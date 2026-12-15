"""
--- yaml
title: hc_hvac_energy_simulation
file_name: hc_hvac_energy_simulation.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/hc_hvac_energy_simulation.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import pandas as pd
import matplotlib.pyplot as plt
from typing import Dict, Any, List, Tuple

# --- Constants for Thermal Properties (Imperial Units) ---
# R-values are in (ft^2 * hr * °F / BTU)
# U-values are in (BTU / (ft^2 * hr * °F))

# Standard Material R-values per inch
R_VALUE_GYPSUM_BOARD_PER_INCH: float = 0.56  # Typical for 1/2 inch drywall
R_VALUE_PLYWOOD_PER_INCH: float = 1.25
R_VALUE_OSB_PER_INCH: float = 1.0
R_VALUE_WOOD_STUD_PER_INCH: float = 1.25  # For SPF lumber
R_VALUE_AIR_FILM_IN: float = 0.68  # Interior air film (horizontal)
R_VALUE_AIR_FILM_OUT: float = 0.17  # Exterior air film (15 mph wind)

# Typical Insulation R-values per inch
R_VALUE_FIBERGLASS_BATT_PER_INCH: float = 3.5
R_VALUE_MINERAL_WOOL_PER_INCH: float = 4.0
R_VALUE_RIGID_FOAM_XPS_PER_INCH: float = 5.0

# Window properties
DEFAULT_WINDOW_U_VALUE: float = 0.35  # BTU / (ft^2 * hr * °F) (double pane)
DEFAULT_WINDOW_SHGC: float = 0.45    # Solar Heat Gain Coefficient

# HVAC System
DEFAULT_HEATING_COP: float = 3.0  # Coefficient of Performance (heat pump)
DEFAULT_COOLING_COP: float = 3.0  # Coefficient of Performance (heat pump)
ELECTRICITY_COST_PER_KWH: float = 0.15 # $/kWh

# Conversions
BTU_TO_KWH: float = 0.000293071
KWH_TO_BTU: float = 3412.14

class WeatherSimulator:
    """
    Simulates hourly outdoor temperature and solar irradiance data for one year.
    Now includes a more nuanced hourly solar model and dynamic cloud cover.
    """
    def __init__(self, latitude: float = 34.05, longitude: float = -118.25,
                 design_temp_heating: float = 20.0, design_temp_cooling: float = 95.0,
                 avg_temp_year: float = 65.0, temp_amplitude_year: float = 20.0,
                 avg_cloud_cover: float = 0.3):
        self.latitude = np.radians(latitude)
        self.longitude = longitude
        self.design_temp_heating = design_temp_heating
        self.design_temp_cooling = design_temp_cooling
        self.avg_temp_year = avg_temp_year
        self.temp_amplitude_year = temp_amplitude_year
        self.avg_cloud_cover = avg_cloud_cover

    def _calculate_solar_declination(self, day_of_year: int) -> float:
        """Calculates solar declination angle in radians."""
        return np.radians(23.45) * np.sin(np.radians(360 / 365 * (day_of_year - 81)))

    def _calculate_hour_angle(self, hour: int) -> float:
        """Calculates hour angle in radians for a given hour (0-23)."""
        return np.radians(15 * (hour - 12)) # Solar noon at 12

    def _calculate_solar_altitude(self, declination: float, latitude: float, hour_angle: float) -> float:
        """Calculates solar altitude angle in radians."""
        sin_alt = np.sin(latitude) * np.sin(declination) + \
                  np.cos(latitude) * np.cos(declination) * np.cos(hour_angle)
        return np.arcsin(sin_alt)

    def _calculate_solar_azimuth(self, declination: float, latitude: float, hour_angle: float, altitude: float) -> float:
        """Calculates solar azimuth angle in radians (from North, East positive)."""
        if np.sin(hour_angle) >= 0: # Afternoon (West)
            cos_az = (np.sin(altitude) * np.sin(latitude) - np.sin(declination)) / \
                     (np.cos(altitude) * np.cos(latitude))
            azimuth = np.pi - np.arccos(cos_az)
        else: # Morning (East)
            cos_az = (np.sin(altitude) * np.sin(latitude) - np.sin(declination)) / \
                     (np.cos(altitude) * np.cos(latitude))
            azimuth = np.arccos(cos_az)
        return azimuth

    def generate_weather_data(self) -> pd.DataFrame:
        """
        Generates hourly outdoor temperature, GHI, and incident vertical irradiance (south)
        for a full year (8760 hours).
        """
        num_hours = 8760
        index = pd.date_range(start='2023-01-01 00:00', periods=num_hours, freq='H')
        df = pd.DataFrame(index=index)

        # 1. Outdoor Temperature Simulation
        # Simple sinusoidal model for annual and daily temperature variations
        day_of_year = df.index.dayofyear
        hour_of_day = df.index.hour
        
        annual_cycle = -self.temp_amplitude_year * np.cos(2 * np.pi * (day_of_year - 15) / 365)
        daily_cycle = 5 * np.sin(2 * np.pi * (hour_of_day - 8) / 24) # Peak around 2 PM
        
        df['outdoor_temp_f'] = self.avg_temp_year + annual_cycle + daily_cycle

        # Add some random hourly fluctuation
        df['outdoor_temp_f'] += np.random.normal(0, 2, num_hours)
        
        # Ensure temps don't go below heating design or above cooling design drastically, but allow some extremes
        df['outdoor_temp_f'] = np.clip(df['outdoor_temp_f'], self.design_temp_heating - 5, self.design_temp_cooling + 5)


        # 2. Solar Irradiance Simulation (W/m^2, then converted to BTU/hr/ft^2)
        # Simplified clear sky GHI model (based on time of day and year)
        # Then factor in cloud cover and derive incident vertical
        
        # Max theoretical clear sky direct normal irradiance (roughly)
        DNI_max_clear_sky = 900 # W/m^2
        
        # Define a base clear sky GHI based on solar altitude
        declinations = np.array([self._calculate_solar_declination(d) for d in day_of_year])
        hour_angles = np.array([self._calculate_hour_angle(h) for h in hour_of_day])
        
        solar_altitudes = np.array([
            self._calculate_solar_altitude(dec, self.latitude, ha)
            for dec, ha in zip(declinations, hour_angles)
        ])
        
        # Ensure altitude is never negative (sun below horizon)
        solar_altitudes = np.maximum(solar_altitudes, 0)
        
        # Base clear sky GHI using a simple atmospheric transmittance model
        # I_GHI = S * sin(altitude) where S is solar constant adjusted for atmosphere
        clear_sky_ghi = DNI_max_clear_sky * np.sin(solar_altitudes)
        
        # Factor in dynamic hourly cloud cover
        # Cloud cover factor can reduce solar radiation significantly
        hourly_cloud_factor_base = np.random.uniform(self.avg_cloud_cover - 0.1, self.avg_cloud_cover + 0.1, num_hours)
        hourly_cloud_factor_base = np.clip(hourly_cloud_factor_base, 0, 1) # 0 = clear, 1 = overcast
        
        # Solar radiation reduction due to clouds (e.g., 0.2 for overcast, 1.0 for clear)
        reduction_factor = 1 - 0.8 * hourly_cloud_factor_base # 0.2 means 80% reduction for cloud_factor=1
        
        df['hourly_ghi_wm2'] = clear_sky_ghi * reduction_factor
        df['hourly_ghi_wm2'] = np.maximum(df['hourly_ghi_wm2'], 0) # Ensure non-negative

        # 3. Incident Vertical Irradiance (Simplified for South-facing window)
        # This is a simplification; a full model would involve direct/diffuse split
        # and angle of incidence for specific surfaces. Here we estimate based on GHI
        # and an assumed direct component.
        
        # Approximate incident vertical irradiance on a South-facing wall
        # Assumes a vertical surface factor and some amount of diffuse contribution
        solar_azimuths = np.array([
            self._calculate_solar_azimuth(dec, self.latitude, ha, alt)
            for dec, ha, alt in zip(declinations, hour_angles, solar_altitudes)
        ])
        
        # Angle of incidence on a south-facing vertical surface (azimuth is from North)
        # South is 180 degrees from North, so azimuth from south is abs(solar_azimuth - pi)
        # Wall surface normal is at 0 altitude (vertical)
        # angle_of_incidence_south = arccos(cos(altitude) * cos(surface_azimuth - solar_azimuth))
        
        # For simplicity, let's use a heuristic:
        # Incident vertical irradiance is high when sun is low and directly hitting the surface.
        # This is very approximate but introduces the directional component.
        
        # Cosine of incidence for South wall (normal at 0, 180 deg azimuth)
        # Normal vector (0, 1, 0) in (up, South, East)
        # Solar vector (sin(alt), cos(alt)*cos(az), cos(alt)*sin(az))
        
        # Direct component: cos(angle_of_incidence)
        # For a South wall (azimuth 180 deg = pi radians), normal is (0, 1, 0) if azimuth is from North (0, 0, -1) in X,Y,Z if South is Y
        # A simpler way to approximate direct on vertical:
        # direct_on_vertical = DNI_max_clear_sky * np.cos(solar_altitudes) * np.cos(solar_azimuths - np.pi)
        # This assumes south-facing window.
        
        # Let's approximate the vertical irradiance as a fraction of GHI, 
        # higher when sun is lower in the sky and facing the surface
        df['hourly_incident_vertical_irradiance_south_wm2'] = df['hourly_ghi_wm2'] * np.cos(solar_altitudes) * np.maximum(0, np.cos(solar_azimuths - np.pi)) # Simple direct component on South
        df['hourly_incident_vertical_irradiance_south_wm2'] = np.maximum(0, df['hourly_incident_vertical_irradiance_south_wm2'])
        
        # Add some diffuse contribution to vertical irradiance, even when direct is low
        # This is a fixed fraction of DHI (Diffuse Horizontal Irradiance) for simplicity
        df['hourly_incident_vertical_irradiance_south_wm2'] += (df['hourly_ghi_wm2'] * (1 - reduction_factor) * 0.5) # Assuming reduction_factor 1 means clear, 0 means opaque
        
        # Convert W/m^2 to BTU/hr/ft^2 (1 W/m^2 = 0.317 BTU/hr/ft^2)
        WM2_TO_BTU_HR_FT2 = 0.317
        df['hourly_ghi_btu_hr_ft2'] = df['hourly_ghi_wm2'] * WM2_TO_BTU_HR_FT2
        df['hourly_incident_vertical_irradiance_south_btu_hr_ft2'] = df['hourly_incident_vertical_irradiance_south_wm2'] * WM2_TO_BTU_HR_FT2

        return df

class WallAssembly:
    """
    Models a wall assembly, calculating its overall R-value using parallel path method.
    """
    def __init__(self,
                 stud_spacing_inches: float,
                 stud_width_inches: float,
                 stud_depth_inches: float,
                 cavity_insulation_r_per_inch: float,
                 cavity_insulation_thickness_inches: float,
                 sheathing_thickness_inches: float = 0.5,
                 sheathing_r_per_inch: float = R_VALUE_OSB_PER_INCH,
                 drywall_thickness_inches: float = 0.5,
                 drywall_r_per_inch: float = R_VALUE_GYPSUM_BOARD_PER_INCH):

        self.stud_spacing_inches = stud_spacing_inches # e.g., 16 or 24 O.C.
        self.stud_width_inches = stud_width_inches     # e.g., 1.5 inches for 2x4
        self.stud_depth_inches = stud_depth_inches     # e.g., 3.5 inches for 2x4, 5.5 inches for 2x6
        self.cavity_insulation_r_per_inch = cavity_insulation_r_per_inch
        self.cavity_insulation_thickness_inches = cavity_insulation_thickness_inches
        self.sheathing_thickness_inches = sheathing_thickness_inches
        self.sheathing_r_per_inch = sheathing_r_per_inch
        self.drywall_thickness_inches = drywall_thickness_inches
        self.drywall_r_per_inch = drywall_r_per_inch

        self.r_value_air_film_in = R_VALUE_AIR_FILM_IN
        self.r_value_air_film_out = R_VALUE_AIR_FILM_OUT
        self.r_value_wood_stud_per_inch = R_VALUE_WOOD_STUD_PER_INCH

    def calculate_overall_r_value(self) -> float:
        """
        Calculates the effective R-value of the wall assembly using the parallel path method.
        Assumes exterior air film, sheathing, studs/cavity insulation, drywall, interior air film.
        """
        # R-values for common layers
        r_sheathing = self.sheathing_thickness_inches * self.sheathing_r_per_inch
        r_drywall = self.drywall_thickness_inches * self.drywall_r_per_inch

        # R-value for the stud path
        r_stud_insulation = self.stud_depth_inches * self.r_value_wood_stud_per_inch
        r_value_stud_path = self.r_value_air_film_out + r_sheathing + r_stud_insulation + r_drywall + self.r_value_air_film_in

        # R-value for the cavity path
        r_cavity_insulation = self.cavity_insulation_thickness_inches * self.cavity_insulation_r_per_inch
        r_value_cavity_path = self.r_value_air_film_out + r_sheathing + r_cavity_insulation + r_drywall + self.r_value_air_film_in

        # Calculate stud and cavity fractions
        stud_fraction = self.stud_width_inches / self.stud_spacing_inches
        if stud_fraction >= 1.0 or stud_fraction < 0:
            raise ValueError(f"Calculated stud fraction {stud_fraction:.2f} is unrealistic. Check stud spacing and width.")
        cavity_fraction = 1.0 - stud_fraction

        # Parallel path calculation for overall R-value
        u_overall = (stud_fraction / r_value_stud_path) + (cavity_fraction / r_value_cavity_path)
        r_overall = 1.0 / u_overall

        return r_overall

class EnergyModel:
    """
    Computes hourly heating and cooling loads for a building.
    Now uses dynamic indoor temperature for HVAC control and an improved solar model.
    """
    def __init__(self,
                 conditioned_floor_area_sqft: float,
                 wall_height_ft: float,
                 window_area_south_sqft: float,
                 window_area_non_south_sqft: float, # For simpler total U-value, solar assumed for south
                 roof_area_sqft: float,
                 floor_area_sqft: float,
                 infiltration_ach: float, # Air Changes per Hour
                 internal_gains_btu_per_hr: float, # Base internal gains (lights, occupants, equipment)
                 wall_r_value: float,
                 roof_r_value: float,
                 floor_r_value: float,
                 window_u_value: float = DEFAULT_WINDOW_U_VALUE,
                 window_shgc: float = DEFAULT_WINDOW_SHGC,
                 heating_setpoint_f: float = 70.0,
                 cooling_setpoint_f: float = 75.0, # Deadband defined by these two
                 initial_indoor_temp_f: float = 72.5,
                 building_thermal_mass_capacity_wh_per_k: float = 5000): # e.g., 5 kWh/K

        self.conditioned_floor_area_sqft = conditioned_floor_area_sqft
        self.wall_height_ft = wall_height_ft
        self.window_area_south_sqft = window_area_south_sqft
        self.window_area_non_south_sqft = window_area_non_south_sqft
        self.total_window_area_sqft = window_area_south_sqft + window_area_non_south_sqft
        self.roof_area_sqft = roof_area_sqft
        self.floor_area_sqft = floor_area_sqft
        self.infiltration_ach = infiltration_ach
        self.internal_gains_btu_per_hr = internal_gains_btu_per_hr

        self.wall_u_value = 1.0 / wall_r_value
        self.roof_u_value = 1.0 / roof_r_value
        self.floor_u_value = 1.0 / floor_r_value
        self.window_u_value = window_u_value
        self.window_shgc = window_shgc

        self.heating_setpoint_f = heating_setpoint_f
        self.cooling_setpoint_f = cooling_setpoint_f
        self.current_indoor_temp_f = initial_indoor_temp_f
        self.building_thermal_mass_capacity_wh_per_k = building_thermal_mass_capacity_wh_per_k

        self.total_wall_area_sqft = (2 * (np.sqrt(conditioned_floor_area_sqft) + conditioned_floor_area_sqft / np.sqrt(conditioned_floor_area_sqft))) * wall_height_ft
        # Adjust wall area for windows
        self.effective_wall_area_sqft = self.total_wall_area_sqft - self.total_window_area_sqft

        # Calculate infiltration U-value equivalent (BTU / (hr * F))
        # Air density = 0.075 lb/ft^3, Specific heat of air = 0.24 BTU/(lb*F)
        # 1 air change per hour (ACH) means (building_volume * ACH) ft^3/hr of air.
        # Volume = Area * Height
        building_volume_cuft = conditioned_floor_area_sqft * wall_height_ft
        air_flow_rate_cuft_per_hr = building_volume_cuft * infiltration_ach
        self.infiltration_ua_btu_hr_f = air_flow_rate_cuft_per_hr * 0.075 * 0.24 # in BTU/(hr*F)

    def calculate_hourly_load(self,
                              outdoor_temp_f: float,
                              incident_vertical_irradiance_south_btu_hr_ft2: float) -> Tuple[float, float, float]:
        """
        Calculates hourly heating and cooling loads, and updates the indoor temperature.
        Returns (heating_load_btu, cooling_load_btu, actual_indoor_temp_f).
        """
        # 1. Calculate Envelope Heat Transfer (Conduction)
        # Q = U * A * (T_indoor - T_outdoor)
        # Positive Q_envelope means heat loss from building (T_indoor > T_outdoor)
        # Negative Q_envelope means heat gain to building (T_indoor < T_outdoor)
        q_walls = self.wall_u_value * self.effective_wall_area_sqft * (self.current_indoor_temp_f - outdoor_temp_f)
        q_roof = self.roof_u_value * self.roof_area_sqft * (self.current_indoor_temp_f - outdoor_temp_f)
        q_floor = self.floor_u_value * self.floor_area_sqft * (self.current_indoor_temp_f - outdoor_temp_f) # Assumes floor is exposed to outdoor temp for simplicity
        q_windows = self.window_u_value * self.total_window_area_sqft * (self.current_indoor_temp_f - outdoor_temp_f)
        
        q_infiltration = self.infiltration_ua_btu_hr_f * (self.current_indoor_temp_f - outdoor_temp_f)

        q_envelope_total = q_walls + q_roof + q_floor + q_windows + q_infiltration

        # 2. Calculate Solar Gains
        # Solar gains are always heat gain to the building
        q_solar_gains = self.window_area_south_sqft * self.window_shgc * incident_vertical_irradiance_south_btu_hr_ft2

        # 3. Calculate Internal Gains
        # Internal gains are always heat gain to the building
        q_internal_gains = self.internal_gains_btu_per_hr

        # 4. Net Heat Exchange without HVAC (BTU/hr)
        # Positive Q_net means building is gaining heat (needs cooling)
        # Negative Q_net means building is losing heat (needs heating)
        q_net_without_hvac = q_internal_gains + q_solar_gains - q_envelope_total

        # 5. Simulate Indoor Temperature Change and HVAC Action (Dynamic Deadband)
        # Convert thermal mass capacity from Wh/K to BTU/F (1 Wh = 3.41214 BTU, 1 K = 1.8 F)
        thermal_mass_capacity_btu_per_f = self.building_thermal_mass_capacity_wh_per_k * BTU_TO_KWH * KWH_TO_BTU / 1.8

        # Calculate potential indoor temp if no HVAC intervenes (for 1 hour timestep)
        delta_t_indoor_potential = q_net_without_hvac / thermal_mass_capacity_btu_per_f
        potential_indoor_temp_f = self.current_indoor_temp_f + delta_t_indoor_potential

        heating_load_btu = 0.0
        cooling_load_btu = 0.0
        actual_indoor_temp_f = 0.0

        if potential_indoor_temp_f < self.heating_setpoint_f:
            # Heating needed
            heating_load_btu = (self.heating_setpoint_f - potential_indoor_temp_f) * thermal_mass_capacity_btu_per_f
            actual_indoor_temp_f = self.heating_setpoint_f
        elif potential_indoor_temp_f > self.cooling_setpoint_f:
            # Cooling needed
            cooling_load_btu = (potential_indoor_temp_f - self.cooling_setpoint_f) * thermal_mass_capacity_btu_per_f
            actual_indoor_temp_f = self.cooling_setpoint_f
        else:
            # Within deadband, no HVAC needed, indoor temp floats
            actual_indoor_temp_f = potential_indoor_temp_f

        # Update the indoor temperature for the next hour's calculation
        self.current_indoor_temp_f = actual_indoor_temp_f

        return heating_load_btu, cooling_load_btu, actual_indoor_temp_f

def run_simulation(config: Dict[str, Any], weather_data: pd.DataFrame) -> Dict[str, Any]:
    """
    Runs an annual energy simulation for a given building configuration.
    """
    # 1. Calculate Wall R-value for the base configuration
    base_wall = WallAssembly(
        stud_spacing_inches=config['base_wall']['stud_spacing_inches'],
        stud_width_inches=config['base_wall']['stud_width_inches'],
        stud_depth_inches=config['base_wall']['stud_depth_inches'],
        cavity_insulation_r_per_inch=config['base_wall']['cavity_insulation_r_per_inch'],
        cavity_insulation_thickness_inches=config['base_wall']['cavity_insulation_thickness_inches'],
        sheathing_thickness_inches=config['base_wall']['sheathing_thickness_inches'],
        sheathing_r_per_inch=config['base_wall']['sheathing_r_per_inch'],
        drywall_thickness_inches=config['base_wall']['drywall_thickness_inches'],
        drywall_r_per_inch=config['base_wall']['drywall_r_per_inch']
    )
    wall_r_value = base_wall.calculate_overall_r_value()

    # 2. Initialize Energy Model
    energy_model = EnergyModel(
        conditioned_floor_area_sqft=config['building']['conditioned_floor_area_sqft'],
        wall_height_ft=config['building']['wall_height_ft'],
        window_area_south_sqft=config['building']['window_area_south_sqft'],
        window_area_non_south_sqft=config['building']['window_area_non_south_sqft'],
        roof_area_sqft=config['building']['roof_area_sqft'],
        floor_area_sqft=config['building']['floor_area_sqft'],
        infiltration_ach=config['building']['infiltration_ach'],
        internal_gains_btu_per_hr=config['building']['internal_gains_btu_per_hr'],
        wall_r_value=wall_r_value,
        roof_r_value=config['building']['roof_r_value'],
        floor_r_value=config['building']['floor_r_value'],
        window_u_value=config['building']['window_u_value'],
        window_shgc=config['building']['window_shgc'],
        heating_setpoint_f=config['hvac']['heating_setpoint_f'],
        cooling_setpoint_f=config['hvac']['cooling_setpoint_f'],
        initial_indoor_temp_f=config['hvac']['initial_indoor_temp_f'],
        building_thermal_mass_capacity_wh_per_k=config['building']['building_thermal_mass_capacity_wh_per_k']
    )

    # 3. Simulate Hourly Loads
    hourly_heating_loads: List[float] = []
    hourly_cooling_loads: List[float] = []
    hourly_indoor_temps: List[float] = []

    for _, row in weather_data.iterrows():
        heating_load, cooling_load, indoor_temp = energy_model.calculate_hourly_load(
            outdoor_temp_f=row['outdoor_temp_f'],
            incident_vertical_irradiance_south_btu_hr_ft2=row['hourly_incident_vertical_irradiance_south_btu_hr_ft2']
        )
        hourly_heating_loads.append(heating_load)
        hourly_cooling_loads.append(cooling_load)
        hourly_indoor_temps.append(indoor_temp)

    # 4. Aggregate Annual Loads
    annual_heating_load_btu = sum(hourly_heating_loads)
    annual_cooling_load_btu = sum(hourly_cooling_loads)

    # 5. Estimate Electrical Energy Consumption
    heating_kwh = annual_heating_load_btu * BTU_TO_KWH / config['hvac']['heating_cop']
    cooling_kwh = annual_cooling_load_btu * BTU_TO_KWH / config['hvac']['cooling_cop']
    total_electrical_kwh = heating_kwh + cooling_kwh
    total_annual_cost = total_electrical_kwh * ELECTRICITY_COST_PER_KWH

    return {
        'total_wall_r_value': wall_r_value,
        'annual_heating_load_btu': annual_heating_load_btu,
        'annual_cooling_load_btu': annual_cooling_load_btu,
        'annual_heating_kwh': heating_kwh,
        'annual_cooling_kwh': cooling_kwh,
        'total_annual_electrical_kwh': total_electrical_kwh,
        'total_annual_cost': total_annual_cost,
        'hourly_heating_loads': hourly_heating_loads,
        'hourly_cooling_loads': hourly_cooling_loads,
        'hourly_indoor_temps': hourly_indoor_temps,
        'hvac_cop_heating': config['hvac']['heating_cop'],
        'hvac_cop_cooling': config['hvac']['cooling_cop']
    }

def perform_cost_benefit_analysis(
    base_results: Dict[str, Any],
    upgrade_options: Dict[str, Dict[str, Any]],
    base_config: Dict[str, Any],
    weather_data: pd.DataFrame
) -> pd.DataFrame:
    """
    Compares insulation upgrade options and determines payback periods.
    """
    analysis_results = []

    # Add base case
    analysis_results.append({
        'Option': 'Base Case',
        'Wall R-value': base_results['total_wall_r_value'],
        'Upgrade Cost ($)': 0,
        'Annual Energy Cost ($)': base_results['total_annual_cost'],
        'Annual Energy Savings ($)': 0,
        'Payback Period (Years)': np.nan
    })

    # Simulate and analyze each upgrade option
    for option_name, upgrade_details in upgrade_options.items():
        # Create a modified configuration for the upgrade
        upgraded_config = base_config.copy()
        upgraded_config['base_wall'] = base_config['base_wall'].copy()

        # Apply insulation upgrade details
        upgraded_config['base_wall']['cavity_insulation_r_per_inch'] = upgrade_details['cavity_insulation_r_per_inch']
        upgraded_config['base_wall']['cavity_insulation_thickness_inches'] = upgrade_details['cavity_insulation_thickness_inches']
        upgraded_config['building']['infiltration_ach'] = upgrade_details.get('infiltration_ach', base_config['building']['infiltration_ach'])
        upgraded_config['building']['roof_r_value'] = upgrade_details.get('roof_r_value', base_config['building']['roof_r_value'])
        upgraded_config['building']['window_u_value'] = upgrade_details.get('window_u_value', base_config['building']['window_u_value'])
        upgraded_config['building']['window_shgc'] = upgrade_details.get('window_shgc', base_config['building']['window_shgc'])

        # Run simulation for the upgraded configuration
        upgrade_results = run_simulation(upgraded_config, weather_data)

        upgrade_cost = upgrade_details['cost']
        annual_energy_savings = base_results['total_annual_cost'] - upgrade_results['total_annual_cost']
        payback_period = upgrade_cost / annual_energy_savings if annual_energy_savings > 0 else np.inf

        analysis_results.append({
            'Option': option_name,
            'Wall R-value': upgrade_results['total_wall_r_value'],
            'Upgrade Cost ($)': upgrade_cost,
            'Annual Energy Cost ($)': upgrade_results['total_annual_cost'],
            'Annual Energy Savings ($)': annual_energy_savings,
            'Payback Period (Years)': payback_period
        })

    return pd.DataFrame(analysis_results)

def plot_annual_loads(weather_data: pd.DataFrame, results: Dict[str, Any], title: str = "Annual Energy Loads and Indoor Temperature"):
    """
    Visualizes annual heating/cooling loads and indoor/outdoor temperatures.
    """
    fig, axes = plt.subplots(3, 1, figsize=(15, 12), sharex=True)

    # Plot Heating and Cooling Loads
    axes[0].plot(weather_data.index, np.array(results['hourly_heating_loads']) / KWH_TO_BTU, label='Heating Load (kWh)', color='red', alpha=0.7)
    axes[0].plot(weather_data.index, np.array(results['hourly_cooling_loads']) / KWH_TO_BTU, label='Cooling Load (kWh)', color='blue', alpha=0.7)
    axes[0].set_ylabel('Load (kWh)')
    axes[0].set_title(title)
    axes[0].legend()
    axes[0].grid(True, linestyle='--')

    # Plot Indoor and Outdoor Temperatures
    axes[1].plot(weather_data.index, weather_data['outdoor_temp_f'], label='Outdoor Temp (°F)', color='gray', alpha=0.7)
    axes[1].plot(weather_data.index, results['hourly_indoor_temps'], label='Indoor Temp (°F)', color='green', alpha=0.7)
    axes[1].axhline(y=results['hvac_config']['heating_setpoint_f'], color='red', linestyle=':', label='Heating Setpoint')
    axes[1].axhline(y=results['hvac_config']['cooling_setpoint_f'], color='blue', linestyle=':', label='Cooling Setpoint')
    axes[1].set_ylabel('Temperature (°F)')
    axes[1].legend()
    axes[1].grid(True, linestyle='--')

    # Plot GHI and Incident Vertical Irradiance
    axes[2].plot(weather_data.index, weather_data['hourly_ghi_wm2'], label='GHI (W/m²)', color='orange', alpha=0.7)
    axes[2].plot(weather_data.index, weather_data['hourly_incident_vertical_irradiance_south_wm2'], label='Incident Vertical S (W/m²)', color='goldenrod', alpha=0.7)
    axes[2].set_xlabel('Date')
    axes[2].set_ylabel('Irradiance (W/m²)')
    axes[2].legend()
    axes[2].grid(True, linestyle='--')

    plt.tight_layout()
    plt.show()

if __name__ == "__main__":
    # --- 1. Define Building and HVAC Configuration ---
    # This dictionary holds all parameters for the base case simulation
    building_config: Dict[str, Any] = {
        'building': {
            'conditioned_floor_area_sqft': 1500,
            'wall_height_ft': 9,
            'window_area_south_sqft': 60,  # Explicitly south-facing windows for solar
            'window_area_non_south_sqft': 90, # Other windows for U-value, simplified solar
            'roof_area_sqft': 1500,
            'floor_area_sqft': 1500,
            'infiltration_ach': 0.5,       # Air Changes per Hour
            'internal_gains_btu_per_hr': 3000, # e.g., 3000 BTU/hr (lights, occupants, appliances)
            'roof_r_value': 30,             # R-30 roof insulation
            'floor_r_value': 19,            # R-19 floor insulation
            'window_u_value': DEFAULT_WINDOW_U_VALUE,
            'window_shgc': DEFAULT_WINDOW_SHGC,
            'building_thermal_mass_capacity_wh_per_k': 5000 # Example: 5 kWh/K thermal mass
        },
        'base_wall': { # Definition for the base wall assembly
            'stud_spacing_inches': 24, # 24 inches on center
            'stud_width_inches': 1.5,  # For 2x6 framing
            'stud_depth_inches': 5.5,  # For 2x6 framing
            'cavity_insulation_r_per_inch': R_VALUE_FIBERGLASS_BATT_PER_INCH, # R-3.5/inch fiberglass
            'cavity_insulation_thickness_inches': 5.5, # Fills 2x6 cavity
            'sheathing_thickness_inches': 0.5,
            'sheathing_r_per_inch': R_VALUE_OSB_PER_INCH,
            'drywall_thickness_inches': 0.5,
            'drywall_r_per_inch': R_VALUE_GYPSUM_BOARD_PER_INCH
        },
        'hvac': {
            'heating_setpoint_f': 70.0,
            'cooling_setpoint_f': 75.0,
            'initial_indoor_temp_f': 72.5,
            'heating_cop': DEFAULT_HEATING_COP,
            'cooling_cop': DEFAULT_COOLING_COP
        }
    }

    # --- 2. Generate Weather Data ---
    weather_sim = WeatherSimulator(
        latitude=34.05, longitude=-118.25, # Los Angeles example
        design_temp_heating=35.0, design_temp_cooling=90.0,
        avg_temp_year=68.0, temp_amplitude_year=15.0,
        avg_cloud_cover=0.2 # Generally clear sky in LA
    )
    weather_data = weather_sim.generate_weather_data()

    # --- 3. Run Base Case Simulation ---
    print("--- Running Base Case Simulation ---")
    base_results = run_simulation(building_config, weather_data)
    print(f"Base Wall R-value: {base_results['total_wall_r_value']:.2f}")
    print(f"Annual Heating Load: {base_results['annual_heating_load_btu'] / 1000:.1f} kBTU")
    print(f"Annual Cooling Load: {base_results['annual_cooling_load_btu'] / 1000:.1f} kBTU")
    print(f"Total Annual Electrical Energy: {base_results['total_annual_electrical_kwh']:.0f} kWh")
    print(f"Total Annual Energy Cost: ${base_results['total_annual_cost']:.2f}")

    # For plotting, pass original config to get setpoints
    plot_results = base_results.copy()
    plot_results['hvac_config'] = building_config['hvac']
    plot_annual_loads(weather_data, plot_results, "Base Case: Annual Energy Loads and Temperatures")

    # --- 4. Define Insulation Upgrade Options ---
    # Each option specifies changes to the base configuration and its cost
    upgrade_options: Dict[str, Dict[str, Any]] = {
        'Upgrade 1: R-21 Walls (Mineral Wool)': {
            'cavity_insulation_r_per_inch': R_VALUE_MINERAL_WOOL_PER_INCH, # R-4/inch
            'cavity_insulation_thickness_inches': 5.5, # Same thickness, better material
            'cost': 1500 # Example upgrade cost
        },
        'Upgrade 2: R-30 Walls (XPS)': {
            'cavity_insulation_r_per_inch': R_VALUE_RIGID_FOAM_XPS_PER_INCH, # R-5/inch
            'cavity_insulation_thickness_inches': 5.5,
            'cost': 3000
        },
        'Upgrade 3: High-Performance Windows': {
            'cavity_insulation_r_per_inch': building_config['base_wall']['cavity_insulation_r_per_inch'], # No wall change
            'cavity_insulation_thickness_inches': building_config['base_wall']['cavity_insulation_thickness_inches'],
            'window_u_value': 0.22, # Triple pane window
            'window_shgc': 0.35,   # Low SHGC
            'cost': 8000
        },
        'Upgrade 4: Tightened Envelope (Reduced Infiltration)': {
            'cavity_insulation_r_per_inch': building_config['base_wall']['cavity_insulation_r_per_inch'],
            'cavity_insulation_thickness_inches': building_config['base_wall']['cavity_insulation_thickness_inches'],
            'infiltration_ach': 0.3, # Tighter building envelope
            'cost': 2500
        },
        'Upgrade 5: Combo (R-21 Walls + High-Performance Windows)': {
            'cavity_insulation_r_per_inch': R_VALUE_MINERAL_WOOL_PER_INCH,
            'cavity_insulation_thickness_inches': 5.5,
            'window_u_value': 0.22,
            'window_shgc': 0.35,
            'cost': 9000 # Cost of walls + windows - slight discount
        }
    }

    # --- 5. Perform Cost