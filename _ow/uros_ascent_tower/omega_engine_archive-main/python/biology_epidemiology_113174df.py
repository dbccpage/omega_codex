"""
--- yaml
title: biology_epidemiology_113174df
file_name: biology_epidemiology_113174df.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/biology_epidemiology_113174df.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import numpy as np
import matplotlib.pyplot as plt
import networkx as nx
from typing import List, Dict, Tuple

class Patch:
    """Represents a single subpopulation (patch) in the metapopulation."""

    def __init__(self, patch_id: int, initial_susceptible: int, 
                 initial_exposed: int = 0, initial_infected: int = 0, initial_recovered: int = 0):
        self.id = patch_id
        self.S = initial_susceptible
        self.E = initial_exposed
        self.I = initial_infected
        self.R = initial_recovered
        self.N = self.S + self.E + self.I + self.R

        # Counter for R0 calculation: tracks new S->E transitions in this time step
        self.secondary_infections_generated_this_step = 0

    def __repr__(self) -> str:
        """String representation of the Patch object."""
        return (f"Patch {self.id}: S={self.S}, E={self.E}, I={self.I}, R={self.R}, N={self.N}, "
                f"New Inf={self.secondary_infections_generated_this_step}")

    def get_state(self) -> Dict[str, int]:
        """Returns the current SEIR and N counts as a dictionary."""
        return {'S': self.S, 'E': self.E, 'I': self.I, 'R': self.R, 'N': self.N}

    def update_state(self, new_S: int, new_E: int, new_I: int, new_R: int):
        """Updates the patch's SEIR counts and recalculates N."""
        self.S = max(0, new_S)
        self.E = max(0, new_E)
        self.I = max(0, new_I)
        self.R = max(0, new_R)
        self.N = self.S + self.E + self.I + self.R

    def reset_secondary_infections_counter(self):
        """Resets the counter for secondary infections generated in a time step."""
        self.secondary_infections_generated_this_step = 0

class Metapopulation:
    """
    Manages the collection of patches, their interconnections, and simulates
    stochastic SEIR dynamics with spatial movement.
    """

    def __init__(self, num_patches: int, N_per_patch: int, beta: float, sigma: float, 
                 gamma: float, move_rate: float, dt: float, adjacency_matrix: np.ndarray = None):
        """
        Initializes the metapopulation model.

        Args:
            num_patches (int): The total number of patches in the metapopulation.
            N_per_patch (int): The initial total population size for each patch.
            beta (float): The effective contact rate (infection rate S -> E).
            sigma (float): The rate of progression from Exposed to Infected (1/latent period).
            gamma (float): The rate of recovery from Infected to Recovered (1/infectious period).
            move_rate (float): The per-individual rate of movement between connected patches per time unit.
            dt (float): The time step for the simulation (e.g., 0.1 days).
            adjacency_matrix (np.ndarray, optional): A square numpy array defining patch connections.
                                                    If None, a random graph is generated.
                                                    Defaults to None.
        """
        self.num_patches = num_patches
        self.N_per_patch = N_per_patch
        self.beta = beta
        self.sigma = sigma
        self.gamma = gamma
        self.move_rate = move_rate
        self.dt = dt

        self.patches: List[Patch] = []
        for i in range(num_patches):
            self.patches.append(Patch(i, N_per_patch, 0, 0, 0)) # All initially susceptible

        if adjacency_matrix is None:
            print("Generating a random graph for patch connections (p=0.3)...")
            self.adjacency_matrix = self._generate_random_graph(num_patches, connection_probability=0.3)
        else:
            self.adjacency_matrix = adjacency_matrix
            assert self.adjacency_matrix.shape == (num_patches, num_patches), \
                "Adjacency matrix must be square and match num_patches."
            assert np.all(self.adjacency_matrix == self.adjacency_matrix.T), \
                "Adjacency matrix must be symmetric for undirected movement."
            assert np.all(np.diag(self.adjacency_matrix) == 0), \
                "Adjacency matrix should not have self-loops (diagonal elements should be zero)."

        self.history: List[Dict] = []

    def _generate_random_graph(self, num_nodes: int, connection_probability: float) -> np.ndarray:
        """
        Generates a random Erdos-Renyi graph adjacency matrix.

        Args:
            num_nodes (int): Number of nodes (patches).
            connection_probability (float): Probability of an edge existing between any two nodes.

        Returns:
            np.ndarray: The symmetric adjacency matrix.
        """
        adj = np.zeros((num_nodes, num_nodes), dtype=int)
        for i in range(num_nodes):
            for j in range(i + 1, num_nodes):
                if np.random.rand() < connection_probability:
                    adj[i, j] = 1
                    adj[j, i] = 1
        return adj

    def _stochastic_seir_step_within_patch(self, patch: Patch) -> Tuple[int, int, int, int, int]:
        """
        Calculates the stochastic SEIR transitions within a single patch for one time step (dt).

        Args:
            patch (Patch): The patch object to simulate.

        Returns:
            tuple: (dS, dE, dI, dR, new_infections_count) representing changes
                   for this patch, and the number of new S->E transitions.
        """
        patch.reset_secondary_infections_counter()

        # S -> E (Infection)
        N_eff = patch.N or 1 # Avoid division by zero if patch is empty. If N=0, I must also be 0, so p_inf will be 0.
        p_inf = 1 - np.exp(-self.beta * patch.I / N_eff * self.dt)
        new_E = np.random.binomial(patch.S, p_inf)
        patch.secondary_infections_generated_this_step = new_E

        # E -> I (Latency period ends)
        p_lat = 1 - np.exp(-self.sigma * self.dt)
        new_I_from_E = np.random.binomial(patch.E, p_lat)

        # I -> R (Recovery)
        p_rec = 1 - np.exp(-self.gamma * self.dt)
        new_R_from_I = np.random.binomial(patch.I, p_rec)

        dS = -new_E
        dE = new_E - new_I_from_E
        dI = new_I_from_E - new_R_from_I
        dR = new_R_from_I

        return dS, dE, dI, dR, new_E

    def _stochastic_movement_step(self, current_patch_states: np.ndarray) -> np.ndarray:
        """
        Calculates stochastic movement of individuals between connected patches for one time step (dt).
        Movement rates are assumed symmetrical between connected patches.

        Args:
            current_patch_states (np.ndarray): A NumPy array of shape (num_patches, 5), where
                                                each row contains the [S, E, I, R, N] counts for a patch
                                                at the beginning of the time step.

        Returns:
            np.ndarray: A NumPy array of shape (num_patches, 5), where each row contains the net change
                        in [S, E, I, R, N] for a patch due to movement.
        """
        # Initialize movement deltas for each compartment for each patch
        # Columns: 0=S, 1=E, 2=I, 3=R, 4=N
        movement_deltas = np.zeros((self.num_patches, 5), dtype=int)

        # Probability of an individual moving from patch i to patch j if they are connected
        p_move_per_connection = 1 - np.exp(-self.move_rate * self.dt)

        for i in range(self.num_patches):
            for j in range(i + 1, self.num_patches): # Only consider each unique pair once
                if self.adjacency_matrix[i, j] == 1:
                    # Movement from i to j
                    movers_S_ij = np.random.binomial(current_patch_states[i, 0], p_move_per_connection)
                    movers_E_ij = np.random.binomial(current_patch_states[i, 1], p_move_per_connection)
                    movers_I_ij = np.random.binomial(current_patch_states[i, 2], p_move_per_connection)
                    movers_R_ij = np.random.binomial(current_patch_states[i, 3], p_move_per_connection)

                    # Movement from j to i (symmetrical)
                    movers_S_ji = np.random.binomial(current_patch_states[j, 0], p_move_per_connection)
                    movers_E_ji = np.random.binomial(current_patch_states[j, 1], p_move_per_connection)
                    movers_I_ji = np.random.binomial(current_patch_states[j, 2], p_move_per_connection)
                    movers_R_ji = np.random.binomial(current_patch_states[j, 3], p_move_per_connection)

                    # Update deltas for patch i
                    movement_deltas[i, 0] += (movers_S_ji - movers_S_ij)
                    movement_deltas[i, 1] += (movers_E_ji - movers_E_ij)
                    movement_deltas[i, 2] += (movers_I_ji - movers_I_ij)
                    movement_deltas[i, 3] += (movers_R_ji - movers_R_ij)
                    # The N delta (index 4) is implicitly handled by patch.update_state recalculating N,
                    # but included here for consistency with the 5-column array structure.
                    movement_deltas[i, 4] += (movers_S_ji + movers_E_ji + movers_I_ji + movers_R_ji) - \
                                              (movers_S_ij + movers_E_ij + movers_I_ij + movers_R_ij)

                    # Update deltas for patch j
                    movement_deltas[j, 0] += (movers_S_ij - movers_S_ji)
                    movement_deltas[j, 1] += (movers_E_ij - movers_E_ji)
                    movement_deltas[j, 2] += (movers_I_ij - movers_I_ji)
                    movement_deltas[j, 3] += (movers_R_ij - movers_R_ji)
                    movement_deltas[j, 4] += (movers_S_ij + movers_E_ij + movers_I_ij + movers_R_ij) - \
                                              (movers_S_ji + movers_E_ji + movers_I_ji + movers_R_ji)
        return movement_deltas

    def run_simulation(self, T_max: float, initial_infected_patch_idx: int = 0, initial_infected_count: int = 1) -> float:
        """
        Runs the SEIR metapopulation simulation.
        Stores the state of all patches at each time step in self.history.
        Also calculates and returns the simulated realized reproductive number.

        The "realized reproductive number" (or effective R, R_t, total secondary infections per initial case)
        is calculated as the total number of secondary infections (S->E transitions) observed throughout
        the simulation, divided by the number of initially infected individuals.
        This differs from the classical Basic Reproduction Number (R0), which refers to the average
        secondary infections in a *wholly susceptible* population at the epidemic's outset.
        The simulation accounts for depletion of susceptibles and spatial dynamics.

        Args:
            T_max (float): Total simulation time.
            initial_infected_patch_idx (int, optional): Index of the patch where the outbreak starts. Defaults to 0.
            initial_infected_count (int, optional): Number of infected individuals to start the outbreak with. Defaults to 1.

        Returns:
            float: The realized reproductive number from this simulation run.
        """
        # Reset patches to initial susceptible state
        for patch in self.patches:
            patch.update_state(self.N_per_patch, 0, 0, 0)
            patch.reset_secondary_infections_counter()
        
        # Introduce initial infected individuals in the specified patch
        if self.patches[initial_infected_patch_idx].S < initial_infected_count:
            print(f"Warning: Initial susceptible count in patch {initial_infected_patch_idx} "
                  f"({self.patches[initial_infected_patch_idx].S}) is less than "
                  f"initial infected count ({initial_infected_count}). Adjusting.")
            initial_infected_count = self.patches[initial_infected_patch_idx].S
        
        self.patches[initial_infected_patch_idx].update_state(
            self.N_per_patch - initial_infected_count,
            0,
            initial_infected_count,
            0
        )

        time_steps = int(T_max / self.dt)
        self.history = []
        total_secondary_infections_across_run = 0

        print(f"Starting simulation for {time_steps} steps (T_max={T_max}, dt={self.dt})...")

        for t_step in range(time_steps):
            current_time = (t_step + 1) * self.dt
            
            # Store current patch states (as NumPy array) before any changes for current step calculations.
            # This ensures movement calculations are based on the state *before* SEIR changes.
            # Columns are [S, E, I, R, N]
            current_patch_states_for_movement_array = np.array([[p.S, p.E, p.I, p.R, p.N] for p in self.patches])

            # Step 1: Calculate SEIR transitions within each patch
            seir_deltas_per_patch: List[Dict[str, int]] = []
            for patch in self.patches:
                dS, dE, dI, dR, new_infections = self._stochastic_seir_step_within_patch(patch)
                seir_deltas_per_patch.append({'S': dS, 'E': dE, 'I': dI, 'R': dR})
                total_secondary_infections_across_run += new_infections
            
            # Step 2: Calculate movement between patches
            # This uses the states *at the beginning of the time step* for movers, from the array snapshot.
            # movement_deltas_per_patch is a (num_patches, 5) NumPy array.
            movement_deltas_per_patch: np.ndarray = self._stochastic_movement_step(current_patch_states_for_movement_array)

            # Step 3: Apply all deltas (SEIR and movement) to update patch states simultaneously
            next_patch_states_snapshot: List[Dict[str, int]] = []
            for i, patch in enumerate(self.patches):
                next_S = patch.S + seir_deltas_per_patch[i]['S'] + movement_deltas_per_patch[i, 0]
                next_E = patch.E + seir_deltas_per_patch[i]['E'] + movement_deltas_per_patch[i, 1]
                next_I = patch.I + seir_deltas_per_patch[i]['I'] + movement_deltas_per_patch[i, 2]
                next_R = patch.R + seir_deltas_per_patch[i]['R'] + movement_deltas_per_patch[i, 3]

                # Update the actual patch object
                patch.update_state(next_S, next_E, next_I, next_R)
                next_patch_states_snapshot.append(patch.get_state())

            # Record the state for this time step
            self.history.append({
                'time': current_time,
                'patches_state': next_patch_states_snapshot,
                'total_secondary_infections_this_step': sum(p.secondary_infections_generated_this_step for p in self.patches)
            })
            
            # Stop condition for R0 calculation: if no more infected/exposed individuals, stop early
            if sum(p.I for p in self.patches) == 0 and sum(p.E for p in self.patches) == 0:
                print(f"Outbreak extinguished at time {current_time:.2f}. Stopping simulation early.")
                break

        # Calculate realized_reproductive_number from the simulation run
        if initial_infected_count > 0:
            realized_reproductive_number = total_secondary_infections_across_run / initial_infected_count
        else:
            realized_reproductive_number = 0.0
            print("Warning: Initial infected count was 0, realized reproductive number cannot be calculated.")

        print(f"Total secondary infections generated during the run: {total_secondary_infections_across_run}")
        print(f"Simulated realized reproductive number based on this run: {realized_reproductive_number:.2f}")

        return realized_reproductive_number

    def plot_total_dynamics(self):
        """Plots the total S, E, I, R populations across all patches over time."""
        if not self.history:
            print("No simulation data to plot. Run simulation first.")
            return

        times = [entry['time'] for entry in self.history]
        total_S = []
        total_E = []
        total_I = []
        total_R = []
        total_N = []

        for entry in self.history:
            s_sum, e_sum, i_sum, r_sum, n_sum = 0, 0, 0, 0, 0
            for patch_state in entry['patches_state']:
                s_sum += patch_state['S']
                e_sum += patch_state['E']
                i_sum += patch_state['I']
                r_sum += patch_state['R']
                n_sum += patch_state['N']
            total_S.append(s_sum)
            total_E.append(e_sum)
            total_I.append(i_sum)
            total_R.append(r_sum)
            total_N.append(n_sum)

        plt.figure(figsize=(14, 7))
        plt.plot(times, total_S, label='Total Susceptible', color='skyblue')
        plt.plot(times, total_E, label='Total Exposed', color='orange')
        plt.plot(times, total_I, label='Total Infected', color='red')
        plt.plot(times, total_R, label='Total Recovered', color='green')
        plt.plot(times, total_N, label='Total Population', linestyle=':', color='gray', alpha=0.7)
        plt.xlabel('Time (days)', fontsize=12)
        plt.ylabel('Number of Individuals', fontsize=12)
        plt.title('Metapopulation SEIR Dynamics (Total Population)', fontsize=14)
        plt.legend(fontsize=10)
        plt.grid(True, linestyle='--', alpha=0.6)
        plt.tight_layout()
        plt.show()

    def plot_patch_dynamics(self, patch_idx: int):
        """Plots S, E, I, R dynamics for a specific patch over time."""
        if not self.history:
            print("No simulation data to plot. Run simulation first.")
            return
        if not (0 <= patch_idx < self.num_patches):
            print(f"Invalid patch index: {patch_idx}. Must be between 0 and {self.num_patches - 1}.")
            return

        times = [entry['time'] for entry in self.history]
        S = [entry['patches_state'][patch_idx]['S'] for entry in self.history]
        E = [entry['patches_state'][patch_idx]['E'] for entry in self.history]
        I = [entry['patches_state'][patch_idx]['I'] for entry in self.history]
        R = [entry['patches_state'][patch_idx]['R'] for entry in self.history]
        N = [entry['patches_state'][patch_idx]['N'] for entry in self.history]

        plt.figure(figsize=(14, 7))
        plt.plot(times, S, label='Susceptible', color='skyblue')
        plt.plot(times, E, label='Exposed', color='orange')
        plt.plot(times, I, label='Infected', color='red')
        plt.plot(times, R, label='Recovered', color='green')
        plt.plot(times, N, label='Population (N)', linestyle=':', color='gray', alpha=0.7)
        plt.xlabel('Time (days)', fontsize=12)
        plt.ylabel('Number of Individuals', fontsize=12)
        plt.title(f'SEIR Dynamics for Patch {patch_idx}', fontsize=14)
        plt.legend(fontsize=10)
        plt.grid(True, linestyle='--', alpha=0.6)
        plt.tight_layout()
        plt.show()

    def plot_r0_contribution_over_time(self):
        """Plots the cumulative sum of secondary infections over time, reflecting the accumulation of the realized reproductive number."""
        if not self.history:
            print("No simulation data to plot. Run simulation first.")
            return

        times = [entry['time'] for entry in self.history]
        cumulative_secondary_infections = np.cumsum([entry['total_secondary_infections_this_step'] for entry in self.history])
        
        plt.figure(figsize=(12, 6))
        plt.plot(times, cumulative_secondary_infections, label='Cumulative Secondary Infections', color='purple', linewidth=2)
        plt.xlabel('Time (days)', fontsize=12)
        plt.ylabel('Cumulative Infections Generated', fontsize=12)
        plt.title('Cumulative Secondary Infections Over Time (for Realized Reproductive Number Calculation)', fontsize=14)
        plt.grid(True, linestyle='--', alpha=0.6)
        plt.legend(fontsize=10)
        plt.tight_layout()
        plt.show()

    def visualize_network(self):
        """Visualizes the metapopulation network structure using NetworkX."""
        G = nx.from_numpy_array(self.adjacency_matrix)
        
        plt.figure(figsize=(9, 9))
        pos = nx.spring_layout(G, seed=42)
        
        nx.draw_networkx_nodes(G, pos, node_color='skyblue', node_size=1500, alpha=0.9, linewidths=1.5, edgecolors='darkblue')
        nx.draw_networkx_edges(G, pos, edge_color='gray', width=1.5, alpha=0.7)
        nx.draw_networkx_labels(G, pos, font_size=10, font_weight='bold', font_color='black')
        
        plt.title('Metapopulation Network Structure', fontsize=16)
        plt.axis('off')
        plt.tight_layout()
        plt.show()


if __name__ == "__main__":
    # --- Simulation Parameters ---
    NUM_PATCHES = 6
    N_PER_PATCH = 500
    INITIAL_INFECTED_COUNT = 5
    INITIAL_INFECTED_PATCH = 0

    # Epidemiological parameters (per day rates)
    BETA = 0.4
    SIGMA = 1/5.0
    GAMMA = 1/10.0

    # Movement parameters (per day rates)
    MOVE_RATE = 0.005

    # Simulation time parameters
    DT = 0.1
    T_MAX = 200

    np.random.seed(42) 

    # --- Create Metapopulation Instance ---
    metapop = Metapopulation(NUM_PATCHES, N_PER_PATCH, BETA, SIGMA, GAMMA, MOVE_RATE, DT)

    print("\n--- Metapopulation Setup ---")
    print(f"Number of patches: {metapop.num_patches}")
    print(f"Population per patch: {metapop.N_per_patch}")
    print(f"Adjacency Matrix:\n{metapop.adjacency_matrix}")
    metapop.visualize_network()

    # --- Run the Simulation and Compute Realized Reproductive Number ---
    print("\n--- Running Simulation ---")
    realized_r_value = metapop.run_simulation(T_MAX, INITIAL_INFECTED_PATCH, INITIAL_INFECTED_COUNT)
    print(f"\nFinal Simulated Realized Reproductive Number: {realized_r_value:.2f} (based on initial {INITIAL_INFECTED_COUNT} infections in patch {INITIAL_INFECTED_PATCH})")

    # --- Plotting Results ---
    print("\n--- Plotting Simulation Results ---")
    metapop.plot_total_dynamics()
    metapop.plot_patch_dynamics(INITIAL_INFECTED_PATCH)
    if NUM_PATCHES > 1 and INITIAL_INFECTED_PATCH + 1 < NUM_PATCHES:
        metapop.plot_patch_dynamics(INITIAL_INFECTED_PATCH + 1) 
    
    metapop.plot_r0_contribution_over_time()

    # --- Comparison with Theoretical R0 (Simplified) ---
    # For a simple SEIR model in a single, isolated population, R0 is approximately beta/gamma.
    # This theoretical value ignores spatial structure and stochasticity for simplicity,
    # and assumes a wholly susceptible population at the start.
    theoretical_r0_isolated = BETA / GAMMA
    print(f"\nTheoretical R0 for an isolated SEIR patch (beta/gamma): {theoretical_r0_isolated:.2f}")

    # The simulated 'Realized Reproductive Number' incorporates the effects of spatial spread,
    # stochasticity, and changes in susceptible population over time, offering a more accurate
    # reflection of the outbreak's potential in the context of the modeled metapopulation.