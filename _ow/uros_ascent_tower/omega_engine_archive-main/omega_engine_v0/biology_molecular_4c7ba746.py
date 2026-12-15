"""
--- yaml
title: biology_molecular_4c7ba746
file_name: biology_molecular_4c7ba746.py
file_location: ~/anomalon/anomalon_kernel/application/engines/hardened_lambdas/biology_molecular_4c7ba746.py
status: Goo
invariance_level: Tier 0
logic_system: Subobject Classifier (Omega)
substrate: Python
---
"""

import random
import matplotlib.pyplot as plt
import numpy as np

# --- Global Constants for Lattice Operations ---
ADJACENT_DELTAS: list[tuple[int, int]] = [(-1, 0), (1, 0), (0, -1), (0, 1)] # Possible movements (up, down, left, right)

class Protein:
    """
    Represents a protein on a 2D square lattice using the HP model.
    The protein is a sequence of H (Hydrophobic) and P (Polar) amino acids.
    """
    def __init__(self, sequence: str):
        if not sequence:
            raise ValueError("Protein sequence cannot be empty.")
        self.sequence = sequence
        self.length = len(sequence)
        # Initialize the protein as a straight line to ensure self-avoidance
        self.coordinates: list[tuple[int, int]] = self._initialize_linear_chain()
        # A set for quick lookup of occupied lattice sites
        self._occupied_sites: set[tuple[int, int]] = set(self.coordinates)

    def _initialize_linear_chain(self) -> list[tuple[int, int]]:
        """Initializes the protein as a straight line along the x-axis."""
        coords = []
        for i in range(self.length):
            coords.append((i, 0))
        return coords

    @staticmethod
    def _are_adjacent(coord1: tuple[int, int], coord2: tuple[int, int]) -> bool:
        """Checks if two coordinates are adjacent on the 2D square lattice."""
        return abs(coord1[0] - coord2[0]) + abs(coord1[1] - coord2[1]) == 1

    def calculate_energy(self) -> int:
        """
        Calculates the energy of the current protein conformation.
        Energy is defined as -1 for each *non-sequential* H-H contact on the lattice.
        P-P, P-H, H-P contacts contribute 0 energy.
        """
        energy = 0
        h_indices = [i for i, aa in enumerate(self.sequence) if aa == 'H']

        for i in range(len(h_indices)):
            for j in range(i + 1, len(h_indices)):
                idx1 = h_indices[i]
                idx2 = h_indices[j]

                # Only consider non-sequential H-H pairs for energy calculation
                if abs(idx1 - idx2) > 1:
                    coord1 = self.coordinates[idx1]
                    coord2 = self.coordinates[idx2]

                    # If two non-sequential H residues are adjacent, they form a favorable contact
                    if Protein._are_adjacent(coord1, coord2):
                        energy -= 1 # Each such contact reduces energy by 1 (favorable)

        return energy

    def propose_move(self) -> tuple[bool, int | None, tuple[int, int] | None]:
        """
        Proposes a random Monte Carlo move: either an end move or a kink move.
        Returns a tuple: (success_status, index_of_moved_residue, new_coordinate_for_residue)
        Success_status is True if a valid move could be generated.
        """
        move_type = random.choice(['end', 'kink'])

        if move_type == 'end':
            return self._try_end_move()
        # The 'elif' ensures only one move type is attempted
        elif move_type == 'kink':
            return self._try_kink_move()
        
        # This part should be unreachable if random.choice only returns 'end' or 'kink'
        return False, None, None

    def _try_end_move(self) -> tuple[bool, int | None, tuple[int, int] | None]:
        """
        Attempts to move one of the end residues (first or last) to an adjacent empty spot.
        Ensures connectivity and self-avoidance.
        """
        if self.length <= 1:
            return False, None, None

        index_to_move = random.choice([0, self.length - 1])
        current_coord = self.coordinates[index_to_move]

        # The end residue must remain connected to its only neighbor
        fixed_neighbor_coord = self.coordinates[1] if index_to_move == 0 else self.coordinates[self.length - 2]

        possible_new_coords = []
        for dx, dy in ADJACENT_DELTAS:
            new_coord = (current_coord[0] + dx, current_coord[1] + dy)
            
            # 1. New position must be adjacent to the fixed neighbor
            if not Protein._are_adjacent(new_coord, fixed_neighbor_coord):
                continue
            
            # 2. New position must not be where the fixed neighbor already is (prevents bond collapse)
            if new_coord == fixed_neighbor_coord:
                continue 

            # 3. New position must be empty (not occupied by any *other* residue in the protein)
            # The current_coord is 'logically freed up' for this check, so we ensure the new_coord
            # doesn't collide with any other residue, nor stay in the same spot (making it a non-move).
            if new_coord in self._occupied_sites and new_coord != current_coord:
                continue 

            possible_new_coords.append(new_coord)

        if not possible_new_coords:
            return False, None, None

        new_coord = random.choice(possible_new_coords)
        return True, index_to_move, new_coord

    def _try_kink_move(self) -> tuple[bool, int | None, tuple[int, int] | None]:
        """
        Attempts a 'kink' or 'corner' move for an internal residue.
        For a segment A-B-C, if A and C are not adjacent, B can potentially move
        to a new position B' such that A-B'-C remains connected and B' is empty.
        """
        if self.length < 3: # Need at least 3 residues (A-B-C) for a kink move
            return False, None, None

        # Select an internal residue (not the first or the last)
        index_to_move = random.randint(1, self.length - 2)

        # Get the coordinates of the chosen residue (B) and its neighbors (A, C)
        coord_prev = self.coordinates[index_to_move - 1] # A
        coord_current = self.coordinates[index_to_move]   # B
        coord_next = self.coordinates[index_to_move + 1]   # C

        # A kink move is only considered if A and C are *not* directly adjacent.
        # This prevents breaking connectivity or self-avoidance in compact Z-like conformations.
        if Protein._are_adjacent(coord_prev, coord_next):
            return False, None, None 

        # Calculate the potential new position for B (let's call it B').
        # This formula finds the unique lattice point that would be adjacent to both A and C,
        # given A, B, C form a 'corner' (L-shape) or are collinear.
        new_x = coord_prev[0] + coord_next[0] - coord_current[0]
        new_y = coord_prev[1] + coord_next[1] - coord_current[1]
        new_coord = (new_x, new_y)

        # Explicitly check if the new position is the same as the current (a non-move)
        if new_coord == coord_current:
            return False, None, None

        # Check validity of the proposed new position (B'):
        # 1. B' must not overlap with A or C (its fixed neighbors)
        if new_coord == coord_prev or new_coord == coord_next:
            return False, None, None 

        # 2. B' must not be occupied by any *other* residue in the protein
        # The current_coord is logically freed up, so we check against all occupied sites
        # excluding the current position.
        if new_coord in self._occupied_sites and new_coord != coord_current:
            return False, None, None

        return True, index_to_move, new_coord

    def apply_move(self, index: int, new_coord: tuple[int, int]):
        """Applies a proposed move to the protein's coordinates and updates internal state."""
        old_coord = self.coordinates[index]
        self.coordinates[index] = new_coord
        self._occupied_sites.remove(old_coord)
        self._occupied_sites.add(new_coord)

    def get_state(self) -> tuple[list[tuple[int, int]], set[tuple[int, int]]]:
        """
        Returns a shallow copy of the current protein state (coordinates and occupied sites).
        A shallow copy is sufficient as coordinates are lists of immutable tuples, and occupied_sites is a set of immutable tuples.
        """
        return self.coordinates.copy(), self._occupied_sites.copy()

    def set_state(self, coordinates: list[tuple[int, int]], occupied_sites: set[tuple[int, int]]):
        """Restores the protein to a previously saved state."""
        self.coordinates = coordinates
        self._occupied_sites = occupied_sites


def monte_carlo_simulation(protein_sequence: str, num_steps: int, temperature: float) -> tuple[list[int], Protein]:
    """
    Simulates protein folding using Monte Carlo sampling and the Metropolis criterion.
    Tracks and returns the energy of the protein at each accepted step.

    Args:
        protein_sequence (str): The HP sequence of the protein (e.g., "HPHPPHPH").
        num_steps (int): The total number of Monte Carlo steps to perform.
        temperature (float): The simulation temperature (T) for the Metropolis criterion.
                             Higher T allows more uphill (unfavorable) moves, promoting exploration.

    Returns:
        tuple: A list of energies recorded, and the final Protein object.
    """
    protein = Protein(protein_sequence)
    energies: list[int] = []
    
    current_energy = protein.calculate_energy()
    energies.append(current_energy)

    print(f"Initial protein conformation: {protein.coordinates}")
    print(f"Initial energy: {current_energy}")

    for step in range(num_steps):
        old_coords, old_occupied_sites = protein.get_state()
        
        success, index_to_move, new_coord = protein.propose_move()

        if not success:
            energies.append(current_energy)
            continue

        # MyPy type check: index_to_move and new_coord are guaranteed not None if success is True.
        protein.apply_move(index_to_move, new_coord) # type: ignore
        new_energy = protein.calculate_energy()

        if new_energy <= current_energy:
            current_energy = new_energy
        else:
            # For unfavorable moves, accept with a probability based on temperature.
            # If temperature is 0, only strictly favorable or equal energy moves are accepted.
            if temperature > 0:
                acceptance_prob = np.exp(-(new_energy - current_energy) / temperature)
                if random.random() < acceptance_prob:
                    current_energy = new_energy
                else:
                    protein.set_state(old_coords, old_occupied_sites)
            else: # temperature is 0, reject uphill moves
                protein.set_state(old_coords, old_occupied_sites)

        energies.append(current_energy)

        if (step + 1) % (num_steps // 10 if num_steps >= 10 else 1) == 0:
            print(f"Step {step + 1}/{num_steps}, Current Energy: {current_energy}")

    print(f"\nSimulation Finished. Final Energy: {current_energy}")
    return energies, protein


def plot_energy_histogram(energies: list[int], title: str = 'Energy Histogram of Protein Conformations'):
    """
    Plots a histogram of the recorded energies, representing the sampled energy landscape.
    """
    if not energies:
        print("No energies to plot for histogram.")
        return

    plt.figure(figsize=(10, 6))
    min_e = min(energies)
    max_e = max(energies)
    bins = np.arange(min_e, max_e + 2) - 0.5 # Center bins on integer energies
    
    plt.hist(energies, bins=bins, edgecolor='black', alpha=0.7, rwidth=0.8)
    
    plt.title(title, fontsize=16)
    plt.xlabel('Energy', fontsize=14)
    plt.ylabel('Frequency', fontsize=14)
    plt.xticks(np.arange(min_e, max_e + 1, 1))
    plt.grid(axis='y', alpha=0.75, linestyle='--')
    plt.tick_params(axis='both', which='major', labelsize=12)
    plt.tight_layout()
    plt.show()

def plot_protein_conformation(protein_obj: Protein, title: str = "Protein Conformation"):
    """
    Plots the protein's conformation on the 2D lattice.
    H residues are red, P residues are blue.
    Non-sequential H-H contacts (contributing to energy) are shown with green dotted lines.
    """
    coords = np.array(protein_obj.coordinates)
    sequence = protein_obj.sequence

    plt.figure(figsize=(8, 8))
    
    # Plot bonds between adjacent residues in the sequence
    if coords.shape[0] > 1:
        plt.plot(coords[:, 0], coords[:, 1], '-', color='gray', linewidth=2, zorder=1)

    # Plot individual residues
    for i, (x, y) in enumerate(coords):
        color = 'red' if sequence[i] == 'H' else 'blue'
        plt.scatter(x, y, color=color, s=400, zorder=2, edgecolors='black', linewidth=1)
        plt.text(x, y, sequence[i], color='white', ha='center', va='center', fontsize=14, fontweight='bold', zorder=3)

    # Plot non-sequential H-H contacts (energy contributors)
    h_indices = [i for i, aa in enumerate(sequence) if aa == 'H']
    for i in range(len(h_indices)):
        for j in range(i + 1, len(h_indices)):
            idx1 = h_indices[i]
            idx2 = h_indices[j]
            if abs(idx1 - idx2) > 1: # Check for non-sequentiality
                coord1 = coords[idx1]
                coord2 = coords[idx2]
                if Protein._are_adjacent(coord1, coord2):
                    plt.plot([coord1[0], coord2[0]], [coord1[1], coord2[1]], ':', 
                             color='green', linewidth=4, alpha=0.8, zorder=0)

    plt.title(f"{title}\nEnergy: {protein_obj.calculate_energy()}", fontsize=16)
    plt.xlabel('X-coordinate', fontsize=12)
    plt.ylabel('Y-coordinate', fontsize=12)
    
    # Set axis limits and aspect ratio for a clear lattice view
    if coords.size > 0:
        x_min, x_max = coords[:, 0].min(), coords[:, 0].max()
        y_min, y_max = coords[:, 1].min(), coords[:, 1].max()
        # Add padding to the plot limits
        max_dim = max(x_max - x_min, y_max - y_min) + 2
        center_x = (x_min + x_max) / 2
        center_y = (y_min + y_max) / 2
        plt.xlim(center_x - max_dim / 2, center_x + max_dim / 2)
        plt.ylim(center_y - max_dim / 2, center_y + max_dim / 2)
    else: # Handle case for empty coordinates (e.g., if protein sequence was single residue)
        plt.xlim(-1, 1)
        plt.ylim(-1, 1)

    plt.gca().set_aspect('equal', adjustable='box')
    plt.grid(True, linestyle='--', alpha=0.6)
    plt.tick_params(axis='both', which='major', labelsize=10)
    plt.tight_layout()
    plt.show()


# --- Main Simulation Execution ---
if __name__ == "__main__":
    # --- Configuration Parameters ---
    protein_sequence_to_simulate = "HPHPPHPH" # Length 8, target energy -4
    
    num_monte_carlo_steps = 500000
    simulation_temperature = 0.5

    print("--- Starting Protein Folding Simulation ---")
    print(f"Protein Sequence: {protein_sequence_to_simulate}")
    print(f"Number of Monte Carlo Steps: {num_monte_carlo_steps}")
    print(f"Simulation Temperature (T): {simulation_temperature}\n")

    # 1. Plot the initial linear conformation
    initial_protein = Protein(protein_sequence_to_simulate)
    plot_protein_conformation(initial_protein, title="Initial Protein Conformation (Linear Chain)")

    # 2. Run the Monte Carlo simulation
    all_energies, final_protein_conformation = monte_carlo_simulation(
        protein_sequence_to_simulate, num_monte_carlo_steps, simulation_temperature
    )

    # 3. Plot the histogram of sampled energies
    plot_energy_histogram(all_energies, title='Energy Histogram of Sampled Conformations')

    # 4. Plot the final protein conformation reached by the simulation
    plot_protein_conformation(final_protein_conformation, title="Final Protein Conformation (Simulated)")

    print("\n--- Simulation Complete ---")
    print(f"Min Energy Observed: {min(all_energies)}")
    print(f"Max Energy Observed: {max(all_energies)}")
    print(f"Average Energy: {np.mean(all_energies):.2f}")