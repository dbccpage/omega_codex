import matplotlib.pyplot as plt
import numpy as np

k = 0.5  # Decay constant
y0 = 10.0  # Initial condition y(0)
t_start = 0.0
t_end = 10.0  # End time for simulation
num_steps = 100  # Number of time steps for numerical solution

def analytical_solution(t, k_val, y0_val):
    return y0_val * np.exp(-k_val * t)

def solve_ode_euler(k_val, y0_val, t_start_val, t_end_val, n_steps):
    t_values = np.linspace(t_start_val, t_end_val, n_steps + 1)
    h = t_values[1] - t_values[0]  # Step size
    y_values = np.zeros(n_steps + 1)
    y_values[0] = y0_val

    y_values[1:] = y_values[:-1] + h * (-k_val * y_values[:-1])

    return t_values, y_values

t_numerical, y_numerical = solve_ode_euler(k, y0, t_start, t_end, num_steps)
t_analytical = np.linspace(t_start, t_end, 500)
y_analytical = analytical_solution(t_analytical, k, y0)

plt.figure(figsize=(10, 6))
plt.plot(t_numerical, y_numerical, marker='o', linestyle='-', color='blue', label='Numerical Solution (Euler)')
plt.plot(t_analytical, y_analytical, linestyle='--', color='red', label='Analytical Solution')
plt.xlabel("Time (x)")
plt.ylabel("y(x)")
plt.title("Numerical vs. Analytical Solution of dy/dx = -ky")
plt.legend()
plt.grid(True)
plt.show()

print("--- Discussion on Numerical Methods ---")
print("The script uses the forward Euler method to approximate the solution.")
print("Forward Euler is a simple and intuitive method, but it can suffer from accuracy issues,")
print("especially for larger step sizes (h) or over longer integration periods.")
print("The error in Euler's method is proportional to the step size (O(h)).")
print("\nFor improved accuracy, one could consider more sophisticated methods like:")
print("- Backward Euler: Implicit method, generally more stable but requires solving an equation at each step.")
print("- Improved Euler (Heun's Method): A predictor-corrector method with higher accuracy (O(h^2)).")
print("- Runge-Kutta methods (e.g., RK4): Widely used due to their good balance of accuracy and computational cost (O(h^4) for RK4).")
print("\nIn this specific case, with a relatively small k and a moderate number of steps, Euler's method")
print("provides a reasonable approximation. However, for more demanding problems, exploring these")
print("alternative methods would be essential.")

print("\n--- Exploring the Impact of Step Size ---")
plt.figure(figsize=(10, 6))

num_steps_fine = 1000
t_numerical_fine, y_numerical_fine = solve_ode_euler(k, y0, t_start, t_end, num_steps_fine)
plt.plot(t_numerical_fine, y_numerical_fine, linestyle='-', color='green', alpha=0.7, label=f'Numerical (Euler, {num_steps_fine} steps)')

# Uncomment this block to see the impact of a larger step size
# num_steps_coarse = 20
# t_numerical_coarse, y_numerical_coarse = solve_ode_euler(k, y0, t_start, t_end, num_steps_coarse)
# plt.plot(t_numerical_coarse, y_numerical_coarse, marker='x', linestyle='None', color='purple', label=f'Numerical (Euler, {num_steps_coarse} steps)')

plt.plot(t_analytical, y_analytical, linestyle='--', color='red', label='Analytical Solution')
plt.xlabel("Time (x)")
plt.ylabel("y(x)")
plt.title("Impact of Step Size on Numerical Solution")
plt.legend()
plt.grid(True)
plt.show()
print(f"As the number of steps increases (from {num_steps} to {num_steps_fine}), the numerical solution generally")
print("approaches the analytical solution, illustrating the reduction in error with smaller step sizes.")
