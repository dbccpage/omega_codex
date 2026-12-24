import sympy
from sympy import symbols, Function, Eq, Integral, sqrt # Removed Sum, Derivative as not used in snippet
from sympy.abc import s

# Constants and Variables
gamma, hbar, G_N, c = symbols('gamma hbar G_N c')
ell_P = symbols('ell_P', real=True, positive=True)
kappa = symbols('kappa', real=True, positive=True)
j1, j2, j3 = symbols('j_1 j_2 j_3', integer=True, nonnegative=True)
a, b, c_idx, i_idx, k_idx = symbols('a b c i k', integer=True) # Renamed to avoid collision with 'c' for speed of light
x, p_sym = symbols('x p') # Renamed p_pt to p_sym for clarity, as 'p' is the intersection point symbol
S_surface = symbols('S')
e_sym, e1_sym, e2_sym = symbols('e e_1 e_2')
dx_b, dx_c = symbols('dx^b dx^c')

# Functions and operators
A_a_i = Function('A_a^i') # Connection A_a^i(x)
E_a_i = Function('E^a_i') # Densitised triad E^a_i(x)
h_e = Function('h_e') # Holonomy h_e[A]
Pexp = Function('mathcal{P}exp') # Path ordered exponential
f_i = Function('f^i') # Smearing function for flux
epsilon_abc = Function('epsilon_{abc}') # Levi-Civita symbol
tau_i = Function('\\tau_i') # SU(2) generators
Psi_Gamma_je_iv = Function('\\Psi_{\\Gamma,\\{j_e\\},\\{i_v\\}}') # Spin-network state
J_i_p = Function('\\widehat{J}_i') # Angular momentum operator at p
tau_i_j1 = Function('\\tau_i^{(j_1)}') # su(2) generator for spin j1

# Define fundamental constants
kappa_def = Eq(kappa, 8 * sympy.pi * G_N / c**3)
ell_P_def = Eq(ell_P**2, hbar * G_N / c**3)

# Custom LaTeX formatter to improve output readability and match problem statement
def custom_latex(expr):
    s_expr = sympy.latex(expr)
    # Fix epsilon_abc to be without \operatorname
    s_expr = s_expr.replace(r'\\operatorname{epsilon}_{abc}', r'\\epsilon_{abc}')
    # Remove braces from f^i if sympy adds them, to match f^i
    s_expr = s_expr.replace(r'f^{i}', r'f^i')
    # Correct A_a^i rendering (from A^{a}_{i} to A_a^i)
    s_expr = s_expr.replace(r'A^{a}_{i}', r'A_a^i')
    # Correct E^a_i rendering (from E^{a}_{i} to E^a_i)
    s_expr = s_expr.replace(r'E^{a}_{i}', r'E^a_i')
    # Correct tau_i rendering (from \tau_{i} to \tau_i)
    s_expr = s_expr.replace(r'\\tau_{i}', r'\\tau_i')
    return s_expr