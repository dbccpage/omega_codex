import numpy as np

def restriction(src, dst):
    if src == dst:
        return 1
    if dst == 'empty':
        return 0
    return 0

def intersect(*args):
    if all(a == 0 for a in args):
        return 0
    if all(a == 1 for a in args):
        return 1
    return 'empty'

def get_space(tup):
    return intersect(*tup)

def c_dim(n):
    return 2**n

def generate_tuples(n):
    return [tuple((i >> j) & 1 for j in range(n-1, -1, -1)) for i in range(2**n)]

def coboundary_matrix(n):
    # n is the degree of the cochain, so δ_n: C^n -> C^{n+1}
    # C^n has 2^(n+1) basis elements
    # C^{n+1} has 2^(n+2) basis elements
    
    tuples_n = generate_tuples(n+1)
    tuples_np1 = generate_tuples(n+2)
    
    dim_in = c_dim(n+1)
    dim_out = c_dim(n+2)
    
    M = np.zeros((dim_out, dim_in), dtype=int)
    
    for i_out, tup_out in enumerate(tuples_np1):
        target_space = get_space(tup_out)
        for k in range(n+2):
            sign = 1 # We are over Z2, so sign is 1
            tup_in = tuple(tup_out[:k] + tup_out[k+1:])
            i_in = tuples_n.index(tup_in)
            source_space = get_space(tup_in)
            
            # value of F(tup_in) restricted to target_space
            r = restriction(source_space, target_space)
            if r == 1:
                M[i_out, i_in] = (M[i_out, i_in] + 1) % 2
                
    return M

def rank_z2(M):
    A = np.copy(M)
    rows, cols = A.shape
    r = 0
    for c in range(cols):
        pivot = r
        while pivot < rows and A[pivot, c] == 0:
            pivot += 1
        if pivot == rows:
            continue
        A[[r, pivot]] = A[[pivot, r]]
        for i in range(rows):
            if i != r and A[i, c] == 1:
                A[i] = (A[i] + A[r]) % 2
        r += 1
    return r

def compute_cohomology():
    D0 = coboundary_matrix(0)
    D1 = coboundary_matrix(1)
    D2 = coboundary_matrix(2)
    D3 = coboundary_matrix(3)
    
    # rank of D0
    r0 = rank_z2(D0)
    # ker of D0 is cols - rank
    k0 = D0.shape[1] - r0
    
    r1 = rank_z2(D1)
    k1 = D1.shape[1] - r1
    
    r2 = rank_z2(D2)
    k2 = D2.shape[1] - r2
    
    r3 = rank_z2(D3)
    k3 = D3.shape[1] - r3
    
    print(f"dim C0: {D0.shape[1]}")
    print(f"dim C1: {D1.shape[1]}")
    print(f"dim C2: {D2.shape[1]}")
    print(f"dim C3: {D3.shape[1]}")
    
    print(f"H0 dim: {k0 - 0}")
    print(f"H1 dim: {k1 - r0}")
    print(f"H2 dim: {k2 - r1}")
    print(f"H3 dim: {k3 - r2}")

compute_cohomology()

