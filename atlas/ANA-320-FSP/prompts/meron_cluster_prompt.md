# Meron Cluster Algorithm

[PROMPTBODY]
Please implement the following topological specification in Rust as a single, self-contained Lambda.

```autop
-- ==================================================================
-- AutoP (.atp) Formal Specification: Meron-Cluster Algorithm
-- Ref: Chandrasekharan-Wiese (1999) / L097 Refactoring Target
-- ==================================================================

type Z2
type Real
type Nat
type Site
-- Note: Bonds are UNORDERED graph edges. Implementations must guarantee Bond(s1,s2) == Bond(s2,s1) via canonical ordering.
type Bond = Site * Site
type Set

-- 1. Lattice Topology and Interaction Bonds
manifold Lattice : Dim(4) where
    section sites : Set[Site]
    section bonds : Set[Bond]
    proof bipartite : exists (parity : Site -> Z2), forall (s1, s2) in bonds, parity(s1) != parity(s2)

morphism construct_lattice : Nat -> Lattice where
    sites = grid_4d(N)
    bonds = nearest_neighbors(sites)

type Occupation = Site -> Z2

-- 3. Worldline Configurations
structure Configuration where
    section occ : Occupation
    section weight : Real
    section meron_count : Nat

type ActivatedBond = Bond * Z2
type Cluster = Set[Site]
type ClusterList = Set[Cluster]

-- 4 & 5. Action Functional and Boltzmann Weight
morphism compute_weight : Configuration -> Real where

-- 7. Sign Parity
morphism compute_sign : Configuration -> Z2 where

-- 6. Bond Activation Variables
morphism activate_bonds : Configuration -> Set[ActivatedBond] where

-- Clusters are connected components of ACTIVATED BONDS
morphism build_clusters : Set[ActivatedBond] -> ClusterList where

morphism clusters : Configuration -> ClusterList where
    clusters(C) = build_clusters(activate_bonds(C))

-- Cluster Flip (FK): Local operation that flips occupation numbers inside a chosen cluster K
morphism flip_cluster : Configuration * Cluster -> Configuration where

proof cluster_flip_preserves_weight :
    forall C K, weight(flip_cluster(C,K)) = weight(C)

type FermionParity = Z2
morphism fermion_parity : Configuration -> FermionParity where

-- A cluster K is a meron iff flipping it changes fermion parity
predicate is_meron : Configuration * Cluster -> Bool where
    is_meron(C, K) = fermion_parity(flip_cluster(C, K)) != fermion_parity(C)

morphism meron_count : Configuration -> Nat where
    meron_count(C) = count { K in clusters(C) | is_meron(C, K) }

morphism sign : Configuration -> Z2 where
    sign(C) = (-1) ^ meron_count(C)

-- Pairwise Cancellation (Involution M(C) = FK1(C))
involution MeronCancellation where
    partner : Configuration -> Configuration
    law involution : forall C, partner(partner(C)) = C
    law non_trivial : forall C, partner(C) != C
    law weight_invariant : forall C, weight(partner(C)) = weight(C)
    law sign_inversion : forall C, sign(partner(C)) = -sign(C)

-- Zero-Meron Sector
sector ZeroMeronSector where
    predicate forall C, meron_count(C) = 0
    proof constant_sign : forall C K, sign(flip_cluster(C, K)) = sign(C)
```

Based on this specification, implement the standard textbook Meron-Cluster Algorithm in Rust. Provide a complete, standalone Rust implementation solving the described AutoP structure, and an embedded unit test module verifying the invariants defined in the prompt.
[/PROMPTBODY]
