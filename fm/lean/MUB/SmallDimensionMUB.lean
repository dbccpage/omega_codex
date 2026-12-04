/-!
# Small-Dimension MUB Constructions, Tomography Inversion, and Contextuality Obstructions

Core Lean 4.33.0 only (zero Mathlib, zero `sorry`, zero `native_decide`,
zero user-defined axioms). AuthorityEffect: None.

Cleanly namespaced, warning-free synthesis of four small-dimension MUB modules
(all historical intake copies preserved byte-identical):
1. Section 1 (`d = 2` over `Z[i]`, from `MubPrimePowerConstruction.lean`):
   complete 3-MUB family + repeated-basis negative control.
2. Section 2 (`d = 2` Clifton–Kent octahedral obstruction, from
   `OctahedralMubCliftonKent.lean`): Bloch radius squared `3 > 1` on all eight
   deterministic vertices + physical-eigenstate control.
3. Section 3 (`d = 3` 4-MUB tomography inversion, from
   `MubTomographyInversion.lean`): generalized exact inversion across all four
   bases and all three outcomes (no `Prop`-field `Repr` derive).
4. Section 4 (`d = 4` 5-MUB isotropic 15-Pauli partition and Clifton–Kent
   scalar purity `4 > 1`, from `Mub4GaloisFieldContextuality.lean`): bracket
   indexing `line[i]` (zero deprecated `List.get`), full formal certification
   of binary coordinates, non-identity, `F_2^4` XOR subgroup closure across all
   5 lines, and non-commutation across all 10 distinct line pairs.
-/

namespace MUB.SmallDimensionMUB

-- ============================================================================
-- Section 1: Dimension-2 complete 3-MUB family over Z[i]
-- ============================================================================

abbrev Gauss := Int × Int

def gadd (a b : Gauss) : Gauss := (a.1 + b.1, a.2 + b.2)

def gmul (a b : Gauss) : Gauss :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def gconj (a : Gauss) : Gauss := (a.1, -a.2)

def gnorm (a : Gauss) : Int := a.1 * a.1 + a.2 * a.2

abbrev Vec2G := Gauss × Gauss

def ip (u v : Vec2G) : Gauss :=
  gadd (gmul (gconj u.1) v.1) (gmul (gconj u.2) v.2)

def vnorm (u : Vec2G) : Int := gnorm u.1 + gnorm u.2

def balanced (u v : Vec2G) : Prop :=
  gnorm (ip u v) * 2 = vnorm u * vnorm v

def z0 : Vec2G := ((1, 0), (0, 0))
def z1 : Vec2G := ((0, 0), (1, 0))
def x0 : Vec2G := ((1, 0), (1, 0))
def x1 : Vec2G := ((1, 0), (-1, 0))
def y0 : Vec2G := ((1, 0), (0, 1))
def y1 : Vec2G := ((1, 0), (0, -1))

def chi (b : Bool) : Int := if b then -1 else 1

theorem i_squared : gmul (0, 1) (0, 1) = (-1, 0) := by decide

theorem squared_norms :
    vnorm z0 = 1 ∧ vnorm z1 = 1 ∧
      vnorm x0 = 2 ∧ vnorm x1 = 2 ∧
        vnorm y0 = 2 ∧ vnorm y1 = 2 := by decide

theorem self_inner :
    ip z0 z0 = (1, 0) ∧ ip z1 z1 = (1, 0) ∧
      ip x0 x0 = (2, 0) ∧ ip x1 x1 = (2, 0) ∧
        ip y0 y0 = (2, 0) ∧ ip y1 y1 = (2, 0) := by decide

theorem basis_orthogonal :
    ip z0 z1 = (0, 0) ∧ ip x0 x1 = (0, 0) ∧ ip y0 y1 = (0, 0) := by decide

theorem cross_unbiased :
    balanced z0 x0 ∧ balanced z0 x1 ∧ balanced z1 x0 ∧ balanced z1 x1 ∧
      balanced z0 y0 ∧ balanced z0 y1 ∧ balanced z1 y0 ∧ balanced z1 y1 ∧
        balanced x0 y0 ∧ balanced x0 y1 ∧ balanced x1 y0 ∧ balanced x1 y1 := by
  unfold balanced ip vnorm gnorm gadd gmul gconj z0 z1 x0 x1 y0 y1
  decide

theorem char_values : chi false = 1 ∧ chi true = -1 := by decide

theorem char_of_double :
    (false ^^ false) = false ∧ (true ^^ true) = false ∧
      chi (false ^^ false) = 1 ∧ chi (true ^^ true) = 1 := by decide

/-- Negative control: repeating the `Z` basis violates mutual unbiasedness (`1 * 2 ≠ 1 * 1`). -/
theorem repeated_z_basis_not_unbiased : ¬ balanced z0 z0 := by
  unfold balanced ip vnorm gnorm gadd gmul gconj z0
  decide

-- ============================================================================
-- Section 2: Dimension-2 Clifton–Kent octahedral Bloch obstruction
-- ============================================================================

theorem binary_spin_squared (x : Int) (h : x = 0 ∨ x = 1) :
    (2 * x - 1) ^ 2 = 1 := by
  rcases h with rfl | rfl <;> decide

structure MUBVertex where
  xz : Int
  xx : Int
  xy : Int
  hz : xz = 0 ∨ xz = 1
  hx : xx = 0 ∨ xx = 1
  hy : xy = 0 ∨ xy = 1

def bloch_radius_sq (v : MUBVertex) : Int :=
  (2 * v.xz - 1) ^ 2 + (2 * v.xx - 1) ^ 2 + (2 * v.xy - 1) ^ 2

theorem octahedral_bloch_radius_sq_is_three (v : MUBVertex) :
    bloch_radius_sq v = 3 := by
  dsimp [bloch_radius_sq]
  rw [binary_spin_squared v.xz v.hz,
      binary_spin_squared v.xx v.hx,
      binary_spin_squared v.xy v.hy]
  rfl

theorem clifton_kent_non_psd_obstruction (v : MUBVertex) :
    bloch_radius_sq v > 1 := by
  rw [octahedral_bloch_radius_sq_is_three v]
  decide

def v000 : MUBVertex := ⟨0, 0, 0, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
def v001 : MUBVertex := ⟨0, 0, 1, Or.inl rfl, Or.inl rfl, Or.inr rfl⟩
def v010 : MUBVertex := ⟨0, 1, 0, Or.inl rfl, Or.inr rfl, Or.inl rfl⟩
def v011 : MUBVertex := ⟨0, 1, 1, Or.inl rfl, Or.inr rfl, Or.inr rfl⟩
def v100 : MUBVertex := ⟨1, 0, 0, Or.inr rfl, Or.inl rfl, Or.inl rfl⟩
def v101 : MUBVertex := ⟨1, 0, 1, Or.inr rfl, Or.inl rfl, Or.inr rfl⟩
def v110 : MUBVertex := ⟨1, 1, 0, Or.inr rfl, Or.inr rfl, Or.inl rfl⟩
def v111 : MUBVertex := ⟨1, 1, 1, Or.inr rfl, Or.inr rfl, Or.inr rfl⟩

theorem all_eight_vertices_eval :
    bloch_radius_sq v000 = 3 ∧ bloch_radius_sq v001 = 3 ∧
    bloch_radius_sq v010 = 3 ∧ bloch_radius_sq v011 = 3 ∧
    bloch_radius_sq v100 = 3 ∧ bloch_radius_sq v101 = 3 ∧
    bloch_radius_sq v110 = 3 ∧ bloch_radius_sq v111 = 3 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Scalar arithmetic identity `(a_uv + a_uv) % 2 = 0` on a supplied integer
adjacency entry (models diagonal self-cancellation in a binary symplectic form;
does not assert matrix-level operator commutation). -/
theorem graph_state_symplectic_commutation (a_uv : Int) :
    (a_uv + a_uv) % 2 = 0 := by
  have h : a_uv + a_uv = 2 * a_uv := by omega
  rw [h, Int.mul_emod_right]

/-- Physical control: a pure `Z`-eigenstate has Bloch vector `(1, 0, 0)` with
squared radius `1 ≤ 1`, unlike all eight octahedral deterministic valuations. -/
theorem physical_eigenstate_bloch_radius_sq_le_one :
    ((1 : Int) ^ 2 + (0 : Int) ^ 2 + (0 : Int) ^ 2) ≤ 1 := by decide

-- ============================================================================
-- Section 3: Dimension-3 4-MUB Exact Tomography Inversion
-- ============================================================================

def scaled_overlap (b1 j1 b2 j2 : Nat) : Int :=
  if b1 = b2 then (if j1 = j2 then 3 else 0) else 1

theorem mub_orthonormal_diag (b j : Nat) : scaled_overlap b j b j = 3 := by
  simp [scaled_overlap]

theorem mub_orthogonal_off (b j1 j2 : Nat) (h : j1 ≠ j2) :
    scaled_overlap b j1 b j2 = 0 := by
  simp [scaled_overlap, h]

theorem mub_cross_overlap (b1 b2 j1 j2 : Nat) (h : b1 ≠ b2) :
    scaled_overlap b1 j1 b2 j2 = 1 := by
  simp [scaled_overlap, h]

/-- Scaled probabilities `3 * p_{b, j}` across the 4 MUBs of dimension 3
(each basis sums to `3`). -/
structure MUBProbabilities where
  prob : Fin 4 → Fin 3 → Int
  norm : ∀ b : Fin 4, prob b 0 + prob b 1 + prob b 2 = 3

def raw_reconstructed_sum (p : MUBProbabilities) (beta : Fin 4) (mu : Fin 3) : Int :=
  (p.prob 0 0 * scaled_overlap 0 0 beta.val mu.val +
   p.prob 0 1 * scaled_overlap 0 1 beta.val mu.val +
   p.prob 0 2 * scaled_overlap 0 2 beta.val mu.val) +
  (p.prob 1 0 * scaled_overlap 1 0 beta.val mu.val +
   p.prob 1 1 * scaled_overlap 1 1 beta.val mu.val +
   p.prob 1 2 * scaled_overlap 1 2 beta.val mu.val) +
  (p.prob 2 0 * scaled_overlap 2 0 beta.val mu.val +
   p.prob 2 1 * scaled_overlap 2 1 beta.val mu.val +
   p.prob 2 2 * scaled_overlap 2 2 beta.val mu.val) +
  (p.prob 3 0 * scaled_overlap 3 0 beta.val mu.val +
   p.prob 3 1 * scaled_overlap 3 1 beta.val mu.val +
   p.prob 3 2 * scaled_overlap 3 2 beta.val mu.val)

def reconstructed_overlap_scaled (p : MUBProbabilities) (beta : Fin 4) (mu : Fin 3) : Int :=
  raw_reconstructed_sum p beta mu / 3 - 3

/-- Exact Wootters–Fields tomography inversion across ALL 4 bases and ALL 3 outcomes
in dimension 3: `raw_reconstructed_sum p beta mu - 9 = 3 * p.prob beta mu` and
`reconstructed_overlap_scaled p beta mu = p.prob beta mu`. -/
theorem exact_inversion_all_bases (p : MUBProbabilities) (beta : Fin 4) (mu : Fin 3) :
    raw_reconstructed_sum p beta mu - 9 = 3 * p.prob beta mu ∧
      reconstructed_overlap_scaled p beta mu = p.prob beta mu := by
  have n0 := p.norm 0
  have n1 := p.norm 1
  have n2 := p.norm 2
  have n3 := p.norm 3
  have hraw : raw_reconstructed_sum p beta mu - 9 = 3 * p.prob beta mu := by
    rcases beta with ⟨b, hb⟩
    rcases mu with ⟨m, hm⟩
    match b, m with
    | 0, 0 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 0, 1 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 0, 2 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 1, 0 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 1, 1 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 1, 2 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 2, 0 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 2, 1 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 2, 2 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 3, 0 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 3, 1 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | 3, 2 => simp [raw_reconstructed_sum, scaled_overlap]; omega
    | _ + 4, _ => omega
    | _, _ + 3 => omega
  refine ⟨hraw, ?_⟩
  unfold reconstructed_overlap_scaled
  have hdiv : raw_reconstructed_sum p beta mu = 3 * (p.prob beta mu + 3) := by omega
  rw [hdiv]
  omega

def prob_mixed : MUBProbabilities where
  prob _ _ := 1
  norm _ := rfl

theorem mixed_state_inversion_all_bases :
    ∀ (beta : Fin 4) (mu : Fin 3), reconstructed_overlap_scaled prob_mixed beta mu = 1 := by
  decide

def prob_pure0 : MUBProbabilities where
  prob b j := if b = 0 then (if j = 0 then 3 else 0) else 1
  norm b := by match b with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

theorem pure_state_0_inversion :
    reconstructed_overlap_scaled prob_pure0 0 0 = 3 ∧
    reconstructed_overlap_scaled prob_pure0 0 1 = 0 ∧
    reconstructed_overlap_scaled prob_pure0 0 2 = 0 ∧
    reconstructed_overlap_scaled prob_pure0 1 0 = 1 ∧
    reconstructed_overlap_scaled prob_pure0 2 0 = 1 ∧
    reconstructed_overlap_scaled prob_pure0 3 0 = 1 := by decide

def prob_pure1 : MUBProbabilities where
  prob b j := if b = 0 then (if j = 1 then 3 else 0) else 1
  norm b := by match b with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl

theorem pure_state_1_inversion :
    reconstructed_overlap_scaled prob_pure1 0 0 = 0 ∧
    reconstructed_overlap_scaled prob_pure1 0 1 = 3 ∧
    reconstructed_overlap_scaled prob_pure1 0 2 = 0 ∧
    reconstructed_overlap_scaled prob_pure1 1 0 = 1 := by decide

-- ============================================================================
-- Section 4: Dimension-4 5-MUB Isotropic 15-Pauli Partition & Clifton–Kent 4 > 1
-- ============================================================================

def scaled_overlap_d4 (b1 j1 b2 j2 : Nat) : Int :=
  if b1 = b2 then (if j1 = j2 then 4 else 0) else 1

theorem mub4_orthonormal_diag (b j : Nat) : scaled_overlap_d4 b j b j = 4 := by
  simp [scaled_overlap_d4]

theorem mub4_orthogonal_off (b j1 j2 : Nat) (h : j1 ≠ j2) :
    scaled_overlap_d4 b j1 b j2 = 0 := by
  simp [scaled_overlap_d4, h]

theorem mub4_cross_overlap (b1 j1 b2 j2 : Nat) (h : b1 ≠ b2) :
    scaled_overlap_d4 b1 j1 b2 j2 = 1 := by
  simp [scaled_overlap_d4, h]

def num_bases_d4 : Nat := 5
def dim_d4 : Nat := 4

theorem total_projectors_d4 : num_bases_d4 * dim_d4 = 20 := rfl

theorem reconstructed_trace_is_one : (num_bases_d4 : Int) * 1 - (dim_d4 : Int) = 1 := rfl

/-- Scalar arithmetic expression for the Clifton–Kent deterministic valuation
purity in `d = 4` (`5 * 1 + 20 / 4 - 2 * 5 + 4 = 4`). Together with
`clifton_kent_d4_purity_obstruction`, this proves scalar arithmetic identities
on the displayed overlap/purity expression rather than matrix-level density-operator
positivity. -/
def valuation_purity_d4 : Int := 5 * 1 + 20 / 4 - 2 * 5 + 4

theorem valuation_purity_eval : valuation_purity_d4 = 4 := rfl

def max_physical_purity : Int := 1

/-- Scalar arithmetic comparison showing the displayed `d = 4` valuation purity
expression `4` exceeds the physical purity ceiling `1`. -/
theorem clifton_kent_d4_purity_obstruction :
    valuation_purity_d4 > max_physical_purity := by decide

theorem clifton_kent_d4_purity_deficit :
    valuation_purity_d4 - max_physical_purity = 3 := rfl

structure Pauli2 where
  x1 : Nat
  z1 : Nat
  x2 : Nat
  z2 : Nat
  deriving DecidableEq, Repr

def spInner (u v : Pauli2) : Nat :=
  (u.x1 * v.z1 + u.z1 * v.x1 + u.x2 * v.z2 + u.z2 * v.x2) % 2

def line0 : List Pauli2 := [⟨0, 1, 0, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 1, 0, 1⟩]
def line1 : List Pauli2 := [⟨1, 0, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1, 0, 1, 0⟩]
def line2 : List Pauli2 := [⟨1, 1, 0, 0⟩, ⟨0, 0, 1, 1⟩, ⟨1, 1, 1, 1⟩]
def line3 : List Pauli2 := [⟨0, 1, 1, 0⟩, ⟨1, 0, 1, 1⟩, ⟨1, 1, 0, 1⟩]
def line4 : List Pauli2 := [⟨0, 1, 1, 1⟩, ⟨1, 1, 1, 0⟩, ⟨1, 0, 0, 1⟩]

theorem line_lengths :
    line0.length = 3 ∧ line1.length = 3 ∧ line2.length = 3 ∧
      line3.length = 3 ∧ line4.length = 3 := by decide

theorem line0_is_isotropic :
    spInner line0[0] line0[1] = 0 ∧
    spInner line0[0] line0[2] = 0 ∧
    spInner line0[1] line0[2] = 0 := by decide

theorem line1_is_isotropic :
    spInner line1[0] line1[1] = 0 ∧
    spInner line1[0] line1[2] = 0 ∧
    spInner line1[1] line1[2] = 0 := by decide

theorem line2_is_isotropic :
    spInner line2[0] line2[1] = 0 ∧
    spInner line2[0] line2[2] = 0 ∧
    spInner line2[1] line2[2] = 0 := by decide

theorem line3_is_isotropic :
    spInner line3[0] line3[1] = 0 ∧
    spInner line3[0] line3[2] = 0 ∧
    spInner line3[1] line3[2] = 0 := by decide

theorem line4_is_isotropic :
    spInner line4[0] line4[1] = 0 ∧
    spInner line4[0] line4[2] = 0 ∧
    spInner line4[1] line4[2] = 0 := by decide

def all15Paulis : List Pauli2 := line0 ++ line1 ++ line2 ++ line3 ++ line4

theorem all15_paulis_length : all15Paulis.length = 15 := rfl

theorem all15_paulis_nodup : all15Paulis.Nodup := by decide

theorem five_mub_isotropic_lines_partition :
    all15Paulis.length = 15 ∧
    all15Paulis.Nodup ∧
    (line0.length = 3 ∧ line1.length = 3 ∧ line2.length = 3 ∧
      line3.length = 3 ∧ line4.length = 3) :=
  ⟨rfl, by decide, by decide⟩

/-- Negative control: `Z ⊗ I` (`line0[0]`) and `X ⊗ I` (`line1[0]`) have symplectic
inner product `1 ≠ 0`, obstructing merging distinct isotropic lines into a single
commuting stabilizer basis. -/
theorem cross_line_noncommuting_witness :
    spInner line0[0] line1[0] = 1 ∧ spInner line0[0] line1[0] ≠ 0 := by decide

/-- Coordinatewise `F_2^4` XOR addition on 2-qubit Pauli labels. -/
def xorPauli (p q : Pauli2) : Pauli2 :=
  ⟨(p.x1 + q.x1) % 2, (p.z1 + q.z1) % 2, (p.x2 + q.x2) % 2, (p.z2 + q.z2) % 2⟩

/-- Decidable check that a `Pauli2` label lies in `F_2^4 \ {0}` (all four
coordinates strictly below `2`, and not the all-zero identity `⟨0, 0, 0, 0⟩`). -/
def isBinaryNonId (p : Pauli2) : Bool :=
  (p.x1 < 2 && p.z1 < 2 && p.x2 < 2 && p.z2 < 2) &&
    !(p.x1 == 0 && p.z1 == 0 && p.x2 == 0 && p.z2 == 0)

def allLines : List (List Pauli2) := [line0, line1, line2, line3, line4]

def linesHaveNonCommutingPair (l1 l2 : List Pauli2) : Bool :=
  l1.any fun p => l2.any fun q => spInner p q == 1

theorem exists_noncommuting_of_linesHaveNonCommutingPair {l1 l2 : List Pauli2}
    (h : linesHaveNonCommutingPair l1 l2 = true) :
    ∃ p ∈ l1, ∃ q ∈ l2, spInner p q = 1 := by
  unfold linesHaveNonCommutingPair at h
  rcases List.any_eq_true.mp h with ⟨p, hp, hqAny⟩
  rcases List.any_eq_true.mp hqAny with ⟨q, hq, hsp⟩
  exact ⟨p, hp, q, hq, beq_iff_eq.mp hsp⟩

/-- Complete formal certification of the `d = 4` 5-MUB isotropic 15-Pauli partition:
1. Every entry of `all15Paulis` has binary coordinates `< 2` in `F_2^4` and is
   non-identity (`⟨0, 0, 0, 0⟩ ∉ all15Paulis`).
2. All 5 lines are closed under `F_2^4` XOR addition (`line[0] ⊕ line[1] = line[2]`),
   certifying each line together with the identity is a 2D isotropic subspace.
3. All `C(5, 2) = 10` distinct pairs of lines `(i < j)` contain a non-commuting
   pair with symplectic inner product `1`. -/
theorem five_mub_isotropic_lines_complete_properties :
    (all15Paulis.all isBinaryNonId = true) ∧
    (⟨0, 0, 0, 0⟩ ∉ all15Paulis) ∧
    (xorPauli line0[0] line0[1] = line0[2] ∧
     xorPauli line1[0] line1[1] = line1[2] ∧
     xorPauli line2[0] line2[1] = line2[2] ∧
     xorPauli line3[0] line3[1] = line3[2] ∧
     xorPauli line4[0] line4[1] = line4[2]) ∧
    (∀ i j : Fin 5, i.val < j.val →
      linesHaveNonCommutingPair (allLines.getD i.val []) (allLines.getD j.val []) = true) := by
  decide

end MUB.SmallDimensionMUB
