import GR002.ExactRat

/-!
# Discrete Cartan-Regge Boost Plane & `Mat2Rat` Spanning-Tree Dressing

Reconstructed from:
- `lean4/RaveraDfmTree.lean` (lines 1-89, `TFQ-1100`)
- `lean4/RaveraDfmFiniteToContinuum.lean` (lines 5-36, 281-385, `TFQ-1134`, `TFQ-1136`)
- `dag/derivations/24_dressing_field/ravera_dfm_dossier.md` (`§3.2`, `§3.9`,
  lines 234-261, 295-383, 2026-10-21 Unified DAG audit errata)

at Git revisions `27f89173efe4a2d98ce0ec48a618f0800595de30` (source scan) and
`a32f21cbe0aaa85cac3c776878ae75093d5aef25` (`origin/main`), ported onto Core
Lean `4.33.0` and `GR002.ExactRat.Q` (zero `Mathlib`, zero `Std`, zero `^`).

Terms and 2026-10-21 Errata Enforced:
1. `spanning_tree_nonabelian_mat2_factorization` (`TFQ-1100`) treats one fixed
   `Mat2Rat` triangle with tree links `01`, `12` and chord `02` (not the full
   Borel `B₂(Q) = T ⋊ N` two-stage hierarchy, `TFQ-1106` lowered).
2. Unanchored root conjugation (`TFQ-0399`, `DFM-ROOT-CONJUGATION`) acts as
   `g(v₀) U^dress g(v₀)⁻¹`; here the gauge at vertex `0` is fixed.
3. `lorentz_boost_preserves_minkowski_and_det_one` (`TFQ-1134`) and
   `cartan_regge_tetrad_dressed_metric_invariance` hold only in the 2×2 rational
   Lorentz boost plane `lorentzBoost2 beta` under the explicit non-null denominator
   term `1 - beta * beta ≠ 0`.
4. `cartan_regge_hinge_holonomy_witness` (`TFQ-1136` lowered,
   `ERRATUM DFM-BIANCHI-GRIBOV-LEAN`) exhibits `h1 = lorentzBoost2 (1 / 2)`
   (`Tr(h1) = 10 / 3 ≠ 2`) and the 2×2 boost-plane inverse-word cancellation
   `h1 * h2 * h2_inv * h1_inv = id`. This is a 2×2 boost witness, **NOT** a 4D
   simplicial 3-cell Bianchi identity (`TFQ-1137` remains `OPEN`).
5. Excluded by scope and 2026-10-21 errata: electroweak/CKM/anomaly claims
   (`§§3.6-3.7`) and false `SU(3)` / Landau Gribov claims (`TFQ-1130`, `TFQ-1131`).
6. Open fence `TFQ-1137` (`DFM-REGGE-GRAVITY-FENCE`): constructing a full 4D
   Regge simplicial geometry, deriving hinge transport from edge lengths, and
   constructing a `Spin⁺(1,3; Q(i))` spin-frame dressing preserving the coupled
   discrete Dirac action around curved 2-hinges remains **OPEN**.

AuthorityEffect: None.
-/

namespace GR002.RaveraDfmCartanRegge

open GR002.ExactRat

@[ext]
structure Mat2Rat where
  a00 : Q
  a01 : Q
  a10 : Q
  a11 : Q
  deriving DecidableEq

namespace Mat2Rat

abbrev zero : Mat2Rat := ⟨0, 0, 0, 0⟩
abbrev id : Mat2Rat := ⟨1, 0, 0, 1⟩

abbrev add (A B : Mat2Rat) : Mat2Rat :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a10 + B.a10, A.a11 + B.a11⟩

abbrev sub (A B : Mat2Rat) : Mat2Rat :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a10 - B.a10, A.a11 - B.a11⟩

abbrev mul (A B : Mat2Rat) : Mat2Rat :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10,
   A.a00 * B.a01 + A.a01 * B.a11,
   A.a10 * B.a00 + A.a11 * B.a10,
   A.a10 * B.a01 + A.a11 * B.a11⟩

abbrev transpose (A : Mat2Rat) : Mat2Rat :=
  ⟨A.a00, A.a10, A.a01, A.a11⟩

abbrev tr (A : Mat2Rat) : Q := A.a00 + A.a11
abbrev det (A : Mat2Rat) : Q := A.a00 * A.a11 - A.a01 * A.a10

end Mat2Rat

theorem mat2_mul_assoc (A B C : Mat2Rat) :
    Mat2Rat.mul (Mat2Rat.mul A B) C = Mat2Rat.mul A (Mat2Rat.mul B C) := by
  ext <;> dsimp [Mat2Rat.mul] <;> rat_ring

theorem mat2_mul_id (A : Mat2Rat) :
    Mat2Rat.mul A Mat2Rat.id = A ∧ Mat2Rat.mul Mat2Rat.id A = A := by
  constructor <;> (ext <;> dsimp [Mat2Rat.mul, Mat2Rat.id] <;> rat_ring)

theorem mat2_transpose_mul (A B : Mat2Rat) :
    Mat2Rat.transpose (Mat2Rat.mul A B) =
      Mat2Rat.mul (Mat2Rat.transpose B) (Mat2Rat.transpose A) := by
  ext <;> dsimp [Mat2Rat.transpose, Mat2Rat.mul] <;> rat_ring

/-- Single fixed `Mat2Rat` triangle tree-chord factorization (`TFQ-1100`), with
gauge at vertex `0` fixed. Does not formalize full `B₂(Q) = T ⋊ N` hierarchy. -/
theorem spanning_tree_nonabelian_mat2_factorization
    (U01 U01_inv U12 U12_inv U02 G1 G1_inv G2 G2_inv : Mat2Rat)
    (hU01 : Mat2Rat.mul U01 U01_inv = Mat2Rat.id)
    (hU12 : Mat2Rat.mul U12 U12_inv = Mat2Rat.id)
    (hG1_r : Mat2Rat.mul G1 G1_inv = Mat2Rat.id)
    (hG2_r : Mat2Rat.mul G2 G2_inv = Mat2Rat.id) :
    let U01_g := Mat2Rat.mul U01 G1
    let U12_g := Mat2Rat.mul (Mat2Rat.mul G1_inv U12) G2
    let U02_g := Mat2Rat.mul U02 G2
    let A1 := U01_g
    let A1_inv := Mat2Rat.mul G1_inv U01_inv
    let A2_inv := Mat2Rat.mul G2_inv (Mat2Rat.mul U12_inv U01_inv)
    Mat2Rat.mul U01_g A1_inv = Mat2Rat.id ∧
    Mat2Rat.mul (Mat2Rat.mul A1 U12_g) A2_inv = Mat2Rat.id ∧
    Mat2Rat.mul U02_g A2_inv = Mat2Rat.mul U02 (Mat2Rat.mul U12_inv U01_inv) := by
  refine ⟨?_, ?_, ?_⟩
  · calc Mat2Rat.mul (Mat2Rat.mul U01 G1) (Mat2Rat.mul G1_inv U01_inv)
      _ = Mat2Rat.mul U01 (Mat2Rat.mul (Mat2Rat.mul G1 G1_inv) U01_inv) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul Mat2Rat.id U01_inv) := by rw [hG1_r]
      _ = Mat2Rat.mul U01 U01_inv := by rw [(mat2_mul_id U01_inv).2]
      _ = Mat2Rat.id := hU01
  · calc Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.mul U01 G1) (Mat2Rat.mul (Mat2Rat.mul G1_inv U12) G2))
                     (Mat2Rat.mul G2_inv (Mat2Rat.mul U12_inv U01_inv))
      _ = Mat2Rat.mul U01 (Mat2Rat.mul (Mat2Rat.mul G1 G1_inv)
            (Mat2Rat.mul U12 (Mat2Rat.mul (Mat2Rat.mul G2 G2_inv)
              (Mat2Rat.mul U12_inv U01_inv)))) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul Mat2Rat.id
            (Mat2Rat.mul U12 (Mat2Rat.mul Mat2Rat.id (Mat2Rat.mul U12_inv U01_inv)))) := by
          rw [hG1_r, hG2_r]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul U12 (Mat2Rat.mul U12_inv U01_inv)) := by
          rw [(mat2_mul_id _).2, (mat2_mul_id _).2]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul (Mat2Rat.mul U12 U12_inv) U01_inv) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U01 (Mat2Rat.mul Mat2Rat.id U01_inv) := by rw [hU12]
      _ = Mat2Rat.mul U01 U01_inv := by rw [(mat2_mul_id U01_inv).2]
      _ = Mat2Rat.id := hU01
  · calc Mat2Rat.mul (Mat2Rat.mul U02 G2) (Mat2Rat.mul G2_inv (Mat2Rat.mul U12_inv U01_inv))
      _ = Mat2Rat.mul U02 (Mat2Rat.mul (Mat2Rat.mul G2 G2_inv) (Mat2Rat.mul U12_inv U01_inv)) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul U02 (Mat2Rat.mul Mat2Rat.id (Mat2Rat.mul U12_inv U01_inv)) := by rw [hG2_r]
      _ = Mat2Rat.mul U02 (Mat2Rat.mul U12_inv U01_inv) := by rw [(mat2_mul_id _).2]

abbrev minkowskiEta2 : Mat2Rat := { a00 := 1, a01 := 0, a10 := 0, a11 := -1 }

/-- 2×2 rational Lorentz boost plane matrix (`1 - beta * beta ≠ 0`). -/
abbrev lorentzBoost2 (beta : Q) : Mat2Rat :=
  let d := 1 - beta * beta
  { a00 := (1 + beta * beta) / d
    a01 := (2 * beta) / d
    a10 := (2 * beta) / d
    a11 := (1 + beta * beta) / d }

abbrev dressedSimplicialMetric2 (e : Mat2Rat) : Mat2Rat :=
  Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.transpose e) minkowskiEta2) e

private theorem neg_beta_sq (beta : Q) : (-beta) * (-beta) = beta * beta := by
  rat_ring

theorem lorentz_boost_preserves_minkowski_and_det_one (beta : Q)
    (hd : 1 - beta * beta ≠ 0) :
    Mat2Rat.det (lorentzBoost2 beta) = 1 ∧
    Mat2Rat.mul (lorentzBoost2 beta) (lorentzBoost2 (-beta)) = Mat2Rat.id ∧
    Mat2Rat.mul (lorentzBoost2 (-beta)) (lorentzBoost2 beta) = Mat2Rat.id ∧
    Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.transpose (lorentzBoost2 beta)) minkowskiEta2)
                (lorentzBoost2 beta) = minkowskiEta2 := by
  let d : Q := 1 - beta * beta
  have hd2 : d * d ≠ 0 := Q.mul_ne_zero hd hd
  have hneg_denom : 1 - (-beta) * (-beta) = d := by
    rw [neg_beta_sq]
  have hneg_num : 1 + (-beta) * (-beta) = 1 + beta * beta := by
    rw [neg_beta_sq]
  have hpos_one :
      ((1 + beta * beta) * (1 + beta * beta) - (2 * beta) * (2 * beta)) = d * d := by
    dsimp [d]; rat_ring
  have hneg_one :
      ((2 * beta) * (2 * beta) - (1 + beta * beta) * (1 + beta * beta)) = -(d * d) := by
    dsimp [d]; rat_ring
  have hmul_diag :
      ((1 + beta * beta) * (1 + beta * beta) + (2 * beta) * (2 * (-beta))) = d * d := by
    dsimp [d]; rat_ring
  have hmul_diag' :
      ((1 + beta * beta) * (1 + beta * beta) + (2 * (-beta)) * (2 * beta)) = d * d := by
    dsimp [d]; rat_ring
  have hmul_off1 :
      ((1 + beta * beta) * (2 * (-beta)) + (2 * beta) * (1 + beta * beta)) = 0 := by
    rat_ring
  have hmul_off2 :
      ((2 * beta) * (1 + beta * beta) + (1 + beta * beta) * (2 * (-beta))) = 0 := by
    rat_ring
  have hmul_off1' :
      ((1 + beta * beta) * (2 * beta) + (2 * (-beta)) * (1 + beta * beta)) = 0 := by
    rat_ring
  have hmul_off2' :
      ((2 * (-beta)) * (1 + beta * beta) + (1 + beta * beta) * (2 * beta)) = 0 := by
    rat_ring
  have hmink_01 :
      (((1 + beta * beta) / d) * ((2 * beta) / d) + (-((2 * beta) / d)) * ((1 + beta * beta) / d)) = 0 := by
    rw [← Q.neg_div, Q.div_mul_div, Q.div_mul_div, Q.add_div]
    have hz : (1 + beta * beta) * (2 * beta) + (-(2 * beta)) * (1 + beta * beta) = 0 := by
      rat_ring
    rw [hz, Q.zero_div]
  have hmink_10 :
      (((2 * beta) / d) * ((1 + beta * beta) / d) + (-((1 + beta * beta) / d)) * ((2 * beta) / d)) = 0 := by
    rw [← Q.neg_div, Q.div_mul_div, Q.div_mul_div, Q.add_div]
    have hz : (2 * beta) * (1 + beta * beta) + (-(1 + beta * beta)) * (2 * beta) = 0 := by
      rat_ring
    rw [hz, Q.zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [Mat2Rat.det, lorentzBoost2]
    change ((1 + beta * beta) / d) * ((1 + beta * beta) / d) -
        ((2 * beta) / d) * ((2 * beta) / d) = 1
    rw [Q.div_mul_div, Q.div_mul_div, Q.sub_div, hpos_one, Q.div_self hd2]
  · ext
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((1 + beta * beta) / d) * ((1 + beta * beta) / d) +
          ((2 * beta) / d) * ((2 * (-beta)) / d) = 1
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, hmul_diag, Q.div_self hd2]
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((1 + beta * beta) / d) * ((2 * (-beta)) / d) +
          ((2 * beta) / d) * ((1 + beta * beta) / d) = 0
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, hmul_off1, Q.zero_div]
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((2 * beta) / d) * ((1 + beta * beta) / d) +
          ((1 + beta * beta) / d) * ((2 * (-beta)) / d) = 0
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, hmul_off2, Q.zero_div]
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((2 * beta) / d) * ((2 * (-beta)) / d) +
          ((1 + beta * beta) / d) * ((1 + beta * beta) / d) = 1
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div]
      have hdiag : (2 * beta) * (2 * (-beta)) + (1 + beta * beta) * (1 + beta * beta) = d * d := by
        dsimp [d]; rat_ring
      rw [hdiag, Q.div_self hd2]
  · ext
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((1 + beta * beta) / d) * ((1 + beta * beta) / d) +
          ((2 * (-beta)) / d) * ((2 * beta) / d) = 1
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, hmul_diag', Q.div_self hd2]
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((1 + beta * beta) / d) * ((2 * beta) / d) +
          ((2 * (-beta)) / d) * ((1 + beta * beta) / d) = 0
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, hmul_off1', Q.zero_div]
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((2 * (-beta)) / d) * ((1 + beta * beta) / d) +
          ((1 + beta * beta) / d) * ((2 * beta) / d) = 0
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div, hmul_off2', Q.zero_div]
    · dsimp [Mat2Rat.mul, lorentzBoost2, Mat2Rat.id]
      rw [hneg_denom, hneg_num]
      change ((2 * (-beta)) / d) * ((2 * beta) / d) +
          ((1 + beta * beta) / d) * ((1 + beta * beta) / d) = 1
      rw [Q.div_mul_div, Q.div_mul_div, Q.add_div]
      have hdiag : (2 * (-beta)) * (2 * beta) + (1 + beta * beta) * (1 + beta * beta) = d * d := by
        dsimp [d]; rat_ring
      rw [hdiag, Q.div_self hd2]
  · ext
    · dsimp [Mat2Rat.mul, Mat2Rat.transpose, minkowskiEta2, lorentzBoost2]
      have h1 : (((1 + beta * beta) / d) * 1 + ((2 * beta) / d) * 0) = (1 + beta * beta) / d := by
        rat_ring
      have h2 : (((1 + beta * beta) / d) * 0 + ((2 * beta) / d) * (-1)) = -((2 * beta) / d) := by
        rat_ring
      change ((((1 + beta * beta) / d) * 1 + ((2 * beta) / d) * 0) * ((1 + beta * beta) / d) +
          (((1 + beta * beta) / d) * 0 + ((2 * beta) / d) * (-1)) * ((2 * beta) / d)) = 1
      rw [h1, h2, ← Q.neg_div, Q.div_mul_div, Q.div_mul_div, Q.add_div]
      have hnum : (1 + beta * beta) * (1 + beta * beta) + (-(2 * beta)) * (2 * beta) = d * d := by
        dsimp [d]; rat_ring
      rw [hnum, Q.div_self hd2]
    · dsimp [Mat2Rat.mul, Mat2Rat.transpose, minkowskiEta2, lorentzBoost2]
      have h1 : (((1 + beta * beta) / d) * 1 + ((2 * beta) / d) * 0) = (1 + beta * beta) / d := by
        rat_ring
      have h2 : (((1 + beta * beta) / d) * 0 + ((2 * beta) / d) * (-1)) = -((2 * beta) / d) := by
        rat_ring
      change ((((1 + beta * beta) / d) * 1 + ((2 * beta) / d) * 0) * ((2 * beta) / d) +
          (((1 + beta * beta) / d) * 0 + ((2 * beta) / d) * (-1)) * ((1 + beta * beta) / d)) = 0
      rw [h1, h2]
      exact hmink_01
    · dsimp [Mat2Rat.mul, Mat2Rat.transpose, minkowskiEta2, lorentzBoost2]
      have h1 : (((2 * beta) / d) * 1 + ((1 + beta * beta) / d) * 0) = (2 * beta) / d := by
        rat_ring
      have h2 : (((2 * beta) / d) * 0 + ((1 + beta * beta) / d) * (-1)) = -((1 + beta * beta) / d) := by
        rat_ring
      change ((((2 * beta) / d) * 1 + ((1 + beta * beta) / d) * 0) * ((1 + beta * beta) / d) +
          (((2 * beta) / d) * 0 + ((1 + beta * beta) / d) * (-1)) * ((2 * beta) / d)) = 0
      rw [h1, h2]
      exact hmink_10
    · dsimp [Mat2Rat.mul, Mat2Rat.transpose, minkowskiEta2, lorentzBoost2]
      have h1 : (((2 * beta) / d) * 1 + ((1 + beta * beta) / d) * 0) = (2 * beta) / d := by
        rat_ring
      have h2 : (((2 * beta) / d) * 0 + ((1 + beta * beta) / d) * (-1)) = -((1 + beta * beta) / d) := by
        rat_ring
      change ((((2 * beta) / d) * 1 + ((1 + beta * beta) / d) * 0) * ((2 * beta) / d) +
          (((2 * beta) / d) * 0 + ((1 + beta * beta) / d) * (-1)) * ((1 + beta * beta) / d)) = -1
      rw [h1, h2, ← Q.neg_div, Q.div_mul_div, Q.div_mul_div, Q.add_div]
      have hnum : (2 * beta) * (2 * beta) + (-(1 + beta * beta)) * (1 + beta * beta) = -(d * d) := by
        dsimp [d]; rat_ring
      rw [hnum, Q.neg_div, Q.div_self hd2]

theorem cartan_regge_tetrad_dressed_metric_invariance (e : Mat2Rat) (beta : Q)
    (hd : 1 - beta * beta ≠ 0) :
    dressedSimplicialMetric2 (Mat2Rat.mul (lorentzBoost2 (-beta)) e) =
      dressedSimplicialMetric2 e := by
  have hneg : 1 - (-beta) * (-beta) ≠ 0 := by
    rw [neg_beta_sq]
    exact hd
  have hmink :
      Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.transpose (lorentzBoost2 (-beta))) minkowskiEta2)
        (lorentzBoost2 (-beta)) = minkowskiEta2 :=
    (lorentz_boost_preserves_minkowski_and_det_one (-beta) hneg).2.2.2
  calc
    dressedSimplicialMetric2 (Mat2Rat.mul (lorentzBoost2 (-beta)) e)
        = Mat2Rat.mul
            (Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.transpose e) (Mat2Rat.transpose (lorentzBoost2 (-beta))))
              minkowskiEta2)
            (Mat2Rat.mul (lorentzBoost2 (-beta)) e) := by
          dsimp [dressedSimplicialMetric2]
          rw [mat2_transpose_mul]
    _ = Mat2Rat.mul (Mat2Rat.transpose e)
          (Mat2Rat.mul
            (Mat2Rat.mul (Mat2Rat.mul (Mat2Rat.transpose (lorentzBoost2 (-beta))) minkowskiEta2)
              (lorentzBoost2 (-beta)))
            e) := by
          simp only [mat2_mul_assoc]
    _ = Mat2Rat.mul (Mat2Rat.transpose e) (Mat2Rat.mul minkowskiEta2 e) := by
          rw [hmink]
    _ = dressedSimplicialMetric2 e := by
          dsimp [dressedSimplicialMetric2]
          rw [mat2_mul_assoc]

/-- 2×2 boost-plane hinge holonomy witness (`TFQ-1136` lowered).
Note: `boost_inverse_word = h1 * h2 * h2_inv * h1_inv = id` is a 2×2 boost
inverse-word cancellation. The 4D simplicial 3-cell Bianchi obligation
(`TFQ-1137`) remains `OPEN`. -/
theorem cartan_regge_hinge_holonomy_witness :
    let h1 := lorentzBoost2 (1 / 2)
    let h1_inv := lorentzBoost2 (-1 / 2)
    let h2 := lorentzBoost2 (1 / 3)
    let h2_inv := lorentzBoost2 (-1 / 3)
    let boost_inverse_word := Mat2Rat.mul (Mat2Rat.mul h1 h2) (Mat2Rat.mul h2_inv h1_inv)
    h1.a00 = 5 / 3 ∧
    h1.a01 = 4 / 3 ∧
    Mat2Rat.tr h1 = 10 / 3 ∧
    Mat2Rat.tr h1 ≠ 2 ∧
    Mat2Rat.det h1 = 1 ∧
    boost_inverse_word = Mat2Rat.id ∧
    Mat2Rat.tr boost_inverse_word = 2 := by
  let h1 := lorentzBoost2 (1 / 2)
  let h1_inv := lorentzBoost2 (-1 / 2)
  let h2 := lorentzBoost2 (1 / 3)
  let h2_inv := lorentzBoost2 (-1 / 3)
  let boost_inverse_word := Mat2Rat.mul (Mat2Rat.mul h1 h2) (Mat2Rat.mul h2_inv h1_inv)
  have hd1 : 1 - (1 / 2 : Q) * (1 / 2) ≠ 0 := by decide
  have hd2 : 1 - (1 / 3 : Q) * (1 / 3) ≠ 0 := by decide
  have hp1 := lorentz_boost_preserves_minkowski_and_det_one (1 / 2) hd1
  have hp2 := lorentz_boost_preserves_minkowski_and_det_one (1 / 3) hd2
  have hCancel : boost_inverse_word = Mat2Rat.id := by
    calc boost_inverse_word
      _ = Mat2Rat.mul (Mat2Rat.mul h1 h2) (Mat2Rat.mul h2_inv h1_inv) := rfl
      _ = Mat2Rat.mul h1 (Mat2Rat.mul (Mat2Rat.mul h2 h2_inv) h1_inv) := by
          simp only [mat2_mul_assoc]
      _ = Mat2Rat.mul h1 (Mat2Rat.mul Mat2Rat.id h1_inv) := by
          have h2inv : h2_inv = lorentzBoost2 (-(1 / 3)) := by
            dsimp [h2_inv]
            rw [Q.neg_div]
          rw [h2inv, hp2.2.1]
      _ = Mat2Rat.mul h1 h1_inv := by rw [(mat2_mul_id h1_inv).2]
      _ = Mat2Rat.id := by
          have h1inv : h1_inv = lorentzBoost2 (-(1 / 2)) := by
            dsimp [h1_inv]
            rw [Q.neg_div]
          rw [h1inv, hp1.2.1]
  refine ⟨by decide, by decide, by decide, by decide, hp1.1, hCancel, ?_⟩
  change Mat2Rat.tr boost_inverse_word = 2
  rw [hCancel]
  decide

inductive AuthorityEffect where
  | none
  deriving DecidableEq

structure ScopeFence where
  mat2TriangleFactorizationMechanized : Bool
  boostPlaneMinkowskiInvarianceMechanized : Bool
  boostPlaneDressedMetricInvarianceMechanized : Bool
  boostPlaneInverseWordWitnessMechanized : Bool
  fullBorelB2HierarchyClaimed : Bool
  su3LandauGribovClaimed : Bool
  fourDSimplicialBianchiClaimed : Bool
  spinFrameDiracActionPreservationClaimed : Bool
  ewCkmAnomalyClaimed : Bool
  authorityEffect : AuthorityEffect
  deriving DecidableEq

def scopeFence : ScopeFence where
  mat2TriangleFactorizationMechanized := true
  boostPlaneMinkowskiInvarianceMechanized := true
  boostPlaneDressedMetricInvarianceMechanized := true
  boostPlaneInverseWordWitnessMechanized := true
  fullBorelB2HierarchyClaimed := false
  su3LandauGribovClaimed := false
  fourDSimplicialBianchiClaimed := false
  spinFrameDiracActionPreservationClaimed := false
  ewCkmAnomalyClaimed := false
  authorityEffect := .none

theorem scopeFence_tfq1137_open :
    scopeFence =
      { mat2TriangleFactorizationMechanized := true
        boostPlaneMinkowskiInvarianceMechanized := true
        boostPlaneDressedMetricInvarianceMechanized := true
        boostPlaneInverseWordWitnessMechanized := true
        fullBorelB2HierarchyClaimed := false
        su3LandauGribovClaimed := false
        fourDSimplicialBianchiClaimed := false
        spinFrameDiracActionPreservationClaimed := false
        ewCkmAnomalyClaimed := false
        authorityEffect := .none } :=
  rfl

theorem authority_effect_none : scopeFence.authorityEffect = .none :=
  rfl

end GR002.RaveraDfmCartanRegge
