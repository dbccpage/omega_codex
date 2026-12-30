import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShuffleCount.Averaging
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter MeasureTheory
open scoped Classical Pointwise Matrix ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShuffleOrbitFiltration
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.PrincipalSeriesJacquet Equiv ArtinGaloisProofs.f43
open ArtinGalois.ParahoricJacquetModule (ParahoricCongruenceSubgroup)

variable {x : LocalCorrespondence.LF} {n i c : ℕ} {C : Fin n → (x.Kˣ →* ℂˣ)} {ϖ : x.Kˣ} {χ : x.K →*₀ ℂ}

def Adm (C : Fin n → (x.Kˣ →* ℂˣ)) (χ : x.K →*₀ ℂ) (w : Shuffle₂ n i) : Prop :=
  ∀ (a : Fin n) (z : x.K), Valued.v z = 1 → cK (C (w.1 a)) z = if a.val < i then 1 else χ z

theorem fac_unit {z : x.K} (h : Valued.v z = 1) (k : Fin n) : fac C k z = cK (C k) z := by
  rw [fac, ArtinGaloisProofs.f43.norm_one_iff.2 h]
  simp

theorem transversalIntegral_smul (w : Shuffle₂ n i) (a : ℂ) (f : GL (Fin n) x.K → ℂ) : TransversalIntegral w (a • f) = a * TransversalIntegral w f :=
  integral_const_mul a _

theorem rr_eq_character_smul_of_mem_Vx {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) {l : GL (Fin n) x.K} (hl : l ∈ IntegralLeviSubgroup i) :
    rr l f.1 = χ (secondBlockDet i l) • f.1 := funext fun g => hf l hl g

theorem transversalIntegral_eq_zero_of_not_adm {f : PS C} (hf : f ∈ IntegralLeviEigenspace C i χ) {w : Shuffle₂ n i} (hw : ¬ Adm C χ w) : TransversalIntegral w f.1 = 0 := by
  simp only [Adm, not_forall] at hw
  obtain ⟨a, z, hz, hne⟩ := hw
  have z0 : z ≠ 0 := fun e => by simp [e] at hz
  let d : Fin n → x.Kˣ := fun b => if b = a then Units.mk0 z z0 else 1
  have dv : ∀ b, Valued.v (d b : x.K) = 1 := fun b => by simp only [d]; split_ifs <;> simp [hz]
  have hK : diagonalGL₂ d ∈ RamanujanSelberg.KO x.v n := by
    have key : ∀ e : Fin n → x.Kˣ, (∀ b, Valued.v (e b : x.K) = 1) → HasIntegralEntries₃ (diagonalGL₂ e).val := fun e he p q => by
      show Valued.v (Matrix.diagonal _ p q) ≤ 1
      rw [Matrix.diagonal_apply]; split_ifs
      · exact (he p).le
      · simp
    refine mem_integralGL_iff_hasIntegralEntries.2 ⟨key d dv, ?_⟩
    have : (diagonalGL₂ d)⁻¹ = diagonalGL₂ fun b => (d b)⁻¹ := inv_eq_of_mul_eq_one_right (Units.ext (by
      show Matrix.diagonal _ * Matrix.diagonal _ = 1
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; funext b; simp))
    rw [this]; exact key _ fun b => by rw [Units.val_inv_eq_inv_val, map_inv₀, dv, inv_one]
  have h1 := transversalIntegral_diagonal (f.2) w d
  rw [rr_eq_character_smul_of_mem_Vx hf (mem_integralLevi_iff.2 ⟨diag_lev d, hK⟩), transversalIntegral_smul] at h1
  have e1 : DiagonalShuffleScalar C w (fun b => (d b : x.K)) = cK (C (w.1 a)) z := by
    rw [DiagonalShuffleScalar, Finset.prod_eq_one (f := fun p : TransversalCoordinates w => ((‖(d p.1.1.1 : x.K)‖ / ‖(d p.1.1.2 : x.K)‖ : ℝ) : ℂ))
      fun p _ => by rw [ArtinGaloisProofs.f43.norm_one_iff.2 (dv _), ArtinGaloisProofs.f43.norm_one_iff.2 (dv _)]; simp, mul_one,
      Finset.prod_eq_single a]
    · simp [d, fac_unit hz]
    · intro b _ hb; simp [d, hb, fac_one]
    · simp
  have e2 : χ (secondBlockDet i (diagonalGL₂ d)) = if a.val < i then 1 else χ z := by
    have : secondBlockDet i (diagonalGL₂ d) = ∏ b : {b : Fin n // i ≤ b.val}, (d b.1 : x.K) := by
      rw [secondBlockDet, show (diagonalGL₂ d).val = Matrix.diagonal fun b => (d b : x.K) from rfl,
        Matrix.submatrix_diagonal _ _ Subtype.val_injective, Matrix.det_diagonal]
      rfl
    rw [this]
    split_ifs with ha
    · rw [Finset.prod_eq_one fun b _ => ?_, map_one]
      have : b.1 ≠ a := fun e => by have := b.2; rw [e] at this; omega
      simp [d, this]
    · rw [Finset.prod_eq_single ⟨a, not_lt.1 ha⟩]
      · simp [d]
      · intro b _ hb
        have : b.1 ≠ a := fun e => hb (Subtype.ext e)
        simp [d, this]
      · simp
  rw [e1, e2, ← sub_eq_zero, ← sub_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 (Ne.symm hne))

def dlt (C : Fin n → (x.Kˣ →* ℂˣ)) (b : GL (Fin n) x.K) : ℂ := ∏ k : Fin n, fac C k (b.val k k)

theorem valuation_firstBlockDet_eq_one (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {j : GL (Fin n) x.K} (hj : j ∈ ParahoricCongruenceSubgroup i c ϖ) :
    Valued.v (j.val.submatrix (fun a : {a : Fin n // a.val < i} => a.1) (fun a : {a : Fin n // a.val < i} => a.1)).det = 1 := by
  obtain ⟨hK, hlow⟩ := mem_parahoricCongruence_iff.1 hj
  let N : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a b => if i ≤ a.val ∧ b.val < i then 0 else j.val a b
  have hN : ∀ a b, Valued.v (N a b) ≤ 1 := fun a b => by
    simp only [N, Matrix.of_apply]; split_ifs
    · simp
    · exact (mem_integralGL_iff_hasIntegralEntries.1 hK).1 a b
  have hd : Valued.v j.val.det = 1 := by
    refine le_antisymm (det_int (mem_integralGL_iff_hasIntegralEntries.1 hK).1) ?_
    have e : Valued.v j.val.det * Valued.v (j⁻¹).val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
    calc 1 = Valued.v j.val.det * Valued.v (j⁻¹).val.det := e.symm
      _ ≤ Valued.v j.val.det * 1 := mul_le_mul_right (det_int (mem_integralGL_iff_hasIntegralEntries.1 hK).2) _
      _ = _ := mul_one _
  have hlt : Valued.v (N.det - j.val.det) < 1 := lt_of_le_of_lt (det_cong hN (mem_integralGL_iff_hasIntegralEntries.1 hK).1 fun a b => by
    simp only [N, Matrix.of_apply]; split_ifs with h
    · rw [zero_sub, Valuation.map_neg]; exact hlow a b h.1 h.2
    · simp) (v_pow_lt hu hc)
  have hNd : Valued.v N.det = 1 := by
    rw [← sub_add_cancel N.det j.val.det, Valuation.map_add_eq_of_lt_right _ (hlt.trans_eq hd.symm), hd]
  have ht : N.det = (Matrix.toSquareBlockProp N fun a : Fin n => a.val < i).det *
      (Matrix.toSquareBlockProp N fun a : Fin n => ¬ a.val < i).det :=
    Matrix.twoBlockTriangular_det N (fun a : Fin n => a.val < i) (fun a ha b hb => by
      show (if i ≤ a.val ∧ b.val < i then (0 : x.K) else j.val a b) = 0
      rw [if_pos ⟨not_lt.1 ha, hb⟩])
  rw [ht, map_mul] at hNd
  have e : Matrix.toSquareBlockProp N (fun a : Fin n => a.val < i) =
      j.val.submatrix (fun a : {a : Fin n // a.val < i} => a.1) (fun a : {a : Fin n // a.val < i} => a.1) :=
    Matrix.ext fun a b => by
      show (if i ≤ a.1.val ∧ b.1.val < i then (0 : x.K) else j.val a.1 b.1) = j.val a.1 b.1
      rw [if_neg fun hh => absurd a.2 (not_lt.2 hh.1)]
  have h1 : Valued.v (Matrix.toSquareBlockProp N fun a : Fin n => ¬ a.val < i).det ≤ 1 :=
    det_int (M := Matrix.toSquareBlockProp N fun a : Fin n => ¬ a.val < i) fun a b => hN a.1 b.1
  have h2 : Valued.v (Matrix.toSquareBlockProp N fun a : Fin n => a.val < i).det ≤ 1 :=
    det_int (M := Matrix.toSquareBlockProp N fun a : Fin n => a.val < i) fun a b => hN a.1 b.1
  rw [← e]
  generalize Valued.v (Matrix.toSquareBlockProp N fun a : Fin n => ¬ a.val < i).det = V1 at h1 hNd
  generalize Valued.v (Matrix.toSquareBlockProp N fun a : Fin n => a.val < i).det = V2 at h2 hNd ⊢
  refine le_antisymm h2 ?_
  rw [← hNd]
  exact mul_le_of_le_one_right' h1

theorem prod_factor_eq_character_secondBlockDet {w : Shuffle₂ n i} (hadm : Adm C χ w) {q : GL (Fin n) x.K} (hq : IsShuffleUpperTriangular w q) (hK : q ∈ RamanujanSelberg.KO x.v n) :
    (∏ a, fac C (w.1 a) (q.val a a)) = χ (secondBlockDet i q) ∧ Valued.v (secondBlockDet i q) = 1 := by
  let b : GL (Fin n) x.K := P0 w.1 * q * (P0 w.1)⁻¹
  have hb : b.val.BlockTriangular id := isShuffleUpperTriangular_conj_iff.1 (show IsShuffleUpperTriangular w ((P0 w.1)⁻¹ * b * P0 w.1) by
    rwa [show (P0 w.1)⁻¹ * b * P0 w.1 = q by simp only [b]; group])
  have hdet : q.val.det = ∏ a, q.val a a := by
    have e1 : b.val.det = q.val.det := by
      simp only [b, Units.val_mul]; exact Matrix.det_units_conj _ _
    rw [← e1, Matrix.det_of_isUpperTriangular hb, ← Equiv.prod_comp w.1]
    refine Finset.prod_congr rfl fun a _ => ?_
    show b.val (w.1 a) (w.1 a) = _
    have : q = (P0 w.1)⁻¹ * b * P0 w.1 := by simp only [b]; group
    conv_rhs => rw [this, conj_permMatrix_apply]
  have hv : Valued.v (∏ a, q.val a a) = 1 := by
    rw [← hdet]
    refine le_antisymm (det_int (mem_integralGL_iff_hasIntegralEntries.1 hK).1) ?_
    have e : Valued.v q.val.det * Valued.v (q⁻¹).val.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, Units.mul_inv, Matrix.det_one, map_one]
    calc 1 = Valued.v q.val.det * Valued.v (q⁻¹).val.det := e.symm
      _ ≤ Valued.v q.val.det * 1 := mul_le_mul_right (det_int (mem_integralGL_iff_hasIntegralEntries.1 hK).2) _
      _ = _ := mul_one _
  have hone : ∀ a, Valued.v (q.val a a) = 1 := fun a => by
    refine le_antisymm ((mem_integralGL_iff_hasIntegralEntries.1 hK).1 a a) ?_
    rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)] at hv
    calc 1 = _ := hv.symm
      _ ≤ Valued.v (q.val a a) * 1 := mul_le_mul_right (Finset.prod_le_one' fun d _ => (mem_integralGL_iff_hasIntegralEntries.1 hK).1 d d) _
      _ = _ := mul_one _
  have hd2 : secondBlockDet i q = ∏ a : {a : Fin n // i ≤ a.val}, q.val a.1 a.1 :=
    Matrix.det_of_isUpperTriangular fun a d had => hq a.1 d.1 (w.2 d.1 a.1 (iff_of_false (by have := d.2; omega) (by have := a.2; omega)) had)
  refine ⟨?_, ?_⟩
  · rw [hd2, map_prod, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin n => i ≤ a.val),
      Finset.prod_eq_one (s := Finset.univ.filter fun a : Fin n => ¬ i ≤ a.val) fun a ha => ?_, mul_one,
      ← Finset.prod_subtype (Finset.univ.filter fun a : Fin n => i ≤ a.val) (by simp) (fun a => χ (q.val a a))]
    · refine Finset.prod_congr rfl fun a ha => ?_
      rw [fac_unit (hone a), hadm a _ (hone a), if_neg (by simpa using (Finset.mem_filter.1 ha).2)]
    · rw [fac_unit (hone a), hadm a _ (hone a), if_pos (by simpa using (Finset.mem_filter.1 ha).2)]
  · rw [hd2, map_prod]; exact Finset.prod_eq_one fun a _ => hone _

def fw (C : Fin n → (x.Kˣ →* ℂˣ)) (c : ℕ) (ϖ : x.Kˣ) (χ : x.K →*₀ ℂ) (w : Shuffle₂ n i) : GL (Fin n) x.K → ℂ := fun g =>
  if h : ∃ p : GL (Fin n) x.K × GL (Fin n) x.K, p.1.val.BlockTriangular id ∧ p.2 ∈ ParahoricCongruenceSubgroup i c ϖ ∧ g = p.1 * P0 w.1 * p.2
  then dlt C h.choose.1 * χ (secondBlockDet i h.choose.2) else 0

theorem borelCharacter_mul₂ {a b : GL (Fin n) x.K} (ha : a.val.BlockTriangular id) (hb : b.val.BlockTriangular id) :
    dlt C (a * b) = dlt C a * dlt C b := by
  rw [dlt, dlt, dlt, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have e : (a * b).val k k = a.val k k * b.val k k := by
    rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single k]
    · intro d _ hd
      rcases lt_or_gt_of_ne hd with l | l
      · rw [ha l, zero_mul]
      · rw [hb l, mul_zero]
    · simp
  have d0 : ∀ g : GL (Fin n) x.K, g.val.BlockTriangular id → g.val k k ≠ 0 := fun g hg => by
    have := g.det_ne_zero
    rw [Matrix.det_of_isUpperTriangular hg] at this
    exact Finset.prod_ne_zero_iff.1 this k (Finset.mem_univ k)
  rw [e, fac, fac, fac, norm_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  simp only [cK]
  rw [dif_pos (mul_ne_zero (d0 a ha) (d0 b hb)), dif_pos (d0 a ha), dif_pos (d0 b hb), Units.mk0_mul, map_mul, Units.val_mul]
  ring

theorem valuation_secondBlockDet_parahoricCongruence (hu : RamanujanSelberg.Unif x.v ϖ) (hc : 1 ≤ c) {j : GL (Fin n) x.K} (hj : j ∈ ParahoricCongruenceSubgroup i c ϖ) :
    Valued.v (secondBlockDet i j) = 1 := by
  have hd := secondBlockDet_mul_congr (g := j⁻¹) (h := j) hu (inv_mem hj) hj
  rw [inv_mul_cancel, secondBlockDet_one] at hd
  refine le_antisymm (valuation_secondBlockDet_le_one (mem_parahoricCongruence_iff.1 hj).1) (not_lt.1 fun hlt => ?_)
  have : Valued.v (secondBlockDet i j⁻¹ * secondBlockDet i j) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_secondBlockDet_le_one (mem_parahoricCongruence_iff.1 (inv_mem hj)).1)) hlt
  have h4 := Valuation.map_add Valued.v (1 - secondBlockDet i j⁻¹ * secondBlockDet i j) (secondBlockDet i j⁻¹ * secondBlockDet i j)
  rw [sub_add_cancel, map_one] at h4
  exact absurd h4 (not_le.2 (max_lt (lt_of_le_of_lt hd (v_pow_lt hu hc)) this))

theorem testFunction_apply (hχ : IsChi c ϖ χ) (hc : 1 ≤ c) {w : Shuffle₂ n i} (hadm : Adm C χ w) {b j : GL (Fin n) x.K}
    (hb : b.val.BlockTriangular id) (hj : j ∈ ParahoricCongruenceSubgroup i c ϖ) : fw C c ϖ χ w (b * P0 w.1 * j) = dlt C b * χ (secondBlockDet i j) := by
  have hex : ∃ p : GL (Fin n) x.K × GL (Fin n) x.K,
    p.1.val.BlockTriangular id ∧ p.2 ∈ ParahoricCongruenceSubgroup i c ϖ ∧ b * P0 w.1 * j = p.1 * P0 w.1 * p.2 := ⟨(b, j), hb, hj, rfl⟩
  rw [fw, dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  generalize hex.choose.1 = b', hex.choose.2 = j' at h1 h2 h3 ⊢
  have hbi : (b'⁻¹).val.BlockTriangular id := by
    have : Invertible b'.val := b'.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular h1
  have hm : (b'⁻¹ * b).val.BlockTriangular id := by rw [Units.val_mul]; exact hbi.mul hb
  let q := (P0 w.1)⁻¹ * (b'⁻¹ * b) * P0 w.1
  have hq : IsShuffleUpperTriangular w q := isShuffleUpperTriangular_conj_iff.2 hm
  have ej : j' = q * j := by
    calc j' = (P0 w.1)⁻¹ * b'⁻¹ * (b' * P0 w.1 * j') := by group
      _ = _ := by rw [← h3]; simp only [q]; group
  have hqJ : q ∈ ParahoricCongruenceSubgroup i c ϖ := by
    rw [show q = j' * j⁻¹ by rw [ej]; group]; exact mul_mem h2 (inv_mem hj)
  obtain ⟨e1, e2⟩ := prod_factor_eq_character_secondBlockDet hadm hq (mem_parahoricCongruence_iff.1 hqJ).1
  have e3 : dlt C (b'⁻¹ * b) = χ (secondBlockDet i q) := by
    rw [← e1, dlt, ← Equiv.prod_comp w.1]
    exact Finset.prod_congr rfl fun a _ => by rw [conj_permMatrix_apply]
  have eb : dlt C b = dlt C b' * χ (secondBlockDet i q) := by rw [← e3, ← borelCharacter_mul₂ h1 hm, mul_inv_cancel_left]
  have hj2 : Valued.v (secondBlockDet i j) = 1 := valuation_secondBlockDet_parahoricCongruence hχ.1 hc hj
  rw [eb, ej, chi_cong hχ (a := secondBlockDet i q * secondBlockDet i j) (by rw [map_mul, e2, hj2, one_mul]) (secondBlockDet_mul_congr hχ.1 hqJ hj),
    map_mul]
  ring

end ArtinGaloisProofs.ShuffleOrbitFiltration
