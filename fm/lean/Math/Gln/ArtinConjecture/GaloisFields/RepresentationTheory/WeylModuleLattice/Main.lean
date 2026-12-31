import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnitaryGroups.IntegralForms
import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.WeylModuleLattice.IntegralModel
set_option autoImplicit false
open scoped Matrix
open WeilDeligneTheory (Mat)
noncomputable section
namespace ArtinGaloisProofs.B3weyl
variable {n : ℕ}

def ball (K : Type) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := by
    intro a b ha hb
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha

theorem det_mem {K : Type} [CommRing K] (S : Subring K) (A : Matrix (Fin n) (Fin n) K) (h : ∀ i j, A i j ∈ S) :
    A.det ∈ S := by
  let A' : Matrix (Fin n) (Fin n) S := fun i j => ⟨A i j, h i j⟩
  have : A = A'.map S.subtype := by ext i j; rfl
  rw [this]
  have e := RingHom.map_det S.subtype A'
  rw [RingHom.mapMatrix_apply] at e
  rw [← e]; exact (A'.det).2

theorem M_mem {K : Type} [Field K] (S : Subring K) {D N d : ℕ} (Cz : Matrix (Fin d) (BoundedExponents₂ n D) ℤ)
    (Bz : Matrix (BoundedExponents₂ n D) (Fin d) ℤ) (g : Matrix (Fin n) (Fin n) K) (hdi : (g.det ^ N)⁻¹ ∈ S)
    (hT : ∀ α β, Tm D g α β ∈ S) (i j : Fin d) :
    ((g.det ^ N)⁻¹ • (Cz.map (Int.castRingHom K) * Tm D g * Bz.map (Int.castRingHom K))) i j ∈ S := by
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul]
  exact mul_mem hdi (sum_mem fun β _ => mul_mem (sum_mem fun α _ => mul_mem (intCast_mem _ _) (hT α β))
    (intCast_mem _ _))

end ArtinGaloisProofs.B3weyl

open ArtinGaloisProofs.B3weyl in
theorem ArtinGalois.UnitaryFormCount.weylLat_holds : ArtinGalois.UnitaryFormCount.WeylLat := by
  unfold ArtinGalois.UnitaryFormCount.WeylLat
  intro p n d _ ι a ξ h
  obtain ⟨N, D, X, Cz, Bz, hX, hW⟩ := construct h
  refine ⟨X, fun g i j => ?_⟩
  intro m
  set M : Matrix (Fin d) (Fin d) (AutomorphyLiftingStatement.Ql p) := (g.val.det ^ N)⁻¹ • (Cz.map (Int.castRingHom (AutomorphyLiftingStatement.Ql p)) *
    Tm D g.val * Bz.map (Int.castRingHom (AutomorphyLiftingStatement.Ql p))) with hMdef
  have key : (X.val * ξ (Matrix.GeneralLinearGroup.map ι.toRingHom g) * X⁻¹.val) i j = ι (M i j) := by
    rw [hX]
    have e1 : (Matrix.GeneralLinearGroup.map ι.toRingHom g).val = g.val.map ι.toRingHom := rfl
    have e3 : (g.val.map ι.toRingHom).det = ι g.val.det := by
      rw [← RingEquiv.coe_toRingHom, RingHom.map_det, RingHom.mapMatrix_apply]; rfl
    rw [e1, monomialMatrix_map, e3, hMdef]
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, map_mul, map_sum, map_inv₀,
      map_pow, map_intCast, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, eq_intCast]
  have hm : m = M i j := by
    show ι.symm _ = _
    rw [key, RingEquiv.symm_apply_apply]
  have hdet : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  refine ⟨fun E hE => ?_, fun hg => ?_, fun t ht hanti => ?_⟩
  · rw [hm]
    have hd : g.val.det ∈ E := det_mem E.toSubalgebra.toSubring _ hE
    have hdi : (g.val.det ^ N)⁻¹ ∈ E := inv_mem (pow_mem hd N)
    exact M_mem E.toSubalgebra.toSubring Cz Bz g.val hdi
      (monomialMatrix_mem_subring E.toSubalgebra.toSubring D g.val hE) i j
  · rw [hm]
    have hinv : (g⁻¹).val.det = (g.val.det)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one])
    have hdi : (g.val.det ^ N)⁻¹ ∈ ball _ := by
      rw [← inv_pow, ← hinv]
      exact pow_mem (det_mem (ball _) _ fun r s => (hg r s).2) N
    exact M_mem (ball _) Cz Bz g.val hdi (monomialMatrix_mem_subring (ball _) D g.val fun r s => (hg r s).1) i j
  · rw [hm, hMdef, ht, monomialMatrix_diagonal, Matrix.det_diagonal]
    have ht0 : ∀ r, t r ≠ 0 := by
      rw [ht, Matrix.det_diagonal] at hdet
      exact fun r => Finset.prod_ne_zero_iff.1 hdet r (Finset.mem_univ r)
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply, smul_eq_mul, Finset.mul_sum,
      Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      eq_intCast]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (Finset.prod_nonneg fun r _ => zpow_nonneg (norm_nonneg _) _) fun β _ => ?_
    by_cases hβ : Bz β j = 0
    · have h0 : (0 : ℝ) ≤ ∏ r, ‖t r‖ ^ a r := Finset.prod_nonneg fun r _ => zpow_nonneg (norm_nonneg _) _
      simpa [hβ] using h0
    obtain ⟨y, hy0, hy⟩ := hW β j hβ
    obtain ⟨hle, heq⟩ := dom h hy0 hy
    have hb := norm_dom hle heq t ht0 hanti
    have hint : ∀ z : ℤ, ‖((z : ℤ) : AutomorphyLiftingStatement.Ql p)‖ ≤ 1 := fun z => intCast_mem (ball _) z
    have hnorm : ‖(∏ r, t r) ^ N‖⁻¹ * ‖∏ r, t r ^ kap β r‖ = ∏ r, ‖t r‖ ^ ((kap β r : ℤ) - N) := by
      rw [norm_pow, norm_prod, norm_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [norm_pow, zpow_sub₀ (norm_ne_zero_iff.2 (ht0 r)), zpow_natCast, zpow_natCast, div_eq_mul_inv, mul_comm]
    calc ‖((∏ r, t r) ^ N)⁻¹ * ((Cz i β : AutomorphyLiftingStatement.Ql p) * (∏ r, t r ^ kap β r) * (Bz β j : AutomorphyLiftingStatement.Ql p))‖
        = ‖(∏ r, t r) ^ N‖⁻¹ * ‖∏ r, t r ^ kap β r‖ * (‖(Cz i β : AutomorphyLiftingStatement.Ql p)‖ * ‖(Bz β j : AutomorphyLiftingStatement.Ql p)‖) := by
          simp only [norm_mul, norm_inv]; ring
      _ ≤ ‖(∏ r, t r) ^ N‖⁻¹ * ‖∏ r, t r ^ kap β r‖ * 1 := by
          gcongr
          exact mul_le_one₀ (hint _) (norm_nonneg _) (hint _)
      _ = ∏ r, ‖t r‖ ^ ((kap β r : ℤ) - N) := by rw [mul_one, hnorm]
      _ ≤ ∏ r, ‖t r‖ ^ a r := hb
