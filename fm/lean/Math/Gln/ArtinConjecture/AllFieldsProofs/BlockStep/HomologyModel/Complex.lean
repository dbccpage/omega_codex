import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.Rank
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.HomologyModel.CoordinateBlocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.StageRingChange
open CategoryTheory

variable {R : Type} [CommRing R] {k : Type} [Field k] {x : R →+* k}

set_option maxHeartbeats 1600000 in
theorem refine_complex (Y : CochainComplex (ModuleCat.{0} R) ℤ) (r : ℤ →₀ ℕ) (hr : ∀ j, ArtinAllFields.OperatorCalculus.RankAt x (𝟙 Y) j (r j)) :
    ∃ (h : ℕ) (deg : Fin h → ℤ) (c : R) (s : ∀ i, Y.X i →ₗ[R] (Fin h → R)) (t : ∀ i, (Fin h → R) →ₗ[R] Y.X i), x c ≠ 0 ∧
      (∀ i, blk deg i ∘ₗ s i = s i) ∧ (∀ i, t i ∘ₗ blk deg i = t i) ∧
      (∀ i, Small x (s (i + 1) ∘ₗ (Y.d i (i + 1)).hom)) ∧ (∀ i, Small x ((Y.d i (i + 1)).hom ∘ₗ t i)) ∧
      (∀ i, Small x (s i ∘ₗ t i - c • blk deg i)) ∧
      (∀ i, ∃ (e : R) (a : Y.X i →ₗ[R] Y.X (i - 1)) (b : Y.X (i + 1) →ₗ[R] Y.X i), x e ≠ 0 ∧
        Small x (t i ∘ₗ s i - e • LinearMap.id - (Y.d (i - 1) i).hom ∘ₗ a - b ∘ₗ (Y.d i (i + 1)).hom)) := by
  have dd : ∀ i j l (v : Y.X i), (Y.d j l).hom ((Y.d i j).hom v) = 0 := fun i j l v => by
    rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Y.d_comp_d]; rfl
  have deg_data : ∀ j, ∃ (m : ℕ) (s₁ : Y.X j →ₗ[R] (Fin m → R)) (t₁ : (Fin m → R) →ₗ[R] Y.X j) (c : R)
      (a₁ : Y.X j →ₗ[R] Y.X (j - 1)) (b₁ : Y.X (j + 1) →ₗ[R] Y.X j),
      x c ≠ 0 ∧ Small x (s₁ ∘ₗ (Y.d (j - 1) j).hom) ∧ Small x ((Y.d j (j + 1)).hom ∘ₗ t₁) ∧ Small x (s₁ ∘ₗ t₁ - c • LinearMap.id) ∧
      Small x (t₁ ∘ₗ s₁ - c • LinearMap.id - (Y.d (j - 1) j).hom ∘ₗ a₁ - b₁ ∘ₗ (Y.d j (j + 1)).hom) := by
    intro j
    obtain ⟨h, a, b, s, t, hh, hA⟩ := rankAt_data Y (hr j) (j - 1) (j + 1) (by ring) rfl
    obtain ⟨h', a', b', s', t', hh', hA'⟩ := rankAt_data Y (hr (j - 1)) (j - 1 - 1) j (by ring) (by ring)
    obtain ⟨h'', a'', b'', s'', t'', hh'', hA''⟩ := rankAt_data Y (hr (j + 1)) j (j + 1 + 1) rfl rfl
    refine refine_degree (Y.d (j - 1) j).hom (Y.d j (j + 1)).hom (dd _ _ _) a b s t h b' s' t' h' a'' s'' t'' h'' hh hh' hh'' hA ?_ ?_
    · refine Small.of_eq ?_ ((hA'.comp_left (Y.d (j - 1) j).hom).smul (-1))
      refine LinearMap.ext fun v => ?_
      simp [dd]; module
    · refine Small.of_eq ?_ ((hA''.comp_right (Y.d j (j + 1)).hom).smul (-1))
      refine LinearMap.ext fun v => ?_
      simp [dd]; module
  choose m s₁ t₁ c a₁ b₁ hc hsd hdt hst hts using deg_data
  set D := r.support
  let cc : R := ∏ j ∈ D, c j
  let κ : ℤ → R := fun j => ∏ j' ∈ D.erase j, c j'
  have hcc : ∀ j ∈ D, c j * κ j = cc := fun j hj => Finset.mul_prod_erase D c hj
  have hx : x cc ≠ 0 := by
    simp only [cc, map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hc j
  have inc_out : ∀ j ∉ D, inc (R := R) D m j = 0 := by
    intro j hj
    have := blk_inc (R := R) D m j
    rw [blk_out D m hj, LinearMap.zero_comp] at this
    exact this.symm
  have res_out : ∀ j ∉ D, res (R := R) D m j = 0 := by
    intro j hj; refine LinearMap.ext fun v => funext fun q => ?_; simp [res, hj]
  refine ⟨hh D m, dg D m, cc, fun i => κ i • (inc D m i ∘ₗ s₁ i), fun i => t₁ i ∘ₗ res D m i, hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [LinearMap.comp_smul, ← LinearMap.comp_assoc, blk_inc]
  · intro i
    rw [LinearMap.comp_assoc, res_blk]
  · intro i
    beta_reduce
    have e : (Y.d i (i + 1)).hom = (Y.d (i + 1 - 1) (i + 1)).hom ∘ₗ (Y.XIsoOfEq (show i = i + 1 - 1 by ring)).hom.hom := by
      rw [← ModuleCat.hom_comp, HomologicalComplex.XIsoOfEq_hom_comp_d]
    rw [e, LinearMap.smul_comp]
    refine Small.of_eq (by simp only [LinearMap.comp_assoc]) ((((hsd (i + 1)).comp_left (inc D m (i + 1))).comp_right
      (Y.XIsoOfEq (show i = i + 1 - 1 by ring)).hom.hom).smul (κ (i + 1)))
  · intro i
    rw [← LinearMap.comp_assoc]
    exact (hdt i).comp_right _
  · intro i
    beta_reduce
    by_cases hi : i ∈ D
    · refine Small.of_eq ?_ (((hst i).comp_left (inc D m i)).comp_right (res D m i) |>.smul (κ i))
      rw [← inc_res D m i, ← hcc i hi]
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, map_smul]
      module
    · rw [res_out i hi, LinearMap.comp_zero, LinearMap.comp_zero, blk_out D m hi, smul_zero, sub_zero]
      exact Small.zero
  · intro i
    beta_reduce
    by_cases hi : i ∈ D
    · refine ⟨cc, κ i • a₁ i, κ i • b₁ i, hx, Small.of_eq ?_ ((hts i).smul (κ i))⟩
      have e : (t₁ i ∘ₗ res D m i) ∘ₗ (κ i • (inc D m i ∘ₗ s₁ i)) = κ i • (t₁ i ∘ₗ s₁ i) := by
        rw [LinearMap.comp_smul, LinearMap.comp_assoc, ← LinearMap.comp_assoc (s₁ i), res_inc D m hi, LinearMap.id_comp]
      rw [e, ← hcc i hi]
      refine LinearMap.ext fun v => ?_
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, map_sub, map_smul]
      module
    · obtain ⟨h, a, b, s, t, hh, hA⟩ := rankAt_data Y (hr i) (i - 1) (i + 1) (by ring) rfl
      have hri : r i = 0 := Finsupp.notMem_support_iff.1 hi
      have ts0 : t ∘ₗ s = 0 := by
        have : IsEmpty (Fin (r i)) := by rw [hri]; infer_instance
        ext v; simp [Subsingleton.elim (s v) 0]
      refine ⟨h, -a, -b, hh, Small.of_eq ?_ hA⟩
      rw [res_out i hi, LinearMap.comp_zero, LinearMap.zero_comp, ts0]
      simp only [LinearMap.comp_neg, LinearMap.neg_comp]
      abel

end ArtinAllFieldsProofs.StageRingChange
