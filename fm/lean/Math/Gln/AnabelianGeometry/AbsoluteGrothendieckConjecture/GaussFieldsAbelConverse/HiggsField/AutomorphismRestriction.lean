import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.LogDerivativeLimits.Basic

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

open AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

variable {p : ℕ} [Fact p.Prime]
  {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC]
  [CharZero CC] [IsAlgClosed CC]
  {CC' : Type} [NontriviallyNormedField CC'] [IsUltrametricDist CC'] [CompleteSpace CC']
  [CharZero CC'] [IsAlgClosed CC']

theorem et_alg_map (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC')
    (hF : ∀ a ∈ S.FF, φ a ∈ S'.FF) {s : CC} (hs : isAlgebraicOverSubfield S.FF s) : isAlgebraicOverSubfield S'.FF (φ s) := by
  obtain ⟨q, hq0, hqK, hqs⟩ := hs
  exact ⟨q.map φ, Polynomial.map_ne_zero hq0, fun n => by rw [coeff_map]; exact hF _ (hqK n),
    by rw [eval_map, eval₂_at_apply, hqs, map_zero]⟩

theorem et_pi_pre (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC')
    (hφn : ∀ a, ‖φ a‖ = ‖a‖) (hF : ∀ a ∈ S.FF, φ a ∈ S'.FF) (σ : isometricAutFixing S'.FF) (z : CC) :
    ∃ w, φ w = σ.1 (φ z) := by
  have hiso : Isometry φ := AddMonoidHomClass.isometry_of_norm φ hφn
  have hcl : IsClosed (Set.range φ) := hiso.isUniformInducing.isComplete_range.isClosed
  have hZ : IsClosed {z : CC | σ.1 (φ z) ∈ Set.range φ} :=
    hcl.preimage ((isometricAutFixing_continuous σ).comp hiso.continuous)
  have hsub : {s : CC | isAlgebraicOverSubfield S.FF s} ⊆ {z : CC | σ.1 (φ z) ∈ Set.range φ} := by
    rintro s ⟨q, hq0, hqK, hqs⟩
    let σ' : CC' →+* CC' := (σ.1 : CC' ≃+* CC').toRingHom
    have hqm : (q.map φ).map σ' = q.map φ := by
      ext n
      rw [coeff_map, coeff_map]
      exact isometricAutFixing_fix σ (hF _ (hqK n))
    have hr : (q.map φ).eval (σ.1 (φ s)) = 0 := by
      rw [← hqm, eval_map]
      change (q.map φ).eval₂ σ' (σ' (φ s)) = 0
      rw [eval₂_at_apply, eval_map, eval₂_at_apply, hqs, map_zero, map_zero]
    have hmem : σ.1 (φ s) ∈ (q.map φ).roots :=
      (mem_roots (Polynomial.map_ne_zero hq0)).2 hr
    rw [(IsAlgClosed.splits q).roots_map φ, Multiset.mem_map] at hmem
    obtain ⟨w, -, hw⟩ := hmem
    exact ⟨w, hw⟩
  have h := closure_minimal hsub hZ
  rw [S.dense] at h
  exact h (Set.mem_univ z)

theorem et_pi_ex (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC')
    (hφn : ∀ a, ‖φ a‖ = ‖a‖) (hF : ∀ a ∈ S.FF, φ a ∈ S'.FF) :
    ∃ π : isometricAutFixing S'.FF → isometricAutFixing S.FF, ∀ σ a, φ ((π σ).1 a) = σ.1 (φ a) := by
  choose g hg using fun (σ : isometricAutFixing S'.FF) (z : CC) => et_pi_pre S S' φ hφn hF σ z
  have hinj : Function.Injective φ := φ.injective
  let gh : isometricAutFixing S'.FF → CC →+* CC := fun σ =>
    { toFun := g σ
      map_one' := hinj (by simp only [hg, map_one])
      map_mul' := fun a b => hinj (by simp only [hg, map_mul])
      map_zero' := hinj (by simp only [hg, map_zero])
      map_add' := fun a b => hinj (by simp only [hg, map_add]) }
  have hbij : ∀ σ, Function.Bijective (gh σ) := by
    intro σ
    refine ⟨fun a b h => ?_, fun w => ?_⟩
    · have e : φ (g σ a) = φ (g σ b) := congrArg φ h
      rw [hg, hg] at e
      exact hinj (σ.1.injective e)
    · obtain ⟨z, hz⟩ := et_pi_pre S S' φ hφn hF σ⁻¹ w
      refine ⟨z, hinj ?_⟩
      change φ (g σ z) = φ w
      rw [hg, hz]
      exact σ.1.apply_symm_apply (φ w)
  have hmem : ∀ σ, (RingEquiv.ofBijective (gh σ) (hbij σ) : RingAut CC) ∈ isometricAutFixing S.FF := by
    intro σ
    refine ⟨fun a => ?_, fun a ha => ?_⟩
    · change ‖g σ a‖ = ‖a‖
      rw [← hφn, hg, isometricAutFixing_norm, hφn]
    · change g σ a = a
      apply hinj
      rw [hg]
      exact isometricAutFixing_fix σ (hF a ha)
  exact ⟨fun σ => ⟨_, hmem σ⟩, fun σ a => hg σ a⟩

theorem et_hom_pi (S : gaussFieldSetting p CC) (S' : gaussFieldSetting p CC') (φ : CC →+* CC')
    (hF : ∀ a ∈ S.FF, φ a ∈ S'.FF) (π : isometricAutFixing S'.FF → isometricAutFixing S.FF)
    (hπ : ∀ σ a, φ ((π σ).1 a) = σ.1 (φ a)) {P : isometricAutFixing S.FF → ℤ_[p]} (hP : Hom S.FF P) :
    Hom S'.FF (fun σ => P (π σ)) := by
  classical
  have hπm : ∀ σ τ, π (σ * τ) = π σ * π τ := by
    intro σ τ
    apply Subtype.ext
    apply RingEquiv.ext
    intro a
    apply φ.injective
    rw [hπ]
    change (σ * τ).1 (φ a) = φ ((π σ).1 ((π τ).1 a))
    rw [isometricAutFixing_mul_apply, hπ, hπ]
  refine ⟨fun σ τ => by dsimp only; rw [hπm, hP.1], fun k => ?_⟩
  obtain ⟨T, hT, e⟩ := hP.2 k
  refine ⟨T.image φ, ?_, fun σ τ h => e _ _ (fun s hs => φ.injective ?_)⟩
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hs
    exact et_alg_map S S' φ hF (hT t ht)
  · rw [hπ, hπ]
    exact h _ (Finset.mem_image_of_mem φ hs)

end AbsoluteGrothendieck.GaussFieldAbelConverse.HiggsFieldBound

end
