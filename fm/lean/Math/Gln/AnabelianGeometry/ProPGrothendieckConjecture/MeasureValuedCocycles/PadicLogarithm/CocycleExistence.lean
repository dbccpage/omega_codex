import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.PadicLogarithm
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative
variable {p : ℕ} [Fact p.Prime] {P : Type} [Group P] [TopologicalSpace P] [Pf P]

theorem fox_exists_continuous_cocycle_with_values {a b : P} (h : Fr p a b) (Q : Type) [Group Q] [Finite Q] (hQ : IsPGroup p Q) (qa qb : Q) (za zb : Q → ℤ_[p]) :
    ∃ (ψ : P →* Q) (F : P → Q → ℤ_[p]), IsLocallyConstant ψ ∧ ψ a = qa ∧ ψ b = qb ∧ (∀ γ, Continuous fun g => F g γ) ∧
      (∀ g g' γ, F (g * g') γ = F g γ + F g' ((ψ g)⁻¹ * γ)) ∧ F a = za ∧ F b = zb := by
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.1 hQ
  have hD : ∀ k, IsPGroup p (Multiplicative (ZMod (p ^ k)) ≀ᵣ Q) := fun k => IsPGroup.of_card (n := k * p ^ m + m) (by
    rw [RegularWreathProduct.card, hm]; simp [pow_add, pow_mul])
  have H := fun k => h.2 _ (hD k) ⟨fun γ => ofAdd (PadicInt.toZModPow k (za γ)), qa⟩ ⟨fun γ => ofAdd (PadicInt.toZModPow k (zb γ)), qb⟩
  choose t ht using fun k => (H k).exists
  obtain ⟨ψ, hψ, hu⟩ := h.2 Q hQ qa qb
  have hr : ∀ k g, (t k g).right = ψ g := by
    intro k g
    have := hu (RegularWreathProduct.rightHom.comp (t k)) ⟨(ht k).1.comp RegularWreathProduct.rightHom, by simp [(ht k).2.1], by simp [(ht k).2.2]⟩
    rw [← this]; rfl
  have hc : ∀ g γ k k' (hk : k ≤ k'), ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (toAdd ((t k' g).left γ)) = toAdd ((t k g).left γ) := by
    intro g γ k k' hk
    let θ : (Multiplicative (ZMod (p ^ k')) ≀ᵣ Q) →* (Multiplicative (ZMod (p ^ k)) ≀ᵣ Q) := MonoidHom.mk'
      (fun w => ⟨fun γ => ofAdd (ZMod.castHom (pow_dvd_pow p hk) (ZMod (p ^ k)) (toAdd (w.left γ))), w.right⟩) (by
        intro w w'
        refine RegularWreathProduct.ext ?_ rfl
        funext γ
        simp only [RegularWreathProduct.mul_left, Pi.mul_apply, toAdd_mul, map_add, ofAdd_add])
    have := (H k).unique (y₁ := θ.comp (t k')) (y₂ := t k)
      ⟨(ht k').1.comp θ, by simp [θ, (ht k').2.1, PadicInt.cast_toZModPow _ _ hk],
        by simp [θ, (ht k').2.2, PadicInt.cast_toZModPow _ _ hk]⟩ (ht k)
    rw [← this]; rfl
  choose f hf using fun g γ => exists_padicInt_of_compatible_residues₂ (fun k => toAdd ((t k g).left γ)) (hc g γ)
  refine ⟨ψ, f, hψ.1, hψ.2.1, hψ.2.2, fun γ => continuous_of_isLocallyConstant_toZModPow₂ _ fun k => ?_, fun g g' γ => ?_, ?_, ?_⟩
  · simp only [hf]; exact (ht k).1.comp fun w => toAdd (w.left γ)
  · exact PadicInt.ext_of_toZModPow.1 fun k => by simp [hf, hr]
  · funext γ; exact PadicInt.ext_of_toZModPow.1 fun k => by simp [hf, (ht k).2.1]
  · funext γ; exact PadicInt.ext_of_toZModPow.1 fun k => by simp [hf, (ht k).2.2]

theorem cocycle_apply_commutator₂ {G R : Type} [Group G] [CommRing R] (ψ : G →* R) (φ : G → R) (h : ∀ g g', φ (g * g') = φ g + ψ g * φ g') (x y : G) :
    φ (x * y * x⁻¹ * y⁻¹) = (1 - ψ y) * φ x + (ψ x - 1) * φ y := by
  have h1 : ψ (x * y * x⁻¹ * y⁻¹) = 1 := by
    have : ψ (x * y * x⁻¹ * y⁻¹) = ψ (x * x⁻¹) * ψ (y * y⁻¹) := by simp only [map_mul]; ring
    simpa using this
  have h2 := h (x * y * x⁻¹ * y⁻¹) (y * x)
  rw [show x * y * x⁻¹ * y⁻¹ * (y * x) = x * y by group, h1, h x y, h y x] at h2
  linear_combination -h2

theorem exists_cocycle_of_rootsOfUnity_freePair (A : FreePair₂ p P) (n : ℕ) (u v : ℂ_[p]) (hu : u ^ p ^ n = 1) (hv : v ^ p ^ n = 1) (h1 : u ≠ 1) : ∃ φ, A.IsNormalisedCrossedHom u v φ := by
  classical
  have hp : p ^ n ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ n) := ⟨hp⟩
  let Q := rootsOfUnity (p ^ n) ℂ_[p]
  have : Fintype Q := Fintype.ofFinite Q
  have hQ : IsPGroup p Q := fun g => ⟨n, Subtype.ext g.2⟩
  obtain ⟨ψ, F, a1, a2, a3, a4, a5, a6, a7⟩ := fox_exists_continuous_cocycle_with_values A.free Q hQ (rootsOfUnity.mkOfPowEq u hu) (rootsOfUnity.mkOfPowEq v hv) 0 (Pi.single 1 1)
  let ι : Q →* ℂ_[p] := (Units.coeHom ℂ_[p]).comp Q.subtype
  let c : ℤ_[p] →+* ℂ_[p] := (algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom
  have hc : Continuous c := (continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val
  have hx : ι (ψ (A.x (ofAdd 1))) = u := by rw [a2]; rfl
  have hy : ι (ψ (A.y (ofAdd 1))) = v := by rw [a3]; rfl
  have hcr : ∀ g g', (u - 1)⁻¹ * ∑ γ, c (F (g * g') γ) * ι γ =
      (u - 1)⁻¹ * ∑ γ, c (F g γ) * ι γ + (ι.comp ψ) g * ((u - 1)⁻¹ * ∑ γ, c (F g' γ) * ι γ) := by
    intro g g'
    have : ∑ γ, c (F g' ((ψ g)⁻¹ * γ)) * ι γ = ι (ψ g) * ∑ γ, c (F g' γ) * ι γ := by
      rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.mulLeft (ψ g)) _ _ fun γ => ?_).symm
      simp only [Equiv.coe_mulLeft, inv_mul_cancel_left, map_mul]; ring
    simp only [a5, map_add, add_mul, Finset.sum_add_distrib, this, MonoidHom.comp_apply]; ring
  refine ⟨fun g => (u - 1)⁻¹ * ∑ γ, c (F g γ) * ι γ, ι.comp ψ, a1.comp ι, hx, hy, ?_, hcr, ?_⟩
  · exact continuous_const.mul (continuous_finsetSum _ fun γ _ => (hc.comp (a4 γ)).mul continuous_const)
  · have := cocycle_apply_commutator₂ (ι.comp ψ) (fun g => (u - 1)⁻¹ * ∑ γ, c (F g γ) * ι γ) hcr (A.x (ofAdd 1)) (A.y (ofAdd 1))
    refine this.trans ?_
    have hs : ∑ γ, c ((Pi.single 1 1 : Q → ℤ_[p]) γ) * ι γ = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro γ _ hγ; simp [Pi.single_eq_of_ne hγ]
      · simp
    simp only [MonoidHom.comp_apply, hx, hy, a6, a7, hs, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, mul_zero, zero_add, mul_one]
    exact mul_inv_cancel₀ (sub_ne_zero.2 h1)
end ProPGrothendieck.MeasureValuedCocycles
