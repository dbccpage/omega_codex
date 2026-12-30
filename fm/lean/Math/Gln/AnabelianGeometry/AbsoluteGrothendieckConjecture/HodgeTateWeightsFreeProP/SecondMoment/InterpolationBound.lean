import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FourierInversion
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.SecondMoment.FiniteOrderCharacters

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.D

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B Polynomial

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem sum_torsionChars_eq_sum_piFinset_nthRoots {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) [Fintype (PPowerTorsionChars p V n)]
    (G : (Fin d → ℂ_[p]) → ℂ_[p]) :
    ∑ ψ : PPowerTorsionChars p V n, G (fun j => (ψ.1 (g j) : ℂ_[p])) =
      ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])), G ζ := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine Finset.sum_bij (fun ψ _ => fun j => (ψ.1 (g j) : ℂ_[p])) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ψ _
    refine Fintype.mem_piFinset.2 fun j => (mem_nthRootsFinset hN 1).2 ?_
    have := congrArg Units.val (ψ.2.2 (g j))
    simpa using this
  · intro ψ₁ _ ψ₂ _ h
    refine Subtype.ext (MonoidHom.ext fun v => Units.ext ?_)
    rw [char_eq_prod_pow_basisExponentHom p hF n ψ₁.1 ψ₁.2.1 ψ₁.2.2 v, char_eq_prod_pow_basisExponentHom p hF n ψ₂.1 ψ₂.2.1 ψ₂.2.2 v]
    exact Finset.prod_congr rfl fun j _ => by rw [congrFun h j]
  · intro ζ hζ
    have hζ' : ∀ j, ζ j ^ (p ^ n) = 1 := fun j =>
      (mem_nthRootsFinset hN 1).1 (Fintype.mem_piFinset.1 hζ j)
    obtain ⟨ψ, hψ⟩ := char_exists p hF n ζ hζ'
    exact ⟨ψ, Finset.mem_univ _, funext hψ⟩

theorem torsionChar_values_mem_piFinset_nthRoots {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    (g : Fin d → V) (n : ℕ) (ψ : PPowerTorsionChars p V n) :
    (fun j => (ψ.1 (g j) : ℂ_[p])) ∈
      Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])) := by
  have hN : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  refine Fintype.mem_piFinset.2 fun j => (mem_nthRootsFinset hN 1).2 ?_
  have := congrArg Units.val (ψ.2.2 (g j))
  simpa using this

theorem finite_PPowerTorsionChars {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) : Finite (PPowerTorsionChars p V n) := by
  refine Finite.of_injective (β := Fintype.piFinset
      (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])))
    (fun ψ => ⟨fun j => (ψ.1 (g j) : ℂ_[p]), torsionChar_values_mem_piFinset_nthRoots p g n ψ⟩) ?_
  intro ψ₁ ψ₂ h
  have h' := congrArg Subtype.val h
  refine Subtype.ext (MonoidHom.ext fun v => Units.ext ?_)
  rw [char_eq_prod_pow_basisExponentHom p hF n ψ₁.1 ψ₁.2.1 ψ₁.2.2 v, char_eq_prod_pow_basisExponentHom p hF n ψ₂.1 ψ₂.2.1 ψ₂.2.2 v]
  exact Finset.prod_congr rfl fun j _ => by
    have := congrFun h' j
    simp only at this
    rw [this]

theorem chars_card {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {d : ℕ}
    {g : Fin d → V} (hF : IsFreeProPBasis p V d g) (n : ℕ) :
    (Nat.card (PPowerTorsionChars p V n) : ℂ_[p]) = (p : ℂ_[p]) ^ (n * d) := by
  have := finite_PPowerTorsionChars p hF n
  have := Fintype.ofFinite (PPowerTorsionChars p V n)
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] (p ^ n)
  have h := sum_torsionChars_eq_sum_piFinset_nthRoots p hF n (fun _ => (1 : ℂ_[p]))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_piFinset, hω.card_nthRootsFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  rw [Nat.card_eq_fintype_card, h]
  push_cast
  ring

theorem secondMoment_norm_le_of_interpolation {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    (ρ : H0 →* MulAut F) {V : Subgroup F} {d : ℕ} {g : Fin d → V} (hF : IsFreeProPBasis p V d g)
    (C : ℝ)
    (hf : ∀ n : ℕ, ∃ f : MvPowerSeries (Fin d) ℂ_[p], f ∈ tateAlgebraEqualRadius ℂ_[p] d (torsionPointRadius p n) ∧
      polyradiusGaussNorm (fun _ => torsionPointRadius p n) f ≤ (p : ℝ) ^ (2 * (n : ℝ) + C) ∧
      ∀ ψ : PPowerTorsionChars p V n,
        evalCpPowerSeries p (fun j => (ψ.1 (g j) : ℂ_[p]) - 1) f = (cohomologyWeightQuadratic p ρ V ψ.1 : ℂ_[p])) :
    ∃ c : ℝ, ∀ (n : ℕ) (v : V), ‖weightQuadraticFourier p ρ V n v‖ ≤ (p : ℝ) ^ (2 * (n : ℝ) + c) := by
  refine ⟨C + d, fun n v => ?_⟩
  obtain ⟨f, hfT, hfG, hfv⟩ := hf n
  have := finite_PPowerTorsionChars p hF n
  have := Fintype.ofFinite (PPowerTorsionChars p V n)
  set a : Fin d → ℕ := fun j => (Multiplicative.toAdd (basisExponentHom p hF n v) j).val
  have hQ : weightQuadraticFourier p ρ V n v = ((p : ℂ_[p]) ^ (n * d))⁻¹ *
      ∑ ζ ∈ Fintype.piFinset (fun _ : Fin d => nthRootsFinset (p ^ n) (1 : ℂ_[p])),
        evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ a k)⁻¹ := by
    unfold weightQuadraticFourier
    rw [chars_card p hF n, finsum_eq_sum_of_fintype,
      ← sum_torsionChars_eq_sum_piFinset_nthRoots p hF n (fun ζ => evalCpPowerSeries p (fun k => ζ k - 1) f * ∏ k, (ζ k ^ a k)⁻¹)]
    congr 1
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [hfv ψ, Units.val_inv_eq_inv_val, char_eq_prod_pow_basisExponentHom p hF n ψ.1 ψ.2.1 ψ.2.2 v,
      Finset.prod_inv_distrib]
  rw [hQ]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc _ ≤ (p : ℝ) ^ d * (p : ℝ) ^ (2 * (n : ℝ) + C) := Four_thm p d n f _ hfT hfG a
    _ = (p : ℝ) ^ (2 * (n : ℝ) + (C + d)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hp0]
        ring_nf

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.D
