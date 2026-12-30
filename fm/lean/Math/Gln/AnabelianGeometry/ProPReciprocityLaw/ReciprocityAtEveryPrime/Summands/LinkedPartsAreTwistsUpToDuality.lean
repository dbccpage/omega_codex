import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.StableLines
import Gln.AnabelianGeometry.ProPReciprocityLaw.Eigenforms.AbelianSummands.LinkedPartsAreTwistsUpToDuality
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TateModule.GaloisRepresentationOnParts

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands

open Filter Topology Function Matrix ProP.Count Eigenforms.Summands Eigenforms.Summands.Lie
open Count.Dense (traceless trace_traceless)

section tangent

variable {G k : Type} [NontriviallyNormedField k] {F : Filter G} {r : ℕ}

theorem eventually_injective [CompleteSpace k] {V E : Type} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [NormedAddCommGroup E] [NormedSpace k E] {T : G → V →ₗ[k] E} {T₀ : V →ₗ[k] E}
    (h : ∀ v, Tendsto (T · v) F (𝓝 (T₀ v))) (injective : Injective T₀) : ∀ᶠ σ in F, Injective (T σ) :=
  let b := Module.finBasis k V
  ((tendsto_pi_nhds.2 fun i => h (b i)).eventually
    (b.linearIndependent.map' T₀ (LinearMap.ker_eq_bot.2 injective)).eventually).mono fun _ =>
      LinearMap.injective_of_linearIndependent b.span_eq

noncomputable def linkDefect (f : Mat r k ≃ₗ[k] Mat r k) (b b' : Mat r k) :
    Mat r k × Mat r k →ₗ[k] k × k × (Fin r × Fin r → Mat r k) where
  toFun A := (A.1.trace, A.2.trace, fun i => f (ad A.1 (stdBasis k _ _ i) * b) - ad A.2 (f (stdBasis k _ _ i)) * b')
  map_add' A B := Prod.ext (trace_add A.1 B.1) <| Prod.ext (trace_add A.2 B.2) <| funext fun i => by
    simp only [ad_apply, Prod.fst_add, Prod.snd_add, add_mul, mul_add, sub_mul, map_add, map_sub, Pi.add_apply]
    abel
  map_smul' c A := Prod.ext (trace_smul c A.1) <| Prod.ext (trace_smul c A.2) <| funext fun i => by
    simp [ad_apply, sub_mul, smul_sub]

theorem ad_traceless_mul_inv {a : Mat r k} (ha : IsUnit a) (X : Mat r k) :
    ad (traceless a) X * a⁻¹ = a * X * a⁻¹ - X := by
  have : ad (traceless a) X = a * X - X * a := by simp [ad_apply, traceless, sub_mul, mul_sub]
  rw [this, sub_mul, mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det _).1 ha)]

open scoped Matrix.Norms.Elementwise in
theorem exists_ad_of_link [CompleteSpace k] [CharZero k] [NeZero r] {ρ ρ' : G → Mat r k} {f : Mat r k ≃ₗ[k] Mat r k}
    (hρ : Tendsto ρ F (𝓝 1)) (hρ' : Tendsto ρ' F (𝓝 1)) (moves : ∃ᶠ σ in F, ¬(ρ σ).IsDiag)
    (hf : ∀ᶠ σ in F, IsUnit (ρ σ) ∧ IsUnit (ρ' σ) ∧ ∀ X, f (ρ σ * X * (ρ σ)⁻¹) = ρ' σ * f X * (ρ' σ)⁻¹) :
    ∃ A A', traceless A ≠ 0 ∧ ∀ X, f (ad A X) = ad A' (f X) := by
  by_contra none
  have injective : Injective (linkDefect f 1 1) := (injective_iff_map_eq_zero _).2 fun ⟨A, A'⟩ h => by
    simp only [linkDefect, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, mul_one] at h
    have link : ∀ X, f (ad A X) = ad A' (f X) := LinearMap.congr_fun <|
      (stdBasis k _ _).ext (f₁ := f.toLinearMap ∘ₗ ad A) (f₂ := ad A' ∘ₗ f.toLinearMap) fun i =>
        sub_eq_zero.1 (congrFun h.2.2 i)
    obtain rfl : A = 0 := by_contra fun ne => none ⟨A, A', by simpa [traceless, h.1], link⟩
    exact Prod.ext rfl (Matches.unique (f := f) (A := 0) (B' := 0) ⟨h.2.1.trans h.1.symm, link⟩ ⟨rfl, by simp [ad_apply]⟩)
  have inverse : Tendsto (Inv.inv : Mat r k → Mat r k) (𝓝 1) (𝓝 1) := by
    simpa using (continuousAt_matrix_inv (1 : Mat r k) (by simp)).tendsto
  have near : ∀ᶠ σ in F, Injective (linkDefect f (ρ σ)⁻¹ (ρ' σ)⁻¹) := by
    refine eventually_injective (fun A => ?_) injective
    refine tendsto_const_nhds.prodMk_nhds <| tendsto_const_nhds.prodMk_nhds <| tendsto_pi_nhds.2 fun i => ?_
    exact ((f.toLinearMap.continuous_of_finiteDimensional.tendsto _).comp ((inverse.comp hρ).const_mul _)).sub
      ((inverse.comp hρ').const_mul _)
  obtain ⟨σ, moves, near, unit, unit', link⟩ := (moves.and_eventually (near.and hf)).exists
  have zero := (injective_iff_map_eq_zero _).1 near (traceless (ρ σ), traceless (ρ' σ)) <| by
    simp [linkDefect, trace_traceless (NeZero.ne (r : k)), ad_traceless_mul_inv unit, ad_traceless_mul_inv unit', link,
      Pi.zero_def]
  rw [sub_eq_zero.1 (congrArg Prod.fst zero)] at moves
  exact moves (isDiag_one.smul _)

end tangent

variable {p g r i j : ℕ} [Fact p.Prime] {ι : ℂ ≃+* ℂ_[p]} {Ω : Mat g ℂ} {R W : Summand Ω r} {τ : ℂ ≃+* ℂ}
  (hΩ : IsVarietyOver ∅ Ω)
include hΩ

theorem tendsto_rep : Tendsto (R.rep ι) numberGalois (𝓝 1) := by
  have : Continuous (R.block ι) := (continuous_const.matrix_mul (continuous_id.matrix_map
    ((continuous_algebraMap ℚ_[p] ℂ_[p]).comp continuous_subtype_val))).matrix_mul continuous_const
  rw [← fixing_algebraicOver_empty]
  exact (this.tendsto' 1 1 (R.block_one ι)).comp (Two.Tate.tendsto_tate hΩ)

variable (hr : 2 ≤ r) (full : IsFull numberGalois (W.rep ι))
  (link : IsLinked numberGalois (shift τ i (R.rep ι)) (shift τ j (W.rep ι)))
include hr full link

theorem isTwist_of_link : IsTwist numberGalois (shift τ i (R.rep ι)) (shift τ j (W.rep ι)) ∨
    IsTwist numberGalois (fun σ => (shift τ i (R.rep ι) σ)⁻¹ᵀ) (shift τ j (W.rep ι)) := by
  have : NeZero r := ⟨by omega⟩
  have hN := normalises_numberGalois τ
  have unit (R : Summand Ω r) (i) : ∀ᶠ σ in numberGalois, IsUnit (shift τ i (R.rep ι) σ) :=
    (hN.tendsto i).eventually ((Two.Tate.eventually_isUnit_rep R ι hΩ).filter_mono fixing_algebraicOver_empty.ge)
  have near (R : Summand Ω r) (i) : Tendsto (shift τ i (R.rep ι)) numberGalois (𝓝 1) :=
    (tendsto_rep hΩ).comp (hN.tendsto i)
  replace full := link.symm.isFull ((hN.isFull_shift j).2 full)
  obtain ⟨f, hf⟩ := link
  replace hf := (unit R i).and ((unit W j).and hf)
  obtain ⟨A, A', ne, h⟩ := exists_ad_of_link (near R i) (near W j) (Dense.frequently_not_isDiag hr full) hf
  exact isTwist_of_ad (by omega) full hf ne h

theorem hasLineOrHyperplane_of_link (hτ : IsLocal ι τ) (h : HasLineOrHyperplane (decomposition ι) (R.rep ι)) :
    HasLineOrHyperplane (decomposition ι) (W.rep ι) := by
  have le := decomposition_le_numberGalois ι
  have unit := (Two.Tate.eventually_isUnit_rep R ι hΩ).filter_mono (decomposition_le_fixing (ι := ι) (by simp))
  rw [← hasLineOrHyperplane_shift hτ.normalises i] at h
  rw [← hasLineOrHyperplane_shift hτ.normalises j]
  obtain ⟨u, hu, twist⟩ | ⟨u, hu, twist⟩ := isTwist_of_link hΩ hr full link
  · exact h.twist hu (le twist)
  · exact (h.contragredient ((hτ.normalises.tendsto i).eventually unit)).twist hu (le twist)

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Summands
