import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FixedRootCount.PolynomialEvaluation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.OpenSubgroupStabilizer
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FixedRootCount.IntegralPolynomial

noncomputable section

namespace PadicSections
namespace G
namespace RootStabilizer

open Polynomial HE RationalFunctionEmbedding

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]

theorem stab (e : k →+* RatFuncZModClosure p) (he : ∀ c, e c ∈ LineArithmeticStep.kA p) (Gp : Subgroup (RatFuncZModGaloisGroup p))
    (hG : ∀ σ : RatFuncZModGaloisGroup p, σ ∈ Gp ↔ ∀ c, σ (e c) = e c) (C M : Subgroup Gp)
    (hMo : IsOpen (M : Set Gp)) (hMC : M ≤ C) :
    ∃ (Q : Polynomial k[X]) (β : RatFuncZModClosure p), Q.Monic ∧ (Q.map (phi e)).Separable ∧
      (∀ σ : Gp, (σ : RatFuncZModGaloisGroup p) β = β ↔ σ ∈ C) ∧
      (∀ α, (Q.map (phi e)).eval α = 0 ↔ ∃ σ : Gp, (σ : RatFuncZModGaloisGroup p) β = α) := by
  classical
  letI iF : Algebra (RatFunc k) (RatFuncZModClosure p) := (lift e he).toAlgebra
  letI iR : Algebra k[X] (RatFuncZModClosure p) := ((lift e he).comp (algebraMap k[X] (RatFunc k))).toAlgebra
  haveI : IsScalarTower k[X] (RatFunc k) (RatFuncZModClosure p) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI i0 : Algebra (RatFunc (ZMod p)) (RatFunc k) := (iota e he).toAlgebra
  haveI : IsScalarTower (RatFunc (ZMod p)) (RatFunc k) (RatFuncZModClosure p) :=
    IsScalarTower.of_algebraMap_eq (fun r => (iota_spec e he r).symm)
  haveI : Algebra.IsAlgebraic (RatFunc k) (RatFuncZModClosure p) :=
    Algebra.IsAlgebraic.extendScalars (R := RatFunc (ZMod p)) (iota e he).injective
  have hRA : algebraMap k[X] (RatFuncZModClosure p) = phi e := RingHom.ext (lift_alg e he)
  have hec : ∀ c, e c = algebraMap (RatFunc k) (RatFuncZModClosure p) (algebraMap k[X] (RatFunc k) (Polynomial.C c)) := by
    intro c
    show e c = lift e he _
    rw [lift_alg]; simp [phi]
  let Ψ : (RatFuncZModClosure p ≃ₐ[RatFunc k] RatFuncZModClosure p) →* RatFuncZModGaloisGroup p :=
    { toFun := fun τ => τ.restrictScalars (RatFunc (ZMod p))
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hΨ : ∀ τ, Ψ τ ∈ Gp := by
    intro τ
    rw [hG]
    intro c
    show τ (e c) = e c
    rw [hec]; exact τ.commutes _
  have hfix : ∀ σ : Gp, ∀ r : RatFunc k,
      (σ : RatFuncZModGaloisGroup p) (algebraMap (RatFunc k) (RatFuncZModClosure p) r) = algebraMap (RatFunc k) (RatFuncZModClosure p) r := by
    intro σ r
    have h1 : ((σ : RatFuncZModGaloisGroup p).toRingEquiv.toRingHom).comp (phi e) = phi e := by
      refine Polynomial.ringHom_ext (fun a => ?_) ?_
      · simp only [RingHom.coe_comp, Function.comp_apply, phi, coe_eval₂RingHom, eval₂_C]
        exact (hG _).1 σ.2 a
      · simp only [RingHom.coe_comp, Function.comp_apply, phi, coe_eval₂RingHom, eval₂_X]
        exact (σ : RatFuncZModGaloisGroup p).commutes RatFunc.X
    have h2 : ((σ : RatFuncZModGaloisGroup p).toRingEquiv.toRingHom).comp (lift e he) = lift e he := by
      refine IsFractionRing.ringHom_ext (A := k[X]) (fun x => ?_)
      have := congrArg (fun f => f x) h1
      simp only [RingHom.coe_comp, Function.comp_apply] at this ⊢
      rw [lift_alg]; exact this
    exact congrArg (fun f => f r) h2
  let T : Gp → (RatFuncZModClosure p ≃ₐ[RatFunc k] RatFuncZModClosure p) := fun σ => AlgEquiv.ofRingEquiv (f := (σ : RatFuncZModGaloisGroup p).toRingEquiv) (hfix σ)
  have hT : ∀ σ a, T σ a = (σ : RatFuncZModGaloisGroup p) a := fun _ _ => rfl
  have hΨT : ∀ σ, Ψ (T σ) = σ := fun σ => AlgEquiv.ext fun _ => rfl
  let C2 : Subgroup (RatFuncZModClosure p ≃ₐ[RatFunc k] RatFuncZModClosure p) := (C.map Gp.subtype).comap Ψ
  have hC2 : ∀ σ : Gp, T σ ∈ C2 ↔ σ ∈ C := by
    intro σ
    show Ψ (T σ) ∈ C.map Gp.subtype ↔ _
    rw [hΨT, Subgroup.mem_map]
    constructor
    · rintro ⟨s, hs, hs'⟩
      have : s = σ := Subtype.ext hs'
      rwa [← this]
    · intro h; exact ⟨σ, h, rfl⟩
  obtain ⟨U, hUo, hU⟩ := isOpen_induced_iff.mp hMo
  have h1U : (1 : RatFuncZModGaloisGroup p) ∈ U := by
    have : (1 : Gp) ∈ (M : Set Gp) := M.one_mem
    rw [← hU] at this; exact this
  obtain ⟨E, hEf, hEU⟩ :=
    (krullTopology_mem_nhds_one_iff (RatFunc (ZMod p)) (RatFuncZModClosure p) U).1 (hUo.mem_nhds h1U)
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule (RatFunc (ZMod p)) E).FG)
  let Ts : Set (RatFuncZModClosure p) := Subtype.val '' (t : Set E)
  haveI : Finite Ts := (t.finite_toSet.image _).to_subtype
  haveI hE' : FiniteDimensional (RatFunc k) (IntermediateField.adjoin (RatFunc k) Ts) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have hC2o : IsOpen (C2 : Set (RatFuncZModClosure p ≃ₐ[RatFunc k] RatFuncZModClosure p)) := by
    refine Subgroup.isOpen_mono (H₁ := (IntermediateField.adjoin (RatFunc k) Ts).fixingSubgroup) ?_
      (IntermediateField.fixingSubgroup_isOpen _)
    intro τ hτ
    have hτT : ∀ y ∈ Ts, τ y = y := fun y hy =>
      (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ y (IntermediateField.subset_adjoin _ _ hy)
    have hsp : ∀ w : E, w ∈ Submodule.span (RatFunc (ZMod p)) (t : Set E) → Ψ τ (w : RatFuncZModClosure p) = w := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw => exact hτT _ ⟨w, hw, rfl⟩
      | zero => simp
      | add a b _ _ ha hb =>
        rw [IntermediateField.coe_add, map_add, ha, hb]
      | smul r a _ ha =>
        rw [IntermediateField.coe_smul, map_smul, ha]
    have hτE : Ψ τ ∈ E.fixingSubgroup := by
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro z hz
      exact hsp ⟨z, hz⟩ (by rw [ht]; trivial)
    have hm : (⟨Ψ τ, hΨ τ⟩ : Gp) ∈ (M : Set Gp) := by
      rw [← hU]; exact hEU hτE
    show Ψ τ ∈ C.map Gp.subtype
    exact ⟨⟨Ψ τ, hΨ τ⟩, hMC hm, rfl⟩
  obtain ⟨β, hβs, hβC⟩ := exists_separable_stabilizer_eq C2 hC2o
  obtain ⟨Q, β', hQm, hQs, hQβ, hQst, hQr⟩ :=
    exists_integral_polynomial_same_stabilizer (R := k[X]) (F := RatFunc k) (A := RatFuncZModClosure p) β hβs
  refine ⟨Q, β', hQm, by rw [← hRA]; exact hQs, ?_, ?_⟩
  · intro σ
    show T σ β' = β' ↔ _
    rw [hQst (T σ), hβC, hC2]
  · intro α
    rw [← hRA]
    constructor
    · intro hα
      obtain ⟨τ, hτ⟩ := hQr α hα
      exact ⟨⟨Ψ τ, hΨ τ⟩, hτ⟩
    · rintro ⟨σ, rfl⟩
      show (Q.map (algebraMap k[X] (RatFuncZModClosure p))).eval (T σ β') = 0
      rw [eval_map_algebraMap] at hQβ ⊢
      have := Polynomial.aeval_algHom_apply ((T σ).restrictScalars k[X]).toAlgHom β' Q
      rw [hQβ, map_zero] at this
      exact this

end RootStabilizer
end G
end PadicSections
