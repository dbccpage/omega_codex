import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Restriction
import Gln.AnabelianGeometry.ReciprocityLaw.HodgeTateWeights.CurvePlaceCompletion
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.Curves
import Gln.AnabelianGeometry.ProPReciprocityLaw.Descent.ModelCover

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP
open Filter Topology NumberField IntermediateField AnabelianReciprocityLaw AnabelianReciprocityLaw.Weights Descent

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ProModel.exists_curve {k κ : Type} [Field k] [CharZero k] [Algebra K k] [Field κ] [Algebra k κ]
    [IsAlgClosure k κ] {X : Extension K} (M : ProModel p X k)
    (hΔ : ∀ N : OpenNormalSubgroup X.Δ, IsPGroup p (X.Δ ⧸ N.toSubgroup)) (ι : AlgebraicClosure K →+* κ)
    (hι : ∀ x : K, ι (algebraMap K _ x) = algebraMap k κ (algebraMap K k x)) {l : Filter (κ ≃+* κ)}
    (hl : l ≤ globalGalois κ) (hk : ∀ᶠ σ in l, ∀ c, σ (algebraMap k κ c) = algebraMap k κ c) :
    ∃ Y : Curve p κ X.Δ, (Marking.id X).Induces ι l Y.aut := by
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have := Algebra.charZero_of_charZero k κ
  have := Models.compactSpace_Δ X
  obtain ⟨M, j, hθ⟩ : ∃ (M : ProModel p X k) (j : κ →ₐ[k] M.C.Ω), ∀ y, M.θ y = j (ι y) := by
    have j : κ →ₐ[k] M.C.Ω := IsAlgClosed.lift
    obtain ⟨e, he⟩ := M.exists_conj (j.toRingHom.comp ι) fun x => (congrArg j (hι x)).trans (j.commutes _)
    exact ⟨M.conj e, j, he⟩
  obtain ⟨Z, _, h, hj⟩ := M.exists_universalCover hΔ j
  obtain ⟨Y, rfl⟩ := spreadsOut p κ X.Δ Z hΔ
  refine ⟨Y, fun U hU => ?_⟩
  obtain ⟨S, hS, hε⟩ := h.exists_finite hU
  filter_upwards [hk, hl Y.eventually_mem_galois,
    hl (hS.eventually_all.2 fun y _ => Y.eventually_lift_eq y)] with σ hk hσ hS
  obtain ⟨s, hsU, hs⟩ := hε (Y.lift σ) hS fun y c e => by
    rw [← j.commutes, ← hj] at e
    rw [(algebraMap Y.E M.C.Ω).injective e, Y.lift_algebraMap σ hσ, hk]
  refine ⟨M.f s, hsU, fun y => j.injective ?_, fun γ => ?_⟩
  · change j _ = j _
    rw [← hθ, M.proj_apply, hθ, ← hj, ← hs, Y.lift_algebraMap σ hσ, hj]
  · exact congrArg Subtype.val (a₂ := MulAut.conjNormal (M.f s) γ) <| eq_of_smul_eq_smul (α := Y.E) <|
      (Y.lift σ).surjective.forall.2 fun y => (Y.lift_smul σ γ y).symm.trans (h.apply_smul hs γ y)

namespace Descent

variable (p) in
theorem localCurveExists : LocalCurveExists p := by
  intro g K _ _ X ι hΔ hX
  obtain ⟨v, hp, hv⟩ := AnabelianReciprocityLaw.DeRham.exists_place ι
  obtain ⟨θ, hθ⟩ := hX.2 v hp
  obtain ⟨M⟩ := (curveAlongIffModel p K _ X θ).1 hθ
  obtain ⟨L, _, j, hj⟩ : ∃ L : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] L ∧
      ∃ j : v.adicCompletion K ≃+* L, ∀ x, (j (algebraMap K _ x)).1 = ι (algebraMap K _ x) :=
    ⟨_, CurvePlace.finiteDimensional_adjoin_range _,
      CurvePlace.exists_completion_equiv v (ι.comp (algebraMap K _)) hv⟩
  let _ := ((algebraMap L (PadicAlgCl p)).comp j.toRingHom).toAlgebra
  have := Algebra.charZero_of_charZero K (v.adicCompletion K)
  have : IsAlgClosure (v.adicCompletion K) (PadicAlgCl p) := ⟨inferInstance, ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := L) x).of_ringHom_of_comp_eq j.toRingHom (RingHom.id _)
      j.surjective Function.injective_id rfl⟩⟩
  refine M.exists_curve hΔ.1 ι (fun x => (hj x).symm) (le_iInf fun c => le_principal_iff.2 ?_) ?_
  · exact (stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) c).mem_nhds (one_mem _)
  · exact eventually_map.2 ((L.fixingSubgroup_isOpen.eventually_mem (one_mem _)).mono
      fun σ hσ c => hσ (j c))

end Descent
end MainClauses.AnabelianReciprocity.ProP
