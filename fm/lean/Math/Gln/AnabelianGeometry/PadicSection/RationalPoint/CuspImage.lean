import Gln.AnabelianGeometry.PadicSection.RationalPoint.Mochizuki
import Gln.AnabelianGeometry.PadicSection.RationalPoint.MochizukiGroup
import Gln.AnabelianGeometry.PadicSection.RationalPoint.CuspModel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point
open SectionsAndComplements.FunctionField₂ Curve MochizukiProPIsomorphism
open scoped Pointwise

namespace Cusp
variable {p : ℕ} [Fact p.Prime] {X : Curve p}

theorem exists_algEquiv_constants (B : Constants X) : ∃ (_ : Algebra X.k (PadicAlgCl p))
    (c : PadicAlgCl p ≃ₐ[X.k] X.constants), ∀ σ a, c ((B.res σ).1 a) = X.restrictConstants σ (c a) := by
  let f : PadicAlgCl p →+* X.constants := B.ι.codRestrict X.constants fun a =>
    mem_algebraicClosure_iff.2 ((B.isAlgebraic_iff _).2 ⟨a, rfl⟩)
  let c := RingEquiv.ofBijective f ⟨f.injective, fun a =>
    ((B.isAlgebraic_iff a).1 (mem_algebraicClosure_iff.1 a.2)).imp fun _ => Subtype.ext⟩
  let := (c.symm.toRingHom.comp (algebraMap X.k X.constants)).toAlgebra
  exact ⟨this, { c with commutes' _ := c.apply_symm_apply _ },
    fun σ a => Subtype.ext ((B.ι_res σ a).trans (coe_restrictConstants σ (c a)).symm)⟩

theorem exists_algEquiv_algebraicClosure {Ω : Type} [Field Ω] [Algebra X.k Ω]
    (ι : X.constants →ₐ[X.k] Ω) :
    ∃ e : X.constants ≃ₐ[X.k] algebraicClosure X.k Ω, ∀ a, (e a : Ω) = ι a := by
  have : IsAlgClosed X.constants := IsAlgClosure.isAlgClosed X.k
  let f : X.constants →ₐ[X.k] algebraicClosure X.k Ω :=
    ι.codRestrict (algebraicClosure X.k Ω).toSubalgebra fun a =>
      mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom ι)
  exact ⟨.ofBijective f (Algebra.IsAlgebraic.algHom_bijective₂ f IsAlgClosed.lift).1, fun _ => rfl⟩

theorem exists_place_of_induces {L Ω E : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra X.k Ω]
    [Group E] {e : X.constants ≃ₐ[X.k] algebraicClosure X.k Ω} {φ : (Ω ≃ₐ[L] Ω) →* E}
    {j : X.Galois →* E} {θ : X.Ω →ₐ[X.k] Ω} (h : Induces e φ j θ) (htr : Algebra.trdeg X.k Ω = 1)
    {v : ValuationSubring Ω} (hv : IsPlace X.k v) :
    ∃ w, IsPlace X.k w ∧ ∀ s : Ω ≃ₐ[L] Ω, s • v = v → φ s ∈ (decomposition X w).map j := by
  let : Algebra X.Ω Ω := θ.toRingHom.toAlgebra
  let : Algebra X.F Ω := (θ.toRingHom.comp (algebraMap X.F X.Ω)).toAlgebra
  have : IsScalarTower X.F X.Ω Ω := .of_algebraMap_eq' rfl
  have : Algebra.IsAlgebraic X.Ω Ω := trdeg_eq_zero_iff.1 <| by
    rw [← trdeg_add_eq X.k X.Ω, ← trdeg_add_eq X.k X.F, trdeg_of_isCurve X.isCurve,
      trdeg_eq_zero (R := X.F), add_zero, add_comm] at htr
    exact Cardinal.add_one_inj.1 (htr.trans (zero_add 1).symm)
  refine ⟨v.comap (algebraMap X.Ω Ω), (isPlace_comap_iff v).2 hv, fun s hs => ?_⟩
  let s' : Ω ≃ₐ[X.F] Ω := .ofRingEquiv (f := s.toRingEquiv) fun a => by
    obtain ⟨b, hb⟩ := h.range a
    exact (congrArg s hb).symm.trans ((s.commutes b).trans hb)
  refine ⟨s'.restrictNormal X.Ω, smul_eq_iff.2 fun z => ?_, h.eq _ _ (s'.restrictNormal_commutes X.Ω)⟩
  rw [ValuationSubring.mem_comap, ValuationSubring.mem_comap, s'.restrictNormal_commutes]
  exact smul_eq_iff.1 hs _

end Cusp

open Cusp in
theorem cuspImageStep : CuspImageStep := by
  intro p _ X B G E _ _ _ π α β x f hp hyp hcurve hfc hfs hfπ _
  obtain ⟨_, c, hc⟩ := exists_algEquiv_constants B
  have := c.symm.isAlgebraic
  obtain ⟨Z⟩ := nonempty_model X.k
    (B.surjective.forall.2 fun σ a => c.injective (by simp only [hc, AlgEquiv.commutes]))
    (fun τ => by
      obtain ⟨σ, hσ⟩ := X.restrictConstants_surjective (c.symm.trans (τ.trans c))
      exact ⟨B.res σ, fun a => c.injective (by simp [hc, hσ])⟩)
    hyp.2.1 hyp.2.2.1 hyp.2.2.2.1 hcurve
  obtain ⟨e, he⟩ := exists_algEquiv_algebraicClosure (Z.ι.comp c.symm.toAlgHom)
  obtain ⟨a, ha⟩ := exists_algebraMap_notMem (L := Z.L) Z.isPlace
  obtain ⟨θ, hθ, -⟩ := exists_induces hp e (φ := f.comp Z.proj) Set.finite_empty G.continuous
    G.surjective (by simpa using G.ker) (exists_proj_mul_ne G) (hfc.comp Z.continuous)
    (hfs.comp Z.surjective) a
    (fun w s hw haw hs => by
      rw [f.comp_apply, Z.unramified w s hw (fun h => ha (h.le haw)) hs, map_one])
    fun s t h => c.surjective.forall.2 fun b => by
      have : π (Z.proj s) = B.res t := by rw [← hfπ, ← G.π_proj, ← h, f.comp_apply]
      simp [← hc, he, Z.apply_ι, this]
  obtain ⟨w, hw, hD⟩ := exists_place_of_induces hθ Z.trdeg Z.isPlace
  refine ⟨w, hw, fun d hd => ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_of_conj_mem_cusp hyp Z.rational Z.inertia hd
  exact hD s hs

end MainClauses.AnabelianReciprocity.PadicSection.Point
