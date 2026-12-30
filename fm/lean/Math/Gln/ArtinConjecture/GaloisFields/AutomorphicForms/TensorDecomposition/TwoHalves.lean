import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TensorDecomposition.StabiliserAlgebra
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
open scoped Classical TensorProduct
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.p2
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems ArtinGalois.Aut ArtinGalois.CuspidalCohomologyInputs ArtinGalois.CuspidalOccurrence

theorem p2c_of (hC : OccurrenceForSatakeEquivalentForm) (hSL : SphLine) (hLI : LocIrr) (hLE : LocEx) (hBu : BurnsideSubalgebraEqTop) (hHE : GlobalHeckeOperatorExists)
    (hIn : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B) : P2c D := by
  intro wt V _ _ σ hσ U Uw S f A hn hLev hSph hReg hSat hocc
  have hS : S.Finite := hLev.2.1
  obtain ⟨hlow, hiso⟩ := hC hIn D wt σ hσ U Uw S f A hn hS hLev hSph
    ⟨f, hSph, Eventually.of_forall (fun _ _ h => h), hReg⟩ hSat hocc
  refine ⟨hlow, ?_, ?_⟩
  · rintro d ⟨σw, hloc, rfl⟩
    obtain ⟨e, -⟩ := hiso σw hloc
    haveI := fun w => fix_fd hIn D U Uw S f hn σw hLev hSph hloc w
    rw [e.finrank_eq, finrank_tens, finprod_eq_prod_of_mulSupport_subset (s := hS.toFinset)]
    · exact Finset.prod_coe_sort hS.toFinset (fun w => Module.finrank ℂ (Fix (σw w) (Uw w)))
    · intro w hw
      rw [Set.Finite.coe_toFinset]
      by_contra hwS
      apply hw
      show Module.finrank ℂ (Fix (σw w) (Uw w)) = 1
      rw [hLev.2.2.1 w hwS]
      exact hSL D f hn w (A w) (σw w) hSph (hSat w hwS) (hloc w)
  · intro W hW hstab
    choose σw hloc using hLE D f hn hSph
    obtain ⟨e, he⟩ := hiso σw hloc
    haveI := fun w => fix_fd hIn D U Uw S f hn σw hLev hSph hloc w
    let X : Submodule ℂ (⨂[ℂ] w : hS.toFinset, Fix (σw w) (Uw w)) :=
      (W.comap (GeneralisedHeckeEigenspace₂ D U σ S A D.β).subtype).map e.toLinearMap
    have hHk : ∀ (i : hS.toFinset) tw Tw, IsLocalHeckeOperator (σw i) (Uw i) tw Tw → Tw ∈ stabAlg X i := by
      intro i tw Tw hT y hy
      obtain ⟨g, hg, rfl⟩ := hy
      obtain ⟨t, ht1, ht2⟩ := loc_emb D i.1 tw
      obtain ⟨φ, hφ⟩ := hHE D σ U Uw S hLev t
      have hTS : HkS D U σ S D.β (CohomologyEndomorphism₂ D U σ φ D.β) :=
        ⟨t, φ, fun w hw => ht2 w (by rintro rfl; exact hw (hS.mem_toFinset.1 i.2)), hφ, rfl⟩
      have h1 := he i t tw φ Tw ht2 ht1 hφ hT (e g)
      rw [LinearEquiv.symm_apply_apply] at h1
      refine ⟨e.symm (PiTensorProduct.map (Function.update (fun _ => LinearMap.id) i Tw) (e g)), ?_, by simp⟩
      show (GeneralisedHeckeEigenspace₂ D U σ S A D.β).subtype (e.symm _) ∈ W
      rw [Submodule.subtype_apply, ← h1]
      exact hstab _ hTS _ hg
    have hall : ∀ (i : hS.toFinset) (T : Module.End ℂ (Fix (σw i) (Uw i))), T ∈ stabAlg X i := by
      intro i T
      have hirr : ∀ Wi : Submodule ℂ (Fix (σw i) (Uw i)), (∀ a ∈ stabAlg X i, ∀ y ∈ Wi, a y ∈ Wi) →
          Wi = ⊥ ∨ Wi = ⊤ :=
        fun Wi hWi => hLI _ _ (σw i) (Uw i) (hLev.2.2.2.1 i).1 (hLev.2.2.2.1 i).2 Wi
          (fun t Tw hT y hy => hWi Tw (hHk i t Tw hT) y hy)
      rw [hBu _ (stabAlg X i) hirr]
      trivial
    rcases tens_irr X (fun i T => hall i T) with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have hxG := hW hx
      have hm : e ⟨x, hxG⟩ ∈ X := ⟨⟨x, hxG⟩, hx, rfl⟩
      rw [h, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at hm
      rw [Submodule.mem_bot]
      exact congrArg Subtype.val hm
    · right
      refine le_antisymm hW fun x hx => ?_
      have hm : e ⟨x, hx⟩ ∈ X := h ▸ Submodule.mem_top
      obtain ⟨y, hy, hye⟩ := hm
      have hyx : (y : HcV D U σ D.β) = x := congrArg Subtype.val (e.injective hye)
      rw [← hyx]
      exact hy

theorem p2e_of (hC : OccurrenceForSatakeEquivalentForm) (hO : OccurrenceInDegreeBeta) (hWc : WtConv) (hF : FixVec) (hSL : SphLine) (hBS : CoefficientModuleIsAlgebraic)
    (hBW : RegularAlgebraicModelOfHasWeight) (hIn : CuspidalCohomologyHypothesesFlath) {B : Base} (D : Datum B) : BottomDegreeDescription D := by
  intro lam V _ _ σ hsig U Uw S f A hn hS hLev hSph hSat
  refine ⟨fun hwt hψ => hO hIn D lam σ hsig U Uw S f A hn hLev hSph hSat hwt hψ,
    fun hocc => hWc hIn D lam σ hsig U Uw S f A hn hLev hSph hSat hocc, ?_⟩
  intro σw hloc hwt
  by_cases hocc : ∃ i, GeneralisedHeckeEigenspace₂ D U σ S A i ≠ ⊥
  · obtain ⟨wt, hσ⟩ := hBS D lam σ hsig
    obtain ⟨f', hn', -, hSph', hag, hreg⟩ := hBW D lam f hn hSph hwt
    exact (hC hIn D wt σ hσ U Uw S f A hn hS hLev hSph ⟨f', hSph', hag, hreg⟩ hSat hocc).2 σw hloc
  · push Not at hocc
    have hβ := hocc D.β
    obtain ⟨w0, hw0, hfix⟩ : ∃ w0 ∈ hS.toFinset, Fix (σw w0) (Uw w0) = ⊥ := by
      by_contra hc
      push Not at hc
      have hne : ∀ w, Fix (σw w) (Uw w) ≠ ⊥ := by
        intro w
        by_cases hw : w ∈ S
        · exact hc w (hS.mem_toFinset.2 hw)
        · apply fix_ne_bot_of_line
          rw [hLev.2.2.1 w hw]
          exact hSL D f hn w (A w) (σw w) hSph (hSat w hw) (hloc w)
      exact hO hIn D lam σ hsig U Uw S f A hn hLev hSph hSat hwt
        (hF hIn D U Uw S f hn σw hLev hSph hloc hne) hβ
    have : Subsingleton (Fix (σw (⟨w0, hw0⟩ : hS.toFinset)) (Uw (⟨w0, hw0⟩ : hS.toFinset))) := by
      refine ⟨fun a b => Subtype.ext ?_⟩
      have hz : ∀ v ∈ Fix (σw w0) (Uw w0), v = 0 := by
        rw [hfix]; intro v hv; exact (Submodule.mem_bot ℂ).1 hv
      exact (hz _ a.2).trans (hz _ b.2).symm
    have := tens_subsingleton (M := fun w : hS.toFinset => Fix (σw w) (Uw w)) ⟨w0, hw0⟩
    have hz0 : ∀ v ∈ GeneralisedHeckeEigenspace₂ D U σ S A D.β, v = 0 := by
      rw [hβ]; intro v hv; exact (Submodule.mem_bot ℂ).1 hv
    have h0 : ∀ z : GeneralisedHeckeEigenspace₂ D U σ S A D.β, (z : HcV D U σ D.β) = 0 := fun z => hz0 _ z.2
    have : Subsingleton (GeneralisedHeckeEigenspace₂ D U σ S A D.β) := ⟨fun a b => Subtype.ext ((h0 a).trans (h0 b).symm)⟩
    refine ⟨LinearEquiv.ofSubsingleton _ _, ?_⟩
    intro w t tw φ Tw _ _ _ _ y
    rw [h0, h0, map_zero]

end ArtinGaloisProofs.p2
