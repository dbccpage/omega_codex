import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.AdelicComparisonAllPrimes
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.IntegralRiemannSums
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField
open scoped Classical commutatorElement
namespace ArtinAllFieldsLemmas.KatzIntegralRiemannSums
open ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime]

theorem pl_mem_levelOf_of_mem (π : Form) {S : Set QPlace} {v : QPlace} (hv : v ∈ S) :
    π.pl v ∈ ArtinAllFieldsProofs.Z.G.levelOf π.K S := ⟨v, hv, rfl⟩

theorem eq_of_mk_eq (π : Form) (S : Set QPlace) (f : GQ → ℂ_[p]) (hf : IsFn π.G S f)
    (a b : π.K.fixingSubgroup)
    (h : (QuotientGroup.mk a : π.K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S)) = QuotientGroup.mk b) :
    f a = f b := by
  let F : π.K.fixingSubgroup → ℂ_[p] := fun x => f x
  have hF : Continuous F := hf.cont.domRestrict
  let N : Subgroup π.K.fixingSubgroup :=
    { carrier := {x | ∀ g, F (g * x) = F g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {x y} hx hy g => by rw [← mul_assoc, hy, hx]
      inv_mem' := fun {x} hx g => by
        conv_rhs => rw [show g = g * x⁻¹ * x by group, hx] }
  have hN : IsClosed (N : Set π.K.fixingSubgroup) := by
    show IsClosed {x | ∀ g, F (g * x) = F g}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_eq (hF.comp (continuous_const.mul continuous_id)) continuous_const
  have hcomm : commutator π.K.fixingSubgroup ≤ N := by
    rw [commutator_def, Subgroup.commutator_le]
    intro x _ y _ g
    have key : ∀ g' x' y' : π.K.fixingSubgroup, F (g' * (x' * y')) = F (g' * (y' * x')) := fun g' x' y' =>
      hf.comm g' g'.2 x' x'.2 y' y'.2
    show F (g * (x * y * x⁻¹ * y⁻¹)) = F g
    calc F (g * (x * y * x⁻¹ * y⁻¹)) = F (g * ((x * y) * (y * x)⁻¹)) := by
          rw [mul_inv_rev]; simp only [mul_assoc]
      _ = F (g * ((y * x)⁻¹ * (x * y))) := key _ _ _
      _ = F (g * (y * x)⁻¹ * (x * y)) := by rw [mul_assoc]
      _ = F (g * (y * x)⁻¹ * (y * x)) := key _ _ _
      _ = F g := by rw [inv_mul_cancel_right]
  haveI : N.Normal := ⟨fun x hx y => by
    have hc : y * x * y⁻¹ * x⁻¹ ∈ N := hcomm (by
      rw [commutator_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top x))
    simpa using N.mul_mem hc hx⟩
  have hI : Subgroup.normalClosure {g : π.K.fixingSubgroup | ∃ v : QPlace,
      (∀ w ∈ ArtinAllFieldsProofs.Z.G.levelOf π.K S, v.ideal.under (𝓞 π.K) ≠ w.asIdeal) ∧ (g : GQ) ∈ v.I} ≤ N := by
    refine Subgroup.normalClosure_le_normal ?_
    rintro i ⟨v, hv, hi⟩ g
    exact hf.unr v (fun hvS => hv _ (pl_mem_levelOf_of_mem π hvS) rfl) g g.2 i i.2 hi
  have hK : ArtinAllFieldsProofs.Z.G.galKer π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S) ≤ N :=
    Subgroup.topologicalClosure_minimal _ (sup_le hcomm hI) hN
  have := hK (QuotientGroup.eq.1 h) a
  rw [show a * (a⁻¹ * b) = b by group] at this
  exact this.symm

theorem pull_facts (π : Form) (S : Set QPlace)
    (rec : ArtinAllFieldsProofs.Z.Gal π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S) ≃* (π.K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S)))
    (hrec : ArtinAllFieldsProofs.Z.G.IsRec π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S) rec) (f : GQ → ℂ_[p]) (hf : IsFn π.G S f) :
    Continuous (ArtinAllFieldsProofs.Z.G.pull rec f) := by
  have hq : Continuous fun q : π.K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S) => f (q.out : GQ) := by
    refine (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 ?_
    have e : ((fun q : π.K.fixingSubgroup ⧸ ArtinAllFieldsProofs.Z.G.galKer π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S) => f (q.out : GQ)) ∘
        QuotientGroup.mk) = fun x : π.K.fixingSubgroup => f x :=
      funext fun x => eq_of_mk_eq π S f hf _ x (Quotient.out_eq _)
    rw [e]
    exact hf.cont.domRestrict
  exact hq.comp hrec.1

theorem main (p : ℕ) [Fact p.Prime] (hStd : ArtinAllFieldsProofs.Z.G.StdOfBase (p := p)) : ArtinAllFieldsProofs.Z.G.KatzMeasureIntegral (p := p) := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureIntegral ArtinAllFieldsProofs.Z.G.SIntegral
  intro _ hU hNF hSet hLev hTr hKatz B hB hC hT π S hπ hG hM f hf hfW
  haveI : NumberField (ArtinAllFieldsProofs.Z.G.fieldE B) := hNF B
  obtain ⟨hle, htc⟩ := hSet B π.K hG
  letI := ArtinAllFieldsProofs.Z.G.algOf B hle
  have hL := hLev B π.K hle S hM
  obtain ⟨Θ, hΘ, -⟩ :=
    (hT p B.ι (ArtinAllFieldsProofs.Z.G.fieldE B) (ArtinAllFieldsProofs.Z.G.embE B) (hStd B hB) π.K).1 _ hL
  obtain ⟨rec, hrec⟩ := hC.1 π.K htc (ArtinAllFieldsProofs.Z.G.levelOf π.K S) hL.finite
  obtain ⟨θ, hθ, -⟩ := hTr π.K S rec hrec Θ
  rw [← hU B hB hC hT π S hπ hG hM θ (hKatz B hB hC π S hπ hG hM hle rec hrec Θ hΘ θ hθ) f hf, hθ f hf]
  obtain ⟨_, _, _⟩ := ArtinAllFieldsProofs.Z.U.headProfinite_holds π.K (ArtinAllFieldsProofs.Z.G.levelOf π.K S)
  exact integ_mem (pull_facts π S rec hrec f hf) (fun g => hfW _ ((rec g).out).2) Θ

end ArtinAllFieldsLemmas.KatzIntegralRiemannSums
