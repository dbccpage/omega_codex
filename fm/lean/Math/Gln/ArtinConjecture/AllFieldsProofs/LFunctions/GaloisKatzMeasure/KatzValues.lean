import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.GaloisKatzMeasure.IntegralBound
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Profiniteness
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.all false
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsLemmas.KatzMeasurePullback
open ArtinAllFieldsProofs.Z.G ArtinSoluble ArtinSoluble.Z

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace}

theorem fn_ker {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f) {k : K.fixingSubgroup}
    (hk : k ∈ galKer K (levelOf K S)) (g : K.fixingSubgroup) :
    f ((g * k : K.fixingSubgroup) : GQ) = f (g : GQ) := by
  let φ : K.fixingSubgroup → ℂ_[p] := fun x => f (x : GQ)
  have hc : Continuous φ := continuousOn_iff_continuous_domRestrict.1 hf.cont
  have comm : ∀ g a b : K.fixingSubgroup, φ (g * (a * b)) = φ (g * (b * a)) := fun g a b =>
    hf.comm g g.2 a a.2 b b.2
  let H : Subgroup K.fixingSubgroup :=
    { carrier := {k | ∀ g, φ (g * k) = φ g}
      one_mem' := fun g => by rw [mul_one]
      mul_mem' := fun {a b} ha hb g => by rw [← mul_assoc, hb, ha]
      inv_mem' := fun {a} ha g => by
        have := ha (g * a⁻¹)
        rw [inv_mul_cancel_right] at this
        exact this.symm }
  have hH : IsClosed (H : Set K.fixingSubgroup) := by
    show IsClosed {k | ∀ g, φ (g * k) = φ g}
    rw [Set.setOf_forall]
    exact isClosed_iInter fun g => isClosed_eq (hc.comp (continuous_const_mul g)) continuous_const
  have : H.Normal := ⟨fun n hn x g => by
    rw [comm g (x * n) x⁻¹, inv_mul_cancel_left]; exact hn g⟩
  have le : galKer K (levelOf K S) ≤ H := by
    refine Subgroup.topologicalClosure_minimal _ (sup_le ?_ (Subgroup.normalClosure_le_normal ?_)) hH
    · rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _ g
      rw [commutatorElement_def,
        show g * (a * b * a⁻¹ * b⁻¹) = g * (a * (b * (a⁻¹ * b⁻¹))) by group,
        comm g a (b * (a⁻¹ * b⁻¹)),
        show g * (b * (a⁻¹ * b⁻¹) * a) = (g * b) * ((a⁻¹ * b⁻¹) * a) by group,
        comm (g * b) (a⁻¹ * b⁻¹) a]
      group
    · rintro i ⟨v, hv, hi⟩ g
      refine hf.unr v (fun m => ?_) g g.2 i i.2 hi
      exact hv ⟨v.ideal.under (𝓞 K), inferInstance,
        Ring.ne_bot_of_isMaximal_of_not_isField inferInstance (RingOfIntegers.not_isField _)⟩ ⟨v, m, rfl⟩ rfl
  exact le hk g

theorem pull_cont {f : GQ → ℂ_[p]} (hf : IsFn K.fixingSubgroup S f)
    (rec : ArtinAllFieldsProofs.Z.Gal K (levelOf K S) ≃* (K.fixingSubgroup ⧸ galKer K (levelOf K S))) (hr : Continuous rec) :
    Continuous (pull rec f) := by
  have h : Continuous fun x : K.fixingSubgroup ⧸ galKer K (levelOf K S) => f ((x.out : K.fixingSubgroup) : GQ) := by
    rw [(QuotientGroup.isQuotientMap_mk _).continuous_iff]
    refine Continuous.congr (continuousOn_iff_continuous_domRestrict.1 hf.cont) fun g => ?_
    obtain ⟨⟨k, hk⟩, e⟩ := QuotientGroup.mk_out_eq_mul (galKer K (levelOf K S)) g
    show f (g : GQ) = f _
    rw [e]
    exact (fn_ker hf hk g).symm
  exact h.comp hr

theorem isFn_of_isChar {χ : GQ → ℂ_[p]} {G : Subgroup GQ} (h : IsChar G S χ) : IsFn G S χ where
  cont := h.cont
  comm g hg a ha b hb := by
    rw [h.mul g hg _ (G.mul_mem ha hb), h.mul g hg _ (G.mul_mem hb ha), h.mul a ha b hb, h.mul b hb a ha,
      mul_comm (χ a) (χ b)]
  unr v hv g hg i hi hi' := by rw [h.mul g hg i hi, h.unr v hv i hi hi', mul_one]

theorem value (n5 : AdelicCharOfGaloisChar (p := p)) (n6 : CharIntegralEqValue (p := p)) (n8 : CriticalWeightsAgree (p := p)) (v : CriticalValuesAgree (p := p))
    (B : Base p) (hB : B.IsStd) [NumberField (fieldE B)] (π π' : Form) (hπ : IsTriv π) (le : π.G ≤ B.E)
    (hS : B.IsModulus false π.G S (B.P false)) (hK : π'.K = K) (h : fieldE B ≤ K) :
    letI := algOf B h
    ∀ rec, IsRec K (levelOf K S) rec → ∀ Θ, ArtinAllFieldsProofs.Z.IsKatz B.ι (fieldE B) (embE B) (levelOf K S) Θ →
      ∀ χ', IsChar π.G S χ' → π.IsTwist B.ι χ' π' → π'.Critical (B.type false) →
        π'.IsBracket S (B.P false) (π'.bracket S (B.P false)) ∧
          integ Θ (pull rec χ') = π'.Val B.ι (B.type false) (fun _ => B.Ω) S (B.P false) := by
  intro rec hr Θ hΘ χ' hc ht hcr
  subst hK
  let _ := algOf B h
  have hc' : IsChar π'.K.fixingSubgroup S χ' := by
    have e : π'.K.fixingSubgroup = π.G := ht.field
    rw [e]; exact hc
  obtain ⟨χ, hχ, hread⟩ := n5 π'.K S rec hr χ' hc'
  have sit : CriticalValueSituation B π π' S χ' rec χ := ⟨hB.period, hπ, le, hS, hr, hc, ht, hcr, hread⟩
  obtain ⟨k, hk, hPer⟩ := n8 B π π' S χ' rec χ sit h
  obtain ⟨F, hF, hFe, hval⟩ := hΘ χ k hχ hk
  obtain ⟨hb, hV⟩ := v B π π' S χ' rec χ sit h k hk hPer F hF hFe
  refine ⟨Classical.epsilon_spec (p := π'.IsBracket S (B.P false)) ⟨F, hb⟩, ?_⟩
  rw [← funext hread, n6 π'.K _ Θ χ hχ, hval, hV]

theorem head (n5 : AdelicCharOfGaloisChar (p := p)) (n6 : CharIntegralEqValue (p := p)) (n8 : CriticalWeightsAgree (p := p)) (v : CriticalValuesAgree (p := p)) :
    KatzMeasureTransport (p := p) := by
  intro B hB _ π S hπ le hS _ h rec hr Θ hΘ θ hθ
  have := ArtinAllFieldsLemmas.KatzUniquenessProfiniteness.compact_gal π.K (levelOf π.K S)
  refine ⟨fun f hf r hb => ?_, fun χ' π' hc ht hcr => ?_⟩
  · rw [hθ f hf]
    exact integ_norm (pull_cont hf rec hr.1) Θ fun g => hb _ ((rec g).out).2
  · have hK : π'.K = π.K := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup π'.K, ← InfiniteGalois.fixedField_fixingSubgroup π.K]
      exact congrArg IntermediateField.fixedField ht.field
    rw [hθ χ' (isFn_of_isChar hc)]
    exact value n5 n6 n8 v B hB π π' hπ le hS hK h rec hr Θ hΘ χ' hc ht hcr

end ArtinAllFieldsLemmas.KatzMeasurePullback

theorem ArtinAllFieldsProofs.Z.G.katzMeasureReductionAllPrimes_holds : ArtinAllFieldsProofs.Z.G.KatzMeasureReductionAllPrimes := by
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureReductionAllPrimes
  intro p hp
  unfold ArtinAllFieldsProofs.Z.G.KatzMeasureReduction
  intro _ _ n5 n6 n8 v
  exact ArtinAllFieldsLemmas.KatzMeasurePullback.head n5 n6 n8 v
