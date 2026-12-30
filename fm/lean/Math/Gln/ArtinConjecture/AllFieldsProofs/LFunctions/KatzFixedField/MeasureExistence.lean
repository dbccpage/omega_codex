import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.MeasureStatement
import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzFixedField.LocallyConstantValues
set_option autoImplicit false

noncomputable section
namespace ArtinAllFieldsLemmas.FixedFieldMeasureExistence

open ArtinSoluble ArtinSoluble.Z ArtinSoluble.C Filter Topology Ultra
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {K : LimitField p} {S : Set (Place p)} {π : ℕ → Form}

theorem isKatz_congr {P Q : Form} (hG : P.G = Q.G) (hH : ∀ v, P.H B.ι v = Q.H B.ι v)
    {S₀ T : Set QPlace} {θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]} (h : B.IsKatz star P S₀ T θ) : B.IsKatz star Q S₀ T θ where
  bound f hf r hr := h.bound f (hG ▸ hf) r (hG ▸ hr)
  val χ R hχ t := h.val χ R (hG ▸ hχ)
    ⟨t.field.trans hG.symm, by rw [hG]; exact t.alg, by simp only [hH]; rw [hG]; exact t.frob⟩

theorem exists_value (h : Triv B K π) (z : ArtinAllFieldsProofs.C.RankOneKatzMeasure B) (hK : IsFixedField K.toSubgroup) (hS : IsLevel K S)
    (hf : ∀ w ∈ S, w.IsFixed) {η : K.toSubgroup →ₜ* ℤ_[p]ˣ} (hη : UnrOut S η)
    (ψ : LocallyConstant (Cl K.toSubgroup S) ℤ) :
    ∃ c ∈ WittSubring p, algebraMap ℂ_[p] (Ultra ℂ_[p]) c =
      B.lim star π S fun g => ofZp p ((η g : ℤ_[p]) * (ψ (toCl K.toSubgroup S g) : ℤ)) := by
  have s := ArtinAllFieldsLemmas.TrivialRankOneSequence.rankOneKatzSequence_of_trivial h z hS
  obtain ⟨M, e⟩ := exists_of_fixed hK
  have setS := setSeq e hS hf
  have hl := isLimFn_mul hη (unrOut_toCl (L := K) (S := S)) ψ
  let a : K.toSubgroup → ℤ_[p] := fun g => (η g : ℤ_[p]) * (ψ (toCl K.toSubgroup S g) : ℤ)
  have inj : Function.Injective (ofZp p) := (algebraMap ℂ_[p] (Ultra ℂ_[p])).injective.comp
    ((algebraMap ℚ_[p] ℂ_[p]).injective.comp Subtype.val_injective)
  have hab : IsAb S a := ⟨fun g x y => inj (hl.comm g x y), fun w hw g i hi => inj (hl.unr w hw g i hi)⟩
  have hc : Continuous a := (Units.continuous_val.comp η.continuous).mul
    (continuous_of_discreteTopology.comp (ψ.continuous.comp (map_continuous (toCl K.toSubgroup S))))
  have hinv : ∀ g k : K.toSubgroup, toAbsoluteGalois p g = toAbsoluteGalois p k → a g = a k := fun g k q => by
    have h1 := hom_factor sep_units hK hS hf hη q
    have h2 := hom_factor (fun c hc => (Cl.residually_p _ _ _ hc).imp fun _ h => h.1) hK hS hf unrOut_toCl q
    simp only [a, h1, h2]
  obtain ⟨f₀, f1, f2, f3⟩ := fnSeq_const e hc hinv hab
  obtain ⟨F, F1, F2, F3⟩ := exists_closed_subfield_integers_eq p
  have ev : ∀ᶠ m in NatHyperfilter, (π m).G = M.toSubgroup ∧ (π m).G ≤ B.E ∧
      B.IsModulus star (π m).G (Place.ofQ p ⁻¹' S) (B.P star) ∧ (π m).IsPadicAvatar B.ι 1 ∧
        ∀ v, (π m).H B.ι v = 1 - .X := by
    filter_upwards [(fieldSeq e).unique h.field, s.ae_le, s.modulus star setS, h.eventuallyIsPadicAvatar, h.H] with m a b c d k
    exact ⟨a, b, c, d, k⟩
  obtain ⟨m₀, e₀, le₀, md₀, av₀, H₀⟩ := ev.exists
  have fn₀ : IsFn (π m₀).G (Place.ofQ p ⁻¹' S) f₀ := e₀ ▸ f2
  refine ⟨B.katz star (π m₀) (Place.ofQ p ⁻¹' S) f₀, ?_, ?_⟩
  · refine F3 _ (z.rational _ _ _ av₀.rank le₀ md₀ F F1 F2
      (fun v _ => ⟨(trivial_euler av₀ v).1, fun i => ?_⟩) _ fn₀ fun g _ => f3 g) ?_
    · rw [H₀, Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X]; split_ifs <;> simp
    · exact (z.isKatz _ _ _ _ av₀.rank le₀ md₀).bound f₀ fn₀ 1 fun g _ => wittSubring_le_integers (f3 g)
  · refine ((Ultra.HasLim.const _).congr ?_).unique (s.hasLim star hl.cont setS f1 ?_)
    · filter_upwards [ev] with m ⟨eG, le, md, av, H⟩
      exact z.unique _ _ _ av.rank le md _
        (isKatz_congr (e₀.trans eG.symm) (fun v => (H₀ v).trans (H v).symm) (z.isKatz _ _ _ _ av₀.rank le₀ md₀))
        _ (eG ▸ f2)
    · exact ev.mono fun m k => k.1 ▸ f2

end ArtinAllFieldsLemmas.FixedFieldMeasureExistence

open ArtinSoluble ArtinSoluble.Z in
theorem ArtinAllFieldsProofs.C.Fixed.measExists_holds : ArtinAllFieldsProofs.C.Fixed.MeasExists := by
  unfold ArtinAllFieldsProofs.C.Fixed.MeasExists
  intro p _ B star K π S W _ y hy η z h hK hS hf hη
  refine ArtinAllFieldsLemmas.FixedFieldMeasureExistence.exists_isMeas_of_range (ArtinAllFieldsLemmas.TrivialRankOneSequence.rankOneKatzSequence_of_trivial h z hS) hη unrOut_toCl fun ψ => ?_
  obtain ⟨c, hc, e⟩ := ArtinAllFieldsLemmas.FixedFieldMeasureExistence.exists_value h z hK hS hf hη ψ
  obtain ⟨a, ha⟩ := hy ⟨c, hc⟩
  exact ⟨a, by rw [RingHom.comp_apply, ha]; exact e⟩
