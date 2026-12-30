import Gln.AnabelianGeometry.PadicSection.Covers.Statements
import Gln.AnabelianGeometry.PadicSection.Covers.Basic
import Gln.AnabelianGeometry.SectionConjecture.UnramifiedOutsideS.InertiaAndRamification
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.Assembly.Part03

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ Forms ProPGrothendieck.MotivicMarkedExtensions.T1 IntermediateField

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {v : ValuationSubring X.Ω} {B Y : X.Cover} {Q : Type}
  [Group Q] {ρ : geometricGroup X B →* Q} {f : X.Ω}

namespace Deck

theorem eq_one_iff (hY : IsCoverOf ρ Y) (σ : geometricGroup X B) :
    ρ σ = 1 ↔ ∀ f ∈ Y ⊔ X.geometric, σ.1 f = f := by
  rw [← hY.mem_iff, ← IntermediateField.mem_fixingSubgroup_iff, Curve.mem_fixingSubgroup_sup,
    and_iff_left (Curve.mem_fixingSubgroup_sup.1 σ.2).2]

theorem finite (hY : IsCoverOf ρ Y) (hρ : Function.Surjective ρ) : Finite Q := by
  have := hY.isEtale.finite
  have : Y.fixingSubgroup.FiniteIndex :=
    ⟨by rw [← finrank_eq_fixingSubgroup_index]; exact Module.finrank_pos.ne'⟩
  have : ρ.ker.FiniteIndex :=
    Subgroup.finiteIndex_of_le (H := Y.fixingSubgroup.subgroupOf _) fun σ => (hY.mem_iff σ).1
  exact .of_equiv _ (QuotientGroup.quotientKerEquivOfSurjective ρ hρ).toEquiv

theorem eq_one_of_residue (hρ : IsUnramified v ρ) (hY : IsCoverOf ρ Y) (σ : geometricGroup X B)
    (h : ∀ f ∈ Y ⊔ X.geometric, f ∈ v → σ.1 f - f ∈ v.nonunits) : ρ σ = 1 := by
  let s : ↥(Y ⊔ X.geometric) ≃ₐ[X.F] ↥(Y ⊔ X.geometric) :=
    { toFun f := ⟨σ.1 f, hY.apply_mem σ f.2⟩
      invFun f := ⟨σ.1⁻¹ f, hY.apply_mem σ⁻¹ f.2⟩
      left_inv f := Subtype.ext (σ.1.symm_apply_apply _)
      right_inv f := Subtype.ext (σ.1.apply_symm_apply _)
      map_mul' f g := Subtype.ext (map_mul σ.1 f.1 g.1)
      map_add' f g := Subtype.ext (map_add σ.1 f.1 g.1)
      commutes' a := Subtype.ext (σ.1.commutes a) }
  have mem (f) (hf : f ∈ Y ⊔ X.geometric) : σ.1 f ∈ v ↔ f ∈ v := by
    refine ⟨fun hσ => by_contra fun hn => ?_, fun hv => ?_⟩
    · have h1 : f⁻¹ ∈ v.nonunits := v.inv_mem_nonunits_iff.2 (.inr hn)
      have h2 := add_mem (h _ (inv_mem hf) (v.nonunits_subset h1)) h1
      rw [sub_add_cancel, map_inv₀, v.inv_mem_nonunits_iff, map_eq_zero] at h2
      exact h2.elim (fun h0 => hn (h0 ▸ zero_mem v)) (· hσ)
    · simpa using add_mem (v.nonunits_subset (h f hf hv)) hv
  obtain ⟨τ, hτ, e⟩ := exists_inertial_lift _ v s ⟨fun f => mem f f.2, fun f hf =>
    (ValuationSubring.mem_nonunits_iff_or _).2
      ((v.mem_nonunits_iff_or.1 (h f f.2 hf)).imp (fun h => Subtype.ext h) id)⟩
  have hB : τ ∈ geometricGroup X B := fun f =>
    (e ⟨f, sup_le_sup_right hY.le _ f.2⟩).trans (σ.2 f)
  exact (eq_one_iff hY σ).2 fun f hf =>
    (e ⟨f, hf⟩).symm.trans ((eq_one_iff hY ⟨τ, hB⟩).1 (hρ.inertia _ hτ) f hf)

theorem exists_sum_eq_one {κ R : Type} [Field κ] [Field R] [Algebra κ R] [Fintype Q]
    (act : Q →* R ≃ₐ[κ] R) (h : Function.Injective act) : ∃ θ, ∑ q, act q θ = 1 := by
  have ind := (linearIndependent_monoidHom R R).comp (fun q => (act q : R →* R))
    fun q q' e => h (AlgEquiv.ext fun a => congrArg (fun m : R →* R => m a) e)
  obtain ⟨a, ha⟩ : ∃ a, ∑ q, act q a ≠ 0 := by
    by_contra! h0
    exact one_ne_zero (Fintype.linearIndependent_iff.1 ind (fun _ => 1)
      (funext fun a => by simpa using h0 a) 1)
  have fix (q : Q) : act q (∑ r, act r a) = ∑ r, act r a := by
    rw [map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun r => by simp
  exact ⟨a / ∑ q, act q a, by simp only [map_div₀, fix, ← Finset.sum_div, div_self ha]⟩

variable [Algebra (PadicAlgCl p) X.Ω] (Φ : Frame X v)

variable (B) in
def galoisEquiv : geometricGroup X B ≃* (X.Ω ≃ₐ[Φ.field B] X.Ω) where
  toFun σ := { σ.1.toRingEquiv with commutes' := fun f => σ.2 ⟨f.1, f.2⟩ }
  invFun σ :=
    ⟨{ σ.toRingEquiv with
        commutes' := fun a => σ.commutes ⟨_, (B ⊔ X.geometric).algebraMap_mem a⟩ },
      fun f => σ.commutes ⟨f.1, f.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

theorem of_unramified (generic : GenericFibreStep) (hurwitz : HurwitzStep) (hB : Φ.IsSmooth B)
    (hρ : IsUnramified v ρ) (hY : IsCoverOf ρ Y) {R} (h : CurvesPositiveChar.ForallUnramifiedInertiaFreeCovering R) :
    R p X.Ω Φ.abs Φ.D (Φ.field B) (Φ.field Y) Φ.x := by
  obtain ⟨gal, g, -, hg, gn, -⟩ := generic p X v Φ B hB.isEtale
  obtain ⟨-, g', -, hg', gn', -⟩ := generic p X v Φ Y hY.isEtale
  have le : Φ.field B ≤ Φ.field Y := fun f hf => sup_le_sup_right hY.le X.geometric hf
  refine h p X.Ω Φ.abs Φ.D _ Φ.ne_two Φ.isNonarchimedean Φ.abs_algebraMap g Φ.x gn gal Φ.D_x hB.good
    _ g' le gn' ?_ ((galoisEquiv B Φ).surjective.forall.2 fun σ => ⟨fun f => hY.apply_mem σ, fun h =>
      (eq_one_iff hY σ).1 (eq_one_of_residue hρ hY σ fun f hf hv =>
        Φ.mem_nonunits_iff.2 (h f hf ((Φ.mem_iff f).1 hv)))⟩)
  have e : (extendScalars le).fixingSubgroup.comap (galoisEquiv B Φ).toMonoidHom =
      Y.fixingSubgroup.subgroupOf _ := Subgroup.ext fun σ =>
    (IntermediateField.mem_fixingSubgroup_iff _ _).trans ((hY.mem_iff σ).trans (eq_one_iff hY σ)).symm
  rw [hurwitz p X B Y g g' hY.le hY.isEtale hg hg', relfinrank_eq_finrank_of_le le,
    finrank_eq_fixingSubgroup_index, Subgroup.relIndex, ← e,
    Subgroup.index_comap_of_surjective _ (galoisEquiv B Φ).surjective]

theorem derivation_x (hY : Φ.IsSmooth Y) {κ R : Type} [Field κ] [Field R] [Algebra κ R]
    {c : PadicAlgCl p → κ} {d : Derivation κ R R} {r : X.Ω → R}
    (hr : CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) c d r) : d (r Φ.x) = 1 := by
  obtain ⟨hx, hv, -⟩ := hY.good.1.1
  rw [(hr.1 _ hx _ hx hv hv).2.2.2, Φ.D_x]
  exact map_one (CurvesPositiveChar.absValueResidueHom Φ.isNonarchimedean hr)

theorem exists_act (generic : GenericFibreStep) (hurwitz : HurwitzStep) (coordinate : CoordinateStep)
    (hB : Φ.IsSmooth B) (unramified : IsUnramified v ρ) (hY : IsCoverOf ρ Y) (hρ : Function.Surjective ρ)
    {κ R : Type} [Field κ] [Field R] [Algebra κ R] (curve : IsCurve κ R) {c : PadicAlgCl p → κ}
    (hc : CurvesPositiveChar.IsConstantResidueMap c) {d : Derivation κ R R} {r : X.Ω → R} (hr : CurvesPositiveChar.IsResidueFieldOf Φ.abs Φ.D (Φ.field Y) c d r)
    (zero : ∀ f, ¬ (f ∈ Y ⊔ X.geometric ∧ f ∈ v) → r f = 0) :
    ∃ act : Q →* R ≃ₐ[κ] R, ActsFreely act ∧ (∀ σ f, act (ρ σ) (r f) = r (σ.1 f)) ∧
      ∀ a, (∀ q, act q a = a) → ∃ f ∈ B ⊔ X.geometric, f ∈ v ∧ r f = a := by
  obtain ⟨good, free⟩ := of_unramified Φ generic hurwitz hB unramified hY CurvesPositiveChar.unramifiedLift_holds
  obtain ⟨_, _, -⟩ := (CurvesPositiveChar.rc_holds p).2 κ c hc
  obtain ⟨_, _, _, -⟩ := coordinate κ R curve
  obtain ⟨gal, g, -, -, gn, -⟩ := generic p X v Φ B hB.isEtale
  obtain ⟨-, g', -, -, gn', -⟩ := generic p X v Φ Y hY.isEtale
  have na := Φ.isNonarchimedean
  obtain ⟨C₀, d₀, r₀, hr₀⟩ :=
    CurvesPositiveChar.field_statement_holds p X.Ω Φ.abs Φ.D _ Φ.ne_two na Φ.abs_algebraMap g Φ.x gn Φ.D_x hB.good.1 κ c hc
  obtain ⟨K₀, hK₀⟩ := (CurvesPositiveChar.hs_holds p κ C₀ d₀ _ (derivation_x Φ hB hr₀)).2.1
  obtain ⟨K, hK⟩ := (CurvesPositiveChar.hs_holds p κ ⟨R⟩ d _ (derivation_x Φ ⟨hY.isEtale, good⟩ hr)).2.1
  obtain ⟨-, γ, -, -, -, -, hγ⟩ := CurvesPositiveChar.deckGroupsReduce_holds p X.Ω Φ.abs Φ.D _ Φ.ne_two na Φ.abs_algebraMap g Φ.x gn
    gal Φ.D_x hB.good κ c C₀ d₀ r₀ K₀ hc hr₀ hK₀ _ ⟨R⟩ d r K g' gn' good free hr hK
  have ker (σ) : γ (galoisEquiv B Φ σ) = 1 ↔ ρ σ = 1 := (hγ _).2.1.trans (eq_one_iff hY σ).symm
  obtain ⟨act, hact⟩ : ∃ act : Q →* R ≃ₐ[κ] R, ∀ σ, act (ρ σ) = γ (galoisEquiv B Φ σ) :=
    ⟨ρ.liftOfSurjective hρ ⟨γ.comp (galoisEquiv B Φ).toMonoidHom, fun σ => (ker σ).2⟩,
      fun σ => ρ.liftOfRightInverse_comp_apply _ _ _ σ⟩
  have comm (σ f) (hf : f ∈ Y ⊔ X.geometric) (hv : Φ.abs f ≤ 1) : act (ρ σ) (r f) = r (σ.1 f) :=
    hact σ ▸ (hγ _).2.2 f hf hv
  refine ⟨act, hρ.forall.2 fun σ P hP h => (ker σ).1 ?_, fun σ f => ?_, fun a ha => ?_⟩
  · have := (hγ (galoisEquiv B Φ σ)).1 1 ⟨P, hP.mem, hP.ne⟩
    rw [pow_one] at this
    exact this (hact σ ▸ h)
  · by_cases hf : f ∈ Y ⊔ X.geometric ∧ f ∈ v
    · exact comm σ f hf.1 ((Φ.mem_iff f).1 hf.2)
    rw [zero f hf, map_zero, zero _ fun h => hf ?_]
    have : σ.1.symm (σ.1 f) ∈ Y ⊔ X.geometric ∧ Φ.abs (σ.1.symm (σ.1 f)) = Φ.abs (σ.1 f) :=
      (free.2 (galoisEquiv B Φ σ⁻¹)).1 _ h.1
    rw [σ.1.symm_apply_apply] at this
    exact ⟨this.1, (Φ.mem_iff f).2 (this.2.le.trans ((Φ.mem_iff _).1 h.2))⟩
  have := finite hY hρ
  have := Fintype.ofFinite Q
  obtain ⟨θ, hθ⟩ := exists_sum_eq_one act ((injective_iff_map_eq_one act).2
    (hρ.forall.2 fun σ h => (ker σ).1 (hact σ ▸ h)))
  obtain ⟨f, hf, hv, e⟩ := hr.2.2 (a * θ)
  choose s hs using hρ
  let u (q : Q) : CurvesPositiveChar.absValueIntegerSubring Φ.abs na (Φ.field Y) :=
    ⟨(s q).1 f, hY.apply_mem _ hf, ((free.2 (galoisEquiv B Φ (s q))).1 f hf).2.le.trans hv⟩
  refine ⟨(∑ q, u q).1, Curve.mem_iff_forall_fixed.2 fun σ hσ => ?_, (Φ.mem_iff _).2 (∑ q, u q).2.2, ?_⟩
  · rw [AddSubmonoidClass.coe_finsetSum, map_sum]
    let τ : geometricGroup X B := ⟨σ, hσ⟩
    exact Fintype.sum_equiv (Equiv.mulLeft (ρ τ)) _ _ fun q =>
      hY.apply_eq (σ := τ * s q) (τ := s (ρ τ * q)) (by rw [map_mul, hs, hs]) hf
  · rw [← CurvesPositiveChar.absValueResidueHom_apply na hr, map_sum, ← mul_one a, ← hθ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => (comm _ f hf hv).symm.trans ?_
    rw [hs, e, map_mul, ha]

end Deck

theorem smoothCoverStep_of (generic : GenericFibreStep) (hurwitz : HurwitzStep) : SmoothCoverStep := by
  intro p _ X v _ Φ B Y Q _ ρ hB hρ hY
  obtain ⟨good, free⟩ := Deck.of_unramified Φ generic hurwitz hB hρ hY CurvesPositiveChar.unramifiedLift_holds
  exact ⟨⟨hY.isEtale, good⟩, free⟩

theorem deckActionStep_of (generic : GenericFibreStep) (hurwitz : HurwitzStep)
    (special : SpecialFibreStep) (coordinate : CoordinateStep) : DeckActionStep := by
  rintro p _ X v B Y Q _ ρ ⟨_, Φ, hB⟩ hρ hY onto
  obtain ⟨smooth, -⟩ := smoothCoverStep_of generic hurwitz p X v Φ B Y Q ρ hB hρ hY
  obtain ⟨curve, c, d, hc, hr⟩ := special p X v Φ Y smooth
  refine ⟨⟨_, Φ, smooth⟩,
    Deck.exists_act Φ generic hurwitz coordinate hB hρ hY onto curve hc hr fun f hf => ?_⟩
  rw [reduce, dif_neg hf]

end MainClauses.AnabelianReciprocity.PadicSection.Covers
