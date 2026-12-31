import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Equidistribution.WeightZeroSystems
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Restriction.Continuity
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.InertiaFixesTowerGeneral
noncomputable section
open Classical PadicSections.B PadicSections.V IsLocalRing
namespace PadicSections.G.FunctionFieldLanglands.SpecializationReduction
theorem bar {L M F A' : Type} [Field L] [Field M] [Field F] [Field A'] [Algebra L M] [Algebra F A'] [Algebra.IsAlgebraic F A'] {w : ValuationSubring M}
    (s : w →+* A') (hs : Function.Surjective s) (hr : ∀ a, s a = 0 ↔ w.valuation a.1 < 1)
    (hF : ∀ y : F, ∃ (a : L) (h : algebraMap L M a ∈ w), s ⟨_, h⟩ = algebraMap F A' y)
    (g : M ≃ₐ[L] M) (hg : ∀ a, g a ∈ w ↔ a ∈ w) : ∃ τ : A' ≃ₐ[F] A', ∀ a : w, τ (s a) = s ⟨g a, (hg a).2 a.2⟩ := by
  let ι : w →+* w := (g : M →+* M).restrict w w (fun x hx => (hg x).2 hx)
  let φ : A' →+* A' := s.liftOfSurjective hs ⟨s.comp ι, fun a ha => (hr _).2 ((SpecializationValuationComparison.lt_of (g : M →+* M) hg _).2 ((hr a).1 ha))⟩
  have hφ : ∀ a, φ (s a) = s (ι a) := fun a => s.liftOfRightInverse_comp_apply _ _ _ a
  let ψ : A' →ₐ[F] A' := ⟨φ, fun y => by
    obtain ⟨a, h, e⟩ := hF y
    rw [← e]; exact (hφ _).trans (congrArg s (Subtype.ext (g.commutes a)))⟩
  exact ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), hφ⟩
theorem red (h4 : LocalSystemEquidistribution.TowerSpecialisationEqualChar) (l : ℕ) [Fact l.Prime] {Ω L M Fb : Type} [Field Ω] [Field L] [Field M] [Field Fb] [Algebra Ω L] [Algebra L M] [IsAlgClosure L M]
    {O : ValuationSubring Ω} [Algebra (ResidueField O) Fb] {S : Set (HPlace Ω L)} (R : GoodReductionWithPlaces Ω O L Fb S) (hO : IsClosedEquicharRankOneValuedField Ω O)
    (hl : (l : ResidueField O) ≠ 0) (w : ValuationSubring M) (hw : ∀ a, algebraMap L M a ∈ w ↔ a ∈ R.Gr.A) (x : L) (hx : x ∈ R.Gr.A)
    (hxr : ∀ W, W ∉ R.redSet ↔ R.Gr.red x ∈ W.1) :
    (∀ w' : ValuationSubring M, (∀ a, algebraMap L M a ∈ w' ↔ a ∈ R.Gr.A) →
      ∃ n : M ≃ₐ[L] M, (∀ t ∈ twT Ω L M l S, n t = t) ∧ ∀ b, n b ∈ w ↔ b ∈ w') ∧
    (∀ (g : M ≃ₐ[L] M) (O' : ValuationSubring M), O' ≤ w → (∀ c ∈ O, algebraMap L M (algebraMap Ω L c) ∈ O') → algebraMap L M x ∈ O' →
      (∀ a, g a ∈ w ↔ a ∈ w) → (∀ a, g a ∈ O' ↔ a ∈ O') → (∀ a ∈ O', O'.valuation (g a - a) < 1) → ∀ t ∈ twT Ω L M l S, g t = t) ∧
    ∀ (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] (π : H →* (M ≃ₐ[L] M)),
      (∀ x, IsOpen {h | π h x = x}) → (∀ g, g ∈ π.range ↔ ∀ a, g a ∈ w ↔ a ∈ w) → ∀ V : Subgroup H, V.Normal → IsOpen (V : Set H) →
      (∀ g : H, ∃ a, g ^ l ^ a ∈ V) → (∀ (h : H) (O' : ValuationSubring M), O' ≤ w → (∀ c ∈ O, algebraMap L M (algebraMap Ω L c) ∈ O') →
        algebraMap L M x ∈ O' → (∀ a, π h a ∈ O' ↔ a ∈ O') → (∀ a ∈ O', O'.valuation (π h a - a) < 1) → h ∈ V) →
      ∀ h, (∀ t ∈ twT Ω L M l S, π h t = t) → h ∈ V := by
  obtain ⟨wT, r, sp, hu, hrs, hr0, hrL, hsp⟩ := h4 l Ω L M Fb (AlgebraicClosure Fb) O S R Fact.out hO hl
  let T := twT Ω L M l S
  let A' := AlgebraicClosure Fb
  let T' := twT (ResidueField O) Fb A' l R.redSet
  have : IsAlgClosed M := IsAlgClosure.isAlgClosed L
  have : IsAlgClosure T M := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosure T' A' := ⟨inferInstance, inferInstance⟩
  have : IsAlgClosed (ResidueField O) := hO.2.2.1
  have hT : ∀ w' : ValuationSubring M, (∀ a, algebraMap L M a ∈ w' ↔ a ∈ R.Gr.A) → ∀ t : T, algebraMap T M t ∈ w' ↔ t ∈ wT := fun w' h t => by
    rw [← (hu (w'.comap (algebraMap T M))).1 (ValuationSubring.ext _ _ h)]; rfl
  obtain ⟨s, hs, hs0, hsr⟩ := SpecializationValuationComparison.ext (A' := A') w wT (hT w hw) r hrs hr0
  have hsL : ∀ (a : L) (h : algebraMap L M a ∈ w), s ⟨_, h⟩ = algebraMap Fb A' (R.Gr.red a) := fun a h => by
    have h' : algebraMap L T a ∈ wT := (hT w hw _).1 h
    exact (hsr ⟨_, h'⟩ h).trans (by rw [hrL]; rfl)
  have hF : ∀ y : Fb, ∃ (a : L) (h : algebraMap L M a ∈ w), s ⟨_, h⟩ = algebraMap Fb A' y := fun y => by
    obtain ⟨a, rfl⟩ := R.Gr.res_surj y
    exact ⟨a, (hw a).2 a.2, by rw [hsL, Defs_red_mem _ a.2]⟩
  have hc : ∀ (c : Ω) (hc : c ∈ O), ∃ h : algebraMap L M (algebraMap Ω L c) ∈ w,
      s ⟨_, h⟩ = algebraMap Fb A' (algebraMap _ Fb (residue O ⟨c, hc⟩)) := fun c hc =>
    ⟨(hw _).2 ((R.Gr.int_iff c).2 hc), by rw [hsL, Defs_red_mem _ ((R.Gr.int_iff c).2 hc), R.Gr.res_const]⟩
  have hov : ∀ W : ValuationSubring A', (∀ c, algebraMap Fb A' (algebraMap (ResidueField O) Fb c) ∈ W) →
      (¬ twOverSet _ Fb R.redSet A' W ↔ algebraMap Fb A' (R.Gr.red x) ∈ W) := fun W hk => by
    refine ⟨fun h => ?_, ?_⟩
    · by_cases ht : W.comap (algebraMap Fb A') = ⊤
      · exact (show _ ∈ W.comap (algebraMap Fb A') from ht ▸ trivial)
      · exact (hxr ⟨_, hk, ht⟩).1 fun h' => h ⟨_, h', rfl⟩
    · rintro h ⟨V, hV, e⟩
      exact (hxr V).2 (e ▸ h) hV
  refine ⟨fun w' h => ?_, fun g O' hle hcO hxO hg hgO hin => ?_, fun H _ _ _ _ π hop hπ V hVn hVo hVl hi h hh => ?_⟩
  · obtain ⟨n, hn⟩ := SpecializationValuationComparison.conj (L := T) w w' fun t => by rw [hT w hw, hT w' h]
    exact ⟨n.restrictScalars L, fun t ht => n.commutes ⟨t, ht⟩, hn⟩
  · obtain ⟨τ, hτ⟩ := bar s hs hs0 hF g hg
    obtain ⟨W, hW⟩ := SpecializationValuationComparison.img s hs hs0 O' hle
    have hk : ∀ c, algebraMap Fb A' (algebraMap (ResidueField O) Fb c) ∈ W := fun c => by
      obtain ⟨c, rfl⟩ := residue_surjective c
      obtain ⟨h, e⟩ := hc c c.2
      rw [← e, ← hW]; exact hcO c c.2
    have hfix := SpecializationFixedPointsVariant.inertia_fixes_tower_general l R.redSet τ W hk ((hov W hk).2 (by rw [← hsL x (hle hxO), ← hW]; exact hxO)) (fun a => by
      obtain ⟨a, rfl⟩ := hs a
      rw [hτ, ← hW, ← hW]; exact hgO a) (fun a ha => by
      obtain ⟨a, rfl⟩ := hs a
      rw [hτ, ← map_sub, ← SpecializationValuationComparison.rel_lt s hs0 hle hW]; exact hin a ((hW a).2 ha))
    have : Normal L T := RestrictionExistence₂.normal_unramifiedTower l S
    have h1 : sp (g.restrictNormal T) = 1 := by
      ext y
      obtain ⟨a, rfl⟩ := hrs y
      have e : algebraMap T M (g.restrictNormal T a) = g (algebraMap T M a) := AlgEquiv.restrictNormal_commutes g T a
      have ha := (hT w hw _).2 a.2
      have ha' : algebraMap T M (g.restrictNormal T a) ∈ w := e ▸ (hg _).2 ha
      rw [← hsp _ a ((hT w hw _).1 ha')]
      refine (hsr ⟨_, (hT w hw _).1 ha'⟩ ha').symm.trans ?_
      have := hτ ⟨_, ha⟩
      rw [hsr a ha] at this
      exact (congrArg s (Subtype.ext e)).trans (this.symm.trans (hfix _ (r a).2))
    have h2 : g.restrictNormal T = 1 := sp.injective (h1.trans (map_one sp).symm)
    intro t ht
    have e := AlgEquiv.restrictNormal_commutes g T ⟨t, ht⟩
    rw [h2] at e; exact e.symm
  · have hst : ∀ h a, π h a ∈ w ↔ a ∈ w := fun h => (hπ _).1 ⟨h, rfl⟩
    choose τ hτ using fun h => bar s hs hs0 hF (π h) (hst h)
    let π' : H →* (A' ≃ₐ[Fb] A') := MonoidHom.mk' τ fun a b => by
      ext y
      obtain ⟨y, rfl⟩ := hs y
      rw [AlgEquiv.mul_apply, hτ, hτ, hτ]; congr 2; rw [map_mul]; rfl
    have hπ' : ∀ h a, π' h (s a) = s ⟨π h a, (hst h a).2 a.2⟩ := hτ
    refine SpecializationFixedPointsVariant.t1 l R.redSet π' (fun y => ?_) (fun σ => ?_) V hVo hVl (fun h W hk hn hW1 hW2 => ?_) h fun t ht => ?_
    · obtain ⟨y, rfl⟩ := hs y
      refine Subgroup.isOpen_mono (H₁ := (MulAction.stabilizer (M ≃ₐ[L] M) (y : M)).comap π)
        (H₂ := (MulAction.stabilizer (A' ≃ₐ[Fb] A') (s y)).comap π') (fun h hh => ?_) (hop y)
      exact (hπ' h y).trans (congrArg s (Subtype.ext hh))
    · obtain ⟨g, hg, hg'⟩ := SpecializationValuationComparison.surj (L := L) w ((σ : A' →+* A').comp s) s (fun a => by rw [← hs0]; simp) hs0 fun a h => by
        rw [RingHom.comp_apply, hsL]; exact σ.commutes _
      obtain ⟨h, rfl⟩ := (hπ g).2 hg
      refine ⟨h, AlgEquiv.ext fun y => ?_⟩
      obtain ⟨y, rfl⟩ := hs y
      rw [hπ', hg']; rfl
    · obtain ⟨O', hle, hW⟩ := SpecializationValuationComparison.pre s hs0 W
      refine hi h O' hle (fun c hc' => ?_) ?_ (fun a => ?_) fun a ha => ?_
      · obtain ⟨h, e⟩ := hc c hc'
        exact (hW ⟨_, h⟩).2 (e ▸ hk _)
      · exact (hW ⟨_, (hw x).2 hx⟩).2 (by rw [hsL]; exact (hov W hk).1 hn)
      · by_cases ha : a ∈ w
        · rw [hW ⟨a, ha⟩, ← hW1, hπ', ← hW]
        · exact ⟨fun h' => absurd ((hst h a).1 (hle h')) ha, fun h' => absurd (hle h') ha⟩
      · have := hW2 _ ((hW ⟨a, hle ha⟩).1 ha)
        rw [hπ', ← map_sub, ← SpecializationValuationComparison.rel_lt s hs0 hle hW] at this
        exact this
    · obtain ⟨a, e⟩ := hrs ⟨t, ht⟩
      have ha := (hT w hw _).2 a.2
      have e' : s ⟨_, ha⟩ = t := by rw [hsr a ha, e]; rfl
      rw [← e', hπ']; exact congrArg s (Subtype.ext (hh _ a.1.2))
end PadicSections.G.FunctionFieldLanglands.SpecializationReduction
