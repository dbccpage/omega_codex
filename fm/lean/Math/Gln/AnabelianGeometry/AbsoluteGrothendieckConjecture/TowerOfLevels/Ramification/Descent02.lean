import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

def finiteRamifiedPlacesBelow (T : Pre0 A) : Prop :=
  ∃ S1 : Set (ValuationSubring (RatFunc (Qb p))), S1.Finite ∧ ∀ (O : Place (Qb p) T.KK) (e : T.E),
    (e : ArithSemidirectProduct₂ A).right = 1 → e ≠ 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
    O.1.comap (algebraMap (RatFunc (Qb p)) T.KK) ∈ S1

theorem place_comap_topFixedField_ne_top (hI : In p) (T : Pre0 A) (O : Place (Qb p) T.KK) :
    O.1.comap (algebraMap (T.M ⊤) T.KK) ≠ ⊤ := by
  intro h
  apply O.2.2
  refine eq_top_iff.2 (fun z _ => ?_)
  obtain ⟨V', hV', hz⟩ := (hI.gal X A T ⊤ isOpen_univ).2.2.2.2.1 z
  have := (hI.gal X A T V' hV').1
  have hint : IsIntegral (RatFunc (Qb p)) (⟨z, hz⟩ : T.M V') := IsIntegral.of_finite _ _
  have hint' : IsIntegral (RatFunc (Qb p)) z := by
    have := hint.map (IsScalarTower.toAlgHom (RatFunc (Qb p)) (T.M V') T.KK)
    simpa using this
  refine places_mem_of_isIntegral O.1 (algebraMap (RatFunc (Qb p)) T.KK) (fun r => ?_) hint'
  have : (algebraMap (RatFunc (Qb p)) (T.M ⊤) r) ∈ O.1.comap (algebraMap (T.M ⊤) T.KK) := by
    rw [h]; trivial
  exact ValuationSubring.mem_comap.1 this

def placeRestrictTopFixedField (hI : In p) (T : Pre0 A) (O : Place (Qb p) T.KK) : Place (Qb p) (T.M ⊤) :=
  ⟨O.1.comap (algebraMap (T.M ⊤) T.KK), fun c => ValuationSubring.mem_comap.2 (O.2.1 c), place_comap_topFixedField_ne_top hI T O⟩

theorem placeRestrictTopFixedField_comap (hI : In p) (T : Pre0 A) (O : Place (Qb p) T.KK) :
    (placeRestrictTopFixedField hI T O).1.comap (algebraMap (RatFunc (Qb p)) (T.M ⊤)) =
      O.1.comap (algebraMap (RatFunc (Qb p)) T.KK) := by
  ext r
  simp only [placeRestrictTopFixedField, ValuationSubring.mem_comap]
  rfl

theorem ramification_fin_over {L : Type} [Field L] [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
    [Algebra (Qb p) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] (s : ValuationSubring (RatFunc (Qb p))) :
    {b : Place (Qb p) L | b.1.comap (algebraMap (RatFunc (Qb p)) L) = s}.Finite := by
  by_cases hne : ∃ b0 : Place (Qb p) L, b0.1.comap (algebraMap (RatFunc (Qb p)) L) = s
  · obtain ⟨b0, hb0⟩ := hne
    by_cases hinf : LiesOverInfty b0
    · refine (finite_liesOverInfty_thm (k := Qb p) (F := L)).subset ?_
      intro b hb
      simp only [Set.mem_ofPred_eq] at hb ⊢
      have h1 : algebraMap (RatFunc (Qb p)) L RatFunc.X ∉ b0.1 := fun hm =>
        (not_le.2 hinf) ((ValuationSubring.valuation_le_one_iff _ _).2 hm)
      have h2 : algebraMap (RatFunc (Qb p)) L RatFunc.X ∉ b.1 := by
        intro hm
        apply h1
        have : RatFunc.X ∈ b.1.comap (algebraMap (RatFunc (Qb p)) L) := ValuationSubring.mem_comap.2 hm
        rw [hb, ← hb0] at this
        exact ValuationSubring.mem_comap.1 this
      exact not_le.1 (fun h => h2 ((ValuationSubring.valuation_le_one_iff _ _).1 h))
    · obtain ⟨q, hq, hqi, hl⟩ := places_exists_lt b0 hinf
      refine (finite_liesOver_thm hq hqi).subset ?_
      intro b hb
      exact liesOver_of_comap_eq hl (hb.trans hb0.symm)
  · refine Set.finite_empty.subset ?_
    intro b hb
    exact hne ⟨b, hb⟩

theorem finitelyManyRamifiedPlaces_of_finiteBelow (hI : In p) (T : Pre0 A) (h : finiteRamifiedPlacesBelow T) : FinitelyManyRamifiedPlaces₂ T := by
  classical
  have := (hI.gal X A T ⊤ isOpen_univ).1
  obtain ⟨S1, hS1, hS⟩ := h
  rcases isEmpty_or_nonempty (Place (Qb p) T.KK) with hE | hN
  · exact ⟨∅, fun O => (hE.false O).elim⟩
  let B : Set (Place (Qb p) (T.M ⊤)) :=
    ⋃ s ∈ S1, {b | b.1.comap (algebraMap (RatFunc (Qb p)) (T.M ⊤)) = s}
  have hB : B.Finite := hS1.biUnion (fun s _ => ramification_fin_over s)
  let g : Place (Qb p) (T.M ⊤) → Place (Qb p) T.KK := fun b =>
    if hb : ∃ O, placeRestrictTopFixedField hI T O = b then hb.choose else Classical.arbitrary _
  refine ⟨(hB.image g).toFinset, fun O e he1 hne hfix => ?_⟩
  have hres : placeRestrictTopFixedField hI T O ∈ B := by
    refine Set.mem_iUnion₂.2 ⟨_, hS O e he1 hne hfix, ?_⟩
    exact placeRestrictTopFixedField_comap hI T O
  have hex : ∃ O', placeRestrictTopFixedField hI T O' = placeRestrictTopFixedField hI T O := ⟨O, rfl⟩
  have hg : g (placeRestrictTopFixedField hI T O) = hex.choose := dif_pos hex
  have hspec : placeRestrictTopFixedField hI T hex.choose = placeRestrictTopFixedField hI T O := hex.choose_spec
  refine ⟨hex.choose, ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨_, hres, hg⟩
  have hagree : ∀ z ∈ T.M ⊤, z ∈ hex.choose.1 ↔ z ∈ O.1 := by
    intro z hz
    have h1 : (⟨z, hz⟩ : T.M ⊤) ∈ (placeRestrictTopFixedField hI T hex.choose).1 ↔ (⟨z, hz⟩ : T.M ⊤) ∈ (placeRestrictTopFixedField hI T O).1 := by
      rw [hspec]
    exact h1
  obtain ⟨d, -, hdD, hMv⟩ := ((hI.gal X A T ⊤ isOpen_univ).2.2.2.2.2.2.1 hex.choose O).1 hagree
  have hd : SemidirectProduct.inl d ∈ T.E := hdD
  refine ⟨⟨_, hd⟩, SemidirectProduct.right_inl d, fun z => ?_⟩
  have := hMv z
  rw [Pre0.a, dif_pos hd] at this
  exact this

end
end AbsoluteGrothendieck.LevelTower.Rm
