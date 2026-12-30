import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerOfLevels.RamifiedPlacesFinite
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def RamifiedBasePlacesFiniteAtEveryPrime (T : Pre0AtEveryPrime A) : Prop :=
  ∃ S1 : Set (ValuationSubring (RatFunc (Qb p))), S1.Finite ∧ ∀ (O : Place (Qb p) T.KK) (e : T.E),
    (e : GroupCrossedProductAtEveryPrime A).right = 1 → e ≠ 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
    O.1.comap (algebraMap (RatFunc (Qb p)) T.KK) ∈ S1

theorem place_comap_top_level_ne_top_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) :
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

def placeBelowTop₂AtEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) : Place (Qb p) (T.M ⊤) :=
  ⟨O.1.comap (algebraMap (T.M ⊤) T.KK), fun c => ValuationSubring.mem_comap.2 (O.2.1 c), place_comap_top_level_ne_top_atEveryPrime hI T O⟩

theorem placeBelowTop_comap₂_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) :
    (placeBelowTop₂AtEveryPrime hI T O).1.comap (algebraMap (RatFunc (Qb p)) (T.M ⊤)) =
      O.1.comap (algebraMap (RatFunc (Qb p)) T.KK) := by
  ext r
  simp only [placeBelowTop₂AtEveryPrime, ValuationSubring.mem_comap]
  rfl

theorem ramC_of_ramifiedBasePlacesFinite_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (h : RamifiedBasePlacesFiniteAtEveryPrime T) : FinitelyManyRamifiedPlaces₃AtEveryPrime T := by
  classical
  have := (hI.gal X A T ⊤ isOpen_univ).1
  obtain ⟨S1, hS1, hS⟩ := h
  rcases isEmpty_or_nonempty (Place (Qb p) T.KK) with hE | hN
  · exact ⟨∅, fun O => (hE.false O).elim⟩
  let B : Set (Place (Qb p) (T.M ⊤)) :=
    ⋃ s ∈ S1, {b | b.1.comap (algebraMap (RatFunc (Qb p)) (T.M ⊤)) = s}
  have hB : B.Finite := hS1.biUnion (fun s _ => ramification_fin_over s)
  let g : Place (Qb p) (T.M ⊤) → Place (Qb p) T.KK := fun b =>
    if hb : ∃ O, placeBelowTop₂AtEveryPrime hI T O = b then hb.choose else Classical.arbitrary _
  refine ⟨(hB.image g).toFinset, fun O e he1 hne hfix => ?_⟩
  have hres : placeBelowTop₂AtEveryPrime hI T O ∈ B := by
    refine Set.mem_iUnion₂.2 ⟨_, hS O e he1 hne hfix, ?_⟩
    exact placeBelowTop_comap₂_atEveryPrime hI T O
  have hex : ∃ O', placeBelowTop₂AtEveryPrime hI T O' = placeBelowTop₂AtEveryPrime hI T O := ⟨O, rfl⟩
  have hg : g (placeBelowTop₂AtEveryPrime hI T O) = hex.choose := dif_pos hex
  have hspec : placeBelowTop₂AtEveryPrime hI T hex.choose = placeBelowTop₂AtEveryPrime hI T O := hex.choose_spec
  refine ⟨hex.choose, ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset]
    exact ⟨_, hres, hg⟩
  have hagree : ∀ z ∈ T.M ⊤, z ∈ hex.choose.1 ↔ z ∈ O.1 := by
    intro z hz
    have h1 : (⟨z, hz⟩ : T.M ⊤) ∈ (placeBelowTop₂AtEveryPrime hI T hex.choose).1 ↔ (⟨z, hz⟩ : T.M ⊤) ∈ (placeBelowTop₂AtEveryPrime hI T O).1 := by
      rw [hspec]
    exact h1
  obtain ⟨d, -, hdD, hMv⟩ := ((hI.gal X A T ⊤ isOpen_univ).2.2.2.2.2.2.1 hex.choose O).1 hagree
  have hd : CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E := hdD
  refine ⟨⟨_, hd⟩, CrossedProductTowers.GroupCrossedProductAtEveryPrime.right_inl d, fun z => ?_⟩
  have := hMv z
  rw [Pre0AtEveryPrime.a, dif_pos hd] at this
  exact this

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def isCentreOfPlaceAtEveryPrime {ι : Type} (T : Pre0AtEveryPrime A) (g : ι → T.KK) (O : Place (Qb p) T.KK) (y : ι → Qb p) : Prop :=
  ∃ j0, y j0 = 1 ∧ ∀ j, O.1.valuation (g j / g j0 - algebraMap (Qb p) T.KK (y j)) < 1
variable (p)

def RamifiedCentresFinite₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ κ : KapAtEveryPrime X, ∀ Φ : FamAtEveryPrime A, Φ.Big κ →
    ∀ (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ →
      (∀ τ' q, Φ.MapsGeneratorsToChain₇ a T f τ' → Φ.IsDecompositionLift₃ T τ' q → PPAtEveryPrime Φ a T f τ' q) → PlaceStabilisersInCuspGroupsAtEveryPrime T →
      ∃ Y0 : Set (Φ.J 0 → Qb p), Y0.Finite ∧ ∀ (O : Place (Qb p) T.KK) (e : T.E),
        (e : GroupCrossedProductAtEveryPrime A).right = 1 → e ≠ 1 → (∀ z, z ∈ O.1 ↔ T.act e z ∈ O.1) →
        ∀ y, isCentreOfPlaceAtEveryPrime T (f 0) O y → y ∈ Y0

def everyPlaceHasCentreAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ →
    ∀ O : Place (Qb p) T.KK, ∃ y, isCentreOfPlaceAtEveryPrime T (f 0) O y

def PlacesBelowCentreFinite₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A)
    (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f → Φ.MapsGeneratorsToChain₇ a T f τ → ∀ y : Φ.J 0 → Qb p,
    {s | ∃ O : Place (Qb p) T.KK, isCentreOfPlaceAtEveryPrime T (f 0) O y ∧ s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}.Finite
variable {p}

theorem branchPointsFinite_of_centres₃_atEveryPrime (hI : InAtEveryPrime p) (hF : RamifiedCentresFinite₂AtEveryPrime p) (hC : everyPlaceHasCentreAtEveryPrime p) (hB : PlacesBelowCentreFinite₂AtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p := by
  intro X A hG
  obtain ⟨κ, hκ⟩ := hF X A hG
  refine ⟨κ, fun Φ hΦ a T f τ hTC hPnt hPP hCusp => ramC_of_ramifiedBasePlacesFinite_atEveryPrime hI T ?_⟩
  obtain ⟨Y0, hY0, hY⟩ := hκ Φ hΦ a T f τ hTC hPnt hPP hCusp
  refine ⟨⋃ y ∈ Y0, {s | ∃ O : Place (Qb p) T.KK, isCentreOfPlaceAtEveryPrime T (f 0) O y ∧
    s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}, hY0.biUnion (fun y _ => hB X A Φ a T f τ hTC hPnt y), ?_⟩
  intro O e he1 hne hfix
  obtain ⟨y, hy⟩ := hC X A Φ a T f τ hTC hPnt O
  exact Set.mem_iUnion₂.2 ⟨y, hY O e he1 hne hfix y hy, O, hy, rfl⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable (p)

def LevelCurveFormBound₂AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X), G0AtEveryPrime X → ∃ cB : (M0 : ModAtEveryPrime X) → PtAtEveryPrime M0 → ModAtEveryPrime X → ℝ,
  ∀ (Φ : FamAtEveryPrime A) (a : Φ.J 0) (T : Pre0AtEveryPrime A) (f : ∀ l, Φ.J l → T.KK) (τ : T.KK →+* Φ.C 0), Φ.GeneratedByMatrixFamily T f →
    Φ.MapsGeneratorsToChain₇ a T f τ → (∀ τ' q, Φ.MapsGeneratorsToChain₇ a T f τ' → Φ.IsDecompositionLift₃ T τ' q → PPAtEveryPrime Φ a T f τ' q) →
    ∀ (l : ℕ) (lam : X.F → ℤ_[p]) (la : Φ.J (l + 1) → ℂ_[p]), IsHom p (Φ.V (l + 1)) lam →
      (fun v : Φ.V (l + 1) => GaussFieldAbelConverse.zc p (lam v) - ∑ j, la j * form ((Φ.z (l + 1)).c j) ((Φ.M (l + 1)).ab v)) ∈
        Submodule.span ℂ_[p] (HomsOfWeight₂ p X.ρ (Φ.V (l + 1)) 0) →
      ∀ y : Φ.J (l + 1) → ℂ_[p], Spec p (fun j => τ (f (l + 1) j)) y →
        ‖ap p la y‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cB (Φ.M 0) (Φ.z 0) (Φ.M l)) * ‖fun j => y (Φ.ι0 (l + 1) j)‖

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem place_comap_level_ne_top_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) :
    O.1.comap (algebraMap (T.M V) T.KK) ≠ ⊤ := by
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
  have : (algebraMap (RatFunc (Qb p)) (T.M V) r) ∈ O.1.comap (algebraMap (T.M V) T.KK) := by
    rw [h]; trivial
  exact ValuationSubring.mem_comap.1 this

def placeBelowLevel₂AtEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => ValuationSubring.mem_comap.2 (O.2.1 c), place_comap_level_ne_top_atEveryPrime hI T V O⟩

theorem exists_const_valuation_sub_lt_one₇_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) {g : T.KK} (hg : g ∈ O.1) :
    ∃ c : Qb p, O.1.valuation (g - algebraMap (Qb p) T.KK c) < 1 := by
  obtain ⟨V', hV', hz⟩ := (hI.gal X A T ⊤ isOpen_univ).2.2.2.2.1 g
  have := (hI.gal X A T V' hV').1
  obtain ⟨c, hc⟩ := exists_value_thm (placeBelowLevel₂AtEveryPrime hI T V' O) (g := (⟨g, hz⟩ : T.M V'))
    (ValuationSubring.mem_comap.2 hg)
  refine ⟨c, ?_⟩
  have := (ramification_lt_one_comap O.1 (algebraMap (T.M V') T.KK) _).1 hc
  rw [map_sub] at this
  exact this

theorem rm_existsCentre_atEveryPrime (hI : InAtEveryPrime p) : everyPlaceHasCentreAtEveryPrime p := by
  classical
  intro X A Φ a T f τ hTC hPnt O
  have ha1 : τ (f 0 a) = 1 := (hPnt.2.2 0).1.1
  have ha0 : f 0 a ≠ 0 := by
    intro h0
    rw [h0, map_zero] at ha1
    exact zero_ne_one ha1
  obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => O.1.valuation (f 0 j))
    ⟨a, Finset.mem_univ a⟩
  have hv0 : O.1.valuation (f 0 j0) ≠ 0 := by
    intro h
    have := hj0 a (Finset.mem_univ a)
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact ha0 this
  have hf0 : f 0 j0 ≠ 0 := fun h => hv0 (by rw [h, map_zero])
  have hmem : ∀ j, f 0 j / f 0 j0 ∈ O.1 := by
    intro j
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ j)) zero_le
  let y : Φ.J 0 → Qb p := fun j => if j = j0 then 1 else (exists_const_valuation_sub_lt_one₇_atEveryPrime hI T O (hmem j)).choose
  refine ⟨y, j0, by simp [y], fun j => ?_⟩
  by_cases hj : j = j0
  · subst hj
    simp [y, div_self hf0]
  · simp only [y, if_neg hj]
    exact (exists_const_valuation_sub_lt_one₇_atEveryPrime hI T O (hmem j)).choose_spec

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open Polynomial
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem finite_places_below_small_ratFunc_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {r : RatFunc (Qb p)} (hr : r ≠ 0) :
    {s | ∃ O : Place (Qb p) T.KK, O.1.valuation (algebraMap (RatFunc (Qb p)) T.KK r) < 1 ∧
      s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}.Finite := by
  have := (hI.gal X A T ⊤ isOpen_univ).1
  refine ((ramification_zero_fin (L := T.M ⊤) hr).image
    (fun b => b.1.comap (algebraMap (RatFunc (Qb p)) (T.M ⊤)))).subset ?_
  rintro s ⟨O, hO, rfl⟩
  exact ⟨placeBelowTop₂AtEveryPrime hI T O, (ramification_lt_one_comap O.1 (algebraMap (T.M ⊤) T.KK) _).2 hO, placeBelowTop_comap₂_atEveryPrime hI T O⟩

theorem x_ne_const₂_atEveryPrime (T : Pre0AtEveryPrime A) (c : Qb p) : T.x ≠ algebraMap (Qb p) T.KK c := by
  intro h
  rw [Pre0AtEveryPrime.x, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK] at h
  have h1 := (algebraMap (RatFunc (Qb p)) T.KK).injective h
  rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at h1
  exact X_ne_C c (RatFunc.algebraMap_injective (Qb p) h1)

theorem placesBelowCentreFinite_holds_atEveryPrime (hI : InAtEveryPrime p) : PlacesBelowCentreFinite₂AtEveryPrime p := by
  classical
  intro X A Φ a T f τ hTC hPnt y
  have ha1 : τ (f 0 a) = 1 := (hPnt.2.2 0).1.1
  have hfa : f 0 a = 1 := τ.injective (by rw [ha1, map_one])
  obtain ⟨jx, hjx⟩ := hTC.2.2.2.1
  have key : ∀ j0 : Φ.J 0, {s | ∃ O : Place (Qb p) T.KK, (y j0 = 1 ∧
      ∀ j, O.1.valuation (f 0 j / f 0 j0 - algebraMap (Qb p) T.KK (y j)) < 1) ∧
      s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}.Finite := by
    intro j0
    by_cases hex : ∃ O : Place (Qb p) T.KK, y j0 = 1 ∧
        ∀ j, O.1.valuation (f 0 j / f 0 j0 - algebraMap (Qb p) T.KK (y j)) < 1
    swap
    · refine Set.finite_empty.subset ?_
      rintro s ⟨O, hO, -⟩
      exact hex ⟨O, hO⟩
    obtain ⟨O1, hy0, hO1⟩ := hex
    have hf0 : f 0 j0 ≠ 0 := by
      intro h
      have := hO1 j0
      rw [h, div_zero, zero_sub, hy0, map_one, Valuation.map_neg, Valuation.map_one] at this
      exact lt_irrefl _ this
    obtain ⟨t, ht0, htO⟩ : ∃ t : T.KK, t ≠ 0 ∧ ∀ O : Place (Qb p) T.KK,
        (∀ j, O.1.valuation (f 0 j / f 0 j0 - algebraMap (Qb p) T.KK (y j)) < 1) → O.1.valuation t < 1 := by
      by_cases h1 : f 0 a / f 0 j0 - algebraMap (Qb p) T.KK (y a) = 0
      · by_cases h2 : f 0 jx / f 0 j0 - algebraMap (Qb p) T.KK (y jx) = 0
        · exfalso
          have e1 := sub_eq_zero.1 h1
          have e2 := sub_eq_zero.1 h2
          rw [hfa] at e1
          have hx : T.x = (f 0 jx / f 0 j0) / (1 / f 0 j0) := by
            rw [hjx]
            field_simp
          rw [e1, e2, ← map_div₀] at hx
          exact x_ne_const₂_atEveryPrime T _ hx
        · exact ⟨_, h2, fun O hO => by simpa using hO jx⟩
      · exact ⟨_, h1, fun O hO => by simpa using hO a⟩
    obtain ⟨V', hV', ht⟩ := (hI.gal X A T ⊤ isOpen_univ).2.2.2.2.1 t
    have := (hI.gal X A T V' hV').1
    have hint0 : IsIntegral (RatFunc (Qb p)) (⟨t, ht⟩ : T.M V') := IsIntegral.of_finite _ _
    have hint : IsIntegral (RatFunc (Qb p)) t := by
      have := hint0.map (IsScalarTower.toAlgHom (RatFunc (Qb p)) (T.M V') T.KK)
      simpa using this
    have hP0 : (minpoly (RatFunc (Qb p)) t).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint ht0
    have hPt : aeval t (minpoly (RatFunc (Qb p)) t) = 0 := minpoly.aeval _ _
    set P := minpoly (RatFunc (Qb p)) t with hPdef
    refine ((finite_places_below_small_ratFunc_atEveryPrime hI T hP0).union (Set.Finite.biUnion
      (s := (((Finset.range (P.natDegree + 1)).filter (fun i => P.coeff i ≠ 0)) : Set ℕ)) (Finset.finite_toSet _)
      (fun i hi => finite_places_below_small_ratFunc_atEveryPrime hI T (inv_ne_zero (Finset.mem_filter.1 hi).2)))).subset ?_
    rintro s ⟨O, ⟨-, hO⟩, rfl⟩
    have hvt := htO O hO
    by_cases hall : ∀ i ∈ Finset.range (P.natDegree + 1), algebraMap (RatFunc (Qb p)) T.KK (P.coeff i) ∈ O.1
    · left
      refine ⟨O, ?_, rfl⟩
      rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hPt
      simp only [Algebra.smul_def, pow_zero, mul_one] at hPt
      have he : algebraMap (RatFunc (Qb p)) T.KK (P.coeff 0) =
          -∑ i ∈ Finset.range P.natDegree, algebraMap (RatFunc (Qb p)) T.KK (P.coeff (i + 1)) * t ^ (i + 1) := by
        linear_combination hPt
      rw [he, Valuation.map_neg]
      refine Valuation.map_sum_lt _ one_ne_zero (fun i hi => ?_)
      rw [map_mul, map_pow]
      have hc := (ValuationSubring.valuation_le_one_iff _ _).2
        (hall (i + 1) (by simp only [Finset.mem_range] at hi ⊢; omega))
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) (pow_lt_one₀ zero_le hvt (Nat.succ_ne_zero i))
    · right
      push Not at hall
      obtain ⟨i, hi, hni⟩ := hall
      have hci : P.coeff i ≠ 0 := by
        intro h
        rw [h, map_zero] at hni
        exact hni O.1.zero_mem
      refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hi, hci⟩), O, ?_, rfl⟩
      rw [ramification_lt_one_iff, map_inv₀, inv_inv]
      exact Or.inr hni
  refine (Set.finite_iUnion key).subset ?_
  rintro s ⟨O, ⟨j0, hy0, hO⟩, rfl⟩
  exact Set.mem_iUnion.2 ⟨j0, O, ⟨hy0, hO⟩, rfl⟩

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CrossedProductExtension.L0
  AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem branchPointsFinite_of_ramifiedCentresFinite₂_atEveryPrime (hI : InAtEveryPrime p) (hF : RamifiedCentresFinite₂AtEveryPrime p) : RamificationLocusFiniteAtEveryPrime p :=
  branchPointsFinite_of_centres₃_atEveryPrime hI hF (rm_existsCentre_atEveryPrime hI) (placesBelowCentreFinite_holds_atEveryPrime hI)

end

end AbsoluteGrothendieck.CrossedProductExtension.LevelTower.Rm

end
