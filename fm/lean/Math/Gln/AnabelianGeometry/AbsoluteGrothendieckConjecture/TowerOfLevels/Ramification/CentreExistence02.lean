import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.Main02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Values

namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X}

theorem ramification_lt_one_iff {K : Type} [Field K] (B : ValuationSubring K) (a : K) :
    B.valuation a < 1 ↔ a = 0 ∨ a⁻¹ ∉ B := by
  by_cases ha : a = 0
  · simp [ha]
  · have h0 : 0 < B.valuation a := by
      rw [zero_lt_iff]
      exact (Valuation.ne_zero_iff _).2 ha
    rw [← ValuationSubring.valuation_le_one_iff, Valuation.map_inv, inv_le_one₀ h0]
    simp [ha]

theorem ramification_lt_one_comap {K L : Type} [Field K] [Field L] (B : ValuationSubring L) (g : K →+* L) (r : K) :
    (B.comap g).valuation r < 1 ↔ B.valuation (g r) < 1 := by
  rw [ramification_lt_one_iff, ramification_lt_one_iff, ValuationSubring.mem_comap, map_inv₀, map_eq_zero]

theorem place_comap_fixedField_ne_top₆ (hI : In p) (T : Pre0 A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) :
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

def placeRestrictFixedField₂ (hI : In p) (T : Pre0 A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) : Place (Qb p) (T.M V) :=
  ⟨O.1.comap (algebraMap (T.M V) T.KK), fun c => ValuationSubring.mem_comap.2 (O.2.1 c), place_comap_fixedField_ne_top₆ hI T V O⟩

theorem exists_const_valuation_sub_lt_one₆ (hI : In p) (T : Pre0 A) (O : Place (Qb p) T.KK) {g : T.KK} (hg : g ∈ O.1) :
    ∃ c : Qb p, O.1.valuation (g - algebraMap (Qb p) T.KK c) < 1 := by
  obtain ⟨V', hV', hz⟩ := (hI.gal X A T ⊤ isOpen_univ).2.2.2.2.1 g
  have := (hI.gal X A T V' hV').1
  obtain ⟨c, hc⟩ := exists_value_thm (placeRestrictFixedField₂ hI T V' O) (g := (⟨g, hz⟩ : T.M V'))
    (ValuationSubring.mem_comap.2 hg)
  refine ⟨c, ?_⟩
  have := (ramification_lt_one_comap O.1 (algebraMap (T.M V') T.KK) _).1 hc
  rw [map_sub] at this
  exact this

theorem rm_existsCentre (hI : In p) : everyPlaceHasCentre p := by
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
  let y : Φ.J 0 → Qb p := fun j => if j = j0 then 1 else (exists_const_valuation_sub_lt_one₆ hI T O (hmem j)).choose
  refine ⟨y, j0, by simp [y], fun j => ?_⟩
  by_cases hj : j = j0
  · subst hj
    simp [y, div_self hf0]
  · simp only [y, if_neg hj]
    exact (exists_const_valuation_sub_lt_one₆ hI T O (hmem j)).choose_spec

end
end AbsoluteGrothendieck.LevelTower.Rm
