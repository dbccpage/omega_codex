import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.TowerPoints.FixedPlace02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02


namespace AbsoluteGrothendieck.LevelTower.Tw
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem tw_fix_fin_atEveryPrime (T : Pre0AtEveryPrime A) (S : Set T.KK) (hS : S.Finite) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N → glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ U → ∀ z ∈ S, T.act e z = z := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, ⊤, by simp, by simp, fun _ _ _ z hz => hz.elim⟩
  | @insert z S _ _ ih =>
    obtain ⟨N, U, hN, hU, h⟩ := ih
    obtain ⟨N', U', hN', hU', h'⟩ := T.cont z
    refine ⟨N ⊓ N', U ⊓ U', hN.inter hN', hU.inter hU', fun e h1 h2 w hw => ?_⟩
    rcases hw with rfl | hw
    · exact h' e h1.2 h2.2
    · exact h e h1.1 h2.1 w hw

theorem tw_fix_place_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) (O : Place (Qb p) T.KK) :
    ∃ (N : Subgroup X.F) (U : Subgroup (padicAbsGaloisGroup p)), IsOpen (N : Set X.F) ∧ IsOpen (U : Set (padicAbsGaloisGroup p)) ∧
      ∀ e : T.E, (e : ArithSemidirectProduct₂AtEveryPrime A).left ∈ N → glAtEveryPrime (e : ArithSemidirectProduct₂AtEveryPrime A) ∈ U → ∀ z ∈ T.M ⊤, z ∈ O.1 ↔ T.act e z ∈ O.1 := by
  classical
  have hg := hI.gal X A T ⊤ (by simp)
  have := hg.1
  obtain ⟨t, htM, ht0, htv, -⟩ := (hg.2.2.2.2.2.1 O).1
  have hs : t⁻¹ ∉ O.1 := fun h => by
    have h1 := (O.1.valuation_le_one_iff _).2 h
    rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 ht0))] at h1
    exact absurd htv (not_lt.2 h1)
  let t' : T.M ⊤ := ⟨t, htM⟩
  have ht' : t' ≠ 0 := fun h => ht0 (congrArg Subtype.val h)
  have hfin := AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂.geo_fin_small (k := Qb p) (G := T.M ⊤)
    (fun _ hp hirr => finite_liesOver_thm (F := T.M ⊤) hp hirr) (finite_liesOverInfty_thm (F := T.M ⊤)) t' ht'
  let sep : Place (Qb p) (T.M ⊤) → T.KK := fun b =>
    if h : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) then (h.choose : T.M ⊤) else 0
  obtain ⟨N, U, hN, hU, h⟩ := tw_fix_fin_atEveryPrime T (insert t (sep '' _)) ((hfin.image sep).insert t)
  refine ⟨N, U, hN, hU, fun e h1 h2 => ?_⟩
  have het : T.act e t = t := h e h1 h2 t (Or.inl rfl)
  let V : ValuationSubring (T.M ⊤) := O.1.comap ((T.act e).toRingHom.comp (algebraMap (T.M ⊤) T.KK))
  have hV : ∀ z : T.M ⊤, z ∈ V ↔ T.act e z ∈ O.1 := fun z => Iff.rfl
  have hVt : t'⁻¹ ∉ V := by
    rw [hV]
    change T.act e t⁻¹ ∉ O.1
    rw [map_inv₀, het]; exact hs
  let b : Place (Qb p) (T.M ⊤) := ⟨V, fun c => by
    rw [hV]
    change T.act e (algebraMap (Qb p) T.KK c) ∈ O.1
    rw [T.semi]; exact O.2.1 _, fun h => hVt (h ▸ trivial)⟩
  have hb : b.1.valuation t' < 1 := by
    refine not_le.1 fun h1 => hVt ((V.valuation_le_one_iff _).1 ?_)
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1
  by_contra hn
  have hex : ∃ z : T.M ⊤, ¬ ((z : T.KK) ∈ O.1 ↔ z ∈ b.1) := by
    by_contra hx
    exact hn fun z hz => not_not.1 fun h' => hx ⟨⟨z, hz⟩, h'⟩
  have h3 := h e h1 h2 (sep b) (Or.inr ⟨b, hb, rfl⟩)
  simp only [sep, dif_pos hex] at h3
  exact hex.choose_spec (by rw [show (hex.choose ∈ b.1) = (T.act e hex.choose ∈ O.1) from rfl, h3])

end

end AbsoluteGrothendieck.LevelTower.Tw
