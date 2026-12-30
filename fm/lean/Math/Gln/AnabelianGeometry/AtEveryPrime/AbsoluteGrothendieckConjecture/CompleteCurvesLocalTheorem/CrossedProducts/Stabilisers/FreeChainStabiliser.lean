import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.FreeChainStabiliser
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Stabilisers.CongruentCosets


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem period_one_eq_zero₃_atEveryPrime (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : z.P x 1 = 0 := by
  have hs : z.β (z.P x 1) = (1 : z.G.De).1 x - x := by
    unfold PtAtEveryPrime.P GF.PP
    exact Classical.epsilon_spec (p := fun a => z.β a = (1 : z.G.De).1 x - x) ⟨0, by rw [sectionBlock_beta_zero_atEveryPrime]; simp⟩
  have h0 : z.β (z.P x 1) = 0 := by rw [hs]; simp
  obtain ⟨c, hc, hb⟩ := (hI.cl X M z).2.1
  have h1 := hb (z.P x 1)
  rw [h0, norm_zero] at h1
  have h2 : ‖z.P x 1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (z.P x 1)]) (norm_nonneg _)
  exact norm_eq_zero.mp h2

theorem pow_dvd_period_one_sub_zero₂_atEveryPrime (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (k : ℕ) (i' : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ z.P x 1 i' - (0 : M.B) i' := by
  rw [period_one_eq_zero₃_atEveryPrime hI]; simp

theorem exists_class_maps_over_element_atEveryPrime (hI : InAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (i : ℕ) (v : X.F) (hv : v ∈ Φ.V i) :
    ∃ T : ∀ l, Φ.I l → Φ.I l,
      (∀ l, i ≤ l → Function.Bijective (T l) ∧ (∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) ∧
        ∀ (x : Φ.I l) (y : Φ.J l → Φ.C 0), Φ.CrossedPointTendsTo l x y → Φ.CrossedPointTendsTo l (T l x) (Φ.nF l v y)) ∧
      (∀ x : Φ.I i, T i x = x) ∧
      ∀ x' : Φ.I (i + 1), Φ.CrossedCongruentAtLevel i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + (Φ.M i).ab v) := by
  obtain ⟨T, h1, h2⟩ := hPR X A Φ i v hv (fun _ => 1)
  have hh : ∀ x : Φ.I i, T i x = x ∧ ∀ x', Φ.par i x' = x →
      Φ.CrossedCongruentAtLevel i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + 0 + (Φ.M i).ab v) := by
    intro x
    refine h2 x 0 (Filter.Eventually.of_forall fun t => ⟨eqv_one_apply₂_atEveryPrime (Φ.zt t i) (Φ.rep i x t), fun i' => ?_⟩)
    exact pow_dvd_period_one_sub_zero₂_atEveryPrime hI (Φ.zt t i) (Φ.rep i x t) _ i'
  refine ⟨T, fun l hl => ⟨(h1 l hl).1, (h1 l hl).2.1, fun x y hx =>
    (h1 l hl).2.2 x y y hx (Filter.Eventually.of_forall fun t j => rfl)⟩, fun x => (hh x).1, fun x' => ?_⟩
  have := (hh (Φ.par i x')).2 x' rfl
  rwa [add_zero] at this

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

def ancestorFibreAtEveryPrime {m : ℕ} (y : Φ.J m → Φ.C 0) (j : ℕ) (hj : j ≤ m) (x : Φ.I m) : Finset (Φ.I m) :=
  Finset.univ.filter fun x'' => Φ.CrossedPointTendsTo m x'' y ∧ ancestorAtAtEveryPrime Φ x'' j hj = ancestorAtAtEveryPrime Φ x j hj

theorem pow_dvd_sub_of_crossedClassFromTower_atEveryPrime {l : ℕ} (w c : (Φ.M l).B) (a a' : (Φ.M l).B) (h : Φ.CrossedCongruentAtLevel l w (c + a)) (h' : Φ.CrossedCongruentAtLevel l w (c + a')) :
    ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣ a' i - a i := by
  intro i
  have h3 := dvd_sub (h i) (h' i)
  convert h3 using 1
  simp only [Pi.add_apply]; ring

theorem relIndex_le_card_ancestorFibre_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (y : Φ.J m → Φ.C 0) :
    ∀ e j (hj : j ≤ m), j + e = m → ∀ x : Φ.I m, Φ.CrossedPointTendsTo m x y →
      (Φ.V m).relIndex (levelStabiliser₂AtEveryPrime Φ hNL m y j) ≤ (ancestorFibreAtEveryPrime Φ y j hj x).card := by
  intro e
  induction e with
  | zero =>
    intro j hj he x hx
    obtain rfl : j = m := by simpa using he
    rw [Subgroup.relIndex_eq_one.mpr (levelStabiliser_le₂_atEveryPrime Φ hNL j y j)]
    exact Finset.card_pos.mpr ⟨x, by simp [ancestorFibreAtEveryPrime, hx]⟩
  | succ e ih =>
    intro j hj he x hx
    have hlt : j < m := by omega
    let TT : ∀ r : X.F, r ∈ Φ.V j → ∀ l, Φ.I l → Φ.I l := fun r hr => (exists_class_maps_over_element_atEveryPrime Φ hI hPR j r hr).choose
    have hTT := fun r hr => (exists_class_maps_over_element_atEveryPrime Φ hI hPR j r hr).choose_spec
    let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V j then ancestorFibreAtEveryPrime Φ y (j + 1) hlt (TT r hr m x) else ∅
    have hSr : ∀ r (hr : r ∈ Φ.V j), S r = ancestorFibreAtEveryPrime Φ y (j + 1) hlt (TT r hr m x) := fun r hr => dif_pos hr
    have hTa : ∀ r (hr : r ∈ Φ.V j) j' (hj' : j' ≤ m), j ≤ j' → ancestorAtAtEveryPrime Φ (TT r hr m x) j' hj' = TT r hr j' (ancestorAtAtEveryPrime Φ x j' hj') :=
      fun r hr j' hj' hjj => ancestorAt_map_comm_atEveryPrime Φ (TT r hr) (fun l hl => ((hTT r hr).1 l hl).2.1) x (m - j') j' (by omega) hjj hj'
    have key := relIndex_mul_le_card_of_disjoint_cosets (levelStabiliser₂AtEveryPrime Φ hNL m y (j + 1)) (levelStabiliser₂AtEveryPrime Φ hNL m y j) S (ancestorFibreAtEveryPrime Φ y j hj x)
      ((Φ.V m).relIndex (levelStabiliser₂AtEveryPrime Φ hNL m y (j + 1)))
      (fun r hr => by
        rw [hSr r hr.1]
        refine ih (j + 1) hlt (by omega) _ ?_
        have h1 : Φ.CrossedPointTendsTo m (TT r hr.1 m x) (Φ.nF m r y) := ((hTT r hr.1).1 m hlt.le).2.2 x y hx
        have h2 : Φ.nF m r y = y := hr.2
        exact Eq.mp (congrArg (fun w => Φ.CrossedPointTendsTo m (TT r hr.1 m x) w) h2) h1)
      (fun r hr x'' hx'' => by
        rw [hSr r hr.1] at hx''
        simp only [ancestorFibreAtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx'' ⊢
        refine ⟨hx''.1, ?_⟩
        rw [ancestorAt_of_lt_atEveryPrime Φ x'' j hlt, hx''.2, ← ancestorAt_of_lt_atEveryPrime Φ _ j hlt, hTa r hr.1 j hj le_rfl]
        exact (hTT r hr.1).2.1 _)
      (fun r hr r' hr' x'' h1 h2 => by
        rw [hSr r hr.1] at h1
        rw [hSr r' hr'.1] at h2
        simp only [ancestorFibreAtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have he : TT r hr.1 (j + 1) (ancestorAtAtEveryPrime Φ x (j + 1) hlt) = TT r' hr'.1 (j + 1) (ancestorAtAtEveryPrime Φ x (j + 1) hlt) := by
          rw [← hTa r hr.1 (j + 1) hlt (by omega), ← hTa r' hr'.1 (j + 1) hlt (by omega), ← h1.2, h2.2]
        have c1 : Φ.CrossedCongruentAtLevel j (Φ.clu j (TT r hr.1 (j + 1) (ancestorAtAtEveryPrime Φ x (j + 1) hlt)))
            (Φ.clu j (ancestorAtAtEveryPrime Φ x (j + 1) hlt) + (Φ.M j).ab r) := (hTT r hr.1).2.2 (ancestorAtAtEveryPrime Φ x (j + 1) hlt)
        have c2 : Φ.CrossedCongruentAtLevel j (Φ.clu j (TT r' hr'.1 (j + 1) (ancestorAtAtEveryPrime Φ x (j + 1) hlt)))
            (Φ.clu j (ancestorAtAtEveryPrime Φ x (j + 1) hlt) + (Φ.M j).ab r') := (hTT r' hr'.1).2.2 (ancestorAtAtEveryPrime Φ x (j + 1) hlt)
        rw [he] at c1
        have h3 := inv_mul_mem_succ_of_ab_congruent_atEveryPrime Φ j r r' hr.1 hr'.1 (pow_dvd_sub_of_crossedClassFromTower_atEveryPrime Φ _ _ _ _ c1 c2)
        exact ⟨h3, ((levelStabiliser₂AtEveryPrime Φ hNL m y j).mul_mem ((levelStabiliser₂AtEveryPrime Φ hNL m y j).inv_mem hr) hr').2⟩)
    have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_levelStabiliser₂_atEveryPrime Φ hNL hlt y) (levelStabiliser_succ_le₂_atEveryPrime Φ hNL m y j)
    rw [← hm, mul_comm]
    exact key

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem normalised_point_unique₂_atEveryPrime (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {m : ℕ} (a : Φ.J 0) (x : Φ.I m) (y y' : Φ.J m → Φ.C 0)
    (h : Φ.CrossedPointTendsTo m x y) (h1 : y (Φ.ι0 m a) = 1) (h' : Φ.CrossedPointTendsTo m x y') (h1' : y' (Φ.ι0 m a) = 1) : y' = y :=
  (((hB0 X A Φ).1 m x).2.2.1 a y h h1).2.2.1 y' h' h1'

def orbitClasses₄AtEveryPrime (l m : ℕ) (y : Φ.J m → Φ.C 0) : Finset (Φ.I m) :=
  Finset.univ.filter fun x => ∃ v ∈ Φ.V l, Φ.CrossedPointTendsTo m x (Φ.nF m v y)

theorem relIndex_le_card_orbitClasses₄_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {l m : ℕ} (hl : l ≤ m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) (x0 : Φ.I m) (hx0 : Φ.CrossedPointTendsTo m x0 y) :
    (Φ.V m).relIndex (Φ.V l) ≤ (orbitClasses₄AtEveryPrime Φ l m y).card := by
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.CrossedPointTendsTo m x y
  have hF : (Φ.V m).relIndex (levelStabiliser₂AtEveryPrime Φ hNL m y l) ≤ F.card :=
    (relIndex_le_card_ancestorFibre_atEveryPrime Φ hI hNL hPR y (m - l) l hl (by omega) x0 hx0).trans
      (Finset.card_le_card fun x hx => by
        simp only [ancestorFibreAtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [F, hx.1])
  let TT : ∀ r : X.F, r ∈ Φ.V l → ∀ l', Φ.I l' → Φ.I l' := fun r hr => (exists_class_maps_over_element_atEveryPrime Φ hI hPR l r hr).choose
  have hTT := fun r hr => (exists_class_maps_over_element_atEveryPrime Φ hI hPR l r hr).choose_spec
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V l then F.image (TT r hr m) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V l), S r = F.image (TT r hr m) := fun r hr => dif_pos hr
  have hAt : ∀ r (hr : r ∈ Φ.V l) x, x ∈ S r → Φ.CrossedPointTendsTo m x (Φ.nF m r y) := by
    intro r hr x hx
    rw [hSr r hr, Finset.mem_image] at hx
    obtain ⟨x1, hx1, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact ((hTT r hr).1 m hl).2.2 x1 y hx1
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelSubgroup_le_zero₄_atEveryPrime Φ hNL l hr
  have key := relIndex_mul_le_card_of_disjoint_cosets (levelStabiliser₂AtEveryPrime Φ hNL m y l) (Φ.V l) S (orbitClasses₄AtEveryPrime Φ l m y) ((Φ.V m).relIndex (levelStabiliser₂AtEveryPrime Φ hNL m y l))
    (fun r hr => by
      rw [hSr r hr, Finset.card_image_of_injective _ ((hTT r hr).1 m hl).1.1]
      exact hF)
    (fun r hr x hx => by
      simp only [orbitClasses₄AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, hAt r hr x hx⟩)
    (fun r hr r' hr' x h1 h2 => by
      have e1 := hAt r hr x h1
      have e2 := hAt r' hr' x h2
      have hn : ∀ r, r ∈ Φ.V l → Φ.nF m r y (Φ.ι0 m a) = 1 := fun r hr => by
        rw [levelAction_apply_base_index_atEveryPrime Φ hNL m r (hV0 r hr) y a, hy1]
      have he := normalised_point_unique₂_atEveryPrime Φ hB0 a x _ _ e1 (hn r hr) e2 (hn r' hr')
      refine ⟨mul_mem (inv_mem hr) hr', ?_⟩
      rw [levelAction_mul₃_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 r hr)) (hV0 r' hr'), he]
      exact levelAction_inv_of_eq₂_atEveryPrime Φ hNL m r (hV0 r hr) y _ rfl)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_le_levelStabiliser₂_atEveryPrime Φ hNL hl y) (levelStabiliser_le₂_atEveryPrime Φ hNL m y l)
  rw [← hm, mul_comm]
  exact key

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem card_classes_lt_rank_atEveryPrime (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (m : ℕ) : Φ.n m + 1 ≤ (Φ.M m).R := by
  have hs := (hB0 X A Φ).2.1 m
  have h1 : ∑ _x : Φ.I m, 1 ≤ ∑ x, Φ.m m x :=
    Finset.sum_le_sum fun x _ => ((hB0 X A Φ).1 m x).2.2.2.1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

theorem rank_sub_one_eq_relIndex_mul₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {l m : ℕ} (hl : l ≤ m) :
    (Φ.M m).R - 1 = (Φ.V m).relIndex (Φ.V l) * ((Φ.M l).R - 1) ∧ (Φ.V m).relIndex (Φ.V l) ≠ 0 := by
  have hm := (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl' := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (levelSubgroup_antitone₃_atEveryPrime Φ hNL hl) (levelSubgroup_le_zero₄_atEveryPrime Φ hNL l)
  have hpos : 0 < (Φ.V m).relIndex (Φ.V 0) :=
    lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos _) hp
  refine ⟨?_, fun h0 => ?_⟩
  · change (Φ.toScAtEveryPrime.M m).R - 1 = _
    rw [hm, hl', ← mul_assoc]
    exact congrArg (· * _) hmul.symm
  · rw [← hmul, h0, zero_mul] at hpos; exact lt_irrefl _ hpos

theorem card_point_orbits_lt_rank₂_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (a : Φ.J 0) (l m : ℕ)
    (hlm : l ≤ m) (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0) (hf : ∀ i, f i ∈ Φ.CrossedVisiblePointLimits a m)
    (hd : ∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) : n < (Φ.M l).R := by
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelSubgroup_le_zero₄_atEveryPrime Φ hNL l hr
  have hn1 : ∀ i, ∀ r, r ∈ Φ.V l → Φ.nF m r (f i) (Φ.ι0 m a) = 1 := fun i r hr => by
    rw [levelAction_apply_base_index_atEveryPrime Φ hNL m r (hV0 r hr) _ a, (hf i).1]
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun i => orbitClasses₄AtEveryPrime Φ l m (f i) := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [orbitClasses₄AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, hv, e1⟩ := hx
    obtain ⟨w, hw, e2⟩ := hx'
    have he := normalised_point_unique₂_atEveryPrime Φ hB0 a x _ _ e1 (hn1 i v hv) e2 (hn1 j w hw)
    apply hne
    refine hd i j (w⁻¹ * v) (mul_mem (inv_mem hw) hv) ?_
    rw [levelAction_mul₃_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 w hw)) (hV0 v hv), ← he]
    exact (levelAction_inv_of_eq₂_atEveryPrime Φ hNL m w (hV0 w hw) _ _ rfl).symm
  have hsum : n * (Φ.V m).relIndex (Φ.V l) ≤ Φ.n m := by
    calc n * (Φ.V m).relIndex (Φ.V l) = ∑ _i : Fin n, (Φ.V m).relIndex (Φ.V l) := by simp
      _ ≤ ∑ i : Fin n, (orbitClasses₄AtEveryPrime Φ l m (f i)).card := Finset.sum_le_sum fun i _ => by
          obtain ⟨x0, -, hx0⟩ := (hf i).2
          exact relIndex_le_card_orbitClasses₄_atEveryPrime Φ hI hNL hPR hB0 hlm a (f i) (hf i).1 x0 hx0
      _ = (Finset.univ.biUnion fun i => orbitClasses₄AtEveryPrime Φ l m (f i)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Φ.I m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Φ.n m := by simp
  have hR := rank_sub_one_eq_relIndex_mul₂_atEveryPrime Φ hNL hlm
  have hI1 := card_classes_lt_rank_atEveryPrime Φ hB0 m
  have hl1 := card_classes_lt_rank_atEveryPrime Φ hB0 l
  have h2 : n * (Φ.V m).relIndex (Φ.V l) ≤ (Φ.V m).relIndex (Φ.V l) * ((Φ.M l).R - 1) := by
    rw [← hR.1]; omega
  rw [mul_comm] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hR.2)
  omega

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
open Classical Pointwise
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem levelAction_succ_restrict₂_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J (m + 1) → Φ.C 0) (j : Φ.J m) :
    Φ.nF (m + 1) v y ((Φ.s m).ι j) = Φ.nF m v (fun j' => y ((Φ.s m).ι j')) j := by
  have he : AbsoluteGrothendieck.SurfaceGroupCrossedProduct.ClosedSurfaceTowers.CrossedProductTowers.CrossedProductAtEveryPrime.inl v ∈ Φ.E0 := ((hNL X A Φ.toScAtEveryPrime m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toScAtEveryPrime m).2.2.1 _ he).2.2.2 y j

theorem chains_eventually_in_distinct_orbits_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (l : ℕ) (y y' : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y)
    (hy' : Φ.Chain a y') (h : ∀ v ∈ Φ.V l, (∀ m, y' m = Φ.nF m v (y m)) → False) :
    ∃ M, ∀ m, M ≤ m → ∀ v ∈ Φ.V l, y' m = Φ.nF m v (y m) → False := by
  let S : ℕ → Set X.F := fun m => {v | v ∈ Φ.V l ∧ y' m = Φ.nF m v (y m)}
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelSubgroup_le_zero₄_atEveryPrime Φ hNL l hr
  have hdec : ∀ m, S (m + 1) ⊆ S m := by
    intro m v hv
    refine ⟨hv.1, funext fun j => ?_⟩
    rw [← (hy' m).2 j, hv.2, levelAction_succ_restrict₂_atEveryPrime Φ hNL m v (hV0 v hv.1)]
    congr 1
    funext j'
    exact (hy m).2 j'
  have hdec' : ∀ M d, S (M + d) ⊆ S M := by
    intro M d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hdec (M + d)).trans ih
  have hVl : IsClosed (Φ.V l : Set X.F) :=
    Subgroup.isClosed_of_isOpen _ (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1
  have hcl : ∀ k, IsClosed (S (l + k)) := by
    intro k
    refine chainCount_closed (Φ.V l) (Φ.V (l + k)) hVl (hNL X A Φ.toScAtEveryPrime (l + k)).2.2.2.2.2.2.2.1 (S (l + k))
      (fun v hv => hv.1) ?_
    intro v hv w hw
    have hw0 : w ∈ Φ.V 0 := levelSubgroup_le_zero₄_atEveryPrime Φ hNL (l + k) hw
    have hwl : w ∈ Φ.V l := levelSubgroup_add_le₂_atEveryPrime Φ hNL k l hw
    simp only [S, Set.mem_ofPred_eq]
    rw [levelAction_mul₃_atEveryPrime Φ hNL (l + k) v w (hV0 v hv) hw0, levelAction_eq_self_of_mem₂_atEveryPrime Φ hNL (l + k) w hw]
    exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨mul_mem hv hwl, h.2⟩⟩
  by_contra hne
  have hne2 : ∀ M, ∃ m, M ≤ m ∧ ∃ v ∈ Φ.V l, y' m = Φ.nF m v (y m) := by
    intro M
    by_contra h2
    exact hne ⟨M, fun m hm v hv he => h2 ⟨m, hm, v, hv, he⟩⟩
  have hne' : ∀ m, (S m).Nonempty := by
    intro m
    obtain ⟨m', hm', v, hv, he⟩ := hne2 m
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact ⟨v, hdec' m d ⟨hv, he⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun k => S (l + k))
    (fun k => hdec (l + k)) (fun k => hne' (l + k)) ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  refine h v (hv 0).1 fun m => ?_
  have h1 := hv m
  rw [add_comm] at h1
  exact (hdec' m l h1).2

theorem card_chain_orbits_lt_rank₂_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (a : Φ.J 0) (l n : ℕ)
    (f : Fin n → ∀ m, Φ.J m → Φ.C 0) (hf : ∀ i, Φ.Chain a (f i))
    (hd : ∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) : n < (Φ.M l).R := by
  have hM : ∀ i j, i ≠ j → ∃ M, ∀ m, M ≤ m → ∀ v ∈ Φ.V l, f j m = Φ.nF m v (f i m) → False :=
    fun i j hij => chains_eventually_in_distinct_orbits_atEveryPrime Φ hNL a l (f i) (f j) (hf i) (hf j) fun v hv hall => hij (hd i j v hv hall)
  let M : Fin n → Fin n → ℕ := fun i j => if h : i = j then 0 else (hM i j h).choose
  let m := l + ∑ i, ∑ j, M i j
  have hle : ∀ i j, M i j ≤ m := fun i j =>
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (M i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Nat.zero_le (∑ j, M i j)) (Finset.mem_univ i))).trans (Nat.le_add_left _ _)
  refine card_point_orbits_lt_rank₂_atEveryPrime Φ hI hNL hPR hB0 a l m (Nat.le_add_right _ _) n (fun i => f i m) (fun i => ((hf i) m).1) ?_
  intro i j v hv he
  by_contra hij
  have h1 := (hM i j hij).choose_spec m (by have := hle i j; simp only [M, dif_neg hij] at this; exact this) v hv he
  exact h1

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X.toBaseAtEveryPrime} (Φ : FamAtEveryPrime A)

theorem eq_ancestorAt_of_ancestor_atEveryPrime {m : ℕ} (x : Φ.I m) {l : ℕ} {x' : Φ.I l} (h : Φ.IsCrossedAncestor x l x') : ∃ hl : l ≤ m, x' = ancestorAtAtEveryPrime Φ x l hl := by
  induction h with
  | refl => exact ⟨le_rfl, (ancestorAt_self_atEveryPrime Φ x _).symm⟩
  | step l x'' _ ih =>
    obtain ⟨hl, rfl⟩ := ih
    refine ⟨by omega, ?_⟩
    rw [ancestorAt_of_lt_atEveryPrime Φ x l (by omega)]

theorem relIndex_mul_card_le_card_orbitClasses₄_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {l m : ℕ} (hl : l ≤ m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) :
    (levelStabiliser₂AtEveryPrime Φ hNL m y l).relIndex (Φ.V l) * (Finset.univ.filter fun x => Φ.CrossedPointTendsTo m x y).card ≤
      (orbitClasses₄AtEveryPrime Φ l m y).card := by
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.CrossedPointTendsTo m x y
  let TT : ∀ r : X.F, r ∈ Φ.V l → ∀ l', Φ.I l' → Φ.I l' := fun r hr => (exists_class_maps_over_element_atEveryPrime Φ hI hPR l r hr).choose
  have hTT := fun r hr => (exists_class_maps_over_element_atEveryPrime Φ hI hPR l r hr).choose_spec
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V l then F.image (TT r hr m) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V l), S r = F.image (TT r hr m) := fun r hr => dif_pos hr
  have hAt : ∀ r (hr : r ∈ Φ.V l) x, x ∈ S r → Φ.CrossedPointTendsTo m x (Φ.nF m r y) := by
    intro r hr x hx
    rw [hSr r hr, Finset.mem_image] at hx
    obtain ⟨x1, hx1, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact ((hTT r hr).1 m hl).2.2 x1 y hx1
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelSubgroup_le_zero₄_atEveryPrime Φ hNL l hr
  exact relIndex_mul_le_card_of_disjoint_cosets (levelStabiliser₂AtEveryPrime Φ hNL m y l) (Φ.V l) S (orbitClasses₄AtEveryPrime Φ l m y) F.card
    (fun r hr => by rw [hSr r hr, Finset.card_image_of_injective _ ((hTT r hr).1 m hl).1.1])
    (fun r hr x hx => by
      simp only [orbitClasses₄AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, hAt r hr x hx⟩)
    (fun r hr r' hr' x h1 h2 => by
      have e1 := hAt r hr x h1
      have e2 := hAt r' hr' x h2
      have hn : ∀ r, r ∈ Φ.V l → Φ.nF m r y (Φ.ι0 m a) = 1 := fun r hr => by
        rw [levelAction_apply_base_index_atEveryPrime Φ hNL m r (hV0 r hr) y a, hy1]
      have he := normalised_point_unique₂_atEveryPrime Φ hB0 a x _ _ e1 (hn r hr) e2 (hn r' hr')
      refine ⟨mul_mem (inv_mem hr) hr', ?_⟩
      rw [levelAction_mul₃_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 r hr)) (hV0 r' hr'), he]
      exact levelAction_inv_of_eq₂_atEveryPrime Φ hNL m r (hV0 r hr) y _ rfl)

theorem isClosed_levelStabiliser₃_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {j m : ℕ} (hj : j ≤ m) (y : Φ.J m → Φ.C 0) :
    IsClosed (levelStabiliser₂AtEveryPrime Φ hNL m y j : Set X.F) := by
  refine chainCount_closed (Φ.V j) (Φ.V m) (Subgroup.isClosed_of_isOpen _ (hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.2.2.1)
    (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.1 _ (fun v hv => hv.1) ?_
  intro v hv w hw
  have hwj : w ∈ Φ.V j := levelSubgroup_antitone₃_atEveryPrime Φ hNL hj hw
  change (v * w ∈ Φ.V j ∧ Φ.nF m (v * w) y = y) ↔ (v ∈ Φ.V j ∧ Φ.nF m v y = y)
  rw [levelAction_mul₃_atEveryPrime Φ hNL m v w (levelSubgroup_le_zero₄_atEveryPrime Φ hNL j hv) (levelSubgroup_le_zero₄_atEveryPrime Φ hNL m hw), levelAction_eq_self_of_mem₂_atEveryPrime Φ hNL m w hw]
  exact ⟨fun h => ⟨hv, h.2⟩, fun h => ⟨mul_mem hv hwj, h.2⟩⟩

theorem levelStabiliser_eventually_le_of_free_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (y : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y) (hF : FreeAtEveryPrime Φ y)
    (l : ℕ) : ∃ m1, ∀ m, m1 ≤ m → levelStabiliser₂AtEveryPrime Φ hNL m (y m) 0 ≤ Φ.V l := by
  let D : ℕ → Set X.F := fun m => (levelStabiliser₂AtEveryPrime Φ hNL m (y m) 0 : Set X.F) ∩ (Φ.V l : Set X.F)ᶜ
  have hdec : ∀ m, D (m + 1) ⊆ D m := by
    intro m v hv
    refine ⟨⟨hv.1.1, funext fun j => ?_⟩, hv.2⟩
    have hym : y m = fun j => y (m + 1) ((Φ.s m).ι j) := funext fun j => ((hy m).2 j).symm
    rw [hym, ← levelAction_succ_restrict₂_atEveryPrime Φ hNL m v hv.1.1, hv.1.2]
  have hdec' : ∀ M d, D (M + d) ⊆ D M := by
    intro M d
    induction d with
    | zero => exact le_rfl
    | succ d ih => exact (hdec (M + d)).trans ih
  have hcl : ∀ m, IsClosed (D m) := fun m =>
    (isClosed_levelStabiliser₃_atEveryPrime Φ hNL (Nat.zero_le m) (y m)).inter
      (Subgroup.isOpen_of_mem_nhds _ ((hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.1.mem_nhds (Φ.V l).one_mem)).isClosed_compl
  by_contra hne
  have hne' : ∀ m, (D m).Nonempty := by
    intro m
    by_contra h0
    apply hne
    refine ⟨m, fun m' hm' v hv => ?_⟩
    by_contra hvl
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm'
    exact h0 ⟨v, hdec' m d ⟨hv, hvl⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed D hdec hne'
    ((hcl 0).isCompact) hcl
  rw [Set.mem_iInter] at hv
  have h1 : v = 1 := hF v (hv 0).1.1 fun m => (hv m).1.2
  exact (hv 0).2 (h1 ▸ (Φ.V l).one_mem)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cn

end
