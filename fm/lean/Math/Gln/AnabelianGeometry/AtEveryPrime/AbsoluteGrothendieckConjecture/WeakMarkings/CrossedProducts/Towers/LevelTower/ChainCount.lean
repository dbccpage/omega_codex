import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.ChainCount
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses


section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def ancestorAtLevel₃AtEveryPrime {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j ≤ m) : Φ.I j :=
  if h : j = m then Fin.cast (by rw [h]) x else Φ.par j (ancestorAtLevel₃AtEveryPrime x (j + 1) (by omega))
termination_by m - j

theorem ancestorAtLevel_self₃_atEveryPrime {m : ℕ} (x : Φ.I m) (h : m ≤ m) : ancestorAtLevel₃AtEveryPrime Φ x m h = x := by
  rw [ancestorAtLevel₃AtEveryPrime]; simp

theorem ancestorAtLevel_of_lt₂_atEveryPrime {m : ℕ} (x : Φ.I m) (j : ℕ) (hj : j < m) :
    ancestorAtLevel₃AtEveryPrime Φ x j hj.le = Φ.par j (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hj) := by
  rw [ancestorAtLevel₃AtEveryPrime]; simp [hj.ne]

theorem ancestorAtLevel_map₃_atEveryPrime {i m : ℕ} (T : ∀ l, Φ.I l → Φ.I l) (hT : ∀ l, i ≤ l → ∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x'))
    (x : Φ.I m) : ∀ e j, j + e = m → i ≤ j → ∀ hj : j ≤ m, ancestorAtLevel₃AtEveryPrime Φ (T m x) j hj = T j (ancestorAtLevel₃AtEveryPrime Φ x j hj) := by
  intro e
  induction e with
  | zero =>
    intro j hj _ h
    obtain rfl : j = m := by simpa using hj
    rw [ancestorAtLevel_self₃_atEveryPrime, ancestorAtLevel_self₃_atEveryPrime]
  | succ e ih =>
    intro j hj hi h
    have hlt : j < m := by omega
    rw [ancestorAtLevel_of_lt₂_atEveryPrime Φ _ j hlt, ancestorAtLevel_of_lt₂_atEveryPrime Φ _ j hlt, ih (j + 1) (by omega) (by omega) hlt, hT j hi]

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A) (hNL : LevelMatricesCocycleAtEveryPrime p)
include hNL

theorem levelGroup_le_zero_atEveryPrime (j : ℕ) : Φ.V j ≤ Φ.V 0 := (hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.2.1

theorem levelGroup_add_le_atEveryPrime : ∀ (e j : ℕ), Φ.V (j + e) ≤ Φ.V j := by
  intro e
  induction e with
  | zero => intro j; exact le_rfl
  | succ e ih => intro j; exact ((hNL X A Φ.toScAtEveryPrime (j + e)).2.2.2.2.2.1).trans (ih j)

theorem levelGroup_le_of_le_atEveryPrime {j m : ℕ} (h : j ≤ m) : Φ.V m ≤ Φ.V j := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h; exact levelGroup_add_le_atEveryPrime Φ hNL e j

theorem levelAction_eq_self_of_mem₃_atEveryPrime (m : ℕ) (v : X.F) (hv : v ∈ Φ.V m) (y : Φ.J m → Φ.C 0) : Φ.nF m v y = y := by
  have h2 := (hNL X A Φ.toScAtEveryPrime m).2.1 v hv
  change ((Φ.N m (CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl v)).map (Φ.z 0).G.io) *ᵥ y = y
  rw [h2, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem levelAction_mul₄_atEveryPrime (m : ℕ) (v v' : X.F) (hv : v ∈ Φ.V 0) (hv' : v' ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) :
    Φ.nF m (v * v') y = Φ.nF m v (Φ.nF m v' y) :=
  (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.1 v hv v' hv' y

theorem levelAction_one₄_atEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) : Φ.nF m 1 y = y :=
  (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.1 y

theorem levelAction_apply_baseIndex₂_atEveryPrime (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J m → Φ.C 0) (b : Φ.J 0) :
    Φ.nF m v y (Φ.ι0 m b) = y (Φ.ι0 m b) := by
  have he : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl v ∈ Φ.E0 := ((hNL X A Φ.toScAtEveryPrime m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toScAtEveryPrime m).2.2.1 _ he).2.2.1 y b

theorem levelAction_inv_atEveryPrime (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y y' : Φ.J m → Φ.C 0) (h : Φ.nF m v y = y') :
    Φ.nF m v⁻¹ y' = y := by
  rw [← h, ← levelAction_mul₄_atEveryPrime Φ hNL m _ _ (inv_mem hv) hv, inv_mul_cancel, levelAction_one₄_atEveryPrime Φ hNL]

def levelPointStabiliser₃AtEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : Subgroup X.F where
  carrier := {v | v ∈ Φ.V j ∧ Φ.nF m v y = y}
  one_mem' := ⟨(Φ.V j).one_mem, levelAction_one₄_atEveryPrime Φ hNL m y⟩
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [levelAction_mul₄_atEveryPrime Φ hNL m a b (levelGroup_le_zero_atEveryPrime Φ hNL j ha.1) (levelGroup_le_zero_atEveryPrime Φ hNL j hb.1), hb.2, ha.2]⟩
  inv_mem' := fun {a} ha => ⟨inv_mem ha.1, levelAction_inv_atEveryPrime Φ hNL m a (levelGroup_le_zero_atEveryPrime Φ hNL j ha.1) y y ha.2⟩

theorem mem_levelPointStabiliser₃_atEveryPrime {m : ℕ} {y : Φ.J m → Φ.C 0} {j : ℕ} {v : X.F} :
    v ∈ levelPointStabiliser₃AtEveryPrime Φ hNL m y j ↔ v ∈ Φ.V j ∧ Φ.nF m v y = y := Iff.rfl

theorem levelPointStabiliser_le₃_atEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) : levelPointStabiliser₃AtEveryPrime Φ hNL m y j ≤ Φ.V j := fun _ h => h.1

theorem levelPointStabiliser_succ_le₃_atEveryPrime (m : ℕ) (y : Φ.J m → Φ.C 0) (j : ℕ) :
    levelPointStabiliser₃AtEveryPrime Φ hNL m y (j + 1) ≤ levelPointStabiliser₃AtEveryPrime Φ hNL m y j :=
  fun _ h => ⟨(hNL X A Φ.toScAtEveryPrime j).2.2.2.2.2.1 h.1, h.2⟩

theorem levelGroup_le_levelPointStabiliser_atEveryPrime {m j : ℕ} (h : j ≤ m) (y : Φ.J m → Φ.C 0) : Φ.V m ≤ levelPointStabiliser₃AtEveryPrime Φ hNL m y j :=
  fun v hv => ⟨levelGroup_le_of_le_atEveryPrime Φ hNL h hv, levelAction_eq_self_of_mem₃_atEveryPrime Φ hNL m v hv y⟩

omit hNL in
theorem isHom_abelianisation_coord_atEveryPrime (j : ℕ) (i : Fin (Φ.M j).h) : IsHom p (Φ.V j) fun y => (Φ.M j).ab y i := by
  obtain ⟨-, -, act, c, up, U, hP, -⟩ := (Φ.M j).ex
  exact hP.2.2.1 i

omit hNL in
theorem inv_mul_mem_levelGroup_succ_of_dvd_atEveryPrime (j : ℕ) (r r' : X.F) (hr : r ∈ Φ.V j) (hr' : r' ∈ Φ.V j)
    (h : ∀ i, (p : ℤ_[p]) ^ Φ.k j ∣ (Φ.M j).ab r' i - (Φ.M j).ab r i) : r⁻¹ * r' ∈ Φ.V (j + 1) := by
  refine ((Φ.s j).hV _).mpr ⟨mul_mem (inv_mem hr) hr', fun i => ?_⟩
  have hh := (isHom_abelianisation_coord_atEveryPrime Φ j i).2
  have h1 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r' i := hh _ (inv_mem hr) _ hr'
  have h2 : (Φ.M j).ab (r⁻¹ * r) i = (Φ.M j).ab r⁻¹ i + (Φ.M j).ab r i := hh _ (inv_mem hr) _ hr
  have h3 : (Φ.M j).ab (1 * 1) i = (Φ.M j).ab 1 i + (Φ.M j).ab 1 i := hh _ (one_mem _) _ (one_mem _)
  rw [inv_mul_cancel] at h2
  rw [one_mul] at h3
  have h4 : (Φ.M j).ab (r⁻¹ * r') i = (Φ.M j).ab r' i - (Φ.M j).ab r i := by
    rw [h1]; linear_combination -h2 - h3
  rw [h4]; exact h i

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem period_one_eq_zero₄_atEveryPrime (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) : z.P x 1 = 0 := by
  have hs : z.β (z.P x 1) = (1 : z.G.De).1 x - x := by
    unfold GaussPoint₂AtEveryPrime.P GF.PP
    exact Classical.epsilon_spec (p := fun a => z.β a = (1 : z.G.De).1 x - x) ⟨0, by rw [point_beta_zero₆_atEveryPrime]; simp⟩
  have h0 : z.β (z.P x 1) = 0 := by rw [hs]; simp
  obtain ⟨c, hc, hb⟩ := (hI.cl X M z).2.1
  have h1 := hb (z.P x 1)
  rw [h0, norm_zero] at h1
  have h2 : ‖z.P x 1‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (z.P x 1)]) (norm_nonneg _)
  exact norm_eq_zero.mp h2

theorem pow_dvd_period_one_sub_zero₃_atEveryPrime (hI : InAtEveryPrime p) {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (x : z.G.CC) (k : ℕ) (i' : Fin M.h) :
    (p : ℤ_[p]) ^ k ∣ z.P x 1 i' - (0 : M.B) i' := by
  rw [period_one_eq_zero₄_atEveryPrime hI]; simp

theorem exists_class_maps_over_levelGroup_atEveryPrime (hI : InAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (i : ℕ) (v : X.F) (hv : v ∈ Φ.V i) :
    ∃ T : ∀ l, Φ.I l → Φ.I l,
      (∀ l, i ≤ l → Function.Bijective (T l) ∧ (∀ x', Φ.par l (T (l + 1) x') = T l (Φ.par l x')) ∧
        ∀ (x : Φ.I l) (y : Φ.J l → Φ.C 0), Φ.PointTendsTo₅ l x y → Φ.PointTendsTo₅ l (T l x) (Φ.nF l v y)) ∧
      (∀ x : Φ.I i, T i x = x) ∧
      ∀ x' : Φ.I (i + 1), Φ.CongruentAtLevel₂ i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + (Φ.M i).ab v) := by
  obtain ⟨T, h1, h2⟩ := hPR X A Φ i v hv (fun _ => 1)
  have hh : ∀ x : Φ.I i, T i x = x ∧ ∀ x', Φ.par i x' = x →
      Φ.CongruentAtLevel₂ i (Φ.clu i (T (i + 1) x')) (Φ.clu i x' + 0 + (Φ.M i).ab v) := by
    intro x
    refine h2 x 0 (Filter.Eventually.of_forall fun t => ⟨eqv_one_apply₄_atEveryPrime (Φ.zt t i) (Φ.rep i x t), fun i' => ?_⟩)
    exact pow_dvd_period_one_sub_zero₃_atEveryPrime hI (Φ.zt t i) (Φ.rep i x t) _ i'
  refine ⟨T, fun l hl => ⟨(h1 l hl).1, (h1 l hl).2.1, fun x y hx =>
    (h1 l hl).2.2 x y y hx (Filter.Eventually.of_forall fun t j => rfl)⟩, fun x => (hh x).1, fun x' => ?_⟩
  have := (hh (Φ.par i x')).2 x' rfl
  rwa [add_zero] at this

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

def sameAncestorClasses₄AtEveryPrime {m : ℕ} (y : Φ.J m → Φ.C 0) (j : ℕ) (hj : j ≤ m) (x : Φ.I m) : Finset (Φ.I m) :=
  Finset.univ.filter fun x'' => Φ.PointTendsTo₅ m x'' y ∧ ancestorAtLevel₃AtEveryPrime Φ x'' j hj = ancestorAtLevel₃AtEveryPrime Φ x j hj

theorem pow_dvd_sub_of_classFromTower₄_atEveryPrime {l : ℕ} (w c : (Φ.M l).B) (a a' : (Φ.M l).B) (h : Φ.CongruentAtLevel₂ l w (c + a)) (h' : Φ.CongruentAtLevel₂ l w (c + a')) :
    ∀ i, (p : ℤ_[p]) ^ Φ.k l ∣ a' i - a i := by
  intro i
  have h3 := dvd_sub (h i) (h' i)
  convert h3 using 1
  simp only [Pi.add_apply]; ring

theorem relIndex_le_card_sameAncestorClasses₃_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) {m : ℕ} (y : Φ.J m → Φ.C 0) :
    ∀ e j (hj : j ≤ m), j + e = m → ∀ x : Φ.I m, Φ.PointTendsTo₅ m x y →
      (Φ.V m).relIndex (levelPointStabiliser₃AtEveryPrime Φ hNL m y j) ≤ (sameAncestorClasses₄AtEveryPrime Φ y j hj x).card := by
  intro e
  induction e with
  | zero =>
    intro j hj he x hx
    obtain rfl : j = m := by simpa using he
    rw [Subgroup.relIndex_eq_one.mpr (levelPointStabiliser_le₃_atEveryPrime Φ hNL j y j)]
    exact Finset.card_pos.mpr ⟨x, by simp [sameAncestorClasses₄AtEveryPrime, hx]⟩
  | succ e ih =>
    intro j hj he x hx
    have hlt : j < m := by omega
    let TT : ∀ r : X.F, r ∈ Φ.V j → ∀ l, Φ.I l → Φ.I l := fun r hr => (exists_class_maps_over_levelGroup_atEveryPrime Φ hI hPR j r hr).choose
    have hTT := fun r hr => (exists_class_maps_over_levelGroup_atEveryPrime Φ hI hPR j r hr).choose_spec
    let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V j then sameAncestorClasses₄AtEveryPrime Φ y (j + 1) hlt (TT r hr m x) else ∅
    have hSr : ∀ r (hr : r ∈ Φ.V j), S r = sameAncestorClasses₄AtEveryPrime Φ y (j + 1) hlt (TT r hr m x) := fun r hr => dif_pos hr
    have hTa : ∀ r (hr : r ∈ Φ.V j) j' (hj' : j' ≤ m), j ≤ j' → ancestorAtLevel₃AtEveryPrime Φ (TT r hr m x) j' hj' = TT r hr j' (ancestorAtLevel₃AtEveryPrime Φ x j' hj') :=
      fun r hr j' hj' hjj => ancestorAtLevel_map₃_atEveryPrime Φ (TT r hr) (fun l hl => ((hTT r hr).1 l hl).2.1) x (m - j') j' (by omega) hjj hj'
    have key := relIndex_mul_le_card_of_disjoint_cosets (levelPointStabiliser₃AtEveryPrime Φ hNL m y (j + 1)) (levelPointStabiliser₃AtEveryPrime Φ hNL m y j) S (sameAncestorClasses₄AtEveryPrime Φ y j hj x)
      ((Φ.V m).relIndex (levelPointStabiliser₃AtEveryPrime Φ hNL m y (j + 1)))
      (fun r hr => by
        rw [hSr r hr.1]
        refine ih (j + 1) hlt (by omega) _ ?_
        have h1 : Φ.PointTendsTo₅ m (TT r hr.1 m x) (Φ.nF m r y) := ((hTT r hr.1).1 m hlt.le).2.2 x y hx
        have h2 : Φ.nF m r y = y := hr.2
        exact Eq.mp (congrArg (fun w => Φ.PointTendsTo₅ m (TT r hr.1 m x) w) h2) h1)
      (fun r hr x'' hx'' => by
        rw [hSr r hr.1] at hx''
        simp only [sameAncestorClasses₄AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx'' ⊢
        refine ⟨hx''.1, ?_⟩
        rw [ancestorAtLevel_of_lt₂_atEveryPrime Φ x'' j hlt, hx''.2, ← ancestorAtLevel_of_lt₂_atEveryPrime Φ _ j hlt, hTa r hr.1 j hj le_rfl]
        exact (hTT r hr.1).2.1 _)
      (fun r hr r' hr' x'' h1 h2 => by
        rw [hSr r hr.1] at h1
        rw [hSr r' hr'.1] at h2
        simp only [sameAncestorClasses₄AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        have he : TT r hr.1 (j + 1) (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt) = TT r' hr'.1 (j + 1) (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt) := by
          rw [← hTa r hr.1 (j + 1) hlt (by omega), ← hTa r' hr'.1 (j + 1) hlt (by omega), ← h1.2, h2.2]
        have c1 : Φ.CongruentAtLevel₂ j (Φ.clu j (TT r hr.1 (j + 1) (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt)))
            (Φ.clu j (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt) + (Φ.M j).ab r) := (hTT r hr.1).2.2 (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt)
        have c2 : Φ.CongruentAtLevel₂ j (Φ.clu j (TT r' hr'.1 (j + 1) (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt)))
            (Φ.clu j (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt) + (Φ.M j).ab r') := (hTT r' hr'.1).2.2 (ancestorAtLevel₃AtEveryPrime Φ x (j + 1) hlt)
        rw [he] at c1
        have h3 := inv_mul_mem_levelGroup_succ_of_dvd_atEveryPrime Φ j r r' hr.1 hr'.1 (pow_dvd_sub_of_classFromTower₄_atEveryPrime Φ _ _ _ _ c1 c2)
        exact ⟨h3, ((levelPointStabiliser₃AtEveryPrime Φ hNL m y j).mul_mem ((levelPointStabiliser₃AtEveryPrime Φ hNL m y j).inv_mem hr) hr').2⟩)
    have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelGroup_le_levelPointStabiliser_atEveryPrime Φ hNL hlt y) (levelPointStabiliser_succ_le₃_atEveryPrime Φ hNL m y j)
    rw [← hm, mul_comm]
    exact key

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem normalised_point_unique₄_atEveryPrime (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {m : ℕ} (a : Φ.J 0) (x : Φ.I m) (y y' : Φ.J m → Φ.C 0)
    (h : Φ.PointTendsTo₅ m x y) (h1 : y (Φ.ι0 m a) = 1) (h' : Φ.PointTendsTo₅ m x y') (h1' : y' (Φ.ι0 m a) = 1) : y' = y :=
  (((hB0 X A Φ).1 m x).2.2.1 a y h h1).2.2.1 y' h' h1'

def orbitClasses₆AtEveryPrime (l m : ℕ) (y : Φ.J m → Φ.C 0) : Finset (Φ.I m) :=
  Finset.univ.filter fun x => ∃ v ∈ Φ.V l, Φ.PointTendsTo₅ m x (Φ.nF m v y)

theorem relIndex_le_card_orbitClasses₆_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) {l m : ℕ} (hl : l ≤ m)
    (a : Φ.J 0) (y : Φ.J m → Φ.C 0) (hy1 : y (Φ.ι0 m a) = 1) (x0 : Φ.I m) (hx0 : Φ.PointTendsTo₅ m x0 y) :
    (Φ.V m).relIndex (Φ.V l) ≤ (orbitClasses₆AtEveryPrime Φ l m y).card := by
  let F : Finset (Φ.I m) := Finset.univ.filter fun x => Φ.PointTendsTo₅ m x y
  have hF : (Φ.V m).relIndex (levelPointStabiliser₃AtEveryPrime Φ hNL m y l) ≤ F.card :=
    (relIndex_le_card_sameAncestorClasses₃_atEveryPrime Φ hI hNL hPR y (m - l) l hl (by omega) x0 hx0).trans
      (Finset.card_le_card fun x hx => by
        simp only [sameAncestorClasses₄AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp [F, hx.1])
  let TT : ∀ r : X.F, r ∈ Φ.V l → ∀ l', Φ.I l' → Φ.I l' := fun r hr => (exists_class_maps_over_levelGroup_atEveryPrime Φ hI hPR l r hr).choose
  have hTT := fun r hr => (exists_class_maps_over_levelGroup_atEveryPrime Φ hI hPR l r hr).choose_spec
  let S : X.F → Finset (Φ.I m) := fun r => if hr : r ∈ Φ.V l then F.image (TT r hr m) else ∅
  have hSr : ∀ r (hr : r ∈ Φ.V l), S r = F.image (TT r hr m) := fun r hr => dif_pos hr
  have hAt : ∀ r (hr : r ∈ Φ.V l) x, x ∈ S r → Φ.PointTendsTo₅ m x (Φ.nF m r y) := by
    intro r hr x hx
    rw [hSr r hr, Finset.mem_image] at hx
    obtain ⟨x1, hx1, rfl⟩ := hx
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    exact ((hTT r hr).1 m hl).2.2 x1 y hx1
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelGroup_le_zero_atEveryPrime Φ hNL l hr
  have key := relIndex_mul_le_card_of_disjoint_cosets (levelPointStabiliser₃AtEveryPrime Φ hNL m y l) (Φ.V l) S (orbitClasses₆AtEveryPrime Φ l m y) ((Φ.V m).relIndex (levelPointStabiliser₃AtEveryPrime Φ hNL m y l))
    (fun r hr => by
      rw [hSr r hr, Finset.card_image_of_injective _ ((hTT r hr).1 m hl).1.1]
      exact hF)
    (fun r hr x hx => by
      simp only [orbitClasses₆AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨r, hr, hAt r hr x hx⟩)
    (fun r hr r' hr' x h1 h2 => by
      have e1 := hAt r hr x h1
      have e2 := hAt r' hr' x h2
      have hn : ∀ r, r ∈ Φ.V l → Φ.nF m r y (Φ.ι0 m a) = 1 := fun r hr => by
        rw [levelAction_apply_baseIndex₂_atEveryPrime Φ hNL m r (hV0 r hr) y a, hy1]
      have he := normalised_point_unique₄_atEveryPrime Φ hB0 a x _ _ e1 (hn r hr) e2 (hn r' hr')
      refine ⟨mul_mem (inv_mem hr) hr', ?_⟩
      rw [levelAction_mul₄_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 r hr)) (hV0 r' hr'), he]
      exact levelAction_inv_atEveryPrime Φ hNL m r (hV0 r hr) y _ rfl)
  have hm := Subgroup.relIndex_mul_relIndex _ _ _ (levelGroup_le_levelPointStabiliser_atEveryPrime Φ hNL hl y) (levelPointStabiliser_le₃_atEveryPrime Φ hNL m y l)
  rw [← hm, mul_comm]
  exact key

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem card_classes_lt_rank₃_atEveryPrime (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (m : ℕ) : Φ.n m + 1 ≤ (Φ.M m).R := by
  have hs := (hB0 X A Φ).2.1 m
  have h1 : ∑ _x : Φ.I m, 1 ≤ ∑ x, Φ.m m x :=
    Finset.sum_le_sum fun x _ => ((hB0 X A Φ).1 m x).2.2.2.1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
  omega

theorem rank_sub_one_eq_relIndex_mul₄_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) {l m : ℕ} (hl : l ≤ m) :
    (Φ.M m).R - 1 = (Φ.V m).relIndex (Φ.V l) * ((Φ.M l).R - 1) ∧ (Φ.V m).relIndex (Φ.V l) ≠ 0 := by
  have hm := (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hl' := (hNL X A Φ.toScAtEveryPrime l).2.2.2.2.2.2.2.2.2.2.2.2.1
  have hp := (hNL X A Φ.toScAtEveryPrime m).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmul := Subgroup.relIndex_mul_relIndex _ _ _ (levelGroup_le_of_le_atEveryPrime Φ hNL hl) (levelGroup_le_zero_atEveryPrime Φ hNL l)
  have hpos : 0 < (Φ.V m).relIndex (Φ.V 0) :=
    lt_of_lt_of_le (pow_pos (Fact.out : p.Prime).pos _) hp
  refine ⟨?_, fun h0 => ?_⟩
  · change (Φ.toScAtEveryPrime.M m).R - 1 = _
    rw [hm, hl', ← mul_assoc]
    exact congrArg (· * _) hmul.symm
  · rw [← hmul, h0, zero_mul] at hpos; exact lt_irrefl _ hpos

theorem card_limit_point_orbits_lt_rank_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (a : Φ.J 0) (l m : ℕ)
    (hlm : l ≤ m) (n : ℕ) (f : Fin n → Φ.J m → Φ.C 0) (hf : ∀ i, f i ∈ Φ.VisiblePointLimits₂ a m)
    (hd : ∀ i j, ∀ v ∈ Φ.V l, f j = Φ.nF m v (f i) → i = j) : n < (Φ.M l).R := by
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelGroup_le_zero_atEveryPrime Φ hNL l hr
  have hn1 : ∀ i, ∀ r, r ∈ Φ.V l → Φ.nF m r (f i) (Φ.ι0 m a) = 1 := fun i r hr => by
    rw [levelAction_apply_baseIndex₂_atEveryPrime Φ hNL m r (hV0 r hr) _ a, (hf i).1]
  have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      fun i => orbitClasses₆AtEveryPrime Φ l m (f i) := by
    intro i _ j _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    simp only [orbitClasses₆AtEveryPrime, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, hv, e1⟩ := hx
    obtain ⟨w, hw, e2⟩ := hx'
    have he := normalised_point_unique₄_atEveryPrime Φ hB0 a x _ _ e1 (hn1 i v hv) e2 (hn1 j w hw)
    apply hne
    refine hd i j (w⁻¹ * v) (mul_mem (inv_mem hw) hv) ?_
    rw [levelAction_mul₄_atEveryPrime Φ hNL m _ _ (inv_mem (hV0 w hw)) (hV0 v hv), ← he]
    exact (levelAction_inv_atEveryPrime Φ hNL m w (hV0 w hw) _ _ rfl).symm
  have hsum : n * (Φ.V m).relIndex (Φ.V l) ≤ Φ.n m := by
    calc n * (Φ.V m).relIndex (Φ.V l) = ∑ _i : Fin n, (Φ.V m).relIndex (Φ.V l) := by simp
      _ ≤ ∑ i : Fin n, (orbitClasses₆AtEveryPrime Φ l m (f i)).card := Finset.sum_le_sum fun i _ => by
          obtain ⟨x0, -, hx0⟩ := (hf i).2
          exact relIndex_le_card_orbitClasses₆_atEveryPrime Φ hI hNL hPR hB0 hlm a (f i) (hf i).1 x0 hx0
      _ = (Finset.univ.biUnion fun i => orbitClasses₆AtEveryPrime Φ l m (f i)).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (Finset.univ : Finset (Φ.I m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = Φ.n m := by simp
  have hR := rank_sub_one_eq_relIndex_mul₄_atEveryPrime Φ hNL hlm
  have hI1 := card_classes_lt_rank₃_atEveryPrime Φ hB0 m
  have hl1 := card_classes_lt_rank₃_atEveryPrime Φ hB0 l
  have h2 : n * (Φ.V m).relIndex (Φ.V l) ≤ (Φ.V m).relIndex (Φ.V l) * ((Φ.M l).R - 1) := by
    rw [← hR.1]; omega
  rw [mul_comm] at h2
  have h3 := Nat.le_of_mul_le_mul_left h2 (Nat.pos_of_ne_zero hR.2)
  omega

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.LevelTower Filter Topology Matrix

noncomputable section
open Classical Pointwise
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem levelAction_succ_restrict₃_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (m : ℕ) (v : X.F) (hv : v ∈ Φ.V 0) (y : Φ.J (m + 1) → Φ.C 0) (j : Φ.J m) :
    Φ.nF (m + 1) v y ((Φ.s m).ι j) = Φ.nF m v (fun j' => y ((Φ.s m).ι j')) j := by
  have he : CrossedProductTowers.CrossedProductGroupAtEveryPrime.inl v ∈ Φ.E0 := ((hNL X A Φ.toScAtEveryPrime m).2.2.2.2.1 v).mpr hv
  exact ((hNL X A Φ.toScAtEveryPrime m).2.2.1 _ he).2.2.2 y j

theorem chains_eventually_not_in_orbit_atEveryPrime (hNL : LevelMatricesCocycleAtEveryPrime p) (a : Φ.J 0) (l : ℕ) (y y' : ∀ m, Φ.J m → Φ.C 0) (hy : Φ.Chain a y)
    (hy' : Φ.Chain a y') (h : ∀ v ∈ Φ.V l, (∀ m, y' m = Φ.nF m v (y m)) → False) :
    ∃ M, ∀ m, M ≤ m → ∀ v ∈ Φ.V l, y' m = Φ.nF m v (y m) → False := by
  let S : ℕ → Set X.F := fun m => {v | v ∈ Φ.V l ∧ y' m = Φ.nF m v (y m)}
  have hV0 : ∀ r, r ∈ Φ.V l → r ∈ Φ.V 0 := fun r hr => levelGroup_le_zero_atEveryPrime Φ hNL l hr
  have hdec : ∀ m, S (m + 1) ⊆ S m := by
    intro m v hv
    refine ⟨hv.1, funext fun j => ?_⟩
    rw [← (hy' m).2 j, hv.2, levelAction_succ_restrict₃_atEveryPrime Φ hNL m v (hV0 v hv.1)]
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
    have hw0 : w ∈ Φ.V 0 := levelGroup_le_zero_atEveryPrime Φ hNL (l + k) hw
    have hwl : w ∈ Φ.V l := levelGroup_add_le_atEveryPrime Φ hNL k l hw
    simp only [S, Set.mem_ofPred_eq]
    rw [levelAction_mul₄_atEveryPrime Φ hNL (l + k) v w (hV0 v hv) hw0, levelAction_eq_self_of_mem₃_atEveryPrime Φ hNL (l + k) w hw]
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

theorem card_chain_orbits_lt_rank₄_atEveryPrime (hI : InAtEveryPrime p) (hNL : LevelMatricesCocycleAtEveryPrime p) (hPR : PairsPermuteClassesAtEveryPrime p) (hB0 : AncestorLimitsBaseLevelAtEveryPrime p) (a : Φ.J 0) (l n : ℕ)
    (f : Fin n → ∀ m, Φ.J m → Φ.C 0) (hf : ∀ i, Φ.Chain a (f i))
    (hd : ∀ i j, ∀ v ∈ Φ.V l, (∀ m, f j m = Φ.nF m v (f i m)) → i = j) : n < (Φ.M l).R := by
  have hM : ∀ i j, i ≠ j → ∃ M, ∀ m, M ≤ m → ∀ v ∈ Φ.V l, f j m = Φ.nF m v (f i m) → False :=
    fun i j hij => chains_eventually_not_in_orbit_atEveryPrime Φ hNL a l (f i) (f j) (hf i) (hf j) fun v hv hall => hij (hd i j v hv hall)
  let M : Fin n → Fin n → ℕ := fun i j => if h : i = j then 0 else (hM i j h).choose
  let m := l + ∑ i, ∑ j, M i j
  have hle : ∀ i j, M i j ≤ m := fun i j =>
    ((Finset.single_le_sum (fun j _ => Nat.zero_le (M i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun i _ => Nat.zero_le (∑ j, M i j)) (Finset.mem_univ i))).trans (Nat.le_add_left _ _)
  refine card_limit_point_orbits_lt_rank_atEveryPrime Φ hI hNL hPR hB0 a l m (Nat.le_add_right _ _) n (fun i => f i m) (fun i => ((hf i) m).1) ?_
  intro i j v hv he
  by_contra hij
  have h1 := (hM i j hij).choose_spec m (by have := hle i j; simp only [M, dif_neg hij] at this; exact this) v hv he
  exact h1

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cn

end
