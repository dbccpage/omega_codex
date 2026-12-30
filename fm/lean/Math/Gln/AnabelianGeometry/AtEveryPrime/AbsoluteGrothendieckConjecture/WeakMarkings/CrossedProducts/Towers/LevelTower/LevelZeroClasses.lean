import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.LevelTower.LevelZeroClasses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem approximant_level_zero₂_atEveryPrime (t : ℕ) : Φ.zt t 0 = Φ.z 0 := cl_sc_eq_atEveryPrime _ _ (Φ.e0 t)

theorem cl_repCl_atEveryPrime (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x, (Φ.zt t l).Cl (Φ.rep l x t) :=
  (Φ.reps l).mono fun _ h x => h.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem eventually_multiplicity_rep_eq₅_atEveryPrime (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x, (Φ.zt t l).m (Φ.rep l x t) = Φ.m l x :=
  Filter.eventually_all.mpr (Φ.hm l)

theorem class_multiplicity_pos₃_atEveryPrime (l : ℕ) (x : Φ.I l) : 0 < Φ.m l x := by
  refine cl_ev_const (((cl_repCl_atEveryPrime Φ l).and (eventually_multiplicity_rep_eq₅_atEveryPrime Φ l)).mono fun t h => ?_)
  have h1 := h.1 x
  change 0 < _ at h1
  rw [h.2 x] at h1
  exact h1

theorem cl_sum_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) (l : ℕ) : ∑ x, Φ.m l x + 1 = (Φ.M l).R := by
  refine cl_ev_const (((Φ.reps l).and (eventually_multiplicity_rep_eq₅_atEveryPrime Φ l)).mono fun t h => ?_)
  have h1 := (hI X (Φ.M l) (Φ.zt t l)).2.2.2.2.1 _ h.1.2
  have h3 := Finset.sum_image (f := (Φ.zt t l).m) (s := Finset.univ) (g := fun x => Φ.rep l x t)
    (fun x _ y _ hxy => h.1.1 hxy)
  have h4 : ∑ x, (Φ.zt t l).m (Φ.rep l x t) + 1 = (Φ.M l).R := by rw [← h3]; exact h1
  rw [← h4]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (h.2 x).symm

theorem cl_x0_inj_atEveryPrime : Function.Injective Φ.x0 := by
  refine cl_ev_const ((Φ.reps 0).mono fun t h => ?_)
  intro x y hxy
  apply h.1
  simp only [Φ.rep0 x t, Φ.rep0 y t]
  exact hxy

theorem level_zero_representatives_atEveryPrime : (Φ.z 0).Reps (Finset.univ.image Φ.x0) := by
  refine cl_ev_const ((Φ.reps 0).mono fun t h => ?_)
  have h2 : (Φ.zt t 0).Reps = (Φ.z 0).Reps := cl_sc_Reps_atEveryPrime _ _ (Φ.e0 t)
  have h5 : (Φ.z 0).Reps (Finset.univ.image fun x => Φ.rep 0 x t) := (congrFun h2 _).mp h.2
  simp only [Φ.rep0 _ t] at h5
  exact h5

theorem cl_m0_atEveryPrime (x : Φ.I 0) : Φ.m 0 x = (Φ.z 0).m (Φ.x0 x) := by
  refine cl_ev_const ((Φ.hm 0 x).mono fun t h => ?_)
  have h2 : (Φ.zt t 0).m = (Φ.z 0).m := cl_sc_m_atEveryPrime _ _ (Φ.e0 t)
  rw [← h, congrFun h2 (Φ.rep 0 x t), Φ.rep0 x t]
  rfl

theorem approximant_eta_level_zero_atEveryPrime (x : Φ.I 0) (t : ℕ) (j b : Φ.J 0) : Φ.Y 0 x t j b = Φ.EtaCoordinateLevelZero x j b := by
  have h2 : (Φ.zt t 0).eta = (Φ.z 0).eta := cl_sc_eta_atEveryPrime _ _ (Φ.e0 t)
  simp only [FamAtEveryPrime.Y, FamAtEveryPrime.et, FamAtEveryPrime.EtaCoordinateLevelZero, GaussPoint₂AtEveryPrime.E]
  rw [congrFun h2 (Φ.rep 0 x t), Φ.rep0 x t]
  rfl

theorem level_zero_rep_levelClasses_atEveryPrime (x : Φ.I 0) : (Φ.z 0).Cl (Φ.x0 x) :=
  (level_zero_representatives_atEveryPrime Φ).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem level_zero_eta_ne_zero_atEveryPrime (x : Φ.I 0) : (Φ.z 0).eta (Φ.x0 x) ≠ 0 := Φ.lev0 _ (level_zero_rep_levelClasses_atEveryPrime Φ x)

theorem at_level_zero_iff₄_atEveryPrime (x : Φ.I 0) (y : Φ.J 0 → Φ.C 0) (hy : y ≠ 0) : Φ.PointTendsTo₅ 0 x y ↔ (Φ.z 0).HasBlockPointAt (Φ.x0 x) y := by
  have key : Φ.PointTendsTo₅ 0 x y ↔ ∀ b j j', Φ.EtaCoordinateLevelZero x j b * y j' - Φ.EtaCoordinateLevelZero x j' b * y j = 0 := by
    refine forall_congr' fun b => forall_congr' fun j => forall_congr' fun j' => ?_
    simp only [approximant_eta_level_zero_atEveryPrime]
    exact ⟨fun h => cl_eqOfTendstoConst h, fun h => by
      rw [show Φ.φ0 0 = RingHom.id _ from rfl]; simp only [RingHom.id_apply, h, tendsto_const_nhds]⟩
  rw [key]
  obtain ⟨j0, hj0⟩ : ∃ j0, y j0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  constructor
  · intro h
    refine ⟨level_zero_eta_ne_zero_atEveryPrime Φ x, fun k => ⟨Φ.EtaCoordinateLevelZero x j0 k / y j0, fun j => ?_⟩⟩
    have := h k j j0
    change (Φ.z 0).E (Φ.x0 x) j k = _
    change (Φ.z 0).E (Φ.x0 x) j k * y j0 - (Φ.z 0).E (Φ.x0 x) j0 k * y j = 0 at this
    change (Φ.z 0).E (Φ.x0 x) j k = (Φ.z 0).E (Φ.x0 x) j0 k / y j0 * y j
    rw [div_mul_eq_mul_div, eq_div_iff hj0]
    linear_combination this
  · rintro ⟨-, h⟩ b j j'
    obtain ⟨la, hla⟩ := h b
    change (Φ.z 0).E (Φ.x0 x) j b * y j' - (Φ.z 0).E (Φ.x0 x) j' b * y j = 0
    rw [hla j, hla j']; ring

theorem visible_level_zero_iff₄_atEveryPrime (x : Φ.I 0) (a : Φ.J 0) : Φ.IsVisiblePoint₃ 0 x a ↔ (Φ.z 0).IsVisible₂ fun j => Φ.EtaCoordinateLevelZero x j a := by
  have h : ∀ t, (Φ.zt t 0).IsVisible₂ (fun j => (Φ.zt t 0).E (Φ.rep 0 x t) j (Φ.ι0 0 a)) ↔
      (Φ.z 0).IsVisible₂ fun j => Φ.EtaCoordinateLevelZero x j a := by
    intro t
    have h1 : (Φ.zt t 0).IsVisible₂ = (Φ.z 0).IsVisible₂ := cl_sc_Vis_atEveryPrime _ _ (Φ.e0 t)
    have h2 : (Φ.zt t 0).E = (Φ.z 0).E := cl_sc_E_atEveryPrime _ _ (Φ.e0 t)
    rw [h1, h2, Φ.rep0 x t]
    rfl
  unfold FamAtEveryPrime.IsVisiblePoint₃
  rw [Filter.eventually_congr (Eventually.of_forall h)]
  exact Filter.eventually_const

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem sum_multiplicity_children_cluster_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) (l : ℕ) (x : Φ.I l) (b : (Φ.M l).B) :
    ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentAtLevel₂ l (Φ.clu l x') b), Φ.m (l + 1) x' = Φ.m l x := by
  refine cl_ev_const ((((Φ.reps l).and (Φ.reps (l + 1))).and (((eventually_multiplicity_rep_eq₅_atEveryPrime Φ l).and (eventually_multiplicity_rep_eq₅_atEveryPrime Φ (l + 1))).and
    (Filter.eventually_all.mpr (Φ.limitVector_eventually l)))).mono fun t h => ?_)
  obtain ⟨μ, C, -, hF⟩ := Φ.fine t l
  have h1 := cl_cnt_atEveryPrime (Φ.st t l) hI hF (fun x => Φ.rep l x t) (fun x => Φ.rep (l + 1) x t) h.1.1.1 h.1.1.2
    h.1.2.1 h.1.2.2 (Φ.par l) (Φ.clu l) (fun x' => h.2.2 x') x b
  calc ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentAtLevel₂ l (Φ.clu l x') b), Φ.m (l + 1) x'
      = ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentAtLevel₂ l (Φ.clu l x') b),
          (Φ.zt t (l + 1)).m (Φ.rep (l + 1) x' t) := Finset.sum_congr rfl fun x' _ => (h.2.1.2 x').symm
    _ = (Φ.zt t l).m (Φ.rep l x t) := by convert h1; exact Iff.rfl
    _ = Φ.m l x := h.2.1.1 x

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem cl_φ0_norm_atEveryPrime : ∀ (l : ℕ) (a : Φ.C 0), ‖Φ.φ0 l a‖ = ‖a‖
  | 0, _ => rfl
  | l + 1, a => by
    show ‖(Φ.s l).φ (Φ.φ0 l a)‖ = _
    rw [(Φ.s l).φ_norm, cl_φ0_norm_atEveryPrime l a]

theorem cl_par_atEveryPrime (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x', (Φ.st t l).Par (Φ.rep (l + 1) x' t) (Φ.rep l (Φ.par l x') t) := by
  refine (Filter.eventually_all.mpr (Φ.limitVector_eventually l)).mono fun t h x' => ?_
  obtain ⟨κ0, a, h1, h2⟩ := h x'
  refine ⟨κ0, h1, (p : ℤ_[p]) ^ (Φ.s l).k • a - Φ.clu l x', ?_⟩
  have h3 : (Φ.zt t l).β ((p : ℤ_[p]) ^ (Φ.s l).k • a - Φ.clu l x') =
      (Φ.zt t l).β ((p : ℤ_[p]) ^ (Φ.s l).k • a) - (Φ.zt t l).β (Φ.clu l x') := cl_beta_sub_atEveryPrime _ _ _
  rw [h3, add_sub]
  dsimp only at h2
  exact eq_sub_of_add_eq h2

theorem cl_stepbd_atEveryPrime (l : ℕ) (t : ℕ) (x' : Φ.I (l + 1)) (μ C : ℝ) (hF : (Φ.st t l).Fine μ C)
    (hc : (Φ.zt t (l + 1)).Cl (Φ.rep (l + 1) x' t))
    (hp : (Φ.st t l).Par (Φ.rep (l + 1) x' t) (Φ.rep l (Φ.par l x') t)) (j : Φ.J l) (b : Φ.J 0) :
    ‖Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)‖ ≤ (∑ i, ‖(Φ.z l).c j i‖) * μ := by
  have h1 := (hF.2.2.2.2.2 _ _ hc hp).1
  simp only [FamAtEveryPrime.Y, FamAtEveryPrime.et]
  erw [cl_frm_ι_atEveryPrime (Φ.s l), cl_frm_φ_atEveryPrime (Φ.s l), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, (Φ.z (l + 1)).G.io_norm]
  exact mul_le_mul_of_nonneg_left (h1 i (Φ.ι0 l b)) (norm_nonneg _)

theorem cl_step_atEveryPrime (l : ℕ) (x' : Φ.I (l + 1)) (j : Φ.J l) (b : Φ.J 0) :
    Tendsto (fun t => Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)) NonprincipalUltrafilter (𝓝 0) := by
  have hK : Tendsto (fun t : ℕ => (∑ i, ‖(Φ.z l).c j i‖) * (p : ℝ) ^ (-(t : ℝ))) NonprincipalUltrafilter (𝓝 0) := by
    simpa using cl_pow_neg.const_mul (∑ i, ‖(Φ.z l).c j i‖)
  refine squeeze_zero_norm' ?_ hK
  refine ((cl_repCl_atEveryPrime Φ (l + 1)).and (cl_par_atEveryPrime Φ l)).mono fun t h => ?_
  obtain ⟨μ, C, hμ, hF⟩ := Φ.fine t l
  refine (cl_stepbd_atEveryPrime Φ l t x' μ C hF (h.1 x') (h.2 x') j b).trans ?_
  exact mul_le_mul_of_nonneg_left hμ (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem cl_lim_atEveryPrime : ∀ (l : ℕ) (x : Φ.I l) (a b : Φ.J 0),
    Tendsto (fun t => Φ.Y l x t (Φ.ι0 l a) b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a b)))
  | 0, x, a, b => by
    simp only [show Φ.ι0 0 a = a from rfl, approximant_eta_level_zero_atEveryPrime]
    exact tendsto_const_nhds
  | l + 1, x, a, b => by
    have h1 := cl_step_atEveryPrime Φ l x (Φ.ι0 l a) b
    have h2 := cl_tφ (Φ.s l).φ (Φ.s l).φ_norm (cl_lim_atEveryPrime l (Φ.par l x) a b)
    have h3 := h1.add h2
    simp only [sub_add_cancel, zero_add] at h3
    exact h3

theorem cl_bdd_atEveryPrime : ∀ (l : ℕ) (x : Φ.I l), ∃ C : ℝ, ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, ‖Φ.Y l x t j b‖ ≤ C
  | 0, x => ⟨∑ j, ∑ b, ‖Φ.EtaCoordinateLevelZero x j b‖, Eventually.of_forall fun t j b => by
      rw [approximant_eta_level_zero_atEveryPrime]
      exact (Finset.single_le_sum (fun b _ => norm_nonneg (Φ.EtaCoordinateLevelZero x j b)) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun j => ∑ b, ‖Φ.EtaCoordinateLevelZero x j b‖) (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ j))⟩
  | l + 1, x => by
    refine ⟨∑ j, (∑ i, ‖(Φ.z (l + 1)).c j i‖) * (p : ℝ) ^ (((Φ.s l).k : ℝ) + cHAtEveryPrime (Φ.M l)), ?_⟩
    refine (cl_repCl_atEveryPrime Φ (l + 1)).mono fun t h j b => ?_
    refine (cl_frm_norm _ _ _ _ fun i => Φ.hi t l _ (h x) i (Φ.ι0 l b)).trans ?_
    exact Finset.single_le_sum (f := fun j => (∑ i, ‖(Φ.z (l + 1)).c j i‖) * (p : ℝ) ^ (((Φ.s l).k : ℝ) + cHAtEveryPrime (Φ.M l)))
      (fun j _ => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (Finset.mem_univ j)

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem cl_atlim_atEveryPrime (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₅ l x y)
    (hy : y (Φ.ι0 l a) = 1) (j : Φ.J l) (b : Φ.J 0) :
    Tendsto (fun t => Φ.Y l x t j b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a b * y j))) := by
  have h1 := hA b j (Φ.ι0 l a)
  rw [hy, map_one] at h1
  have h2 := (cl_lim_atEveryPrime Φ l x a b).mul_const (Φ.φ0 l (y j))
  have h3 := h1.add h2
  rw [zero_add, ← map_mul] at h3
  refine h3.congr fun t => ?_
  ring

theorem eta_ancestorZero_eq_mul₂_atEveryPrime (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₅ l x y)
    (hy : y (Φ.ι0 l a) = 1) (j b : Φ.J 0) :
    Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) j b = Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a b * y (Φ.ι0 l j) :=
  (Φ.φ0 l).injective (tendsto_nhds_unique (cl_lim_atEveryPrime Φ l x j b) (cl_atlim_atEveryPrime Φ l x a y hA hy (Φ.ι0 l j) b))

theorem cl_E_R1_atEveryPrime (hI : InAtEveryPrime p) (x : Φ.I 0) : ∃ (r : Φ.C 0) (F : Φ.J 0 → Φ.C 0), r ≠ 0 ∧ F ≠ 0 ∧
    ∀ j k, Φ.EtaCoordinateLevelZero x j k = r * F j * F k := by
  obtain ⟨⟨r, yv, hr, he⟩, -⟩ := hI.r1 X (Φ.M 0) (Φ.z 0) (Φ.full 0) Φ.lev0 _ (level_zero_rep_levelClasses_atEveryPrime Φ x)
  have hE : ∀ j k, Φ.EtaCoordinateLevelZero x j k = r * (Φ.z 0).G.frm ((Φ.z 0).c j) yv * (Φ.z 0).G.frm ((Φ.z 0).c k) yv := by
    intro j k
    show (Φ.z 0).G.frm ((Φ.z 0).c j) (fun i => (Φ.z 0).eta (Φ.x0 x) i k) = _
    simp only [he]
    exact cl_frm_smul _ _ _ _ _
  refine ⟨r, _, hr, ?_, hE⟩
  intro h0
  apply level_zero_eta_ne_zero_atEveryPrime Φ x
  funext i k
  rw [he]
  have : (Φ.z 0).G.frm ((Φ.z 0).c k) yv = 0 := congrFun h0 k
  rw [this, mul_zero]; rfl

theorem cl_Eaa_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₅ l x y)
    (hy : y (Φ.ι0 l a) = 1) : Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) a a ≠ 0 := by
  intro h0
  obtain ⟨r, F, hr, hF, hE⟩ := cl_E_R1_atEveryPrime Φ hI (Φ.ancestorZero l x)
  have hFa : F a = 0 := by
    rw [hE] at h0
    have : r * (F a * F a) = 0 := by rw [← h0]; ring
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hr
    · exact mul_self_eq_zero.mp h
  apply hF
  funext j
  have h1 := eta_ancestorZero_eq_mul₂_atEveryPrime Φ l x a y hA hy j j
  rw [hE, hE a j, hFa] at h1
  simp only [mul_zero, zero_mul] at h1
  have : r * (F j * F j) = 0 := by rw [← h1]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hr
  · exact mul_self_eq_zero.mp h

theorem cl_atuniq_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₅ l x y)
    (hy : y (Φ.ι0 l a) = 1) (y' : Φ.J l → Φ.C 0) (hA' : Φ.PointTendsTo₅ l x y') (hy' : y' (Φ.ι0 l a) = 1) : y' = y := by
  funext j
  have h1 := (Φ.φ0 l).injective (tendsto_nhds_unique (cl_atlim_atEveryPrime Φ l x a y hA hy j a) (cl_atlim_atEveryPrime Φ l x a y' hA' hy' j a))
  exact (mul_left_cancel₀ (cl_Eaa_atEveryPrime Φ hI l x a y hA hy) h1).symm

theorem at_ancestorZero₂_atEveryPrime (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsTo₅ l x y)
    (hy : y (Φ.ι0 l a) = 1) : Φ.PointTendsTo₅ 0 (Φ.ancestorZero l x) fun j => y (Φ.ι0 l j) := by
  intro b j j'
  simp only [approximant_eta_level_zero_atEveryPrime, show Φ.φ0 0 = RingHom.id _ from rfl, RingHom.id_apply]
  have : Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) j b * y (Φ.ι0 l j') - Φ.EtaCoordinateLevelZero (Φ.ancestorZero l x) j' b * y (Φ.ι0 l j) = 0 := by
    rw [eta_ancestorZero_eq_mul₂_atEveryPrime Φ l x a y hA hy j b, eta_ancestorZero_eq_mul₂_atEveryPrime Φ l x a y hA hy j' b]; ring
  rw [this]
  exact tendsto_const_nhds

theorem cl_atpar_atEveryPrime (l : ℕ) (x' : Φ.I (l + 1)) (y' : Φ.J (l + 1) → Φ.C 0) (hA : Φ.PointTendsTo₅ (l + 1) x' y') :
    Φ.PointTendsTo₅ l (Φ.par l x') fun j => y' ((Φ.s l).ι j) := by
  intro b j j'
  have e : ∀ w, Φ.φ0 (l + 1) w = (Φ.s l).φ (Φ.φ0 l w) := fun _ => rfl
  have h1 := hA b ((Φ.s l).ι j) ((Φ.s l).ι j')
  have h2 := (cl_step_atEveryPrime Φ l x' j b).mul_const (Φ.φ0 (l + 1) (y' ((Φ.s l).ι j')))
  have h3 := (cl_step_atEveryPrime Φ l x' j' b).mul_const (Φ.φ0 (l + 1) (y' ((Φ.s l).ι j)))
  have h4 := (h1.sub h2).add h3
  have h5 : (0 : Φ.C (l + 1)) - 0 * Φ.φ0 (l + 1) (y' ((Φ.s l).ι j')) + 0 * Φ.φ0 (l + 1) (y' ((Φ.s l).ι j)) = 0 := by
    ring
  rw [h5] at h4
  rw [tendsto_zero_iff_norm_tendsto_zero] at h4 ⊢
  refine h4.congr fun t => ?_
  rw [← (Φ.s l).φ_norm]
  congr 1
  simp only [e, map_sub, map_mul]
  ring

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem baseFieldMap_constant_atEveryPrime : ∀ (l : ℕ) (c : ℂ_[p]), Φ.φ0 l ((Φ.z 0).G.io c) = (Φ.z l).G.io c
  | 0, _ => rfl
  | l + 1, c => by
    show (Φ.s l).φ (Φ.φ0 l ((Φ.z 0).G.io c)) = _
    rw [baseFieldMap_constant_atEveryPrime l c, (Φ.s l).mapCompEmbedding]

theorem norm_eta_ancestorZero_mul_eval_le_atEveryPrime (hI : InAtEveryPrime p) (hD : WeightZeroOneDecompositionAtEveryPrime p) (l : ℕ) (x' : Φ.I (l + 1)) (a : Φ.J 0)
    (y : Φ.J (l + 1) → Φ.C 0) (𝒴 : ContinuousPadicComplexHoms p (Φ.V (l + 1)) →ₗ[ℂ_[p]] Φ.C 0) (hA : Φ.PointTendsTo₅ (l + 1) x' y)
    (hy : y (Φ.ι0 (l + 1) a) = 1) (hE : IsEvAtEveryPrime (Φ.z (l + 1)) y 𝒴) (i : Fin (Φ.M (l + 1)).h)
    (φ : ContinuousPadicComplexHoms p (Φ.V (l + 1))) (hφ : ∀ v : Φ.V (l + 1), (φ : Φ.V (l + 1) → ℂ_[p]) v = GaussFieldAbelConverse.zc p ((Φ.M (l + 1)).ab v i))
    (b : Φ.J 0) :
    ‖Φ.EtaCoordinateLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ‖ ≤ (p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l)) := by
  obtain ⟨-, -, L, hL⟩ := hD.1 X (Φ.M (l + 1)) (Φ.z (l + 1)) (Φ.full (l + 1))
  have hφc : φ = cl_co_atEveryPrime _ i := Subtype.ext (funext hφ)
  have h𝒴 : 𝒴 φ = ∑ j, (Φ.z 0).G.io (L i j) * y j := by
    rw [hφc]; exact cl_ev_co_atEveryPrime _ _ L (hL _ _) y 𝒴 hE i
  have hlim : Tendsto (fun t => ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b) NonprincipalUltrafilter
      (𝓝 (Φ.φ0 (l + 1) (Φ.EtaCoordinateLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ))) := by
    have e : Φ.φ0 (l + 1) (Φ.EtaCoordinateLevelZero (Φ.ancestorZero (l + 1) x') a b * 𝒴 φ) =
        ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.φ0 (l + 1) (Φ.EtaCoordinateLevelZero (Φ.ancestorZero (l + 1) x') a b * y j) := by
      rw [h𝒴, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_mul, map_mul, baseFieldMap_constant_atEveryPrime]; ring
    rw [e]
    exact tendsto_finsetSum _ fun j _ => (cl_atlim_atEveryPrime Φ (l + 1) x' a y hA hy j b).const_mul _
  have hev : ∀ᶠ t in NonprincipalUltrafilter, ‖∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b‖ ≤
      (p : ℝ) ^ ((Φ.k l : ℝ) + cHAtEveryPrime (Φ.M l)) := by
    refine (cl_repCl_atEveryPrime Φ (l + 1)).mono fun t h => ?_
    have h1 := hL _ (Φ.z (l + 1)).G (fun i => (Φ.zt t (l + 1)).eta (Φ.rep (l + 1) x' t) i (Φ.ι0 (l + 1) b))
      (fun c hc => (hI.cl X _ (Φ.zt t (l + 1))).2.2.2.2.2.2.2.2 _ (h x') |>.2.2.1 c hc _) i
    have h2 := Φ.hi t l _ (h x') i (Φ.ι0 l b)
    have h3 : ∑ j, (Φ.z (l + 1)).G.io (L i j) * Φ.Y (l + 1) x' t j b =
        (Φ.zt t (l + 1)).eta (Φ.rep (l + 1) x' t) i (Φ.ι0 (l + 1) b) := h1.symm
    rw [h3]
    exact h2
  have h4 := le_of_tendsto hlim.norm hev
  rwa [cl_φ0_norm_atEveryPrime] at h4

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl

end

section

namespace AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.WeakMarkings.U.L0
  AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_B0_atEveryPrime (hI : InAtEveryPrime p) (hD : WeightZeroOneDecompositionAtEveryPrime p) : AncestorLimitsBaseLevelAtEveryPrime p := by
  intro X A Φ
  refine ⟨fun l x => ⟨fun a b => cl_lim_atEveryPrime Φ l x a b, cl_bdd_atEveryPrime Φ l x, fun a y hA hy =>
      ⟨cl_Eaa_atEveryPrime Φ hI l x a y hA hy, fun j b => cl_atlim_atEveryPrime Φ l x a y hA hy j b,
        fun y' hA' hy' => cl_atuniq_atEveryPrime Φ hI l x a y hA hy y' hA' hy', at_ancestorZero₂_atEveryPrime Φ l x a y hA hy⟩,
      class_multiplicity_pos₃_atEveryPrime Φ l x, (cl_repCl_atEveryPrime Φ l).mono fun t h => h x, fun b => sum_multiplicity_children_cluster_atEveryPrime Φ hI.cl l x b⟩,
    fun l => cl_sum_atEveryPrime Φ hI.cl l,
    fun l x' => ⟨fun j b => cl_step_atEveryPrime Φ l x' j b, fun y' h => cl_atpar_atEveryPrime Φ l x' y' h,
      fun a y 𝒴 hA hy hE i φ hφ b => norm_eta_ancestorZero_mul_eval_le_atEveryPrime Φ hI hD l x' a y 𝒴 hA hy hE i φ hφ b⟩,
    cl_x0_inj_atEveryPrime Φ, level_zero_representatives_atEveryPrime Φ, fun t => approximant_level_zero₂_atEveryPrime Φ t,
    fun x => ⟨cl_m0_atEveryPrime Φ x, fun t j b => approximant_eta_level_zero_atEveryPrime Φ x t j b, fun y hy => at_level_zero_iff₄_atEveryPrime Φ x y hy, fun a => visible_level_zero_iff₄_atEveryPrime Φ x a⟩⟩

end

end AbsoluteGrothendieck.WeakMarkings.U.LevelTower.Cl

end
