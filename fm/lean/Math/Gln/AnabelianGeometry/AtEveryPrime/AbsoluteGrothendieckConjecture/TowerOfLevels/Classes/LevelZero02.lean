import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LevelZero02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Basic02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem perturbed_point_level_zero_atEveryPrime (t : ℕ) : Φ.zt t 0 = Φ.z 0 := cl_sc_eq_atEveryPrime _ _ (Φ.e0 t)

theorem cl_repCl_atEveryPrime (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x, (Φ.zt t l).Cl (Φ.rep l x t) :=
  (Φ.reps l).mono fun _ h x => h.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem eventually_multiplicity_rep_eq₇_atEveryPrime (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x, (Φ.zt t l).m (Φ.rep l x t) = Φ.m l x :=
  Filter.eventually_all.mpr (Φ.hm l)

theorem class_multiplicity_pos₄_atEveryPrime (l : ℕ) (x : Φ.I l) : 0 < Φ.m l x := by
  refine cl_ev_const (((cl_repCl_atEveryPrime Φ l).and (eventually_multiplicity_rep_eq₇_atEveryPrime Φ l)).mono fun t h => ?_)
  have h1 := h.1 x
  change 0 < _ at h1
  rw [h.2 x] at h1
  exact h1

theorem cl_sum_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) (l : ℕ) : ∑ x, Φ.m l x + 1 = (Φ.M l).R := by
  refine cl_ev_const (((Φ.reps l).and (eventually_multiplicity_rep_eq₇_atEveryPrime Φ l)).mono fun t h => ?_)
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

theorem level_zero_representatives₂_atEveryPrime : (Φ.z 0).Reps (Finset.univ.image Φ.x0) := by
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

theorem limit_coord_level_zero_eq_atEveryPrime (x : Φ.I 0) (t : ℕ) (j b : Φ.J 0) : Φ.Y 0 x t j b = Φ.EtaCoordinatesAtLevelZero x j b := by
  have h2 : (Φ.zt t 0).eta = (Φ.z 0).eta := cl_sc_eta_atEveryPrime _ _ (Φ.e0 t)
  simp only [FamAtEveryPrime.Y, FamAtEveryPrime.et, FamAtEveryPrime.EtaCoordinatesAtLevelZero, PtAtEveryPrime.E]
  rw [congrFun h2 (Φ.rep 0 x t), Φ.rep0 x t]
  rfl

theorem levelClassesAtPoint_level_zero_atEveryPrime (x : Φ.I 0) : (Φ.z 0).Cl (Φ.x0 x) :=
  (level_zero_representatives₂_atEveryPrime Φ).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem eta_level_zero_ne_zero₃_atEveryPrime (x : Φ.I 0) : (Φ.z 0).eta (Φ.x0 x) ≠ 0 := Φ.lev0 _ (levelClassesAtPoint_level_zero_atEveryPrime Φ x)

theorem at_level_zero_iff₆_atEveryPrime (x : Φ.I 0) (y : Φ.J 0 → Φ.C 0) (hy : y ≠ 0) : Φ.PointTendsToClass 0 x y ↔ (Φ.z 0).HasBlockPointAt (Φ.x0 x) y := by
  have key : Φ.PointTendsToClass 0 x y ↔ ∀ b j j', Φ.EtaCoordinatesAtLevelZero x j b * y j' - Φ.EtaCoordinatesAtLevelZero x j' b * y j = 0 := by
    refine forall_congr' fun b => forall_congr' fun j => forall_congr' fun j' => ?_
    simp only [limit_coord_level_zero_eq_atEveryPrime]
    exact ⟨fun h => cl_eqOfTendstoConst h, fun h => by
      rw [show Φ.φ0 0 = RingHom.id _ from rfl]; simp only [RingHom.id_apply, h, tendsto_const_nhds]⟩
  rw [key]
  obtain ⟨j0, hj0⟩ : ∃ j0, y j0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  constructor
  · intro h
    refine ⟨eta_level_zero_ne_zero₃_atEveryPrime Φ x, fun k => ⟨Φ.EtaCoordinatesAtLevelZero x j0 k / y j0, fun j => ?_⟩⟩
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

theorem visible_level_zero_iff₆_atEveryPrime (x : Φ.I 0) (a : Φ.J 0) : Φ.IsEventuallyVisiblePoint 0 x a ↔ (Φ.z 0).IsVisible₂ fun j => Φ.EtaCoordinatesAtLevelZero x j a := by
  have h : ∀ t, (Φ.zt t 0).IsVisible₂ (fun j => (Φ.zt t 0).E (Φ.rep 0 x t) j (Φ.ι0 0 a)) ↔
      (Φ.z 0).IsVisible₂ fun j => Φ.EtaCoordinatesAtLevelZero x j a := by
    intro t
    have h1 : (Φ.zt t 0).IsVisible₂ = (Φ.z 0).IsVisible₂ := cl_sc_Vis_atEveryPrime _ _ (Φ.e0 t)
    have h2 : (Φ.zt t 0).E = (Φ.z 0).E := cl_sc_E_atEveryPrime _ _ (Φ.e0 t)
    rw [h1, h2, Φ.rep0 x t]
    rfl
  unfold FamAtEveryPrime.IsEventuallyVisiblePoint
  rw [Filter.eventually_congr (Eventually.of_forall h)]
  exact Filter.eventually_const

end

end AbsoluteGrothendieck.LevelTower.Cl
