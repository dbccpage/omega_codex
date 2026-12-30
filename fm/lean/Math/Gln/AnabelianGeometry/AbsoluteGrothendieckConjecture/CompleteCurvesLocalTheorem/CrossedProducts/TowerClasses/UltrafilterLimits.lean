import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Notation.Part02
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Classes.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.CrossedProducts.Statements.Tower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitCompleteCurves.CrossedProductTowers.CompleteCurveTowers.Defs

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem cl_beta_inj (hI : ClassesOfPoint p) {X : Ctx p} {M : Mod X} (z : Pt M) {a b : M.B} (h : z.β a = z.β b) :
    a = b := by
  obtain ⟨-, ⟨c, hc, hb⟩, -⟩ := hI X M z
  have h1 := hb (a - b)
  rw [cl_beta_sub, h, sub_self, norm_zero] at h1
  have h2 : ‖a - b‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (a - b)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h2)

section Sc0
variable {X : Ctx p} {M : Mod X} (z : Pt M) (e : Fin (M.d + 1) → ℕ) (he : ∀ j, e j = 0)
include he

end Sc0

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem approximant_point_level_zero (t : ℕ) : Φ.zt t 0 = Φ.z 0 := cl_sc_eq _ _ (Φ.e0 t)

theorem cl_repCl (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x, (Φ.zt t l).Cl (Φ.rep l x t) :=
  (Φ.reps l).mono fun _ h x => h.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem eventually_multiplicity_rep_eq₃ (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x, (Φ.zt t l).m (Φ.rep l x t) = Φ.m l x :=
  Filter.eventually_all.mpr (Φ.hm l)

theorem class_multiplicity_pos (l : ℕ) (x : Φ.I l) : 0 < Φ.m l x := by
  refine cl_ev_const (((cl_repCl Φ l).and (eventually_multiplicity_rep_eq₃ Φ l)).mono fun t h => ?_)
  have h1 := h.1 x
  change 0 < _ at h1
  rw [h.2 x] at h1
  exact h1

theorem cl_sum (hI : ClassesOfPoint p) (l : ℕ) : ∑ x, Φ.m l x + 1 = (Φ.M l).R := by
  refine cl_ev_const (((Φ.reps l).and (eventually_multiplicity_rep_eq₃ Φ l)).mono fun t h => ?_)
  have h1 := (hI X (Φ.M l) (Φ.zt t l)).2.2.2.2.1 _ h.1.2
  have h3 := Finset.sum_image (f := (Φ.zt t l).m) (s := Finset.univ) (g := fun x => Φ.rep l x t)
    (fun x _ y _ hxy => h.1.1 hxy)
  have h4 : ∑ x, (Φ.zt t l).m (Φ.rep l x t) + 1 = (Φ.M l).R := by rw [← h3]; exact h1
  rw [← h4]
  congr 1
  exact Finset.sum_congr rfl fun x _ => (h.2 x).symm

theorem cl_x0_inj : Function.Injective Φ.x0 := by
  refine cl_ev_const ((Φ.reps 0).mono fun t h => ?_)
  intro x y hxy
  apply h.1
  simp only [Φ.rep0 x t, Φ.rep0 y t]
  exact hxy

theorem base_classes_are_representatives : (Φ.z 0).Reps (Finset.univ.image Φ.x0) := by
  refine cl_ev_const ((Φ.reps 0).mono fun t h => ?_)
  have h2 : (Φ.zt t 0).Reps = (Φ.z 0).Reps := cl_sc_Reps _ _ (Φ.e0 t)
  have h5 : (Φ.z 0).Reps (Finset.univ.image fun x => Φ.rep 0 x t) := (congrFun h2 _).mp h.2
  simp only [Φ.rep0 _ t] at h5
  exact h5

theorem cl_m0 (x : Φ.I 0) : Φ.m 0 x = (Φ.z 0).m (Φ.x0 x) := by
  refine cl_ev_const ((Φ.hm 0 x).mono fun t h => ?_)
  have h2 : (Φ.zt t 0).m = (Φ.z 0).m := cl_sc_m _ _ (Φ.e0 t)
  rw [← h, congrFun h2 (Φ.rep 0 x t), Φ.rep0 x t]
  rfl

theorem class_coordinates_level_zero (x : Φ.I 0) (t : ℕ) (j b : Φ.J 0) : Φ.Y 0 x t j b = Φ.CrossedLevelZeroEtaCoordinate x j b := by
  have h2 : (Φ.zt t 0).eta = (Φ.z 0).eta := cl_sc_eta _ _ (Φ.e0 t)
  simp only [Fam.Y, Fam.et, Fam.CrossedLevelZeroEtaCoordinate, Pt.E]
  rw [congrFun h2 (Φ.rep 0 x t), Φ.rep0 x t]
  rfl

theorem crossedTowerClassLimits_base_class (x : Φ.I 0) : (Φ.z 0).Cl (Φ.x0 x) :=
  (base_classes_are_representatives Φ).1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))

theorem eta_base_class_ne_zero₂ (x : Φ.I 0) : (Φ.z 0).eta (Φ.x0 x) ≠ 0 := Φ.lev0 _ (crossedTowerClassLimits_base_class Φ x)

theorem at_level_zero_iff₃ (x : Φ.I 0) (y : Φ.J 0 → Φ.C 0) (hy : y ≠ 0) : Φ.CrossedPointTendsTo 0 x y ↔ (Φ.z 0).BlockHasPointAt (Φ.x0 x) y := by
  have key : Φ.CrossedPointTendsTo 0 x y ↔ ∀ b j j', Φ.CrossedLevelZeroEtaCoordinate x j b * y j' - Φ.CrossedLevelZeroEtaCoordinate x j' b * y j = 0 := by
    refine forall_congr' fun b => forall_congr' fun j => forall_congr' fun j' => ?_
    simp only [class_coordinates_level_zero]
    exact ⟨fun h => cl_eqOfTendstoConst h, fun h => by
      rw [show Φ.φ0 0 = RingHom.id _ from rfl]; simp only [RingHom.id_apply, h, tendsto_const_nhds]⟩
  rw [key]
  obtain ⟨j0, hj0⟩ : ∃ j0, y j0 ≠ 0 := by
    by_contra hc; push Not at hc; exact hy (funext hc)
  constructor
  · intro h
    refine ⟨eta_base_class_ne_zero₂ Φ x, fun k => ⟨Φ.CrossedLevelZeroEtaCoordinate x j0 k / y j0, fun j => ?_⟩⟩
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

theorem visible_level_zero_iff₂ (x : Φ.I 0) (a : Φ.J 0) : Φ.IsCrossedEventuallyVisible 0 x a ↔ (Φ.z 0).IsVisiblePoint₂ fun j => Φ.CrossedLevelZeroEtaCoordinate x j a := by
  have h : ∀ t, (Φ.zt t 0).IsVisiblePoint₂ (fun j => (Φ.zt t 0).E (Φ.rep 0 x t) j (Φ.ι0 0 a)) ↔
      (Φ.z 0).IsVisiblePoint₂ fun j => Φ.CrossedLevelZeroEtaCoordinate x j a := by
    intro t
    have h1 : (Φ.zt t 0).IsVisiblePoint₂ = (Φ.z 0).IsVisiblePoint₂ := cl_sc_Vis _ _ (Φ.e0 t)
    have h2 : (Φ.zt t 0).E = (Φ.z 0).E := cl_sc_E _ _ (Φ.e0 t)
    rw [h1, h2, Φ.rep0 x t]
    rfl
  unfold Fam.IsCrossedEventuallyVisible
  rw [Filter.eventually_congr (Eventually.of_forall h)]
  exact Filter.eventually_const

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

section St
variable {X : Ctx p} {M M' : Mod X} {z : Pt M} {z' : Pt M'} (s : Step z z')

theorem cl_cnt (hI : ClassesOfPoint p) {μ C : ℝ} (hF : s.Fine μ C) {n n' : ℕ} (R : Fin n → z.G.CC)
    (R' : Fin n' → z'.G.CC) (hR : Function.Injective R) (hRs : z.Reps (Finset.univ.image R))
    (hR' : Function.Injective R') (hRs' : z'.Reps (Finset.univ.image R'))
    (par : Fin n' → Fin n) (clu : Fin n' → M.B) (hc : ∀ x', s.Clu (R' x') (R (par x') + z.β (clu x')))
    (x : Fin n) (b : M.B) :
    ∑ x' ∈ Finset.univ.filter (fun x' => par x' = x ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ clu x' i - b i), z'.m (R' x') =
      z.m (R x) := by
  have hEq := ((hI X M z).2.2.2.2.2.2.1 (R x)).2.2.2.1 (R x + z.β b) ⟨b, rfl⟩
  have hκ : z.Cl (R x + z.β b) := by
    show 0 < z.m _
    rw [hEq.1]; exact hRs.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hsum := (hF.2.2.2.2.1 _ hRs' _ hκ).1
  rw [Finset.sum_filter, Finset.sum_image (fun a _ b _ h => hR' h)] at hsum
  rw [Finset.sum_filter, ← hEq.1, ← hsum]
  refine Finset.sum_congr rfl fun x' _ => ?_
  have hcl' : z'.Cl (R' x') := hRs'.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x'))
  have key : s.Clu (R' x') (R x + z.β b) ↔ par x' = x ∧ ∀ i, (p : ℤ_[p]) ^ s.k ∣ clu x' i - b i := by
    constructor
    · intro h
      obtain ⟨a, ha⟩ := exists_eq_add_beta_of_cluster₂ s hF hcl' h (hc x')
      have e1 : R (par x') = R x + z.β (b + (p : ℤ_[p]) ^ s.k • a - clu x') := by
        rw [cl_beta_sub, cl_beta_add]; linear_combination ha
      have hx : R x = R (par x') := hRs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (par x'))) ⟨_, e1⟩
      have hx' : par x' = x := (hR hx).symm
      refine ⟨hx', fun i => ⟨a i, ?_⟩⟩
      rw [hx'] at ha
      have e2 : z.β (clu x') = z.β (b + (p : ℤ_[p]) ^ s.k • a) := by
        rw [cl_beta_add]; linear_combination ha
      rw [cl_beta_inj hI z e2]
      simp [Pi.smul_apply, smul_eq_mul]
    · rintro ⟨hx, hd⟩
      choose d hd using hd
      have hb : b = clu x' + (p : ℤ_[p]) ^ s.k • (-d) := funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination -(hd i)
      have h3 := cluster_add_beta_pow_smul s (hc x') (-d)
      rw [hx] at h3
      convert h3 using 1
      rw [hb, cl_beta_add]; ring
  simp only [key]
end St

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem sum_multiplicity_children_cluster_eq (hI : ClassesOfPoint p) (l : ℕ) (x : Φ.I l) (b : (Φ.M l).B) :
    ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CrossedCongruentAtLevel l (Φ.clu l x') b), Φ.m (l + 1) x' = Φ.m l x := by
  refine cl_ev_const ((((Φ.reps l).and (Φ.reps (l + 1))).and (((eventually_multiplicity_rep_eq₃ Φ l).and (eventually_multiplicity_rep_eq₃ Φ (l + 1))).and
    (Filter.eventually_all.mpr (Φ.limitVector_eventually l)))).mono fun t h => ?_)
  obtain ⟨μ, C, -, hF⟩ := Φ.fine t l
  have h1 := cl_cnt (Φ.st t l) hI hF (fun x => Φ.rep l x t) (fun x => Φ.rep (l + 1) x t) h.1.1.1 h.1.1.2
    h.1.2.1 h.1.2.2 (Φ.par l) (Φ.clu l) (fun x' => h.2.2 x') x b
  calc ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CrossedCongruentAtLevel l (Φ.clu l x') b), Φ.m (l + 1) x'
      = ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CrossedCongruentAtLevel l (Φ.clu l x') b),
          (Φ.zt t (l + 1)).m (Φ.rep (l + 1) x' t) := Finset.sum_congr rfl fun x' _ => (h.2.1.2 x').symm
    _ = (Φ.zt t l).m (Φ.rep l x t) := by convert h1; exact Iff.rfl
    _ = Φ.m l x := h.2.1.1 x

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
end

section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.L0
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.CrossedProductTowers Filter Topology Matrix
noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

variable {X : Ctx p} {A : Arith X.toBase} (Φ : Fam A)

theorem cl_φ0_norm : ∀ (l : ℕ) (a : Φ.C 0), ‖Φ.φ0 l a‖ = ‖a‖
  | 0, _ => rfl
  | l + 1, a => by
    show ‖(Φ.s l).φ (Φ.φ0 l a)‖ = _
    rw [(Φ.s l).φ_norm, cl_φ0_norm l a]

theorem cl_par (l : ℕ) : ∀ᶠ t in NonprincipalUltrafilter, ∀ x', (Φ.st t l).Par (Φ.rep (l + 1) x' t) (Φ.rep l (Φ.par l x') t) := by
  refine (Filter.eventually_all.mpr (Φ.limitVector_eventually l)).mono fun t h x' => ?_
  obtain ⟨κ0, a, h1, h2⟩ := h x'
  refine ⟨κ0, h1, (p : ℤ_[p]) ^ (Φ.s l).k • a - Φ.clu l x', ?_⟩
  have h3 : (Φ.zt t l).β ((p : ℤ_[p]) ^ (Φ.s l).k • a - Φ.clu l x') =
      (Φ.zt t l).β ((p : ℤ_[p]) ^ (Φ.s l).k • a) - (Φ.zt t l).β (Φ.clu l x') := cl_beta_sub _ _ _
  rw [h3, add_sub]
  dsimp only at h2
  exact eq_sub_of_add_eq h2

theorem cl_stepbd (l : ℕ) (t : ℕ) (x' : Φ.I (l + 1)) (μ C : ℝ) (hF : (Φ.st t l).Fine μ C)
    (hc : (Φ.zt t (l + 1)).Cl (Φ.rep (l + 1) x' t))
    (hp : (Φ.st t l).Par (Φ.rep (l + 1) x' t) (Φ.rep l (Φ.par l x') t)) (j : Φ.J l) (b : Φ.J 0) :
    ‖Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)‖ ≤ (∑ i, ‖(Φ.z l).c j i‖) * μ := by
  have h1 := (hF.2.2.2.2.2 _ _ hc hp).1
  simp only [Fam.Y, Fam.et]
  erw [cl_frm_ι (Φ.s l), cl_frm_φ (Φ.s l), ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub, norm_mul, (Φ.z (l + 1)).G.io_norm]
  exact mul_le_mul_of_nonneg_left (h1 i (Φ.ι0 l b)) (norm_nonneg _)

theorem cl_step (l : ℕ) (x' : Φ.I (l + 1)) (j : Φ.J l) (b : Φ.J 0) :
    Tendsto (fun t => Φ.Y (l + 1) x' t ((Φ.s l).ι j) b - (Φ.s l).φ (Φ.Y l (Φ.par l x') t j b)) NonprincipalUltrafilter (𝓝 0) := by
  have hK : Tendsto (fun t : ℕ => (∑ i, ‖(Φ.z l).c j i‖) * (p : ℝ) ^ (-(t : ℝ))) NonprincipalUltrafilter (𝓝 0) := by
    simpa using cl_pow_neg.const_mul (∑ i, ‖(Φ.z l).c j i‖)
  refine squeeze_zero_norm' ?_ hK
  refine ((cl_repCl Φ (l + 1)).and (cl_par Φ l)).mono fun t h => ?_
  obtain ⟨μ, C, hμ, hF⟩ := Φ.fine t l
  refine (cl_stepbd Φ l t x' μ C hF (h.1 x') (h.2 x') j b).trans ?_
  exact mul_le_mul_of_nonneg_left hμ (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem cl_lim : ∀ (l : ℕ) (x : Φ.I l) (a b : Φ.J 0),
    Tendsto (fun t => Φ.Y l x t (Φ.ι0 l a) b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.CrossedLevelZeroEtaCoordinate (Φ.ancestorZero l x) a b)))
  | 0, x, a, b => by
    simp only [show Φ.ι0 0 a = a from rfl, class_coordinates_level_zero]
    exact tendsto_const_nhds
  | l + 1, x, a, b => by
    have h1 := cl_step Φ l x (Φ.ι0 l a) b
    have h2 := cl_tφ (Φ.s l).φ (Φ.s l).φ_norm (cl_lim l (Φ.par l x) a b)
    have h3 := h1.add h2
    simp only [sub_add_cancel, zero_add] at h3
    exact h3

theorem cl_bdd : ∀ (l : ℕ) (x : Φ.I l), ∃ C : ℝ, ∀ᶠ t in NonprincipalUltrafilter, ∀ j b, ‖Φ.Y l x t j b‖ ≤ C
  | 0, x => ⟨∑ j, ∑ b, ‖Φ.CrossedLevelZeroEtaCoordinate x j b‖, Eventually.of_forall fun t j b => by
      rw [class_coordinates_level_zero]
      exact (Finset.single_le_sum (fun b _ => norm_nonneg (Φ.CrossedLevelZeroEtaCoordinate x j b)) (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun j => ∑ b, ‖Φ.CrossedLevelZeroEtaCoordinate x j b‖) (fun j _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
          (Finset.mem_univ j))⟩
  | l + 1, x => by
    refine ⟨∑ j, (∑ i, ‖(Φ.z (l + 1)).c j i‖) * (p : ℝ) ^ (((Φ.s l).k : ℝ) + cH (Φ.M l)), ?_⟩
    refine (cl_repCl Φ (l + 1)).mono fun t h j b => ?_
    refine (cl_frm_norm _ _ _ _ fun i => Φ.hi t l _ (h x) i (Φ.ι0 l b)).trans ?_
    exact Finset.single_le_sum (f := fun j => (∑ i, ‖(Φ.z (l + 1)).c j i‖) * (p : ℝ) ^ (((Φ.s l).k : ℝ) + cH (Φ.M l)))
      (fun j _ => mul_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _) (by positivity)) (Finset.mem_univ j)

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.X.CompleteCurveLocalTheorem.LevelTower.Cl
end
