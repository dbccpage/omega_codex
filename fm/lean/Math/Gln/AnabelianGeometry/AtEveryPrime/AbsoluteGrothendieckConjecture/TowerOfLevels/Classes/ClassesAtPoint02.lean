import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.ClassesAtPoint02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.OneStep02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Statement02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem cl_atlim_atEveryPrime (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsToClass l x y)
    (hy : y (Φ.ι0 l a) = 1) (j : Φ.J l) (b : Φ.J 0) :
    Tendsto (fun t => Φ.Y l x t j b) NonprincipalUltrafilter (𝓝 (Φ.φ0 l (Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b * y j))) := by
  have h1 := hA b j (Φ.ι0 l a)
  rw [hy, map_one] at h1
  have h2 := (cl_lim_atEveryPrime Φ l x a b).mul_const (Φ.φ0 l (y j))
  have h3 := h1.add h2
  rw [zero_add, ← map_mul] at h3
  refine h3.congr fun t => ?_
  ring

theorem ancestorZero_eta_coord_eq_mul_atEveryPrime (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsToClass l x y)
    (hy : y (Φ.ι0 l a) = 1) (j b : Φ.J 0) :
    Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) j b = Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a b * y (Φ.ι0 l j) :=
  (Φ.φ0 l).injective (tendsto_nhds_unique (cl_lim_atEveryPrime Φ l x j b) (cl_atlim_atEveryPrime Φ l x a y hA hy (Φ.ι0 l j) b))

theorem cl_E_R1_atEveryPrime (hI : InAtEveryPrime p) (x : Φ.I 0) : ∃ (r : Φ.C 0) (F : Φ.J 0 → Φ.C 0), r ≠ 0 ∧ F ≠ 0 ∧
    ∀ j k, Φ.EtaCoordinatesAtLevelZero x j k = r * F j * F k := by
  obtain ⟨⟨r, yv, hr, he⟩, -⟩ := hI.r1 X (Φ.M 0) (Φ.z 0) (Φ.full 0) Φ.lev0 _ (levelClassesAtPoint_level_zero_atEveryPrime Φ x)
  have hE : ∀ j k, Φ.EtaCoordinatesAtLevelZero x j k = r * (Φ.z 0).G.frm ((Φ.z 0).c j) yv * (Φ.z 0).G.frm ((Φ.z 0).c k) yv := by
    intro j k
    show (Φ.z 0).G.frm ((Φ.z 0).c j) (fun i => (Φ.z 0).eta (Φ.x0 x) i k) = _
    simp only [he]
    exact cl_frm_smul _ _ _ _ _
  refine ⟨r, _, hr, ?_, hE⟩
  intro h0
  apply eta_level_zero_ne_zero₃_atEveryPrime Φ x
  funext i k
  rw [he]
  have : (Φ.z 0).G.frm ((Φ.z 0).c k) yv = 0 := congrFun h0 k
  rw [this, mul_zero]; rfl

theorem cl_Eaa_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsToClass l x y)
    (hy : y (Φ.ι0 l a) = 1) : Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) a a ≠ 0 := by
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
  have h1 := ancestorZero_eta_coord_eq_mul_atEveryPrime Φ l x a y hA hy j j
  rw [hE, hE a j, hFa] at h1
  simp only [mul_zero, zero_mul] at h1
  have : r * (F j * F j) = 0 := by rw [← h1]; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hr
  · exact mul_self_eq_zero.mp h

theorem cl_atuniq_atEveryPrime (hI : InAtEveryPrime p) (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsToClass l x y)
    (hy : y (Φ.ι0 l a) = 1) (y' : Φ.J l → Φ.C 0) (hA' : Φ.PointTendsToClass l x y') (hy' : y' (Φ.ι0 l a) = 1) : y' = y := by
  funext j
  have h1 := (Φ.φ0 l).injective (tendsto_nhds_unique (cl_atlim_atEveryPrime Φ l x a y hA hy j a) (cl_atlim_atEveryPrime Φ l x a y' hA' hy' j a))
  exact (mul_left_cancel₀ (cl_Eaa_atEveryPrime Φ hI l x a y hA hy) h1).symm

theorem ancestorZero_at_restricted_point_atEveryPrime (l : ℕ) (x : Φ.I l) (a : Φ.J 0) (y : Φ.J l → Φ.C 0) (hA : Φ.PointTendsToClass l x y)
    (hy : y (Φ.ι0 l a) = 1) : Φ.PointTendsToClass 0 (Φ.ancestorZero l x) fun j => y (Φ.ι0 l j) := by
  intro b j j'
  simp only [limit_coord_level_zero_eq_atEveryPrime, show Φ.φ0 0 = RingHom.id _ from rfl, RingHom.id_apply]
  have : Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) j b * y (Φ.ι0 l j') - Φ.EtaCoordinatesAtLevelZero (Φ.ancestorZero l x) j' b * y (Φ.ι0 l j) = 0 := by
    rw [ancestorZero_eta_coord_eq_mul_atEveryPrime Φ l x a y hA hy j b, ancestorZero_eta_coord_eq_mul_atEveryPrime Φ l x a y hA hy j' b]; ring
  rw [this]
  exact tendsto_const_nhds

theorem cl_atpar_atEveryPrime (l : ℕ) (x' : Φ.I (l + 1)) (y' : Φ.J (l + 1) → Φ.C 0) (hA : Φ.PointTendsToClass (l + 1) x' y') :
    Φ.PointTendsToClass l (Φ.par l x') fun j => y' ((Φ.s l).ι j) := by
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

end AbsoluteGrothendieck.LevelTower.Cl
