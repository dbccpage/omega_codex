import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.Clusters02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Classes.LevelZero02

namespace AbsoluteGrothendieck.LevelTower.Cl
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
open Classical
variable {p : ℕ} [Fact p.Prime]

section St
variable {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {z : PtAtEveryPrime M} {z' : PtAtEveryPrime M'} (s : StepAtEveryPrime z z')

theorem cluster_add_beta_prime_pow_smul₂_atEveryPrime {x' : z'.G.CC} {κ : z.G.CC} (h : s.Clu x' κ) (a : M.B) :
    s.Clu x' (κ + z.β ((p : ℤ_[p]) ^ s.k • a)) := by
  obtain ⟨κ0, a1, h1, rfl⟩ := h
  refine ⟨κ0, a1 + a, h1, ?_⟩
  rw [smul_add, cl_beta_add_atEveryPrime]; ring

theorem cluster_eq_add_beta_prime_pow_smul_atEveryPrime {μ C : ℝ} (hF : s.Fine μ C) {x' : z'.G.CC} {κ1 κ2 : z.G.CC} (hc : z'.Cl x')
    (h1 : s.Clu x' κ1) (h2 : s.Clu x' κ2) : ∃ a : M.B, κ2 = κ1 + z.β ((p : ℤ_[p]) ^ s.k • a) := by
  obtain ⟨κ0, a1, n1, rfl⟩ := h1
  obtain ⟨κ0', a2, n2, rfl⟩ := h2
  obtain ⟨κ, nκ, hκ⟩ := hF.2.2.2.1 x' hc
  have d1 : ‖x' - s.φ κ0‖ ≤ μ := (n1.2 κ nκ.1).trans hκ
  have d2 : ‖x' - s.φ κ0'‖ ≤ μ := (n2.2 κ nκ.1).trans hκ
  have d3 : ‖κ0 - κ0'‖ ≤ μ := by
    rw [← s.φ_norm, map_sub]
    have : s.φ κ0 - s.φ κ0' = -(x' - s.φ κ0) + (x' - s.φ κ0') := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ d2)
    rwa [norm_neg]
  obtain ⟨a3, ha3⟩ := hF.2.1 κ0 κ0' n1.1 n2.1 d3
  refine ⟨a3 + a2 - a1, ?_⟩
  rw [ha3, smul_sub, smul_add, cl_beta_sub_atEveryPrime, cl_beta_add_atEveryPrime]; ring

theorem cl_cnt_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) {μ C : ℝ} (hF : s.Fine μ C) {n n' : ℕ} (R : Fin n → z.G.CC)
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
      obtain ⟨a, ha⟩ := cluster_eq_add_beta_prime_pow_smul_atEveryPrime s hF hcl' h (hc x')
      have e1 : R (par x') = R x + z.β (b + (p : ℤ_[p]) ^ s.k • a - clu x') := by
        rw [cl_beta_sub_atEveryPrime, cl_beta_add_atEveryPrime]; linear_combination ha
      have hx : R x = R (par x') := hRs.2.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)) _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (par x'))) ⟨_, e1⟩
      have hx' : par x' = x := (hR hx).symm
      refine ⟨hx', fun i => ⟨a i, ?_⟩⟩
      rw [hx'] at ha
      have e2 : z.β (clu x') = z.β (b + (p : ℤ_[p]) ^ s.k • a) := by
        rw [cl_beta_add_atEveryPrime]; linear_combination ha
      rw [cl_beta_inj_atEveryPrime hI z e2]
      simp [Pi.smul_apply, smul_eq_mul]
    · rintro ⟨hx, hd⟩
      choose d hd using hd
      have hb : b = clu x' + (p : ℤ_[p]) ^ s.k • (-d) := funext fun i => by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        linear_combination -(hd i)
      have h3 := cluster_add_beta_prime_pow_smul₂_atEveryPrime s (hc x') (-d)
      rw [hx] at h3
      convert h3 using 1
      rw [hb, cl_beta_add_atEveryPrime]; ring
  simp only [key]

end St
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (Φ : FamAtEveryPrime A)

theorem sum_multiplicity_children_in_cluster_atEveryPrime (hI : ClassesOfPointAtEveryPrime p) (l : ℕ) (x : Φ.I l) (b : (Φ.M l).B) :
    ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentModLevel₂ l (Φ.clu l x') b), Φ.m (l + 1) x' = Φ.m l x := by
  refine cl_ev_const ((((Φ.reps l).and (Φ.reps (l + 1))).and (((eventually_multiplicity_rep_eq₇_atEveryPrime Φ l).and (eventually_multiplicity_rep_eq₇_atEveryPrime Φ (l + 1))).and
    (Filter.eventually_all.mpr (Φ.limitVector_eventually l)))).mono fun t h => ?_)
  obtain ⟨μ, C, -, hF⟩ := Φ.fine t l
  have h1 := cl_cnt_atEveryPrime (Φ.st t l) hI hF (fun x => Φ.rep l x t) (fun x => Φ.rep (l + 1) x t) h.1.1.1 h.1.1.2
    h.1.2.1 h.1.2.2 (Φ.par l) (Φ.clu l) (fun x' => h.2.2 x') x b
  calc ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentModLevel₂ l (Φ.clu l x') b), Φ.m (l + 1) x'
      = ∑ x' ∈ Finset.univ.filter (fun x' => Φ.par l x' = x ∧ Φ.CongruentModLevel₂ l (Φ.clu l x') b),
          (Φ.zt t (l + 1)).m (Φ.rep (l + 1) x' t) := Finset.sum_congr rfl fun x' _ => (h.2.1.2 x').symm
    _ = (Φ.zt t l).m (Φ.rep l x t) := by convert h1; exact Iff.rfl
    _ = Φ.m l x := h.2.1.1 x

end

end AbsoluteGrothendieck.LevelTower.Cl
