import Gln.GaussianModel.AllRanks.Zeta.EulerProduct.TestFunctions

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Grand.Jacquet
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsRapid IsBruhat hat power norm_power continuous_power)
open scoped Classical SchwartzMap
variable {E : Type} [Field E] [NumberField E]
variable {a b N : ℕ} {S : Finset (Place E)} {A X : Mat a b E} {v : Place E} {δ : ℝ}

abbrev RealMat (a b : ℕ) (E : Type) [Field E] := Fin a × Fin b → mixedEmbedding.mixedSpace E

def realMat (X : Mat a b E) : RealMat a b E := fun p => arch (X p.1 p.2)

theorem realMat_congr {Y : Mat a b E} (r : X.map arch = Y.map arch) : realMat X = realMat Y := funext fun i => congr($r i.1 i.2)

structure IsProduct (φ : RealMat a b E → ℂ) (F : Mat a b E → ℂ) : Prop where
  bruhat : IsBruhat F
  product : ∃ c : (∀ v : Place E, Matrix (Fin a) (Fin b) (v.adicCompletion E)) → ℂ, ∀ X, F X = φ (realMat X) * c fun v => X.map (ev v)

def InCell (S : Finset (Place E)) (δ : ℝ) (A X : Mat a b E) : Prop := ∀ i j v, ‖ev v (X i j - A i j)‖ ≤ if v ∈ S then δ else 1

def cellTest (φ : RealMat a b E → ℂ) (S : Finset (Place E)) (δ : ℝ) (A X : Mat a b E) : ℂ := if InCell S δ A X then φ (realMat X) else 0

theorem inCell_iff (w : Whole S A) : InCell S δ A X ↔ Whole S X ∧ ∀ v ∈ S, ∀ i j, ‖X.map (ev v) i j - ev v (A i j)‖ ≤ δ := by
  have (v : Place E) (o : v ∉ S) (i j) : ‖ev v (X i j) - ev v (A i j)‖ ≤ 1 ↔ ‖ev v (X i j)‖ ≤ 1 := by
    rw [← mem_integers, ← mem_integers, sub_eq_add_neg]
    exact add_mem_cancel_right (neg_mem (mem_integers.2 (w v o i j)))
  simp only [InCell, map_sub]
  refine ⟨fun m => ⟨fun v o i j => (this v o i j).1 (by simpa only [o, ite_false] using m i j v), fun v o i j => (m i j v).trans (by simp [o])⟩, fun m i j v => ?_⟩
  split_ifs with o
  exacts [m.2 v o i j, (this v o i j).2 (m.1 v o i j)]

theorem usual_cellTest (w : Whole S A) (φ) : IsUsual S (cellTest φ S δ A) :=
  ⟨fun z => ((inCell_iff w).1 (ite_ne_right_iff.1 z).1).1,
    fun p q r e => if_congr (by simp +contextual only [inCell_iff w, p, q, e]) (congrArg _ (realMat_congr r)) rfl⟩

theorem bruhat_cellTest (w : Whole S A) (p : 0 < δ) (φ : 𝓢(RealMat a b E, ℂ)) : IsBruhat (cellTest φ S δ A) := by
  obtain ⟨N, ne, l⟩ := exists_nat_small S (ε := fun v => min δ (δ + ‖fun i j => ev v (A i j)‖)⁻¹) fun v => by positivity
  simp only [lt_min_iff] at l
  refine Bruhat.of_slices ne (fun y z i v => ?_) (fun y u m => if_congr (forall₃_congr fun i j v => ?_) (congrArg _ (funext fun i => ?_)) rfl)
    fun y => ⟨if InCell S δ A (of y.curry) then φ else 0, fun u => ?_⟩
  · obtain ⟨out, near⟩ := (inCell_iff w).1 (ite_ne_right_iff.1 z).1
    rw [map_mul, map_natCast]
    by_cases o : v ∈ S
    · exact (norm_mul_le_of_le (l v o).2.le ((norm_le_norm_sub_add _ _).trans (add_le_add (near v o i.1 i.2)
        ((norm_le_pi_norm (fun j => ev v (A i.1 j)) i.2).trans (norm_le_pi_norm (fun i j => ev v (A i j)) i.1))))).trans inv_mul_le_one
    · exact (norm_mul_le_of_le (norm_nat_le v N) (out v o i.1 i.2)).trans (one_mul _).le
  · have : ‖ev v (u (i, j))‖ ≤ if v ∈ S then δ else 1 := ((m _).2 v).trans (by split_ifs with o; exacts [(l v o).1.le, norm_nat_le v N])
    simp only [of_apply, Function.curry_apply, Pi.add_apply, add_sub_right_comm, map_add]
    exact ⟨fun h => by simpa only [add_sub_cancel_right] using (norm_sub_le_max ..).trans (max_le h this),
      fun h => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h this)⟩
  · simp [realMat, norm_le_zero_iff.1 (m _).1]
  · have : InCell S δ A (of (fun i => withArch (u i) (y i)).curry) ↔ InCell S δ A (of y.curry) := by simp [InCell]
    simp only [cellTest, this]
    split_ifs
    exacts [congrArg φ (funext fun i => arch_withArch ..), rfl]

theorem product_cellTest (w : Whole S A) (p : 0 < δ) (φ : 𝓢(RealMat a b E, ℂ)) : IsProduct φ (cellTest φ S δ A) :=
  ⟨bruhat_cellTest w p φ, fun x => if ∀ i j v, ‖x v i j - ev v (A i j)‖ ≤ if v ∈ S then δ else 1 then 1 else 0, fun X => by
    rw [mul_ite, mul_one, mul_zero]
    exact if_congr (by simp only [InCell, map_sub, map_apply]) rfl rfl⟩

theorem close_of_cellTest {φ : RealMat a b E → ℂ} (s : ∀ u, φ u ≠ 0 → dist u (realMat A) ≤ δ) (z : cellTest φ S δ A X ≠ 0) : Close S δ X A := fun i j => by
  rw [cellTest, ite_ne_right_iff] at z
  refine ⟨?_, fun v m => (z.1 i j v).trans (by simp [m])⟩
  rw [map_sub, ← dist_eq_norm]
  exact (dist_le_pi_dist (realMat X) (realMat A) (i, j)).trans (s _ z.2)

theorem norm_cellTest {φ : RealMat a b E → ℂ} (pos : ∀ u, ‖φ u‖ = φ u) (X) : ‖cellTest φ S δ A X‖ = cellTest φ S δ A X := by
  rw [cellTest]; split_ifs <;> simp [pos]

theorem cellTest_self (p : 0 < δ) (φ) : cellTest φ S δ A A = φ (realMat A) := ite_eq_left fun i j v => by split_ifs <;> simp [p.le]

theorem exists_real_bump (x : RealMat a b E) (p : 0 < δ) : ∃ φ : 𝓢(RealMat a b E, ℂ), (∀ u, ‖φ u‖ = φ u) ∧ φ x = 1 ∧ ∀ u, φ u ≠ 0 → dist u x ≤ δ := by
  let c : ContDiffBump x := ⟨_, _, half_pos p, half_lt_self p⟩
  obtain ⟨φ, e⟩ : ∃ φ : 𝓢(RealMat a b E, ℂ), ∀ u, φ u = c u :=
    ⟨(c.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp c.contDiff), fun _ => rfl⟩
  exact ⟨φ, by simp [e, c.nonneg], by simpa [e] using c.one_of_mem_closedBall (Metric.mem_closedBall_self c.rIn_pos.le),
    fun u z => le_of_not_ge fun l => z (by simp [e, c.zero_of_le_dist l])⟩

theorem exists_test_bump (w : Whole S A) (p : 0 < δ) : ∃ F, (∃ φ : 𝓢(RealMat a b E, ℂ), IsProduct φ F) ∧
    IsUsual S F ∧ (∀ X, ‖F X‖ = F X) ∧ F A = 1 ∧ ∀ X, F X ≠ 0 → Close S δ X A := by
  obtain ⟨φ, pos, one, near⟩ := exists_real_bump (realMat A) p
  exact ⟨_, ⟨φ, product_cellTest w p φ⟩, usual_cellTest w φ, norm_cellTest pos, (cellTest_self p φ).trans one, fun _ => close_of_cellTest near⟩

theorem exists_bump (w : Whole S A) (p : 0 < δ) : ∃ Φ : Mat a b E → ℝ,
    IsBruhat (fun X => (Φ X : ℂ)) ∧ IsUsual S (fun X => (Φ X : ℂ)) ∧ (∀ X, 0 ≤ Φ X) ∧ Φ A = 1 ∧ ∀ X, Φ X ≠ 0 → Close S δ X A := by
  obtain ⟨F, ⟨φ, b⟩, u, pos, one, near⟩ := exists_test_bump w p
  refine ⟨(‖F ·‖), ?_⟩
  simp only [pos]
  exact ⟨b.1, u, by simpa [one]⟩

end Grand.Jacquet
