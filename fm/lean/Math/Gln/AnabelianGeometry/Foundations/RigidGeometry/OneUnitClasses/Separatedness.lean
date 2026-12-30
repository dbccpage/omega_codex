import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.OrthogonalDecomposition
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordFunctionClass.Reduction
import Gln.AnabelianGeometry.Foundations.Curves.ChartReadings.DegreeZero
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
variable {K : Type} [NormedCommRing K]

theorem norm_natCast_le_one_of_cover (C : Ce K) (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
  have := C.um.1
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih C.um.2.2.1)

theorem norm_one_add_pow_prime_sub_one_le_max₂ (C : Ce K) {l : ℕ} (hl : l.Prime) (z : K) (hz : ‖z‖ ≤ 1) :
    ‖(1 + z) ^ l - 1‖ ≤ max (‖(l : K)‖ * ‖z‖) (‖z‖ ^ l) := by
  have := C.um.1
  have e : (1 + z) ^ l - 1 = ∑ m ∈ (Finset.range (l + 1)).erase 0, z ^ m * 1 ^ (l - m) * (l.choose m : K) := by
    rw [add_comm, add_pow, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 (Nat.succ_pos l))]
    simp
  rw [e]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (le_max_of_le_right (by positivity)) ?_
  intro m hm
  obtain ⟨hm0, hm⟩ := Finset.mem_erase.1 hm
  have hml : m ≤ l := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
  rw [one_pow, mul_one]
  rcases hml.lt_or_eq with h | h
  · obtain ⟨q, hq⟩ := hl.dvd_choose_self hm0 h
    rw [hq]
    push_cast
    refine le_max_of_le_left ?_
    calc ‖z ^ m * ((l : K) * (q : K))‖ ≤ ‖z ^ m‖ * (‖(l : K)‖ * ‖(q : K)‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖z‖ * (‖(l : K)‖ * 1) := by
          gcongr
          · exact (norm_pow_le' z (Nat.pos_of_ne_zero hm0)).trans (pow_le_of_le_one (norm_nonneg _) hz hm0)
          · exact norm_natCast_le_one_of_cover C q
      _ = ‖(l : K)‖ * ‖z‖ := by ring
  · subst h
    simp only [Nat.choose_self, Nat.cast_one, mul_one]
    exact le_max_of_le_right (norm_pow_le' z (Nat.pos_of_ne_zero hm0))

theorem prime_nsmul_component_succ (C : Ce K) {l : ℕ} (y : C.Z l) (n : ℕ) : l • C.at y (n + 1) = C.at y n := by
  have h := congrFun (AddMonoidHom.mem_ker.mp y.2) n
  simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply,
    Pi.zero_apply, sub_eq_zero] at h
  have h' := congrArg Subtype.val h
  simpa [Ce.at] using h'

theorem unitClass_pow_eq_nsmul (h1 : N1) (C : Ce K) (u : K) (hu : IsUnit u) (n : ℕ) : C.cl (u ^ n) = n • C.cl u := by
  induction n with
  | zero => simpa using unitClass_one₂ C
  | succ n ih =>
    rw [pow_succ, ((h1 K C).2.1 _ _ (hu.pow n) hu).1, ih, succ_nsmul]

theorem unitClass_mem_filtration (C : Ce K) {ρ : ℝ} (u : K) (hu : U1 u) (hρ : ‖u - 1‖ ≤ ρ) : C.cl u ∈ C.G ρ :=
  AddSubgroup.subset_closure ⟨u, ⟨hu, hρ⟩, rfl⟩

theorem exists_prime_pow_nsmul_mem_filtration (h1 : N1) (C : Ce K) {l : ℕ} (hl : l.Prime) (hll : ‖(l : K)‖ < 1) {ρ : ℝ} (hρ : 0 < ρ)
    (g : C.Q) (hg : g ∈ C.G 1) : ∃ k : ℕ, l ^ k • g ∈ C.G ρ := by
  obtain ⟨z, -, hz1, -, rfl⟩ := ((h1 K C).2.2 1 zero_le_one).1 g |>.1 hg
  set t := ‖z‖ with ht
  have t0 : 0 ≤ t := norm_nonneg _
  set s := max ‖(l : K)‖ (t ^ (l - 1)) with hs
  have hl1 : l - 1 ≠ 0 := by have := hl.two_le; omega
  have s1 : s < 1 := max_lt hll (pow_lt_one₀ t0 hz1 hl1)
  have s0 : 0 ≤ s := le_max_of_le_left (norm_nonneg _)
  have key : ∀ k : ℕ, ‖(1 + z) ^ (l ^ k) - 1‖ ≤ s ^ k * t := by
    intro k
    induction k with
    | zero => simp [ht]
    | succ k ih =>
      set w := (1 + z) ^ (l ^ k) - 1 with hw
      have hwt : ‖w‖ ≤ t := ih.trans (mul_le_of_le_one_left t0 (pow_le_one₀ s0 s1.le))
      have e : (1 + z) ^ (l ^ (k + 1)) = (1 + w) ^ l := by rw [hw, pow_succ, pow_mul]; ring
      rw [e]
      refine (norm_one_add_pow_prime_sub_one_le_max₂ C hl w (hwt.trans hz1.le)).trans (max_le ?_ ?_)
      · calc ‖(l : K)‖ * ‖w‖ ≤ s * (s ^ k * t) := mul_le_mul (le_max_left _ _) ih (norm_nonneg _) s0
          _ = s ^ (k + 1) * t := by ring
      · have hl' : l = (l - 1) + 1 := by have := hl.two_le; omega
        calc ‖w‖ ^ l = ‖w‖ ^ (l - 1) * ‖w‖ := by rw [← pow_succ, ← hl']
          _ ≤ s * (s ^ k * t) := mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hwt _).trans (le_max_right _ _)) ih
              (norm_nonneg _) s0
          _ = s ^ (k + 1) * t := by ring
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hρ s1
  refine ⟨k, ?_⟩
  have hz : U1 (1 + z) := by simpa [U1] using hz1
  obtain ⟨v, -, hv, -⟩ := (h1 K C).1 _ hz
  have hu : IsUnit (1 + z) := IsUnit.of_mul_eq_one _ hv
  rw [← unitClass_pow_eq_nsmul h1 C _ hu]
  have b := key k
  have b2 : s ^ k * t ≤ s ^ k := mul_le_of_le_one_right (pow_nonneg s0 _) hz1.le
  refine unitClass_mem_filtration C _ ?_ (b.trans (b2.trans hk.le))
  exact lt_of_le_of_lt (b.trans (mul_le_of_le_one_left t0 (pow_le_one₀ s0 s1.le))) hz1

theorem compatibleSeq_eq_of_sub_mem_filtration (h2 : N2) (C : Ce K) {l : ℕ} (hl : l.Prime) (hll : ‖(l : K)‖ < 1) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (y y' : C.Z l) (h : ∀ n, C.at y n - C.at y' n ∈ C.G ρ) : y = y' := by
  have hs : ∀ n, C.at y' n ∈ C.G 1 ∧ l • C.at y' (n + 1) - C.at y' n ∈ C.G ρ := fun n =>
    ⟨(y'.1 n).2, by rw [prime_nsmul_component_succ C y' n, sub_self]; exact zero_mem _⟩
  exact (h2 l K C ρ (C.at y') hl hll h0 h1 hs).unique h (fun n => by rw [sub_self]; exact zero_mem _)

theorem eq_zero_of_forall_mem_filtration (h1 : N1) (C : Ce K) (g : C.Q) (h : ∀ δ > 0, g ∈ C.G δ) : g = 0 := by
  obtain ⟨z, hzh, hz1, -, rfl⟩ := ((h1 K C).2.2 (1 / 2) (by norm_num)).1 _ |>.1 (h _ (by norm_num))
  have h0 : C.h 0 = 0 := map_zero _
  have hz : ∀ δ > 0, ‖z‖ ≤ δ := by
    intro δ hδ
    have := (((h1 K C).2.2 δ hδ.le).2 z 0 hzh h0 hz1 (by simp)).1
    simp only [add_zero, unitClass_one₂, sub_zero] at this
    exact this (h δ hδ)
  have : z = 0 := by
    by_contra hne
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hne
    linarith [hz _ (half_pos hp)]
  rw [this, add_zero, unitClass_one₂]
