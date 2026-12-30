import Gln.GaussianModel.AllRanks.Chart.Cuts

noncomputable section

namespace Grand.Tube

open MeasureTheory Set Limit Ample
open scoped SchwartzMap

variable {n : ℕ} {N : Window} {c : Chain n} {F G χ χ' : AtomicBall n N → ℝ} {φ ψ : Test (Fin n) ℝ} {R S a a' t : ℝ} {k k' : ℤ}

theorem exists_weight_le {ι : Type} {R : ι → ℝ} {N : ι → Window} {χ : ∀ i, AtomicBall n (N i) → ℝ} (h : Weight R N χ) : ∃ A : ι → ℝ, Bounded R A ∧ ∀ i B, |χ i B| ≤ A i := by
  classical
  induction h with
  | const h => exact ⟨_, h.abs, fun _ _ => le_rfl⟩
  | cut => exact ⟨_, .const 1, fun _ _ => (abs_of_nonneg (cut_nonneg ..)).trans_le (cut_le_one ..)⟩
  | add _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, a.1.add b.1, fun i B => (abs_add_le ..).trans (add_le_add (a.2 i B) (b.2 i B))⟩
  | mul _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, a.1.mul b.1, fun i B => norm_mul_le_of_le (α := ℝ) (a.2 i B) (b.2 i B)⟩
  | @frames J s d f b u v h => ?_
  refine ⟨_, v.mul ((bounded_turns (n := n) (u.mul u)).mul u.abs), fun i B => (Finset.abs_sum_le_sum_abs ..).trans
    ((Finset.sum_le_card_nsmul _ _ _ fun j m => ?_).trans_eq (nsmul_eq_mul ..))⟩
  rcases eq_or_ne ((d i j).sum (f i j) B) 0 with z | z
  · rw [z, abs_zero]; positivity
  obtain ⟨x, p, rfl, w⟩ := Datum.exists_of_sum_ne z
  rw [Datum.ball, Datum.sum_ball, Datum.frame_forms, p.coords_forms, finsum_eq_sum_of_support_subset (s := turns n (b i * b i)), ← nsmul_eq_mul]
  · refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_card_nsmul _ _ _ fun γ _ => ?_)
    split_ifs
    exacts [le_trans (by simpa using (h i j m).le (p.1.act γ) 0 (by simp)) (le_abs_self (b i)), by simp]
  · exact Function.support_subset_iff.2 fun γ z => mem_turns ((h i j m).height p.1 w).1 ((h i j m).height (p.1.act γ) (ite_ne_right_iff.1 z).2).1

theorem converges_congr (h : Converges c N F) (z : F 0 = G 0) (e : ∀ t ∈ c.times N.mod, F (c.ball N t) = G (c.ball N t)) : Converges c N G := by
  rwa [Converges, indicator_congr e, z] at h

theorem total_add (h : Converges c N F) (h' : Converges c N G) :
    (Converges c N fun B => F B + G B) ∧ c.total N (fun B => F B + G B) = c.total N F + c.total N G := by
  simp only [Converges, Chain.total, indicator_add, add_sub_add_comm]
  exact ⟨h.add h', integral_add h h'⟩

theorem total_sub (h : Converges c N F) (h' : Converges c N G) :
    (Converges c N fun B => F B - G B) ∧ c.total N (fun B => F B - G B) = c.total N F - c.total N G := by
  simp only [Converges, Chain.total, indicator_sub, sub_sub_sub_comm ((c.times N.mod).indicator (fun t => F (c.ball N t)) _) ((c.times N.mod).indicator _ _)]
  exact ⟨h.sub h', integral_sub h h'⟩

theorem total_mul (c : Chain n) (a : ℝ) (F : AtomicBall n N → ℝ) : c.total N (fun B => a * F B) = a * c.total N F := by
  simp only [Chain.total, ← integral_const_mul, mul_sub, indicator_const_mul _ (fun t => F (c.ball N t)), indicator_const_mul _ fun _ => F 0]

theorem total_sum {A : Type*} {s : Finset A} {F : A → AtomicBall n N → ℝ} (h : ∀ a ∈ s, Converges c N (F a)) :
    (Converges c N fun B => ∑ a ∈ s, F a B) ∧ c.total N (fun B => ∑ a ∈ s, F a B) = ∑ a ∈ s, c.total N (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp [Converges, Chain.total]
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons, (ih h.2).2] using total_add h.1 (ih h.2).1

theorem half_smul (χ : AtomicBall n N → ℝ) (a : ℝ) (φ) (c) : half χ (a • φ) c = a * half χ φ c := by
  refine (congrArg _ (funext fun B => ?_)).trans (total_mul ..)
  obtain ⟨j, f, rfl⟩ := B.exists_frame
  simp only [AtomicBall.mass_ball, BallForms.m, Test.smul_apply, smul_eq_mul, integral_const_mul, mul_left_comm _ a, tsum_mul_left]

theorem fits_add (f : N.Fits φ) (g : N.Fits ψ) : N.Fits ⇑(φ + ψ) :=
  ⟨fun {x} z => (eq_or_ne (φ x) 0).elim (fun e => g.support (by simpa [e] using z)) f.support, fun a b => congrArg₂ (· + ·) (f.periodic a b) (g.periodic a b)⟩

theorem half_add (f : N.Fits φ) (g : N.Fits ψ) (h : Converges c N fun B => χ B * B.mass φ) (h' : Converges c N fun B => χ B * B.mass ψ) :
    half χ (φ + ψ) c = half χ φ c + half χ ψ c :=
  (total_congr (by simp [mass_zero, mul_add]) fun t m => by simp only [← c.mass_eq_ball N m, f, g, fits_add, map_add, mul_add]).trans (total_add h h').2

theorem half_sub_cut (h : Converges c N fun B => χ B * B.mass φ) (h' : Converges c N fun B => χ' B * B.mass φ) :
    half (fun B => χ B - χ' B) φ c = half χ φ c - half χ' φ c := by simpa only [half, sub_mul] using (total_sub h h').2

theorem hodge_smul (χ : AtomicBall n N → ℝ) (a : ℝ) (φ : 𝓢(Euc (Fin n), ℝ)) (c) : hodge χ ⇑(a • φ) c = a * hodge χ φ c := by
  simp [hodge, AtomicBall.zeroMass, integral_const_mul, mul_left_comm _ a, total_mul]

theorem hodge_add {φ ψ : 𝓢(Euc (Fin n), ℝ)} (h : Converges c N fun B => χ B * B.zeroMass φ) (h' : Converges c N fun B => χ B * B.zeroMass ψ) :
    hodge χ ⇑(φ + ψ) c = hodge χ φ c + hodge χ ψ c :=
  (congrArg _ (funext fun B => (congrArg (χ B * ·) (integral_add (φ.toBoundedContinuousFunction.integrable _)
    (ψ.toBoundedContinuousFunction.integrable _))).trans (mul_add ..))).trans (total_add h h').2

theorem hodge_sub_cut {φ} (h : Converges c N fun B => χ B * B.zeroMass φ) (h' : Converges c N fun B => χ' B * B.zeroMass φ) :
    hodge (fun B => χ B - χ' B) φ c = hodge χ φ c - hodge χ' φ c := by simpa only [hodge, sub_mul] using (total_sub h h').2

theorem hodge_eq_zero {φ : Euc (Fin n) → ℝ} (h : ∀ u, φ u = 0) (χ : AtomicBall n N → ℝ) (c) : hodge χ φ c = 0 := by
  simp [hodge, AtomicBall.zeroMass, h, Chain.total]

theorem mass_mirror_mirror (c : Chain n) (M : ℕ) [NeZero M] (t) (φ : Test (Fin n) ℝ) : c.mass M t φ.mirror.mirror = c.mass M t φ := by
  have e (ξ) : φ.mirror.mirror.mirror ξ = φ.mirror ξ := by rw [Test.mirror_mirror, Test.mirror_neg, add_self_div_two]
  apply le_antisymm <;> rw [← sub_nonneg, ← map_sub] <;> exact c.mass_nonneg_of_mirror M t (by simp [e])

theorem half_mirror_mirror {M : ℕ} [NeZero M] (l : φ.level ∣ M) (χ : AtomicBall n (.sym M) → ℝ) (c) : half χ φ.mirror.mirror c = half χ φ c := by
  have l' := (Test.level_mirror_dvd _).trans ((Test.level_mirror_dvd _).trans l)
  refine total_congr (by simp [mass_zero]) fun t m => ?_
  rw [← c.mass_eq_ball _ m (Window.fits_of_level l l), ← c.mass_eq_ball _ m (Window.fits_of_level l' l'), mass_mirror_mirror]

theorem InReach.cover_eq_one (h : InReach n N R k a) (h' : InReach n N R k' a') (m : c ∈ Omega N (reach n N R)) (e : t ∈ c.times N.mod)
    (z : exactCut N k' a' (c.ball N t) ≠ exactCut N k a (c.ball N t)) (l : coverHeight n N R ≤ S) : cover N S (c.ball N t) = 1 := by
  have := basicCut_sub R k a k' a' (c.ball N t)
  rw [h.basicCut_eq m e, h'.basicCut_eq m e, right_eq_mul₀ (sub_ne_zero.2 z)] at this
  exact (cover_le_one ..).antisymm (this.ge.trans ((mul_le_of_le_one_right (cover_nonneg ..) (cut_le_one ..)).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (indices_mono l) fun _ _ _ => Datum.sum_nonneg _ (fun x _ => Box.nonneg _ x) _)))

def _root_.Grand.Chart.step (U : Chart n N) (k k' : ℤ) (B : AtomicBall n N) : ℝ := U.ω B * (exactCut N k' 0 B - exactCut N k 0 B)

theorem _root_.Grand.Chart.IsBounded.exceptional_step {ι : Type} {R : ι → ℝ} {N : ι → Window} {U : ∀ i, Chart n (N i)} (h : Chart.IsBounded R U) {k k' : ι → ℤ}
    (hk : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs) (hk' : Bounded R fun i => (11 / 10 : ℝ) ^ (k' i).natAbs) :
    Exceptional R N fun i => (U i).step (k i) (k' i) :=
  ((h.exceptional_ω.mul_exactCut (a := fun _ => 0) hk' (.const _)).sub (h.exceptional_ω.mul_exactCut (a := fun _ => 0) hk (.const _))).congr fun _ _ => (mul_sub ..).symm

theorem _root_.Grand.Chart.IsBounded.adapted {ι : Type} {R : ι → ℝ} {N : ι → Window} {U : ∀ i, Chart n (N i)} (h : Chart.IsBounded R U) {k : ι → ℤ}
    (A : ∀ i, (U i).Adapted (k i)) : Bounded R fun i => (11 / 10 : ℝ) ^ (k i).natAbs :=
  (bounded_reach (n := n) h.size h.height).of_nonneg (fun _ => by positivity) fun i => ((A i).inReach le_rfl).index

theorem InReach.total_step (h : InReach n N R k 0) (h' : InReach n N R k' 0) (three : 3 ≤ N.size) (m : c ∈ Omega N (reach n N R)) (l : coverHeight n N R ≤ S)
    (v : ∀ i, Converges c N fun B => (Chart.of three i).step k k' B * F B) :
    c.total N (fun B => (exactCut N k' 0 B - exactCut N k 0 B) * F B) = ∑ i ∈ indices n N S, c.total N fun B => (Chart.of three i).step k k' B * F B := by
  rw [← (total_sum fun i _ => v i).2]
  simp only [Chart.step, ← Finset.sum_mul, ← cover_eq_sum]
  refine total_congr (by simp only [exactCut_origin c.dim_ne_zero]; simp) fun t e => ?_
  have := h.cover_eq_one (S := S) h' m e
  grind

variable {P : Type} [Places n P] {p : P}

theorem exists_inReach (m : c.InTube) (N k a) : ∃ R, InReach n N R k a ∧ c ∈ Omega N (reach n N R) := by
  obtain ⟨R, m⟩ := exists_mem_omega m N
  exact ⟨max R (max ((11 / 10) ^ k.natAbs) (Real.exp (2 * |a|))), ⟨le_trans (by simp) le_reach, le_trans (by simp) le_reach⟩, Omega_mono (le_trans (by simp) le_reach) m⟩

theorem converges_exact (m : (chain p).InTube) (k a) (f : N.Fits φ) : Converges (chain p) N fun B => exactCut N k a B * B.mass φ := by
  obtain ⟨R, h, m⟩ := exists_inReach m N k a
  exact converges_congr ((basic_basicCut (R := id) (N := fun _ => N) (k := fun _ => k) (a := fun _ => a) (.const _) (.const R) (.const _) (.const _)).converges_half 0 p f)
    (by rw [basicCut_origin (chain p).dim_ne_zero, exactCut_origin (chain p).dim_ne_zero]) fun t e => by rw [h.basicCut_eq m e]

theorem converges_exact_hodge (m : (chain p).InTube) (N k a) (φ : 𝓢(Euc (Fin n), ℝ)) : Converges (chain p) N fun B => exactCut N k a B * B.zeroMass φ := by
  obtain ⟨R, h, m⟩ := exists_inReach m N k a
  exact converges_congr ((basic_basicCut (R := id) (N := fun _ => N) (k := fun _ => k) (a := fun _ => a) (.const _) (.const R) (.const _) (.const _)).converges_hodge 0 p φ)
    (by rw [basicCut_origin (chain p).dim_ne_zero, exactCut_origin (chain p).dim_ne_zero]) fun t e => by rw [h.basicCut_eq m e]

theorem _root_.Grand.Chart.basic_step (U : Chart n N) (k k') : Basic id (fun _ => N) fun _ => U.step k k' :=
  (U.isBounded.exceptional_step (k := fun _ => k) (k' := fun _ => k') (.const _) (.const _)).basic

theorem InReach.half_step (h : InReach n N R k 0) (h' : InReach n N R k' 0) (three : 3 ≤ N.size) (m : chain p ∈ Omega N (reach n N R)) (l : coverHeight n N R ≤ S)
    (f : N.Fits φ) : half (exactCut N k' 0) φ (chain p) - half (exactCut N k 0) φ (chain p) = ∑ i ∈ indices n N S, half ((Chart.of three i).step k k') φ (chain p) :=
  have t := inTube_of_mem (Omega_subset m)
  (half_sub_cut (converges_exact t _ _ f) (converges_exact t _ _ f)).symm.trans (h.total_step h' three m l fun _ => (Chart.basic_step ..).converges_half 0 p f)

theorem InReach.hodge_step (h : InReach n N R k 0) (h' : InReach n N R k' 0) (three : 3 ≤ N.size) (m : chain p ∈ Omega N (reach n N R)) (l : coverHeight n N R ≤ S)
    (φ : 𝓢(Euc (Fin n), ℝ)) :
    hodge (exactCut N k' 0) φ (chain p) - hodge (exactCut N k 0) φ (chain p) = ∑ i ∈ indices n N S, hodge ((Chart.of three i).step k k') φ (chain p) :=
  have t := inTube_of_mem (Omega_subset m)
  (hodge_sub_cut (converges_exact_hodge t _ _ _ φ) (converges_exact_hodge t _ _ _ φ)).symm.trans
    (h.total_step h' three m l fun _ => (Chart.basic_step ..).converges_hodge 0 p φ)

end Grand.Tube
