import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.BoundedFrames

namespace ArthurParameters.Spectator.Round

open Function Module Filter Plane Finsupp

noncomputable section

variable {k G J : Type} [Field k] {ℜ : (base k 5).Alg} {q b m n c : ℕ} [AddCommGroup G] [Fintype J]

structure HasWeightedRankBoundCost (c : ℕ) (x : ℝ) (w : Bundle ℜ →₀ ℝ) : Prop where
  degrees : ∀ W ∈ w.support, W.twist ≤ c ∧ W.c ≤ c
  cost : (w.sum fun W a => |a| * Fintype.card W.ι) ≤ x

namespace HasWeightedRankBoundCost

variable {x y : ℝ} {v w : Bundle ℜ →₀ ℝ}

theorem add (h : HasWeightedRankBoundCost c x v) (h' : HasWeightedRankBoundCost c y w) : HasWeightedRankBoundCost c (x + y) (v + w) := by
  classical
  refine ⟨fun W m => (Finset.mem_union.1 (support_add m)).elim (h.1 W) (h'.1 W), .trans ?_ (add_le_add h.2 h'.2)⟩
  rw [sum_of_support_subset _ support_add _ (by simp), sum_of_support_subset v Finset.subset_union_left _ (by simp),
    sum_of_support_subset w Finset.subset_union_right _ (by simp), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun W _ => by rw [← add_mul]; gcongr; exact abs_add_le ..

theorem smul {a : ℝ} (h : HasWeightedRankBoundCost c x w) (l : |a| ≤ y) : HasWeightedRankBoundCost c (y * x) (a • w) := by
  refine ⟨fun W m => h.1 W (support_smul m), .trans ?_ (mul_le_mul_of_nonneg_left h.2 ((abs_nonneg _).trans l))⟩
  rw [sum_smul_index (by simp), mul_sum]
  exact Finset.sum_le_sum fun W _ => by simp only [abs_mul, mul_assoc]; gcongr

theorem sum {w : J → Bundle ℜ →₀ ℝ} (h : ∀ i, HasWeightedRankBoundCost c x (w i)) : HasWeightedRankBoundCost c (∑ _ : J, x) (∑ i, w i) := by
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => constructor <;> simp
  | cons i s n ih => simpa only [Finset.sum_cons] using (h i).add ih

end HasWeightedRankBoundCost

@[simps!] def Plane.Quadratic.odd {K : Type} [CommRing K] [Algebra k K] {P : Plane k K c} {f : P.Line → G} (h : Quadratic f) : P.Line →+ G :=
  .mk' (fun L => f L - f (-L)) fun L M => by
    have := h (-L - M) L M
    rw [form] at this
    linear_combination (norm := abel_nf) -this

namespace Model

variable [Infinite k] (X : Model ℜ q b m) [IsMulCommutative ℜ.B]

def bundle (L : X.P.Line) : Bundle ℜ := ((L.nonempty_dual X.R .id).some.frame X.R).bundle

def theta (U : Bundle ℜ) : (X.I → ℝ) →ₗ[ℝ] Bundle ℜ →₀ ℝ :=
  Fintype.linearCombination ℝ fun i => single (kron (X.bundle (X.v i.1 i.2)) U) 1 - single (kron (X.bundle (-X.v i.1 i.2)) U) 1

theorem exists_linearCombination_eq_smul_theta {T : Set (X.I → ℝ)} (compact : IsCompact T) (h : ∀ x ∈ T, ∀ s, X.gram s x x ≤ 1) :
    ∃ (e n : ℕ) (sc : X.Φ.Scale e n) (U : Frame (lattice X.R sc.split₂.1 0)), ∀ x ∈ T, ∃ w, IsBoundedBundleCombination (48 * (2 * b + 2 + q)) w ∧
      ∀ (G : Type) [AddCommGroup G] [Module ℝ G] (ν : Bundle ℜ → G), AdditiveOn 0 ν →
        linearCombination ℝ ν w = linearCombination ℝ ν ((n ^ 2 : ℝ)⁻¹ • X.theta U.bundle x) := by
  classical
  let N := Fintype.card X.I + 1
  obtain ⟨e, n, sc, small, dual, pos⟩ := X.Φ.exists_scale
    ((X.eventually_small (compact.insert 0) (by simpa using h) N).and (X.eventually_dual.and (eventually_gt_atTop 0)))
  obtain ⟨U, _, _, card⟩ : ∃ U : Frame (lattice X.R sc.split₂.1 0), U.twist ≤ b ∧ U.c ≤ b ∧ Fintype.card U.ι ≤ b * n ^ 2 := by
    obtain rfl := sc.eq; exact X.frame ..
  refine ⟨e, n, sc, U, fun x hx => ?_⟩
  have zero := zero_mem (ℜ.deg (0 : ℤ))
  have key {L} (h : X.Small n L) : ∃ w, HasWeightedRankBoundCost (48 * (2 * b + 2 + q)) (3 * (b * n ^ 2) + 3 * (b * n ^ 2)) w ∧
      ∀ (G : Type) [AddCommGroup G] [Module ℝ G] (ν : Bundle ℜ → G) (hν : AdditiveOn 0 ν), linearCombination ℝ ν w = (quadratic_cls U hν).odd L := by
    have H {L} (h : X.Small n L) (a : ℝ) (one : |a| = 1) :
        ∃ V : Frame (lattice X.R sc.split₂.1 L), HasWeightedRankBoundCost (48 * (2 * b + 2 + q)) (3 * (b * n ^ 2)) (single V.bundle a) := by
      obtain ⟨D, _, _⟩ := dual e sc L h
      refine ⟨D.mul U (add_zero L), fun W m => ?_, ?_⟩
      · obtain rfl := Finset.mem_singleton.1 (support_single_subset m)
        simp only; omega
      · rw [sum_single_index (by simp), one, one_mul]
        exact_mod_cast (Fintype.card_prod (Fin 3) U.ι).trans_le (by simpa using card)
    obtain ⟨V, a⟩ := H h 1 abs_one
    obtain ⟨W, b⟩ := H (L := -L) ⟨neg_mem h.mem, by simpa using h.lt⟩ (-1) (by simp)
    exact ⟨_, a.add b, fun G _ _ ν hν => by simp [V.cls_eq hν zero, W.cls_eq hν zero, sub_eq_add_neg]⟩
  obtain ⟨w, cost, hw⟩ := key <| small x (.inr hx) (fun i => ⌊n * x i⌋) <| (pi_norm_le_iff_of_nonneg N.cast_nonneg).2 fun i => by
    simpa [abs_sub_comm, Int.abs_fract] using (Int.fract_lt_one (n * x i)).le.trans (Nat.one_le_cast.2 (Nat.succ_pos _) : (1 : ℝ) ≤ N)
  choose v costs hv using fun i => key <| small 0 (.inl rfl) (Pi.single i N) <| (pi_norm_le_iff_of_nonneg N.cast_nonneg).2 fun j => by
    obtain rfl | n := eq_or_ne j i
    exacts [by simp, by simp [n]]
  have total := (cost.add (.sum fun i => (costs i).smul (a := Int.fract (n * x i) / N) (y := 1 / N)
    (by rw [abs_div, Int.abs_fract, Nat.abs_cast]; gcongr; exact (Int.fract_lt_one _).le))).smul (abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n ^ 2 : ℝ)⁻¹)).le
  have ne : (N : ℝ) ≠ 0 := by positivity
  refine ⟨_, ⟨total.1, total.2.trans ?_⟩, fun G _ _ ν hν => ?_⟩
  · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    grw [show (Fintype.card X.I : ℝ) ≤ N from mod_cast Nat.le_succ _]
    field_simp
    norm_cast
    omega
  have cls {L} (h : L ∈ X.Φ.eigen) : ν (kron (X.bundle L) U.bundle) = (lattice X.R sc.split₂.1 ((n : ℤ) • L)).cls ν :=
    let ⟨V, e⟩ := (L.nonempty_dual X.R .id).some.exists_frame (sc.sim h).2 U (add_zero _); ((V.cls_eq hν zero).trans (congrArg ν e)).symm
  have odd (s i) : ν (kron (X.bundle (X.v s i)) U.bundle) - ν (kron (X.bundle (-X.v s i)) U.bundle) = (n : ℤ) • (quadratic_cls U hν).odd (X.v s i) := by
    rw [cls (X.eigen ..), cls (neg_mem (X.eigen ..)), ← map_zsmul, smul_neg]; rfl
  have one (i : X.I) : X.comb (Pi.single i N) = (N : ℤ) • X.v i.1 i.2 := by simp [comb, Pi.single_apply]
  simp only [theta, Fintype.linearCombination_apply, map_smul, map_add, map_sum, map_sub, linearCombination_single, one_smul, odd, hw G ν hν, hv _ G ν hν, one]
  rw [comb, map_sum, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_zsmul, map_zsmul, Int.fract]
  match_scalars
  field_simp
  ring

variable [Module.Finite (base k 5).A ℜ.B]

theorem pairing_theta (N : (variety ℜ).Mod) [Module.Finite ℜ.B N] (U : Bundle ℜ) {x y} {δ : ℝ} (h : ∀ s, X.gram s x y = δ) :
    linearCombination ℝ (fun V => linearCombination ℝ (fun W => hilb (times N (kron V W))) (X.theta U y)) (X.theta U x) =
      (-2 * δ) • second (hilb (times N (kron U U))) := by
  have H (L M) : hilb (times N (kron (kron (X.bundle L) U) (kron (X.bundle M) U))) = twisted X.R (times N (kron U U)) (L + M) := by
    obtain ⟨V, e⟩ := (L.nonempty_dual X.R .id).some.exists_frame (L' := L) ⟨1, by simp⟩ ((M.nonempty_dual X.R .id).some.frame X.R) rfl
    rw [hilb_swap, hilb_kron, twisted_eq _ V, e]; rfl
  have sum := X.sum_form (times N (kron U U)) (a := fun i : X.I × X.I => x i.1 * y i.2) (L := fun i => X.v i.1.1 i.1.2) (M := fun i => X.v i.2.1 i.2.2)
    fun s => by rw [Fintype.sum_prod_type, X.sum_dot, h]
  have quad := quadratic_twisted X.R (times N (kron U U))
  generalize twisted X.R (times N (kron U U)) = f at H sum quad
  rw [show -2 * δ = 4 * (-δ / 2) by ring, mul_smul, ← sum, Fintype.sum_prod_type]
  simp only [theta, Fintype.linearCombination_apply, map_smul, map_sum, map_sub, linearCombination_single, one_smul, H, ← Finset.sum_sub_distrib, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  generalize X.v i.1 i.2 = L, X.v j.1 j.2 = M
  have : quad.bilin L M - quad.bilin L (-M) - quad.bilin (-L) M + quad.bilin (-L) (-M) = (4 : ℝ) • quad.bilin L M := by
    simp only [map_neg, AddMonoidHom.neg_apply]; module
  simp only [Quadratic.bilin, AddMonoidHom.mk'_apply, form] at this ⊢
  linear_combination (norm := module) (x i * y j) • this

include X in
theorem hasBall (l : 5 ^ n ≤ m) : HasBall ℜ (48 * (2 * b + 2 + q)) n := by
  obtain ⟨a, iso⟩ := X.exists_isometry l
  let A (u : EuclideanSpace ℝ (Fin n)) := ∑ i, u i • a i
  obtain ⟨e, t, sc, U, H⟩ := X.exists_linearCombination_eq_smul_theta ((isCompact_closedBall 0 1).image (f := A) (by fun_prop)) <| Set.forall_mem_image.2 fun u h s => by
    simpa [A, iso, ← sq, EuclideanSpace.real_norm_sq_eq] using pow_le_one₀ (n := 2) (norm_nonneg u) (mem_closedBall_zero_iff.1 h)
  replace H (u) (h : ‖u‖ ≤ 1) := H (A u) ⟨u, mem_closedBall_zero_iff.2 h, rfl⟩
  refine ⟨fun i => (t ^ 2 : ℝ)⁻¹ • X.theta U.bundle (a i), fun u h => (H u h).imp fun w h => ⟨h.1, fun ν hν => ?_⟩, fun N right d pos big u hu => ?_⟩
  · simp [h.2 ℝ ν (additiveOn_zero hν), A, Finset.mul_sum, mul_left_comm]
  obtain ⟨D, le, deg⟩ := X.exists_degree (toMod N) big
  have : 0 < D := by linarith
  obtain ⟨w, cheap, hw⟩ := H (-(d / (2 * D)) • u) <| by
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]; exact (mul_le_of_le_one_left (norm_nonneg _) (div_le_one_of_le₀ (by linarith) (by positivity))).trans hu
  refine ⟨w, cheap, fun i => ?_⟩
  have fix (j x) (h : x ∈ X.P.S j 0) : (X.Φ.F₂ ^ e) x = x := iterate_fixed (X.fixes h) e
  have ne : (t : ℝ) ≠ 0 := by simpa using sc.split₂.pos.2.ne'
  replace hw := hw _ (fun V => linearCombination ℝ (fun W => hilb (times (toMod N) (kron V W))) (X.theta U.bundle (a i))) fun A B C h => by
    simp only [hilb_kron, fun W => additiveOn_hilb (times (toMod N) W) (zero_smul _) A B C h, linearCombination_apply, smul_add, sum_add]
  rw [map_smul, X.pairing_theta _ _ (δ := -(d / (2 * D)) * u i) (by simp [A, iso]), hilb_kron, X.second_times _ fix, X.second_times _ fix, deg] at hw
  replace hw := (congrArg ((t ^ 2 : ℝ)⁻¹ • ·) hw).trans (by match_scalars; field_simp : _ = (d * u i) • (1 : Germ (atTop : Filter ℤ) ℝ))
  have coe (w : Bundle ℜ →₀ ℝ) (f : Bundle ℜ → ℤ → ℝ) :
      linearCombination ℝ (fun V => (f V : Germ (atTop : Filter ℤ) ℝ)) w = ↑fun j => linearCombination ℝ (f · j) w := by
    induction w using induction_linear <;> simp only [map_zero, map_add, linearCombination_single, *] <;> rfl
  simp only [fun V W => (hilb_comm _ V W).trans (hilb_sections N right V W), coe, ← Germ.coe_one, ← Germ.coe_smul] at hw
  filter_upwards [Germ.coe_eq.1 hw] with j h
  simpa [linearCombination_apply, sum_smul_index, mul_sum, mul_assoc, mul_left_comm] using h

end Model

end

end ArthurParameters.Spectator.Round
