import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.IntersectionPairing
import Gln.GaussianModel.ArthurParameters.HermitianCurveAlgebras.RoundBall.GramMatrix

namespace ArthurParameters.Spectator.Round.Model

open Function Module Filter Plane Line Topology

noncomputable section

variable {k : Type} [Field k] [Infinite k] {ℜ : (base k 5).Alg} {q b m : ℕ} (X : Model ℜ q b m) {L : X.P.Line} (s : X.ι)

abbrev I := X.ι × Fin m

def comb (z : X.I → ℤ) : X.P.Line := ∑ i, z i • X.v i.1 i.2

theorem comb_mem (z) : X.comb z ∈ X.Φ.eigen := sum_mem fun _ _ => zsmul_mem (X.eigen ..) _

open Classical in
def gram : LinearMap.BilinForm ℝ (X.I → ℝ) :=
  -((X.part s).dot X.P.h₁ X.P.h₂)⁻¹ • Matrix.toBilin' (.of fun i j => (X.part s).dot (X.v i.1 i.2) (X.v j.1 j.2))

theorem gram_apply (x y) : X.gram s x y = -((X.part s).dot X.P.h₁ X.P.h₂)⁻¹ * ∑ i, ∑ j, x i * y j * (X.part s).dot (X.v i.1 i.2) (X.v j.1 j.2) := by
  simp [gram, Matrix.toBilin'_apply, mul_right_comm _ (y _)]

theorem sum_dot (x y) : ∑ i, ∑ j, x i * y j * (X.part s).dot (X.v i.1 i.2) (X.v j.1 j.2) = -X.gram s x y * (X.part s).dot X.P.h₁ X.P.h₂ := by
  have := (X.part s).dot_pos
  rw [gram_apply]
  field_simp

theorem dot_comb (z) : (X.part s).dot (X.comb z) (X.comb z) = -X.gram s (z ·) (z ·) * (X.part s).dot X.P.h₁ X.P.h₂ := by
  rw [← sum_dot, comb, map_sum (X.part s).dot, AddMonoidHom.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => (map_sum ..).trans (Finset.sum_congr rfl fun j _ => by simp; ring)

theorem continuous_gram : Continuous fun x => X.gram s x x := by simp only [gram_apply]; fun_prop

theorem χ_eigen (h : L ∈ X.Φ.eigen) (j : ℤ) :
    (X.part s).χ (L + j • X.P.h₂ - X.P.h₁) = (X.part s).χ (j • X.P.h₂ - X.P.h₁) + (X.part s).linear L + (X.part s).dot L L / 2 := by
  have : (X.part s).dot (j • X.P.h₂ - X.P.h₁) L = 0 := by simp [Frobenii.dot_right h, Frobenii.dot_left h _ gen₁]
  rw [Part.dot_eq, add_comm _ L, ← add_sub_assoc, Part.χ_eq _ L] at this
  linarith

theorem count (h : L ∈ X.Φ.eigen) : (X.part s).χ (L + (2 * b + 2 + q : ℤ) • X.P.h₂ - X.P.h₁) ≤ 0 ∧ ∀ l,
    -(X.part s).χ (L + (2 * b + 2 + q : ℤ) • X.P.h₂ - X.P.h₁) < finrank k ↥(X.P.S l 0 ⊓ Round.part k (X.part s).ε) →
      Glues fun α => (L + (2 * b + 2 + q : ℤ) • X.P.h₂ + (l - 1) • X.P.h₁).E α ⊓ Round.part k (X.part s).ε :=
  (X.part s).count (Frobenii.relGen h).cast (by simp [Frobenii.dot_right h])

theorem gram_nonneg (x) : 0 ≤ X.gram s x x := by
  have H (z : X.I → ℤ) : 0 ≤ X.gram s (z ·) (z ·) := by
    refine nonneg_of_mul_nonneg_left (leading_nonneg (-2 * (X.part s).χ ((2 * b + 2 + q : ℤ) • X.P.h₂ - X.P.h₁)) (-2 * (X.part s).linear (X.comb z))
      (.of_forall fun n => ?_)) (X.part s).dot_pos
    have h := zsmul_mem (X.comb_mem z) n
    have := (X.χ_eigen s h _).symm.trans_le (X.count s h).1
    simp only [map_zsmul, AddMonoidHom.smul_apply, dot_comb, zsmul_eq_mul, Int.cast_natCast] at this
    linarith
  have : Tendsto (fun n : ℝ => n⁻¹ • fun i => (⌊n * x i⌋ : ℝ)) atTop (𝓝 x) := tendsto_pi_nhds.2 fun i => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_inv_atTop_zero.const_sub (x i)) tendsto_const_nhds ?_ ?_ <;>
      filter_upwards [eventually_gt_atTop 0] with n l
    exacts [(le_inv_mul_iff₀ l).2 (by rw [mul_sub, mul_inv_cancel₀ l.ne']; exact (Int.sub_one_lt_floor _).le), (inv_mul_le_iff₀ l).2 (Int.floor_le _)]
  exact ge_of_tendsto' (((X.continuous_gram s).tendsto x).comp this) fun n => by
    simpa [mul_assoc] using mul_nonneg (mul_self_nonneg n⁻¹) (H fun i => ⌊n * x i⌋)

theorem gram_comm (x y) : X.gram s x y = X.gram s y x := by
  rw [gram_apply, gram_apply, Finset.sum_comm]
  congr! 3 with i _ j
  rw [mul_comm (x _), Part.dot_comm]

theorem exists_isometry {n : ℕ} (l : 5 ^ n ≤ m) : ∃ a : Fin n → X.I → ℝ, ∀ s x y, X.gram s (a x) (a y) = if x = y then 1 else 0 := by
  classical
  have H (s) : ∃ a : Fin n → X.I → ℝ, ∀ x y, X.gram s (a x) (a y) = if x = y then 1 else 0 := by
    obtain ⟨D, pos, a, b⟩ := X.angle s
    have p := inv_pos.2 (X.part s).dot_pos
    refine exists_orthonormal _ (X.gram_comm s) (X.gram_nonneg s) (fun i => Pi.single (s, i) 1) (mul_pos p pos) (fun i => ?_) (fun i j h => ?_) n l
    · simpa [gram_apply, Pi.single_apply, mul_left_comm] using mul_le_mul_of_nonneg_left (a i) p.le
    · simpa [gram_apply, Pi.single_apply] using mul_le_mul_of_nonneg_left (b i j h) p.le
  choose a H using H
  have (s : X.ι) (x y) : X.gram s (fun i => a i.1 x i) y = X.gram s (a s x) y := by
    rw [gram_apply, gram_apply]
    congr! 2 with i
    obtain rfl | n := eq_or_ne s i.1
    exacts [rfl, by simp [X.other _ n]]
  exact ⟨fun x i => a i.1 x i, fun s x y => by rw [this, gram_comm, this, gram_comm, H]⟩

structure Small (n : ℕ) (L : X.P.Line) : Prop where
  mem : L ∈ X.Φ.eigen
  lt (t : X.ι) : -(X.part t).χ ((2 * b + 2 + q : ℤ) • X.P.h₂ - X.P.h₁) + |(X.part t).linear L| - (X.part t).dot L L / 2 < n ^ 2 * (X.part t).dot X.P.h₁ X.P.h₂

theorem eventually_small {T : Set (X.I → ℝ)} (compact : IsCompact T) (h : ∀ x ∈ T, ∀ s, X.gram s x x ≤ 1) (ρ : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x ∈ T, ∀ z : X.I → ℤ, ‖(z · : X.I → ℝ) - (n : ℝ) • x‖ ≤ ρ → X.Small n (X.comb z) := by
  let f (s) (η : ℝ) (x : X.I → ℝ) := -η ^ 2 * (X.part s).χ ((2 * b + 2 + q : ℤ) • X.P.h₂ - X.P.h₁) + η * |∑ i, x i * (X.part s).linear (X.v i.1 i.2)| +
    X.gram s x x * (X.part s).dot X.P.h₁ X.P.h₂ / 2
  have H (s) : ∀ᶠ η in 𝓝 0, ∀ x ∈ T ×ˢ Metric.closedBall 0 ρ, f s η (x.1 + η • x.2) < (X.part s).dot X.P.h₁ X.P.h₂ :=
    (compact.prod (isCompact_closedBall ..)).eventually_forall_of_forall_eventually fun x m =>
      ContinuousAt.eventually_lt (by simp only [f, gram_apply]; fun_prop) continuousAt_const (by simp [f]; nlinarith [h _ m.1 s, (X.part s).dot_pos])
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually (eventually_all.2 H), eventually_gt_atTop 0] with n H pos x m z l
  refine ⟨X.comb_mem z, fun s => lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (H s (x, _) ⟨m, mem_closedBall_zero_iff.2 l⟩) (by positivity))⟩
  rw [smul_sub, inv_smul_smul₀ (by positivity), add_sub_cancel, dot_comb]
  simp only [f, comb, map_sum, map_zsmul, zsmul_eq_mul, map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, abs_mul, abs_inv, Nat.abs_cast]
  field_simp
  ring

theorem eventually_dual : ∀ᶠ n : ℕ in atTop, ∀ e, X.Φ.Scale e n → ∀ L, X.Small n L →
    ∃ D : L.Dual (n ^ 2) X.P.coords (X.Φ.F₂ ^ e), D.twist ≤ 36 * (2 * b + 2 + q) ∧ D.c ≤ 36 * (2 * b + 2 + q) := by
  have t : Tendsto (fun n : ℕ => (n ^ 2 : ℤ)) atTop atTop := (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have dim (s) : ∀ᶠ j : ℤ in atTop, j * (X.part s).dot X.P.h₁ X.P.h₂ ≤ finrank k ↥(X.P.S ((q + 2) * j) 0 ⊓ Round.part k (X.part s).ε) := by
    filter_upwards [(tendsto_id.const_mul_atTop' (by omega : (0 : ℤ) < q + 2)).eventually (X.part s).eventually_finrank,
      (tendsto_intCast_atTop_atTop.atTop_mul_const (X.part s).dot_pos).eventually_ge_atTop (-(X.part s).linear X.P.h₂)] with j ⟨_, a⟩ b
    refine le_of_mul_le_mul_right (.trans ?_ a) (by positivity)
    push_cast [id]
    linarith
  filter_upwards [t.eventually (eventually_all.2 dim), t.eventually_ge_atTop (2 * b + 1)] with n dim big e sc L h
  generalize hA : 2 * b + 2 + q = A
  have one : (A : ℤ) ≤ n ^ 2 * A := le_mul_of_one_le_left (by omega) (by omega)
  have eq : (2 * b + 2 + q : ℤ) = A := by omega
  have gen {L} (h : X.Small n L) : (L + (4 * A : ℤ) • X.P.h₁ + (4 * (n ^ 2 * A) : ℤ) • X.P.h₂).Gen := by
    have v : (L + (2 * b + 2 + q : ℤ) • X.P.h₂ + ((q + 2) * n ^ 2 - 1 : ℤ) • X.P.h₁).Van := fun x m => by
      choose a f g using fun s => (X.count s h.mem).2 _ (lt_of_lt_of_le (by rw [X.χ_eigen s h.mem]; push_cast; linarith [h.lt s, neg_abs_le ((X.part s).linear L)]) (dim s))
        ((X.part s).ε * x) ⟨(Line.pencil _).of (i := (q + 2) * n ^ 2 - 1 + (X.part s).pole) (mul_E (Γ_le_E (S_le_Γ (X.part s).mem rfl)) m), Ideal.mem_span_singleton.2 ⟨_, rfl⟩⟩
      exact ⟨∑ s, a s, sum_mem fun s _ => (f s).1, by rw [← one_mul x, ← X.sum, Finset.sum_mul, ← Finset.sum_sub_distrib]; exact sum_mem fun s _ => (g s).1⟩
    have r := Frobenii.relGen h.mem
    rw [eq] at v
    exact (sc.transfer (j := q + 2) (m := A) (m' := 4 * (n ^ 2 * A)) h.mem big (v.gen (r.mono ((q + 2) * n ^ 2) (A - 2 * b - 2))) (by omega)).mono
      (4 * A - q - 4 - 2 * b) (by omega) rfl |>.gen (r.mono (4 * A) (4 * (n ^ 2 * A) - 2 * b - 2))
  obtain ⟨s, hs⟩ := (gen (L := -L) ⟨neg_mem h.mem, by simpa using h.lt⟩).spans
  choose σ m sum using fun i => hs.exact₀_Γ (L := ((36 * A : ℕ) : ℤ) • X.P.h₁ + ((n ^ 2 : ℕ) * (36 * A : ℕ) : ℤ) • X.P.h₂)
    ((Frobenii.relGen (zsmul_mem h.mem 3)).mono (24 * A) (24 * (n ^ 2 * A) - 2 * b - 2 - q) (by omega) rfl).rel
    (fun _ => ((Frobenii.relGen (zsmul_mem h.mem 2)).mono (28 * A) (28 * (n ^ 2 * A) - 2 * b - 2 - q) (by omega) rfl).rel)
    (fun _ => (Frobenii.van (j := 8 * A) (m := 8 * (n ^ 2 * A)) (j' := 28 * A) (m' := 28 * (n ^ 2 * A)) (zsmul_mem h.mem 2) ((gen h).smul 2).cast (by omega) (by omega)).cast)
    _ (pow_mem_Γ X.R sc.split₂.1 i (36 * A))
  exact ⟨⟨4 * A, 36 * A, s, σ, fun a => cast_Γ (hs.mem a), fun i a => cast_Γ (m i a), sum⟩, Nat.mul_le_mul_right _ (by decide), le_rfl⟩

end

end ArthurParameters.Spectator.Round.Model
