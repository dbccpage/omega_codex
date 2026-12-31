import Gln.GaussianModel.Arakelov.Transfer.OrderAlongGraph

noncomputable section
namespace Arakelov.Transfer
open Polynomial Filter Topology Finset
variable {k : Type} [Field k]

section
variable {R : Type} [CommRing R] [Algebra k R] {Y Z : Submodule k R} {n m w : ℕ} {F : R[X]} {g : R}

def polyDegreeLTCoeffIn (Y : Submodule k R) (n : ℕ) : Submodule k R[X] := (degreeLT R n).restrictScalars k ⊓ ⨅ j, Y.comap ((lcoeff R j).restrictScalars k)
variable (k) in
def multiples (w : ℕ) (g : R) (n : ℕ) : Submodule k R[X] := polyDegreeLTCoeffIn ⊤ w ⊓ (Ideal.span {(X - C g) ^ n}).restrictScalars k

theorem mem_polyDegreeLTCoeffIn : F ∈ polyDegreeLTCoeffIn Y n ↔ (∀ j ≥ n, F.coeff j = 0) ∧ ∀ j, F.coeff j ∈ Y := by simp [polyDegreeLTCoeffIn, mem_degreeLT, degree_lt_iff_coeff_zero]
theorem mem_coeffSubspace_top : F ∈ polyDegreeLTCoeffIn (k := k) ⊤ n ↔ F.degree < n := by simp [polyDegreeLTCoeffIn, mem_degreeLT]
theorem mem_multiples : F ∈ multiples k w g n ↔ F.degree < w ∧ (X - C g) ^ n ∣ F := and_congr (mem_coeffSubspace_top (k := k)) Ideal.mem_span_singleton
theorem polyDegreeLTCoeffIn_mono (h : Y ≤ Z) (l : n ≤ m) : polyDegreeLTCoeffIn Y n ≤ polyDegreeLTCoeffIn Z m := fun _ e => mem_polyDegreeLTCoeffIn.2 ((mem_polyDegreeLTCoeffIn.1 e).imp (fun e j k => e j (l.trans k)) fun e j => h (e j))
theorem multiples_anti (l : n ≤ m) : multiples k w g m ≤ multiples k w g n := fun _ e => mem_multiples.2 ((mem_multiples.1 e).imp_right (pow_dvd_pow _ l).trans)

def coeffs (k) [Field k] [Algebra k R] (n : ℕ) : R[X] →ₗ[k] Fin n → R := .pi fun j => (lcoeff R j).restrictScalars k

theorem polyDegreeLTCoeffIn_eq_zero (h : F ∈ polyDegreeLTCoeffIn Y n) (e : coeffs k n F = 0) : F = 0 := Polynomial.ext fun j => (lt_or_ge j n).elim (fun l => congr($e ⟨j, l⟩)) ((mem_polyDegreeLTCoeffIn.1 h).1 j)
theorem map_coeffs_coeffSubspace : (polyDegreeLTCoeffIn Y n).map (coeffs k n) = .pi .univ fun _ => Y := le_antisymm (by rintro _ ⟨_, h, rfl⟩ j _; exact (mem_polyDegreeLTCoeffIn.1 h).2 j) fun x h => by
  classical
  refine ⟨ofFn n x, mem_polyDegreeLTCoeffIn.2 ⟨fun _ => ofFn_coeff_eq_zero_of_ge _, fun j => ?_⟩, funext fun j => ofFn_coeff_eq_val_of_lt x j.2⟩
  obtain l | l := lt_or_ge j n <;> simp [l, show ∀ j, x j ∈ Y from (h · trivial)]

theorem coeff_rem (g : R) (n i j : ℕ) : ∃ z : ℤ, z.natAbs ≤ 2 ^ i * (2 ^ i * 2 ^ i) ∧ (X ^ i %ₘ (X - C g) ^ n).coeff j = z * g ^ (i - j) := by
  refine ⟨∑ e ∈ range (i + 1), if e < n then i.choose e * e.choose j * (-1) ^ (e - j) else 0, ?_, ?_⟩
  · refine (Int.natAbs_sum_le ..).trans ((sum_le_card_nsmul _ _ _ fun e m => ?_).trans (Nat.mul_le_mul_right _ (by simpa using Nat.lt_two_pow_self)))
    split_ifs <;> simp [Int.natAbs_mul]
    exact mul_le_mul' (Nat.choose_le_two_pow ..) ((Nat.choose_le_choose _ (mem_range_succ_iff.1 m)).trans (Nat.choose_le_two_pow ..))
  nontriviality R
  nth_rw 1 [← sub_add_cancel X (C g), add_pow, ← modByMonicHom_apply, map_sum, finsetSum_coeff, Int.cast_sum, sum_mul]
  refine sum_congr rfl fun e m => ?_
  rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm, ← smul_eq_C_mul, map_smul, modByMonicHom_apply]
  split_ifs with l
  · rw [(modByMonic_eq_self_iff (monic_pow ..)).2 (degree_lt_degree (by simpa)), coeff_smul, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow]
    obtain x | x := lt_or_ge e j
    · simp [Nat.choose_eq_zero_of_lt x]
    · rw [show i - j = i - e + (e - j) by simp at m; omega, neg_pow]; simp; ring
  · simp [(modByMonic_eq_zero_iff_dvd (monic_pow g n)).2 (pow_dvd_pow _ (not_lt.1 l))]

theorem modByMonic_mem_coeffSubspace (h : ∀ i, ∀ j < n, F.coeff i * g ^ (i - j) ∈ Y) : F %ₘ (X - C g) ^ n ∈ polyDegreeLTCoeffIn Y n := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact Subsingleton.elim 0 (F %ₘ _) ▸ zero_mem _
  have d := (degree_lt_iff_coeff_zero _ n).1 ((degree_modByMonic_lt F (monic_pow g n)).trans_le (degree_le_of_natDegree_le (by simp)))
  refine mem_polyDegreeLTCoeffIn.2 ⟨d, fun j => (lt_or_ge j n).elim (fun l => ?_) fun l => d j l ▸ zero_mem _⟩
  rw [F.as_sum_support, ← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, -, e⟩ := coeff_rem g n i j
  rw [← smul_X_eq_monomial, map_smul, coeff_smul, modByMonicHom_apply, e, smul_eq_mul, mul_left_comm, ← zsmul_eq_mul]
  exact zsmul_mem (h i j l) z

theorem sub_rem_mem (h : F ∈ polyDegreeLTCoeffIn (k := k) ⊤ w) : F - F %ₘ (X - C g) ^ n ∈ multiples k w g n :=
  ⟨sub_mem h (mem_coeffSubspace_top.2 (degree_modByMonic_le_left.trans_lt (mem_coeffSubspace_top.1 h))), Ideal.mem_span_singleton.2 (dvd_sub_comm.1 (dvd_modByMonic_sub ..))⟩

theorem coeffSubspace_of_points [CharZero k] {M : ℕ} (b : F ∈ polyDegreeLTCoeffIn (k := k) ⊤ w) (h : ∀ a : Fin M, F ∈ polyDegreeLTCoeffIn Y n ⊔ multiples k w (a : R) n) (l : w ≤ M * n) : F ∈ polyDegreeLTCoeffIn Y w := by
  refine mem_polyDegreeLTCoeffIn.2 ⟨(mem_polyDegreeLTCoeffIn.1 b).1, fun j => (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ m => ?_⟩
  rw [Submodule.mem_dualAnnihilator] at m
  obtain ⟨d, hd⟩ : ∃ d : R[X] → k[X], ∀ F j, (d F).coeff j = φ (F.coeff j) :=
    ⟨fun F => ∑ j ∈ F.support, monomial j (φ (F.coeff j)), by simp +contextual [coeff_monomial]⟩
  suffices d F = 0 by rw [← hd, this, coeff_zero]
  refine eq_zero_of_dvd_of_degree_lt (p := ∏ a : Fin M, (X - C (a : k)) ^ n) (Fintype.prod_dvd_of_coprime
    (fun _ _ ne => (pairwise_coprime_X_sub_C ((Nat.cast_injective (R := k)).comp Fin.val_injective) ne).pow) fun a => ?_) ?_
  · obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (h a)
    obtain ⟨y, rfl⟩ := (mem_multiples.1 hy).2
    refine ⟨d y, Polynomial.ext fun j => ?_⟩
    rw [show (X - C (a : R)) ^ n = ((X - C (a : k)) ^ n).map (algebraMap k R) by simp]
    simp only [hd, coeff_add, map_add, m _ ((mem_polyDegreeLTCoeffIn.1 hx).2 j), zero_add, coeff_mul, coeff_map, ← Algebra.smul_def, map_sum, map_smul, smul_eq_mul]
  · refine ((degree_lt_iff_coeff_zero _ (M * n)).2 fun j e => by simp [hd, (mem_polyDegreeLTCoeffIn.1 b).1 j (l.trans e)]).trans_le ?_
    simp [degree_prod, -map_natCast]

variable [Module.Finite k R]

instance : Module.Finite k (polyDegreeLTCoeffIn Y n) :=
  .of_injective ((coeffs k n).domRestrict _) ((injective_iff_map_eq_zero _).2 fun x e => Subtype.ext (polyDegreeLTCoeffIn_eq_zero x.2 e))
instance : Module.Finite k (multiples k w g n) := Submodule.finiteDimensional_of_le inf_le_left

theorem dim_coeffSubspace : dim (polyDegreeLTCoeffIn Y n) = n * dim Y := by rw [← dim_map (coeffs k n) fun _ => polyDegreeLTCoeffIn_eq_zero, map_coeffs_coeffSubspace, dim_pi]; simp

theorem dim_multiples (l : n ≤ w) : dim (multiples k w g n) = (w - n) * dim (⊤ : Submodule k R) := by
  let f := (modByMonicHom ((X - C g) ^ n)).restrictScalars k
  have : (polyDegreeLTCoeffIn ⊤ w).map f = polyDegreeLTCoeffIn ⊤ n := le_antisymm (by rintro _ ⟨_, _, rfl⟩; exact modByMonic_mem_coeffSubspace (by simp)) fun F m => ⟨F, polyDegreeLTCoeffIn_mono le_rfl l m, by
    nontriviality R
    exact (modByMonic_eq_self_iff (monic_pow ..)).2 (by simpa [degree_eq_natDegree (monic_pow g n).ne_zero] using mem_coeffSubspace_top.1 m)⟩
  have e := dim_map_add (polyDegreeLTCoeffIn ⊤ w) f
  rw [this, dim_coeffSubspace, dim_coeffSubspace, show f.ker = (Ideal.span {(X - C g) ^ n}).restrictScalars k from
    Submodule.ext fun _ => (modByMonic_eq_zero_iff_dvd (monic_pow ..)).trans Ideal.mem_span_singleton.symm] at e
  unfold multiples; linarith

theorem dim_spread {T : Submodule k R[X]} (M : ℕ) (le : T ≤ polyDegreeLTCoeffIn Y n) :
    w * dim Y ≤ dim (polyDegreeLTCoeffIn Y w ⊓ ⨅ a : Fin M, T ⊔ multiples k w (a : R) n) + M * (n * dim Y - dim T) := by
  let f := LinearMap.pi fun a : Fin M => T.mkQ ∘ₗ (modByMonicHom ((X - C (a : R)) ^ n)).restrictScalars k
  have x := dim_map_add (polyDegreeLTCoeffIn Y n) T.mkQ
  rw [T.ker_mkQ, inf_eq_right.2 le, dim_coeffSubspace] at x
  rw [← dim_coeffSubspace, ← dim_map_add (polyDegreeLTCoeffIn Y w) f, add_comm, ← x, add_sub_cancel_right]
  have : Module.Finite k (Submodule.pi .univ fun _ : Fin M => (polyDegreeLTCoeffIn Y n).map T.mkQ) := .of_fg (Submodule.fg_pi fun _ => .of_finite)
  refine add_le_add (dim_mono fun F h => ⟨h.1, (Submodule.mem_iInf _).2 fun a => ?_⟩) ((dim_mono (Z := .pi .univ fun _ => (polyDegreeLTCoeffIn Y n).map T.mkQ) ?_).trans (by simp [dim_pi]))
  · exact add_sub_cancel (F %ₘ (X - C (a : R)) ^ n) F ▸ Submodule.add_mem_sup ((Submodule.Quotient.mk_eq_zero T).1 (congrFun (h.2 : f F = 0) a)) (sub_rem_mem (polyDegreeLTCoeffIn_mono le_top le_rfl h.1))
  · rintro _ ⟨F, h, rfl⟩ a _
    exact ⟨_, modByMonic_mem_coeffSubspace fun i j _ => by simpa [mul_comm] using nsmul_mem ((mem_polyDegreeLTCoeffIn.1 h).2 i) (a.1 ^ (i - j)), rfl⟩
end

variable {U : Ruler} {R : U → Type} [∀ i, CommRing (R i)] [∀ i, Algebra k (R i)] [∀ i, Module.Finite k (R i)]
  {ℒ : Closed U.l fun i => polyDegreeLTCoeffIn (⊤ : Submodule k (R i)) (U.w i)} {g : ∀ i, R i} {c t : ℝ} {n M : U → ℕ}

theorem Ruler.Rate.le (h : U.Rate n t) (l : t < c) : ∀ᶠ i in U.l, n i ≤ c * U.w i := by
  filter_upwards [h.eventually_le_const l, U.big.eventually_gt_atTop 0] with i h p using (div_le_iff₀ p).1 h

variable (ℒ) in
def Closed.Marks (g : ∀ i, R i) (c : ℝ) : Prop := ∀ ⦃n t⦄, U.Rate n t → 0 ≤ t → t < c → ℒ.Mem fun i => multiples k (U.w i) (g i) (n i)

theorem Closed.of_tight {E : U → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)] {B : ∀ i, Submodule k (E i)} (𝒟 : Closed U.l B) {Y : ∀ i, ℕ → Submodule k (E i)}
    (le : ∀ i n, Y i n ≤ B i) (anti : ∀ i, Antitone (Y i)) (size : ∀ i, ∃ d ≥ 0, dim (B i) = U.w i * d ∧ ∀ n ≤ U.w i, dim (Y i n) = (U.w i - n) * d) (one : c ≤ 1)
    (h : ∀ n n', 0 < n → n < n' → n' ≤ c → ∃ T, 𝒟.Mem T ∧ ∀ᶠ i in U.l, Y i (U.part n' i) ≤ T i ∧ T i ≤ Y i (U.part n i)) (r : U.Rate n t) (p : 0 ≤ t) (l : t < c) :
    𝒟.Mem fun i => Y i (n i) := 𝒟.limit (fun _ => le ..) fun ε pos => by
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (lt_min pos (sub_pos.2 l)) 4
  obtain ⟨_, _⟩ := lt_min_iff.1 small
  obtain ⟨T, m, h⟩ := h (t + δ) (t + 2 * δ) (by linarith) (by linarith) (by linarith)
  refine ⟨T, m, ?_⟩
  filter_upwards [h, show ∀ᶠ i in U.l, n i < U.part (t + δ) i by by_rates; linarith, show ∀ᶠ i in U.l, U.part (t + 2 * δ) i < U.w i by by_rates; linarith,
    show ∀ᶠ i in U.l, U.part (t + 2 * δ) i < n i + U.part (3 * δ) i by by_rates; linarith, (Ruler.Rate.part (c := 3 * δ) (by linarith)).le (c := ε) (by linarith)] with i h a b d e
  have := 𝒟.finite i
  have := Submodule.finiteDimensional_of_le (le i (n i))
  have := Submodule.finiteDimensional_of_le (𝒟.le m i)
  obtain ⟨s, z, hB, hY⟩ := size i
  grw [gap_le le_rfl (h.2.trans (anti i a.le))]
  have x := dim_mono h.1
  rw [hY _ b.le] at x
  rw [hY _ (a.le.trans (le_trans (Nat.ceil_mono (by gcongr; linarith)) b.le)), hB]
  rify at d; nlinarith only [x, d, e, z]

theorem short_of_parts (h : ∀ t, ℒ.Mem fun i => polyDegreeLTCoeffIn ⊤ (U.w i) ⊓ polyDegreeLTCoeffIn ⊤ (U.part t i)) (r : U.Rate n t) (p : 0 ≤ t) (l : t < 1) :
    ℒ.Mem fun i => polyDegreeLTCoeffIn ⊤ (U.w i) ⊓ polyDegreeLTCoeffIn ⊤ (n i) := ℒ.limit (fun _ => inf_le_left) fun ε pos => by
  obtain ⟨δ, pos, small⟩ := exists_pos_mul_lt (lt_min pos (sub_pos.2 l)) 3
  obtain ⟨_, _⟩ := lt_min_iff.1 small
  refine ⟨_, h (t + δ), ?_⟩
  filter_upwards [show ∀ᶠ i in U.l, n i < U.part (t + δ) i by by_rates; linarith, show ∀ᶠ i in U.l, U.part (t + δ) i < U.w i by by_rates; linarith,
    show ∀ᶠ i in U.l, U.part (t + δ) i < n i + U.part (2 * δ) i by by_rates; linarith, (Ruler.Rate.part (c := 2 * δ) (by linarith)).le (c := ε) (by linarith)] with i a b d e
  rw [inf_eq_right.2 (polyDegreeLTCoeffIn_mono le_rfl b.le), inf_eq_right.2 (polyDegreeLTCoeffIn_mono le_rfl (a.trans b).le), gap_of_le (polyDegreeLTCoeffIn_mono le_rfl a.le), dim_coeffSubspace, dim_coeffSubspace, dim_coeffSubspace]
  rify at d; nlinarith only [d, e, dim_nonneg (Y := (⊤ : Submodule k (R i)))]

theorem polyDegreeLTCoeffIn_mem [CharZero k] {B Y : ∀ i, Submodule k (R i)} {D : ℕ} (short : ∀ t, ℒ.Mem fun i => polyDegreeLTCoeffIn ⊤ (U.w i) ⊓ polyDegreeLTCoeffIn ⊤ (U.part t i))
    (nat : ∀ a : ℕ, ℒ.Marks (fun _ => a) 1) (marks : ℒ.Marks g c) (hc : 0 < c) (mem : ℒ.Mem fun i => polyDegreeLTCoeffIn (B i) (U.w i)) (r : U.Rate M t) (p : 0 ≤ t) (l : t < 1)
    (inj : ∀ i n, ∀ F ∈ polyDegreeLTCoeffIn (B i) (D * n), (X - C (g i)) ^ n ∣ X ^ M i * F → F = 0) (count : ∀ i, dim (Y i) ≤ D * dim (B i))
    (near : ∀ ε > 0, ∀ᶠ η in 𝓝[>] 0, ∀ᶠ i in U.l, ∃ Z ≥ Y i, dim Z ≤ dim (Y i) + ε * dim (⊤ : Submodule k (R i)) ∧
      ∀ j ≤ M i + D * U.part η i, M i ≤ j + U.part η i → ∀ b ∈ B i, b * g i ^ j ∈ Z) : ℒ.Mem fun i => polyDegreeLTCoeffIn (Y i) (U.w i) := by
  refine ℒ.limit (fun _ => polyDegreeLTCoeffIn_mono le_top le_rfl) fun ε pos => ?_
  have small {c : ℝ} (p : 0 < c) (C : ℝ) : ∀ᶠ δ in 𝓝[>] 0, C * δ < c := nhdsWithin_le_nhds (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually_lt_const p)
  obtain ⟨η, near, (hη : 0 < η), s₁, s₂⟩ := ((near (ε / 4) (by positivity)).and (eventually_mem_nhdsWithin.and ((small hc 1).and (small (sub_pos.2 l) (D + 1))))).exists
  have : 0 ≤ D * η := by positivity
  have : NeZero (⌊η⁻¹⌋₊ + 1) := inferInstance
  have lo : 1 < (⌊η⁻¹⌋₊ + 1 : ℕ) * η := (inv_lt_iff_one_lt_mul₀ hη).1 (Nat.lt_succ_floor _)
  have hi : (⌊η⁻¹⌋₊ + 1 : ℕ) * η < 3 := by grw [Nat.cast_succ, Nat.floor_le (by positivity), add_mul, inv_mul_cancel₀ hη.ne']; linarith
  generalize ⌊η⁻¹⌋₊ + 1 = K at *
  have rn := Ruler.Rate.part (U := U) hη.le
  have mT := ℒ.inf (short η) (ℒ.sup (ℒ.inf (ℒ.inf mem (nat 0 r p l)) (short_of_parts short (r.add (rn.mul D)) (by positivity) (by linarith))) (marks rn hη.le (by linarith)))
  refine ⟨_, ℒ.iInf fun a : Fin K => ℒ.sup mT (nat a rn hη.le (by linarith)), ?_⟩
  filter_upwards [near, Ruler.Rate.self.lt (rn.mul K) lo, (rn.mul K).le hi, (r.add (rn.mul D)).lt .self (by linarith)] with i ⟨Z, le, hZ, mul⟩ l₁ l₂ l₃
  have inside := ℒ.le mT i
  generalize U.part η i = n at *
  set T := polyDegreeLTCoeffIn ⊤ (U.w i) ⊓ polyDegreeLTCoeffIn (⊤ : Submodule k (R i)) n ⊓ _
  have up : T ≤ polyDegreeLTCoeffIn Z n := by
    rintro F ⟨⟨-, b⟩, m⟩
    obtain ⟨x, ⟨⟨hx, d⟩, -, top⟩, y, hy, rfl⟩ := Submodule.mem_sup.1 m
    convert modByMonic_mem_coeffSubspace (F := x) (g := g i) (n := n) (Y := Z) fun e j _ => _
    · obtain _ | _ := subsingleton_or_nontrivial (R i)
      · subsingleton
      rw [← modByMonic_eq_of_dvd_sub (p₁ := x + y) (monic_pow ..) (by simpa using (mem_multiples.1 hy).2), (modByMonic_eq_self_iff (monic_pow ..)).2]
      simpa [degree_eq_natDegree (monic_pow (g i) n).ne_zero] using mem_coeffSubspace_top.1 b
    by_cases z : x.coeff e = 0
    · simp [z]
    have := mt ((mem_polyDegreeLTCoeffIn.1 top).1 e) z
    have := mt (X_pow_dvd_iff.1 (by simpa using (mem_multiples.1 d).2) e) z
    exact mul _ (by omega) (by omega) _ ((mem_polyDegreeLTCoeffIn.1 hx).2 e)
  have := Submodule.finiteDimensional_of_le up
  have big : D * n * dim (B i) ≤ dim T := by
    rw [← Nat.cast_mul, ← dim_coeffSubspace, ← dim_map ((modByMonicHom ((X - C (g i)) ^ n)).restrictScalars k ∘ₗ .mulLeft k (X ^ M i))
      fun F m e => inj i n F m ((modByMonic_eq_zero_iff_dvd (monic_pow ..)).1 e)]
    refine dim_mono (Submodule.map_le_iff_le_comap.2 fun F m => ?_)
    have b : X ^ M i * F ∈ polyDegreeLTCoeffIn (B i) (M i + D * n) := by
      simp only [mem_polyDegreeLTCoeffIn, coeff_X_pow_mul'] at m ⊢
      exact ⟨fun j _ => by simp [m.1 (j - M i) (by omega)], fun j => by split_ifs <;> simp [m.2]⟩
    have b' := polyDegreeLTCoeffIn_mono le_top l₃.le b
    have s := sub_rem_mem (g := g i) (n := n) b'
    refine ⟨⟨(Submodule.sub_mem_iff_right _ b').1 s.1, modByMonic_mem_coeffSubspace (by simp)⟩, (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left ?_)).1 (Submodule.mem_sup_right s)⟩
    exact ⟨⟨polyDegreeLTCoeffIn_mono le_rfl l₃.le b, b', Ideal.mem_span_singleton.2 (by simp)⟩, b', polyDegreeLTCoeffIn_mono le_top le_rfl b⟩
  have all : ⨅ a : Fin K, T ⊔ multiples k (U.w i) (a : R i) n ≤ polyDegreeLTCoeffIn Z (U.w i) := fun F m => by
    rw [Submodule.mem_iInf] at m
    exact coeffSubspace_of_points (sup_le inside inf_le_left (m 0)) (fun a => sup_le_sup_right up _ (m a)) l₁.le
  have sp := dim_spread (w := U.w i) K up
  rw [inf_eq_right.2 all] at sp
  grw [gap_le (polyDegreeLTCoeffIn_mono le le_rfl) all, dim_coeffSubspace, dim_coeffSubspace, dim_coeffSubspace]
  have z := dim_nonneg (Y := (⊤ : Submodule k (R i)))
  have : n * dim Z - dim T ≤ n * (ε / 4 * dim (⊤ : Submodule k (R i))) := by grw [hZ, count i]; linarith
  grw [this, ← mul_assoc, ← Nat.cast_mul, l₂] at sp
  linarith [mul_le_mul_of_nonneg_left hZ (U.w i).cast_nonneg]

end Arakelov.Transfer
