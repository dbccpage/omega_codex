import Gln.GaussianModel.AllRanks.Heights.FarHeight.BoundedModel
import Gln.GaussianModel.AllRanks.Heights.ScalarMatrices
import Gln.GaussianModel.AllRanks.SmallDirections.Chebyshev
import Gln.GaussianModel.AllRanks.SmallDirections.ChebyshevMean

noncomputable section

namespace Grand.FarHeight
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology 𝔸 Scalar NumberField Real
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n N : ℕ} [HasField n] {c s : ℝ} (H : FarHeight W n) {x y : ℕ → τ → Qbar}

structure IsNumber (x : ℕ → τ → Qbar) (D : ∀ k, Weil.Divisor (H.K k)) : Prop where
  logs (k) : HasLogs (H.e k) (D k) (x k)
  bounded : ∃ s, ∀ᶠ k in H.𝒰, Weil.deg |D k| ≤ s * H.unit k

def number (x : ℕ → τ → Qbar) : Auto H.world := Classical.epsilon fun a => H.limit.To (fun k => (Grand.number W (x k)).1.graph) a.1.graph

namespace IsNumber
variable {H} {D E : ∀ k, Weil.Divisor (H.K k)} (h : H.IsNumber x D) (h' : H.IsNumber y E)
include h

theorem ht_term_le (k) : Bdl (Grand.number W (x k)).1.graph ∧ ht (Grand.number W (x k)).1.graph ≤ Weil.deg |D k| :=
  hasSize_zero.1 ((h.logs k).hasSize.mono (Weil.deg_mono (sup_le (le_abs_self _) (abs_nonneg _))) le_rfl)

theorem to_number : H.limit.To (fun k => (Grand.number W (x k)).1.graph) (H.number x).1.graph := by
  obtain ⟨s, b⟩ := h.bounded
  obtain ⟨G, t⟩ := H.limit.exists_lim (.of_ht_le (b.mono fun k l => (h.ht_term_le k).imp_right fun m => (div_le_iff₀ (H.unit_pos k)).2 (m.trans l)))
  obtain ⟨a, rfl⟩ := ModelUltralimit.exists_auto t
  exact Classical.epsilon_spec (p := fun a : Auto H.world => H.limit.To _ a.1.graph) ⟨a, t⟩

theorem on_number : On ∅ (H.number x).1.graph := by
  rw [← H.incl.on_iff, H.limit.to_iff.1 h.to_number]; exact on_ultralimit (.of_forall fun k => (h.logs k).on_number)

theorem size (l : ∀ ε > 0, ∀ᶠ k in H.𝒰, Weil.deg |D k| ≤ (s + ε) * H.unit k) : (matrixClass (H.number x)).Size s 0 :=
  InvertibleMatrixClass.size_matrixClass.2 <| (ModelUltralimit.hasSize_iff h.to_number).2 fun ε p => (l ε p).mono fun k l => (hasSize_zero.2 (h.ht_term_le k)).mono l (by positivity)

protected theorem inv : H.IsNumber (fun k i => (x k i)⁻¹) fun k => -D k := ⟨fun k => (h.logs k).inv, by simpa using h.bounded⟩

include h'

protected theorem mul : H.IsNumber (fun k i => x k i * y k i) fun k => D k + E k :=
  have ⟨s, a⟩ := h.bounded; have ⟨t, b⟩ := h'.bounded
  ⟨fun k => (h.logs k).mul (h'.logs k), s + t, (a.and b).mono fun k l => by linarith [Weil.deg_abs_add (D k) (E k)]⟩

protected theorem div : H.IsNumber (fun k i => x k i / y k i) fun k => D k - E k := by simpa only [sub_eq_add_neg, div_eq_mul_inv] using h.mul h'.inv

theorem number_congr (e : ∀ᶠ k in H.𝒰, ∀ᶠ i in τ.𝒰, x k i = y k i) : H.number x = H.number y :=
  Auto.graph_inj.1 ((h.to_number.congr (e.mono fun k e => by rw [(h.logs k).number_congr (h'.logs k) e])).unique h'.to_number)

theorem number_mul : (H.number fun k i => x k i * y k i) = H.number x * H.number y := Auto.graph_inj.1 <| (h.mul h').to_number.unique <| by
  simpa only [(h.logs _).number_mul (h'.logs _)] using ModelUltralimit.to_mul h.to_number h'.to_number

theorem number_div : (H.number fun k i => x k i / y k i) = H.number x / H.number y :=
  eq_div_of_mul_eq' (by simp [← (h.div h').number_mul h', (h'.logs _).ne])

theorem size_div (l : ∀ ε > 0, ∀ᶠ k in H.𝒰, Weil.deg |D k - E k| ≤ (s + ε) * H.unit k) : (matrixClass (H.number x) / matrixClass (H.number y)).Size s 0 := by
  rw [div_eq_mul_inv, ← matrixClass_inv, ← matrixClass_mul_of_scalar h.on_number, ← div_eq_mul_inv, ← h.number_div h']; exact (h.div h').size l

omit h' in
theorem of_near (logs : ∀ k, HasLogs (H.e k) (E k) (y k)) (l : ∀ ε > 0, ∀ᶠ k in H.𝒰, Weil.deg |E k - D k| ≤ ε * H.unit k) :
    H.IsNumber y E ∧ (matrixClass (H.number y) / matrixClass (H.number x)).Size 0 0 :=
  have ⟨s, b⟩ := h.bounded
  have num : H.IsNumber y E := ⟨logs, 1 + s, (b.and (l 1 one_pos)).mono fun k l => by linarith [sub_add_cancel (E k) (D k) ▸ Weil.deg_abs_add (E k - D k) (D k)]⟩
  ⟨num, num.size_div h (by simpa using l)⟩

end IsNumber

def window (k : ℕ) : Finset (Fin n → ℚ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-⌈k.factorial * H.side k ^ 2⌉) ⌈k.factorial * H.side k ^ 2⌉).image fun u i => u i / k.factorial

theorem eventually_covers (φ : Test (Fin n) ℝ) : ∀ᶠ k in H.𝒰, Covers (H.side k) (H.window k) φ := by
  filter_upwards [H.le_atTop (eventually_ge_atTop φ.level)] with k l t near z
  obtain ⟨u, e⟩ := Height.exists_int_of_mem (t := t) k.factorial_ne_zero
    (finite_addr _ t ▸ lives (Nat.dvd_factorial (Nat.pos_of_ne_zero φ.level_ne_zero) l) k.factorial_ne_zero _ z)
  replace e i : k.factorial * t i = u i := congrFun e i
  refine Finset.mem_image.2 ⟨u, Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ((Int.cast_le (R := ℝ)).1 ?_)), funext fun i => by rw [← e]; field⟩
  grw [← Int.le_ceil, ← near, ← norm_le_pi_norm t i, Int.cast_abs, ← Rat.cast_intCast, ← e]
  simp [← Rat.norm_cast_real]

variable (b : ∀ k, H.K k) (φ ψ : Test (Fin n) ℝ)

def scalarTerm (k : ℕ) : τ → Qbar := powers τ (H.window k) (fun t => H.e k (b k + (H.dir k).site t)) fun t => φ (addr (H.side k) t)

def scalar : Auto H.world := H.number (H.scalarTerm b φ)

def rho : InvertibleMatrixClass H.world := matrixClass (H.scalar b φ)

def rhoHt : ℝ := ht (H.scalar b φ).1.graph

theorem deg_scalar (k T) : Weil.deg |(H.dir k).scalar (b k) T φ| = (H.dir k).height (b k) T φ / H.excess k * H.unit k := by
  have := H.side_pos k; have := H.excess_pos k
  rw [SmallDir.height, unit]; field

theorem _root_.Grand.Height.isChebyshev_div {h : Test (Fin n) ℝ → ℝ} {C C' T : ℝ} (c : IsChebyshev C h) (p : 0 < T) (l : C ≤ C' * T) :
    IsChebyshev C' (h · / T) := by
  refine ⟨nonneg_of_mul_nonneg_left (c.nonneg.trans l) p, fun s q φ M d z q0 lv sp => ?_⟩
  have : 0 ≤ d := by simpa using sp (β := Unit) ∅ 0 0 (by simp) fun _ _ _ _ => by simp; positivity
  have : 0 ≤ ∑ a ∈ s, q a * Test.decay (φ a) := Finset.sum_nonneg fun a m => mul_nonneg (q0 a m) (by simp)
  simp only [mul_div, ← Finset.sum_div]
  grw [div_le_iff₀ p, c.sum_le s q φ z q0 lv sp, l]; linarith

def chebConst (n : ℕ) : ℝ := max (SmallDir.isChebyshev n).choose (SmallDir.height_le n).choose

theorem chebConst_pos (n) : 0 < chebConst n := lt_max_of_lt_left (SmallDir.isChebyshev n).choose_spec.1

namespace IsOffset
variable {H b} (o : H.IsOffset b c)
include o

theorem deg_scalar_le (z : N ≠ 0) (d : φ.level ∣ N) {T : ℕ → Finset (Fin n → ℚ)} (v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ) :
    ∀ᶠ k in H.𝒰, Weil.deg |(H.dir k).scalar (b k) (T k) φ| ≤ chebConst n * (1 + c) * N ^ (n + 1) * Test.cheb φ * H.unit k := by
  filter_upwards [o.posLog_le, v] with k ⟨m, l⟩ v
  have := H.unit_pos k; have p := H.excess_pos k; have := o.1; have ⟨a, h⟩ := (SmallDir.height_le n).choose_spec
  rw [deg_scalar]; gcongr
  grw [div_le_iff₀ p, h _ _ m _ N z φ d v, l, show (SmallDir.height_le n).choose ≤ chebConst n from le_max_right ..]; linarith

theorem isNumber {T : ℕ → Finset (Fin n → ℚ)} (v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ) (h : ∀ k, HasLogs (H.e k) ((H.dir k).scalar (b k) (T k) φ) (x k)) :
    H.IsNumber x fun k => (H.dir k).scalar (b k) (T k) φ := ⟨h, _, o.deg_scalar_le φ φ.level_ne_zero dvd_rfl v⟩

theorem isNumber_scalar : H.IsNumber (H.scalarTerm b φ) fun k => (H.dir k).scalar (b k) (H.window k) φ :=
  o.isNumber φ (H.eventually_covers φ) fun _ => hasLogs_powers ..

theorem size_number_div {T : ℕ → Finset (Fin n → ℚ)} (v : ∀ᶠ k in H.𝒰, Covers (H.side k) (T k) φ)
    (h : ∀ k, HasLogs (H.e k) ((H.dir k).scalar (b k) (T k) φ) (x k)) : (matrixClass (H.number x) / H.rho b φ).Size 0 0 := by
  obtain ⟨A, a, le⟩ := SmallDir.deg_window_le n
  refine (o.isNumber φ v h).size_div (o.isNumber_scalar φ) fun ε p => ?_
  have t := ((tendsto_rpow_neg_atTop (y := 1 / 8) (by simp)).comp H.tendsto_side).const_mul (A * (1 + c) * φ.level ^ (n + 1) * Test.decay φ)
  filter_upwards [o.posLog_le, v, H.eventually_covers φ, t.eventually_le_const (u := ε) (by simpa)] with k ⟨m, l⟩ v v' t
  have := H.side_pos k; have := H.excess_pos k
  grw [(div_le_iff₀ (by positivity)).1 (le _ _ m _ _ _ φ.level_ne_zero φ (lives dvd_rfl φ.level_ne_zero) v v'), l, unit, ← t]
  rw [Function.comp]; linarith

theorem on_scalar : On ∅ (H.scalar b φ).1.graph := (o.isNumber_scalar φ).on_number

theorem scalar_add : H.scalar b (φ + ψ) = H.scalar b φ * H.scalar b ψ :=
  ((o.isNumber_scalar _).number_congr ((o.isNumber_scalar φ).mul (o.isNumber_scalar ψ)) (.of_forall fun _ => powers_add ..)).trans
    ((o.isNumber_scalar φ).number_mul (o.isNumber_scalar ψ))

theorem scalar_zero : H.scalar b 0 = 1 := by simpa using o.scalar_add 0 0

theorem scalar_neg : H.scalar b (-φ) = (H.scalar b φ)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← o.scalar_add, o.scalar_zero])

theorem matrixClass_scalar_mul (a) : matrixClass (H.scalar b φ * a) = H.rho b φ * matrixClass a := matrixClass_mul_of_scalar (o.on_scalar φ) a

theorem rho_add : H.rho b (φ + ψ) = H.rho b φ * H.rho b ψ := by rw [rho, o.scalar_add, o.matrixClass_scalar_mul, ← rho]

theorem rho_zero : H.rho b 0 = 1 := by simp [rho, o.scalar_zero]

theorem rho_neg : H.rho b (-φ) = (H.rho b φ)⁻¹ := by simp [rho, o.scalar_neg]

theorem rho_sub : H.rho b (φ - ψ) = H.rho b φ / H.rho b ψ := by rw [sub_eq_add_neg, o.rho_add, o.rho_neg, div_eq_mul_inv]

theorem rho_sum {β : Type*} (s : Finset β) (φ : β → Test (Fin n) ℝ) : H.rho b (∑ a ∈ s, φ a) = ∏ a ∈ s, H.rho b (φ a) := by
  induction s using Finset.cons_induction <;> simp [o.rho_zero, o.rho_add, *]

theorem rho_nsmul (m : ℕ) : H.rho b (m • φ) = H.rho b φ ^ m := by simpa using o.rho_sum (.range m) fun _ => φ

theorem size_rho_le (z : N ≠ 0) (d : φ.level ∣ N) : (H.rho b φ).Size (chebConst n * (1 + c) * N ^ (n + 1) * Test.cheb φ) 0 :=
  (o.isNumber_scalar φ).size fun ε p => (o.deg_scalar_le φ z d (H.eventually_covers φ)).mono fun k l => by linarith [mul_pos p (H.unit_pos k)]

theorem bounded_scalar_graph : Bdl (H.scalar b φ).1.graph := (hasSize_zero.1 (InvertibleMatrixClass.size_matrixClass.1 (o.size_rho_le φ φ.level_ne_zero dvd_rfl))).1

theorem rhoHt_le (z : N ≠ 0) (d : φ.level ∣ N) : H.rhoHt b φ ≤ chebConst n * (1 + c) * N ^ (n + 1) * Test.cheb φ :=
  (hasSize_zero.1 (InvertibleMatrixClass.size_matrixClass.1 (o.size_rho_le φ z d))).2

theorem size_rho : (H.rho b φ).Size (H.rhoHt b φ) 0 := InvertibleMatrixClass.size_matrixClass.2 (.of_height_le₂ (o.bounded_scalar_graph φ) le_rfl)

theorem rhoHt_nonneg : 0 ≤ H.rhoHt b φ := ht_nonneg (o.bounded_scalar_graph φ)

theorem rhoHt_le_iff : H.rhoHt b φ ≤ s ↔ (H.rho b φ).Size s 0 := ⟨fun l => (o.size_rho φ).mono l le_rfl, fun h => (hasSize_zero.1 (InvertibleMatrixClass.size_matrixClass.1 h)).2⟩

theorem rhoHt_add : H.rhoHt b (φ + ψ) ≤ H.rhoHt b φ + H.rhoHt b ψ := by simpa [o.rhoHt_le_iff, o.rho_add] using (o.size_rho φ).mul (o.size_rho ψ)

theorem rhoHt_neg : H.rhoHt b (-φ) = H.rhoHt b φ :=
  have key φ : H.rhoHt b (-φ) ≤ H.rhoHt b φ := (o.rhoHt_le_iff _).2 (o.rho_neg φ ▸ (o.size_rho φ).inv)
  (key φ).antisymm (by simpa using key (-φ))

theorem disc_rho : disc (H.rho b φ) (H.rho b ψ) ≤ H.rhoHt b (φ - ψ) :=
  (InvertibleMatrixClass.Size.disc_le (o.rho_sub φ ψ ▸ o.size_rho (φ - ψ))).trans_eq (add_zero _)

theorem rho_div_self : H.rho b φ / H.rho b φ = 1 := by rw [← o.rho_sub, sub_self, o.rho_zero]

theorem isChebyshev : IsChebyshev (chebConst n * (1 + c)) (H.rhoHt b) := by
  have ⟨a, h⟩ := (SmallDir.isChebyshev n).choose_spec
  refine .of_limit (o.posLog_le.mono fun k ⟨m, l⟩ => Height.isChebyshev_div (h (H.dir k) (b k) m (H.window k)) (H.excess_pos k) ?_) fun φ ε p => ?_
  · have := H.excess_pos k; have := o.1
    grw [l, show (SmallDir.isChebyshev n).choose ≤ chebConst n from le_max_left ..]; linarith
  by_contra low
  have := (o.rhoHt_le_iff φ).2 <| (o.isNumber_scalar φ).size (s := H.rhoHt b φ - ε) fun δ q => by
    filter_upwards [Ultrafilter.eventually_not.2 low, H.eventually_covers φ] with k l v
    rw [ite_eq_left v] at l
    rw [deg_scalar]; exact mul_le_mul_of_nonneg_right (by linarith) (H.unit_pos k).le
  linarith

end IsOffset

theorem origin : H.IsOffset 0 0 := .zero

end Grand.FarHeight
