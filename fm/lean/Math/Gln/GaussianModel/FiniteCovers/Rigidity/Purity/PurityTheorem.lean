import Gln.GaussianModel.FiniteCovers.Rigidity.Persistence.Main
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.Growth
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.AdditiveLimits
import Gln.GaussianModel.FiniteCovers.Rigidity.Purity.CayleyHamilton

noncomputable section
namespace FiniteCoverTheory.Rigid.Purity
open GaussianFoundations GaussianFoundations.Motives Filter Topology MeasureTheory Real
open Integers (PrimePlace placesOver)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {S : Stage L Z} {d : ℕ} {Θ : Z →ₜ* Matrix (Fin d) (Fin d) ℂ} {E : Subfield ℝ}
  {s : Nat.Primes → Multiset ℂ}

theorem exists_persists {M : Frame Z} (h : M.Integral S.T) (inj : Function.Injective M.val) {x} (i : IsIntegralIn S.T E (M.val x)) {ξ : ℕ → ℝ}
    (r : Tendsto ξ atTop atTop) {σ : ℕ → ℝ →+ ℝ} (b : ∀ B, ∃ C, Rarely S.Θ.primes ξ B fun j ω => C < |σ j (M.val x (S.T.θ ω))|) {B ε} (p : 0 < ε)
    (n : ¬Rarely S.Θ.primes ξ B fun j ω => ε < |σ j (M.val x (S.T.θ ω))|) : ∃ e, Tendsto e atTop atTop ∧ Persists S.T E (M.val x) (ξ ∘ e) (σ ∘ e) := by
  contrapose! n
  obtain ⟨_, -, -, k⟩ := exists_limits S h i i
  refine tendsto_of_subseq_tendsto fun e t => ?_
  obtain ⟨Φ, -, e', m, c⟩ := k (ξ ∘ e) (fun j z => σ (e j) (M.val x z)) (σ ∘ e) 0 (r.comp t) (by simp) fun B => (b B).imp fun _ l => by exact (Tendsto.comp l t :)
  have t := t.comp m.tendsto_atTop
  obtain rfl : Φ = 0 := by_contra fun ne => n _ t (S.persists h inj i (r.comp t) ne c)
  exact ⟨e', by simpa [Rarely] using c B ε p⟩

variable (S Θ E s) in
structure HasRoots : Prop where
  weight : ∃ β, ∀ t, Θ (Z.real t) = exp (β * t) • 1
  field : NumberField E
  card (p) : (s p).card = d
  roots : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver S.Θ.primes p, (Θ (S.T.θ (p, v))).charpoly.roots = s p
  sums : ∀ᶠ p in cofinite, ∀ k : ℕ, ((s p).map (· ^ k)).sum ∈ E.map Complex.ofRealHom
  integral : ∀ᶠ p in cofinite, ∀ α ∈ s p, IsIntegral ℤ α
  bounded : ∃ A : ℕ, ∀ᶠ p in cofinite, ∀ σ : ℂ →+* ℂ, ∀ α ∈ s p, ‖σ α‖ ≤ p ^ A

theorem map_powerSum (σ : ℂ →+* ℂ) (s : Multiset ℂ) (k : ℕ) : σ (s.map (· ^ k)).sum = ((s.map σ).map (· ^ k)).sum := by simp [map_multiset_sum]

namespace HasRoots
variable (h : HasRoots S Θ E s)
include h

theorem trace : ∀ᶠ p in cofinite, ∀ᵐ v ∂placesOver S.Θ.primes p, (Θ (S.T.θ (p, v))).trace.re ∈ E ∧ (Θ (S.T.θ (p, v))).trace.re = (s p).sum := by
  filter_upwards [h.roots, h.sums] with p r m
  obtain ⟨x, m, e⟩ : ∃ x ∈ E, x = (s p).sum := by simpa using m 1
  filter_upwards [r] with v r
  rw [Matrix.trace_eq_sum_roots_charpoly, r, ← e]
  exact ⟨m, rfl⟩

theorem norm_sum_le : ∃ A : ℕ, ∀ᶠ p in cofinite, ∀ σ : ℂ →+* ℂ, ‖σ (s p).sum‖ ≤ p ^ A := by
  obtain ⟨A, b⟩ := h.bounded
  refine ⟨d + A, b.mono fun p b σ => (norm_map_sum_le (b σ)).trans ?_⟩
  rw [h.card, pow_add]
  gcongr
  exact_mod_cast (Nat.lt_pow_self p.2.one_lt).le

theorem isIntegralIn : IsIntegralIn S.T E fun z => (Θ z).trace.re := ⟨h.field, h.norm_sum_le.imp fun A b => by
  filter_upwards [h.trace, h.integral, b] with p t i b
  filter_upwards [t] with v ⟨m, e⟩
  exact ⟨m, (isIntegral_algHom_iff Complex.ofRealHom.toIntAlgHom Complex.ofReal_injective).1 ((congrArg _ e).mpr (.multiset_sum i)), e ▸ b⟩⟩

theorem exists_large {σ : ℂ →+* ℂ} {C β} (n : NotIsolated C fun p r => ‖σ ((s p).map (· ^ r)).sum‖)
    (rate : IsRate C β fun p => ‖σ ((s p).map (· ^ 1)).sum‖) : ∀ᶠ p in cofinite, ∃ α ∈ s p, exp (β * log p) ≤ ‖σ α‖ := by
  have c := n.pos
  obtain ⟨_, w⟩ := h.weight
  obtain ⟨M, int, inj, k⟩ := exists_integral_frame Θ w (fun _ : Unit => Complex.reLm ∘ₗ Matrix.traceLinearMap _ ℝ ℂ) fun _ => h.isIntegralIn
  obtain ⟨x, f⟩ : ∃ x, M.val x = fun z => (Θ z).trace.re := k ()
  have tr {ξ} (r : Tendsto ξ atTop atTop) (B) : ∀ᶠ v in usual S.Θ.primes ξ B, ((s v.2.1).map (· ^ 1)).sum = (M.val x (S.T.θ v.2) : ℂ) :=
    (usual_of_primes (P := fun ω => (Θ (S.T.θ ω)).trace.re ∈ E ∧ (Θ (S.T.θ ω)).trace.re = (s ω.1).sum) r h.trace).mono fun _ e => by rw [f, e.2]; simp
  obtain ⟨ξ, y, lead⟩ := rate.exists_leading c
  let part (b : ℂ) (j) : ℝ →+ ℝ := .mk' (fun g => (b * σ g).re / exp (y j)) fun _ _ => by simp only [Complex.ofReal_add, map_add, mul_add, Complex.add_re, add_div]
  have abs_part (b j g) : |part b j g| = |(b * σ g).re| / exp (y j) := (abs_div _ _).trans (by rw [abs_exp])
  obtain ⟨b, one, big⟩ : ∃ b, ‖b‖ = 1 ∧ ¬Rarely S.Θ.primes ξ C fun j ω => 3⁻¹ < |part b j (M.val x (S.T.θ ω))| := by
    by_contra! k
    refine lead.frequently n (D := S.Θ.primes) ?_
    filter_upwards [rarely_iff.1 (k 1 norm_one), rarely_iff.1 (k _ Complex.norm_I), tr lead.1 C] with v a b e l
    simp only [abs_part, not_lt, div_le_iff₀ (exp_pos _), one_mul, Complex.I_mul_re, abs_neg, e] at a b l
    linarith [Complex.norm_le_abs_re_add_abs_im (σ (M.val x (S.T.θ v.2))), exp_pos (y v.1)]
  have le {e : ℕ → ℕ} (t : Tendsto e atTop atTop) (a B) : ∀ᶠ v in usual S.Θ.primes (fun j => ξ (e j) - a) B, ∀ g : ℝ,
      |part b (e v.1) (g * M.val x (S.T.θ v.2))| ≤ ‖σ g‖ * (C * exp (|β| * B + 2 - β * a)) := by
    filter_upwards [(lead.comp t).usual_le n a B, tr (tendsto_atTop_add_const_right _ (-a) (lead.1.comp t)) B] with v l e g
    grw [abs_part, Complex.abs_re_le_norm, ← l, e]
    simp [one, mul_div_assoc]
  obtain ⟨e, t, B, k⟩ := exists_persists int inj (f ▸ h.isIntegralIn) lead.1 (fun B => ⟨C * exp (|β| * B + 2), rarely_iff.2 (by
    simpa using (le tendsto_id 0 B).mono fun _ l => l 1)⟩) (by norm_num) big
  filter_upwards [k, h.roots, h.sums, h.integral] with p k roots sums i
  by_contra! small
  obtain ⟨η, pos, k⟩ := k d
  obtain ⟨r, g, m, dvd⟩ := exists_relation sums i (exp_pos _) small (η := η / (C * exp (|β| * B + 2))) (by positivity) (h.card p)
  choose u mem eq using fun l => Subfield.mem_map.1 (m l).1
  obtain rfl : (fun l => (u l : ℂ)) = g := funext eq
  refine not_forall.2 (k (fun l => r * (d - l)) u (fun l => ⟨mem l, ?_⟩) (roots.mono fun v roots ζ => ?_)) fun l => rarely_iff.2 ?_
  · exact (isIntegral_algHom_iff Complex.ofRealHom.toIntAlgHom Complex.ofReal_injective).1 (m l).2.1
  · generalize S.T.θ (p, v) = θ at roots
    rw [← roots, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (Matrix.charpoly_monic _)] at dvd
    have : Θ (θ ^ (r * d)) = ∑ l : Fin d, u l • Θ (θ ^ (r * l)) := by
      simpa [sub_eq_zero, AlgHom.map_smul_of_tower] using Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero dvd (Matrix.aeval_self_charpoly _)
    have e (l : Fin d) : ζ * (θ ^ (r * d))⁻¹ * θ ^ (r * l) = ζ * (θ ^ (r * (d - l)))⁻¹ := by
      rw [show r * d = r * l + r * (d - l) by rw [← mul_add, Nat.add_sub_cancel' l.2.le], pow_add]; group
    conv_lhs => rw [← inv_mul_cancel_right ζ (θ ^ (r * d)), f]; dsimp; rw [map_mul, this]
    simp only [Finset.mul_sum, mul_smul_comm, ← map_mul, e, f, Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, Complex.smul_re, smul_eq_mul]
  · refine (le t _ B).mono fun v k => not_lt.2 ((k _).trans ?_)
    grw [(m l).2.2, ← exp_nat_mul, exp_sub, mul_left_comm β]
    exact le_of_eq (by field_simp)

variable {a : ℚ} (size : ∀ p, ∀ α ∈ s p, ‖α‖ = exp (a * log p))
include size

theorem norm_le {σ : ℂ ≃+* ℂ} {C} (n : NotIsolated C fun p r => ‖σ.toRingHom ((s p).map (· ^ r)).sum‖) : ∀ᶠ p in cofinite, ∀ α ∈ s p, ‖σ α‖ ≤ exp (a * log p) := by
  rcases d.eq_zero_or_pos with rfl | pos
  · simp [Multiset.card_eq_zero.1 (h.card _)]
  have le := (norm_le_rate n).mono fun p k γ l => Multiset.forall_mem_map_iff.1 (k _ (fun r => congrArg _ (map_powerSum _ _ r)) γ l)
  obtain ⟨A, b⟩ := h.norm_sum_le
  obtain ⟨β, rate⟩ := exists_rate (A := A) (t := fun p => ‖σ.toRingHom ((s p).map (· ^ 1)).sum‖) n.pos (b.mono fun _ b => by simpa using b σ) <| by
    obtain ⟨p, le⟩ := le.exists
    obtain ⟨α, m⟩ := Multiset.card_pos_iff_exists_mem.1 (h.card p ▸ pos)
    have : 0 < ‖σ α‖ := by simpa using (exp_pos _).trans_eq (size p α m).symm
    obtain ⟨γ, l⟩ := ((tendsto_exp_atBot.comp (tendsto_id.atBot_mul_const p.2.log_pos)).eventually_lt_const this).exists
    exact ⟨γ, fun k => l.not_ge (le γ k α m)⟩
  have le := le.mono fun p k α m => ge_of_tendsto (x := 𝓝[>] β) (f := fun γ => exp (γ * log p)) (Continuous.continuousWithinAt (by fun_prop))
    (eventually_nhdsWithin_of_forall fun γ l => k γ (rate.above γ l) α m)
  have large := (h.exists_large n rate).mp (le.mono fun _ l => Exists.imp fun α k => And.intro k.1 ((l α k.1).antisymm k.2))
  obtain ⟨β, rfl⟩ := exists_rat (large.mp (h.integral.mono fun p i ⟨α, m, e⟩ => ⟨σ α, (i α m).map σ.toRingHom.toIntAlgHom, e⟩))
  obtain ⟨A, b⟩ := h.bounded
  filter_upwards [le, large, b] with p le ⟨α, m, e⟩ b α' m'
  exact (le α' m').trans (e.ge.trans (((balanced (size p α m)).le (balanced e) ⟨_, Set.forall_mem_range.2 (b · α m)⟩).trans_eq (size p α m)))

theorem pure (n : ∀ σ : ℂ →+* ℂ, ∃ C, NotIsolated C fun p r => ‖σ ((s p).map (· ^ r)).sum‖) :
    ∀ᶠ p in cofinite, ∀ α ∈ s p, ∀ σ : ℂ →+* ℂ, ‖σ α‖ = ‖α‖ := by
  have := h.field
  let ι := Complex.ofRealHom.comp E.subtype
  choose τ e using exists_aut ι
  filter_upwards [eventually_all.2 fun φ => h.norm_le size (n (τ φ).toRingHom).choose_spec, h.sums] with p l sums α m
  refine (balanced (size p α m)).eq fun σ => size p α m ▸ SlidingFunctions.Traces.norm_le_of_sums (exp_pos _) ⟨d, fun k => ?_⟩ (Multiset.mem_map_of_mem σ m)
  obtain ⟨x, m, eq⟩ := sums k
  have : σ ((s p).map (· ^ k)).sum = (τ (σ.comp ι)).toRingHom ((s p).map (· ^ k)).sum := eq ▸ (e (σ.comp ι) ⟨x, m⟩).symm
  rw [← map_powerSum, this, ← h.card p, ← Multiset.card_map (· ^ k)]
  exact norm_map_sum_le (Multiset.forall_mem_map_iff.2 fun α m => by rw [map_pow, norm_pow]; gcongr; exact l _ α m)

end FiniteCoverTheory.Rigid.Purity.HasRoots
