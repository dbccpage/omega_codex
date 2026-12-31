import Gln.GaussianModel.AllRanks.SmallDirections.Local
import Gln.GaussianModel.AllRanks.SmallDirections.FejerBounds
import Gln.GaussianModel.AllRanks.SmallDirections.SubfieldValuations

noncomputable section

namespace Grand.Scalar

open NumberField Real Finset Weil
open ZMod (stdAddChar)
open scoped BigOperators

variable {n k : ℕ} {F : Type} [Field F] [NumberField F] (H : IntegralBasisVectors n k F)

theorem exists_bound_deg_primes_three_div_char_sq : ∃ Z ≥ (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K] (r), deg ((primes K r).times fun v => 3 / char v ^ 2) ≤ Z := by
  refine ⟨∑' k : ℕ, 6 * (k : ℝ) ^ (1 / 2 - 2 : ℝ), by positivity, fun K _ _ r => ?_⟩
  rw [deg_primes_times r fun p => 3 / p ^ 2]
  refine (sum_le_sum fun p _ => ?_).trans (((summable_nat_rpow.2 (by norm_num)).mul_left 6).sum_le_tsum _ fun _ _ => by positivity)
  grw [log_natCast_le_rpow_div p one_half_pos, rpow_sub' (by simp) (by norm_num), rpow_two]; exact le_of_eq (by ring)

theorem exists_of_solution [NeZero n] [NeZero k] : ∃ (m : ℕ) (C : ℝ), ∀ X ≥ (1 : ℝ), ∀ {K : Type} [Field K] [NumberField K] (site : (Fin n → ℚ) →ₗ[ℚ] K)
    (α : (Fin n → ℤ) →+ K), (∃ ι z, α = H.form ι z) →
    Function.Injective site → (∀ t, site (fun i => t i) = α t) → ∀ (O : Finset K) (δ : ℝ) (D : Divisor K), 0 ≤ δ → δ * X ^ n ≤ 1 / 2 → 0 ≤ D → deg D ≤ 1 →
    (∀ σ, D (.inl σ) ≤ 1) → (∀ v, ∀ y ≥ 0, ∀ i, abv v (α (H.vec i)) ≤ exp y → 𝔼 u ∈ walks n m X, log (abv v (α (bump X H i u))) ≤ δ * y + D v) →
    (∀ b ∈ O, ∀ v, 𝔼 u ∈ walks n m X, log (abv v (b + α (bump X H 0 u))) ≤ 0) →
    ∃ S : SmallDir n C X K, S.site = site ∧ ∀ b ∈ O, b ∈ S.members ∧ house b ≤ exp C := by
  obtain ⟨m, mixing⟩ := exists_mixing H
  obtain ⟨A, one, cages⟩ := exists_local_fewResiduesSubgroup m H
  obtain ⟨Q, pQ, eQ⟩ : ∃ Q ≥ 0, Q = k * H.bound * exp 2 := ⟨_, by have := H.one_le_bound; positivity, rfl⟩
  obtain ⟨Z, -, junks⟩ := exists_bound_deg_primes_three_div_char_sq
  obtain ⟨C, c₁, c₂, c₃, c₄⟩ : ∃ C : ℝ, 1 ≤ C ∧ n * Q ≤ C ∧ 1 + n * Q * (reach m H * H.bound + (m + 1)) ≤ C ∧
      10 + 4 * (A * (3 * A + Z)) + n * Q * 2 + 3 * 2 ^ n ≤ C := by simp only [← max_le_iff]; exact ⟨_, le_rfl⟩
  refine ⟨m, C, fun X x K _ _ site α ⟨ι, w, lin⟩ inj eq O δ D pδ lδ pD dD iD sol off => ?_⟩
  have pX : 0 < X := by linarith
  have half : δ ≤ 1 / 2 := (le_mul_of_one_le_right pδ (one_le_pow₀ x)).trans lδ
  have inj' : Function.Injective α := funext eq ▸ inj.comp Int.cast_injective.comp_left
  have coord (σ : K →+* ℂ) (j) : ‖σ (α (Pi.single j 1))‖ ≤ Q / X := by
    have e (t) : σ (α t) = H.form (σ.comp ι) (σ ∘ w) t := lin ▸ H.map_form ..
    obtain ⟨i, top⟩ := Finite.exists_max fun j => ‖H.form (σ.comp ι) (σ ∘ w) (H.vec j)‖
    suffices ‖H.form (σ.comp ι) (σ ∘ w) (H.vec i)‖ ≤ exp 2 / X by
      grw [e, H.norm_form_le fun j => (top j).trans this, Pi.norm_single, eQ]; exact le_of_eq (by simp; ring)
    rw [le_div_iff₀' pX]
    by_contra! h
    have p := (exp_pos 2).trans h
    have l := (lt_log_iff_exp_lt p).2 h
    have s := sol (.inl σ) _ (zero_le_two.trans l.le) i (by rw [exp_log p, abv_inl, e]; exact le_mul_of_one_le_left (by simp) x)
    simp only [abv_inl, e] at s
    have := (le_expect (walks_nonempty x) fun u k => log_le_log p (le_norm_bump x top k)).trans s
    nlinarith [iD σ]
  have size (t) : house (site t) ≤ n * Q * (‖t‖ / X) := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => by
    have (j : Fin n) : site (Pi.single j 1) = α (Pi.single j 1) := by rw [← eq]; congr 1; ext; simp [Pi.single_apply]
    change ‖σ (site t)‖ ≤ _
    rw [congrArg site (pi_eq_sum_univ' t), map_sum, map_sum]
    refine (norm_sum_le_of_le (n := fun _ => ‖t‖ * (Q / X)) _ fun j _ => ?_).trans_eq (by simp; ring)
    grw [map_smul, this, ← coord σ j, ← norm_le_pi_norm t j]; simp [Algebra.smul_def, ← Rat.norm_cast_real]
  have size' {t R} (h : ‖t‖ ≤ R * X) : house (α t) ≤ n * Q * R := by grw [← eq, size, ← (div_le_iff₀ pX).2 h]; rfl
  let junk : Divisor K := A • ((1 / X ^ n) • primes K (A * X ^ n) + (primes K (A * X ^ n)).times fun v => 3 / char v ^ 2)
  have pj : 0 ≤ junk := fun v => by have : 0 ≤ primes K (A * X ^ n) v := primes_nonneg _ v; simp [junk]; positivity
  let mean (v : Place K) (res : K → ZMod (char v)) := (∑ j ∈ {(0 : ZMod (char v))}ᶜ, ‖𝔼 t ∈ cube n X, stdAddChar (j * res (α t))‖ ^ 2) / char v
  have (v : Place K) : ∃ (G : AddSubgroup K) (res : K → ZMod (char v)) (θ : ℝ), (∀ t, α t ∈ G) ∧ (∀ b ∈ O, b ∈ G) ∧
      (∀ x ∈ G, ∀ y ∈ G, res (x - y) = res x - res y) ∧ 0 ≤ θ ∧ θ ≤ primes K (X ^ n) v ∧
      (v.isRight → ∀ x ∈ G, abv v x ≤ exp (2 * (δ * θ + D v + junk v) + 1 / 4 * (θ * mean v res) - θ * hit (res x))) := by
    rcases v with σ | 𝔭
    · exact ⟨⊤, 0, 0, by simp, by simp, fun _ _ _ _ => (sub_self _).symm, by simp [primes]⟩
    obtain ⟨G, res, θ, c, all, mem, sub, p, l, lead, le, i, b, alt, key⟩ := cages X x (ultra 𝔭) (char_prime 𝔭) (fun _ => abv_int_lt_one) α
      (fun i j t => by grw [lin, H.form_op, map_mul, abv_le_one 𝔭 (map_isIntegral_int ι (H.integral ..)), one_mul]) inj' O
    refine ⟨G, res, θ, all, mem, sub, p, ?_, fun _ z h => (le z h).trans ?_⟩
    · obtain rfl | z := eq_or_ne θ 0
      exacts [primes_nonneg _ _, by rwa [primes_apply, ite_eq_left (lead z).1, zeros_inr]]
    have g : b ∈ G := alt.elim (· ▸ zero_mem G) (mem b ·.1)
    have a : θ * 𝔼 u ∈ walks n m X, hit (res (b + α (bump X H i u))) ≤ θ * (1 / 8 * mean _ res) := by
      obtain rfl | z := eq_or_ne θ 0
      · simp
      obtain ⟨j, ne⟩ := (lead z).2
      have (t : Fin n → ℤ) : res (b + α t) = res b + res (α t) := by rw [← sub_eq_iff_eq_add, ← sub _ (add_mem g (all t)) _ (all t)]; simp
      simp only [this]
      exact mul_le_mul_of_nonneg_left (mixing X x _ (.ofMapSub (res <| α ·) fun s t => by rw [map_sub, sub _ (all s) _ (all t)]) j ne _ i) p
    have d : 0 ≤ D (.inr 𝔭) := pD _
    have e : 𝔼 u ∈ walks n m X, log (abv (.inr 𝔭) (b + α (bump X H i u))) ≤ δ * (max c 0 + θ) + D (.inr 𝔭) := by
      obtain rfl | ⟨k, rfl⟩ := alt
      · simpa using sol _ (max c 0 + θ) (by positivity) i ((le _ (all _)).trans (exp_le_exp.2 (by
          nlinarith [le_max_left c 0, (abs_le.1 (abs_hit_le_one (res (α (H.vec i))))).1])))
      · exact (off b k _).trans (by positivity)
    rw [← zeros_inr, ← primes_apply, show _ * A * _ = junk (.inr 𝔭) by simp [junk]; ring] at key
    have j : 0 ≤ junk (.inr 𝔭) := pj _
    gcongr
    obtain s | s := le_total c 0
    · exact s.trans (by positivity)
    · rw [max_eq_left s] at e; linarith [mul_le_mul_of_nonneg_right half s]
  choose G res θ all mem sub p l le using this
  let depth : Divisor K := .onFinset (primes K (X ^ n)).support θ fun v h => Finsupp.mem_support_iff.2 (((p v).lt_of_ne' h).trans_le (l v)).ne'
  let E := depth.times fun v => mean v (res v)
  let cap := (2 : ℝ) • (δ • depth + D + junk) + (1 / 4 : ℝ) • E
  let S : FewResiduesSubgroup K (deg cap) (X ^ n) := ⟨⨅ v, G v, res, fun v _ _ a b => sub v _ (AddSubgroup.mem_iInf.1 a v) _ (AddSubgroup.mem_iInf.1 b v), depth, p, l, cap,
    add_nonneg (smul_nonneg zero_le_two (add_nonneg (add_nonneg (smul_nonneg pδ p) pD) pj)) (smul_nonneg (by simp) fun v => mul_nonneg (p v) (by positivity)),
    le_rfl, fun 𝔭 _ h => le _ rfl _ (AddSubgroup.mem_iInf.1 h _)⟩
  have sites (t) : α t ∈ S.members := AddSubgroup.mem_iInf.2 (all · t)
  have bound : deg cap ≤ C := by
    have d : deg depth ≤ _ := S.deg_depth (by positivity)
    have a : deg E ≤ 2 * (deg cap + n * Q * 2) + 2 * deg depth / _ := S.deg_energy_le sites (cube_nonempty pX.le) (fun _ => inj') fun i a j b => by
      grw [Scalar.posLog_le_self (house_nonneg _), ← map_sub]; exact size' (by grw [norm_sub_le, (mem_cube pX.le).1 a, (mem_cube pX.le).1 b, two_mul])
    have b : 2 * deg depth / #(cube n X) ≤ 6 * 2 ^ n := by
      grw [d, ← le_card_cube pX.le, ← (lt_add_one X).le, div_pow]; exact le_of_eq (by field)
    have c : deg junk ≤ A * (3 * A + Z) := by
      simp only [junk, map_smul, map_add, smul_eq_mul]; grw [junks, deg_primes_le (by positivity)]; exact le_of_eq (by field)
    have e : deg cap = 2 * (δ * deg depth + deg D + deg junk) + 1 / 4 * deg E := by simp only [cap, map_smul, map_add, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left d pδ]
  have big : C ≤ exp C := by linarith [add_one_le_exp C]
  refine ⟨⟨{ S with deg_cap := bound }, c₁, x, site, fun _ => inj, fun t => eq t ▸ sites t, fun t => by grw [size, c₂.trans big]⟩, rfl,
    fun b h => ⟨AddSubgroup.mem_iInf.2 (mem · b h), (pi_norm_le_iff_of_nonneg (exp_nonneg C)).2 fun σ => ?_⟩⟩
  obtain ⟨u, k, l⟩ := exists_le_of_expect_le (walks_nonempty x) (off b h (.inl σ))
  grw [← big, ← c₃, ← size' (norm_bump_le (H := H) x 0 k), ← norm_embedding_le_house _ σ, ← (log_nonpos_iff (by simp)).1 l]
  simpa using norm_le_add_norm_add (σ b) _

end Grand.Scalar
