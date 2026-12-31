import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.AffinoidPoints
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.Freeness
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial Matrix
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc Filter Topology CritCl
variable {p N : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] [NeZero N] {s : Bool} {𝒱 : Weight N} {S : Finset (Emb p K)}
  {g : Fn K N} {φ ψ : AffinoidPoint K N → ℂ_[p]} {r : ℝ}

variable (s φ) in
def Flat : Prop := ∃ F : Mats K N → ℂ_[p], ∀ ω, φ ω = pw ω.w (∏ σ ∈ cmType K !s, ω.y σ 0 0) * F ω.y

theorem Flat.zero : Flat s fun _ : AffinoidPoint K N => 0 := ⟨0, by simp⟩
theorem Flat.add : Flat s φ → Flat s ψ → Flat s fun ω => φ ω + ψ ω := fun ⟨F, h⟩ ⟨G, k⟩ => ⟨F + G, by simp [h, k, mul_add]⟩
theorem Flat.mul (c : ℂ_[p]) : Flat s φ → (∀ ω, ψ ω = c * φ ω) → Flat s ψ := fun ⟨F, h⟩ e => ⟨fun y => c * F y, fun ω => by rw [e, h, mul_left_comm]⟩

theorem expandW (hg : g ∈ polys s 𝒱 S) : ∃ (n : ℕ) (G : ℕ → Fn K N), (∀ i, G i ∈ polys s 𝒱 S) ∧ (∀ i, Flat s (G i)) ∧
    ∀ ω, g ω = ∑ i ∈ .range (n + 1), ω.w ^ i * G i ω := by
  obtain ⟨n, Q, b, rfl⟩ := Submodule.mem_span_set'.1 hg
  refine ⟨Finset.univ.sup fun j => (Q j).natDegree, fun i => ∑ j, Polynomial.C ((Q j).coeff i) • (b j).1,
    fun i => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (b j).2), fun i => ?_, fun ω => ?_⟩
  · refine Finset.sum_induction _ (fun f : Fn K N => Flat s f) (fun _ _ => Flat.add) Flat.zero fun j _ => ?_
    obtain ⟨k, u, m, -, e⟩ := (b j).2
    refine Flat.mul (φ := (b j).1) (algebraMap _ _ ((Q j).coeff i)) ⟨fun y => gen s 𝒱 u m 0 y / (p : ℂ_[p]) ^ k, fun ω => ?_⟩ fun ω => by rw [fn_smul, Polynomial.aeval_C]
    simp only [e, gen, pw0, one_mul, mul_div_assoc]
  · rw [sum_smul_eq (A := NormalClosureIntegers K) .univ Q (fun j => (b j).1) _ le_rfl, fn_sum]
    simp only [fn_smul, Polynomial.aeval_X_pow]

variable [HasQuad K] (hp : 2 < p)
include hp

theorem flat_le {G : ℕ → AffinoidPoint K N → ℂ_[p]} {t : Finset ℕ} (fl : ∀ i, Flat s (G i)) (h : ∀ ω : AffinoidPoint K N, ‖ω.w‖ = 1 → ‖∑ i ∈ t, ω.w ^ i * G i ω‖ ≤ r) {i} (hi : i ∈ t) (ω) :
    ‖G i ω‖ ≤ r := by
  choose F e using fl
  rw [e, norm_mul, norm_weightPow_prod_eq_one hp ω.le, one_mul]
  have := fiber_le (t := t) (r := r) id (c := fun i => F i ω.y) (fun w hw => ?_) i
  · simpa [Finset.sum_filter, hi] using this
  have := h ⟨w, ω.y, hw.le, ω.mem⟩ hw
  simp only [e, mul_left_comm (w ^ _), ← Finset.mul_sum] at this
  rwa [norm_mul, norm_weightPow_prod_eq_one hp hw.le, one_mul] at this

theorem max_w (hg : g ∈ polys s 𝒱 S) (r0 : 0 ≤ r) (h : ∀ ω : AffinoidPoint K N, ‖ω.w‖ = 1 → ‖g ω‖ ≤ r) (ω) : ‖g ω‖ ≤ r := by
  obtain ⟨n, G, -, fl, e⟩ := expandW hg
  simp only [e] at h ⊢
  exact norm_sum_le_of_forall_le₇ r0 fun i hi => WeightCharacter.mul_le (npow ω.le i) (flat_le hp fl h hi ω)

theorem split (hg : g ∈ polys s 𝒱 S) (h : ∀ ω : AffinoidPoint K N, ω.w = 0 → ‖g ω‖ ≤ r) :
    ∃ a ∈ polys s 𝒱 S, ∃ b ∈ polys s 𝒱 S, (∀ ω, ‖a ω‖ ≤ r) ∧ ∀ ω, g ω = ω.w * b ω + a ω := by
  obtain ⟨n, G, m, fl, e⟩ := expandW hg
  simp only [Finset.sum_range_succ', pow_succ', mul_assoc, ← Finset.mul_sum, pow_zero, one_mul] at e
  refine ⟨G 0, m 0, ∑ i ∈ .range n, (.X ^ i : (NormalClosureIntegers K)[X]) • G (i + 1), Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (m _), fun ω => ?_, fun ω => ?_⟩
  · obtain ⟨F, hF⟩ := fl 0
    have := h ⟨0, ω.y, by simp, ω.mem⟩ rfl
    rw [hF, norm_mul, norm_weightPow_prod_eq_one hp ω.le, one_mul]
    simpa only [e, hF, pw0, zero_mul, zero_add, one_mul] using this
  · simp only [e, fn_sum, fn_smul, Polynomial.aeval_X_pow]

theorem X_dvd {f : Crit K s 𝒱} (z : ∀ ω : AffinoidPoint K N, ω.w = 0 → f ω = 0) : ∃ g, f = (.X : (NormalClosureIntegers K)[X]) • g := by
  have (n : ℕ) : ∃ b ∈ polys s 𝒱 (cmType K !s), ∀ ω, ‖f ω - ω.w * b ω‖ ≤ (p : ℝ)⁻¹ ^ n := by
    obtain ⟨g, hg, -, l⟩ := approx f (inv_prime_pow_pos₂ p n)
    obtain ⟨a, -, b, hb, le, e⟩ := split (r := (p : ℝ)⁻¹ ^ n) hp hg fun ω h => by simpa only [z ω h, zero_sub, norm_neg] using l ω
    exact ⟨b, hb, fun ω => norm_sub_le_trans₂ (l ω) (by rw [e, add_sub_cancel_left]; exact le ω)⟩
  choose b hb l using this
  have c (n m) (le : n ≤ m) : ∀ ω, ‖b n ω - b m ω‖ ≤ (p : ℝ)⁻¹ ^ n := max_w hp (Submodule.sub_mem _ (hb n) (hb m)) (inv_prime_pow_pos₂ p n).le fun ω h => by
    have := norm_sub_le_trans₂ (norm_sub_le_symm (l n ω)) ((l m ω).trans (inv_prime_pow_anti p le))
    rwa [← mul_sub, norm_mul, h, one_mul] at this
  choose φ t using fun ω => cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := (b · ω)) _ (fun n m le => (dist_eq_norm _ _).trans_le (c n m le ω)) (tendsto_inv_prime_pow_zero p))
  have near (n ω) : ‖b n ω - φ ω‖ ≤ (p : ℝ)⁻¹ ^ n := le_of_tendsto ((t ω).const_sub _).norm (eventually_atTop.2 ⟨n, fun m le => c n m le ω⟩)
  have b0 := max_w hp (hb 0) zero_le_one fun ω h => by simpa only [norm_mul, h, one_mul] using norm_le_of_norm_sub_le (crit_le f ω) (l 0 ω)
  obtain ⟨g, rfl⟩ := (Crit.exists_iff (s := s) (𝒱 := 𝒱) (φ := φ)).2 ⟨fun ω => norm_le_of_norm_sub_le (b0 ω) (near 0 ω), fun ε pos =>
    ((tendsto_inv_prime_pow_zero p).eventually_le_const pos).exists.elim fun n h => ⟨b n, hb n, fun ω => (norm_sub_le_symm (near n ω)).trans h⟩⟩
  refine ⟨g, Crit.ext fun ω => eq_of_norm_sub_le_zero (ge_of_tendsto' (tendsto_inv_prime_pow_zero p) fun n => norm_sub_le_trans₂ (l n ω) ?_)⟩
  rw [Crit.smul_apply, Polynomial.aeval_X, ← mul_sub]
  exact WeightCharacter.mul_le ω.le (near n ω)

variable (K s 𝒱) in
theorem bijMod {π : NormalClosureIntegers K} (ne : π ≠ 0) (mx : (Ideal.span {π}).IsMaximal) :
    ∃ (ι : Type) (b : ι → Crit K s 𝒱), ∀ n : ℕ, BijMod (Polynomial.C π ^ n) (Finsupp.linearCombination (NormalClosureIntegers K)[X] b) := by
  have pos : 0 < ‖π.1‖ := norm_pos_iff.2 fun h => ne (Subtype.ext h)
  have ne' : algebraMap _ ℂ_[p] π ≠ 0 := norm_pos_iff.1 (by rwa [norm_algebraMap_OK])
  have sm (c : NormalClosureIntegers K) (f : Crit K s 𝒱) (ω) : (Polynomial.C c • f) ω = algebraMap _ ℂ_[p] c * f ω := by rw [Crit.smul_apply, Polynomial.aeval_C]
  have su (t : Finset ℕ) (G : ℕ → Crit K s 𝒱) (ω) : (∑ i ∈ t, (.X ^ i : (NormalClosureIntegers K)[X]) • G i) ω = ∑ i ∈ t, ω.w ^ i * G i ω := by
    simp only [crit_sum, Crit.smul_apply, Polynomial.aeval_X_pow]
  refine (exists_bijMod (A := NormalClosureIntegers K) mx {f : Crit K s 𝒱 | Flat s f.fn} Flat.zero (fun _ a _ b => Flat.add a b) (fun c f h => Flat.mul _ h (sm c f))
    (fun f => ?_) fun t G f fl e i hi => ?_).imp fun ι => .imp fun b h => h.pow fun f g e => Crit.ext fun ω => mul_left_cancel₀ ne' ?_
  · obtain ⟨g, hg, le, l⟩ := approx f pos
    obtain ⟨n, G, m, fl, e⟩ := expandW hg
    choose! F hF using fun i (hi : i ∈ Finset.range (n + 1)) => (Crit.exists_iff (s := s) (𝒱 := 𝒱) (φ := G i)).2 ⟨flat_le hp fl (fun ω _ => e ω ▸ le ω) hi, 
      fun ε pos => ⟨G i, m i, fun _ => by simpa using pos.le⟩⟩
    refine ⟨∑ i ∈ .range (n + 1), (.X ^ i : (NormalClosureIntegers K)[X]) • F i, Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_), Crit.dvd_iff.2 fun ω => ?_⟩
    · rw [Set.mem_setOf_eq, hF i hi]; exact fl i
    · rw [Crit.sub_apply, su, Finset.sum_congr rfl fun i hi => by rw [hF i hi], ← e]; exact l ω
  · obtain ⟨g, hg⟩ := (Crit.dvd_iff (f := G i) (a := π)).2 (flat_le (G := fun i => (G i).fn) hp fl (fun ω _ => su t G ω ▸ Crit.dvd_iff.1 ⟨f, e⟩ ω) hi)
    exact ⟨g, Flat.mul (algebraMap _ ℂ_[p] π)⁻¹ (fl i) fun ω => by rw [hg, sm, inv_mul_cancel_left₀ ne'], hg⟩
  · rw [← sm, ← sm]; exact congrArg (fun f : Crit K s 𝒱 => f ω) e
end ArtinAllFields.EF.An.RatioSeries
