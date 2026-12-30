import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.NormalForm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.IdentityPrinciple
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Series.WeightExpansion
noncomputable section
set_option linter.unusedSectionVars false
open scoped Classical Polynomial
namespace ArtinAllFields.EF.An.RatioSeries
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Loc
variable {p N : ℕ} [Fact p.Prime] (K : PField p) [FiniteDimensional ℚ_[p] K] [HasQuad K] [NeZero N] (s : Bool) (𝒱 : Weight N)

theorem cauchy₁ {Q : ℂ_[p][X]} {r : ℝ} (h : ∀ x, ‖x‖ ≤ 1 → ‖Q.eval x‖ ≤ r) (m) : ‖Q.coeff m‖ ≤ r := WeightCharacter.coeff_le (fun w e => h w e.le) m
theorem cauchy {ι : Type} [Finite ι] {Q : MvPolynomial ι ℂ_[p]} {r : ℝ} (h : ∀ x : ι → ℂ_[p], (∀ i, ‖x i‖ ≤ 1) → ‖Q.eval x‖ ≤ r) (m) : ‖Q.coeff m‖ ≤ r := mv_le h m

theorem exists_proj : ∃ E : Matrix 𝒱.d 𝒱.d ℤ, ∀ y : Matrix (Fin N) (Fin N) ℂ_[p], y 0 0 ≠ 0 →
    (𝒱.ρ (clr y)).mulVec (𝒱.vec ·) = (E.map Int.cast).mulVec ((𝒱.ρ y).mulVec (𝒱.vec ·)) := ⟨proj 𝒱, fun _ => hv_clr_eq_proj_mulVec 𝒱⟩
theorem clr_smul_homogeneous {y : Matrix (Fin N) (Fin N) ℂ_[p]} (h : y 0 0 ≠ 0) (t : ℂ_[p]) :
    (𝒱.ρ (R := ℂ_[p]) (clr (Matrix.diagonal (fun i : Fin N => if i = 0 then 1 else t) * y))).mulVec (𝒱.vec ·) = t ^ (∑ i with i ≠ 0, 𝒱.hw i) • (𝒱.ρ (clr y)).mulVec (𝒱.vec ·) := hv_clr_sc_mul_eq_pow_smul 𝒱 h t

variable (hp : 2 < p)
include hp

theorem taylor : ∃ k : ℕ, ∀ S, ∀ g ∈ polys (K := K) s 𝒱 S, ∀ ω₀ : AffinoidPoint K N, (∀ ω : AffinoidPoint K N, ω.w = ω₀.w → ‖g ω‖ ≤ 1) →
    ∃ Q : (Emb p K → 𝒱.d) → MvPolynomial (SeriesCoordinateIndex N S) ℂ_[p], (∀ u m, ‖(Q u).coeff m‖ ≤ 1) ∧ ∀ ω : AffinoidPoint K N, ω.w = ω₀.w →
      (p : ℂ_[p]) ^ k * g ω = ∑ u, (Q u).eval (fun i => (rat S ω.y i - rat S ω₀.y i) / (p : ℂ_[p]) ^ k) * gen s 𝒱 u 0 ω.w ω.y := by
  refine (form K s 𝒱 hp).imp fun k H S g hg ω₀ b => ?_
  obtain ⟨n, Q, e, l⟩ := H S g hg
  have (F : MvPolynomial (SeriesCoordinateIndex N S) (NormalClosureIntegers K)[X]) : ∃ G : MvPolynomial (SeriesCoordinateIndex N S) ℂ_[p], ∀ t, G.eval t = ev ω₀.w (fun i => rat S ω₀.y i + (p : ℂ_[p]) ^ k * t i) F := by
    induction F using MvPolynomial.induction_on with
    | C a => exact ⟨.C (a.aeval ω₀.w), by simp [ev_C]⟩
    | add _ _ h k => exact h.elim fun a h => k.elim fun b k => ⟨a + b, by simp only [RingHom.map_add, h, k, implies_true]⟩
    | mul_X _ i h => exact h.elim fun a h => ⟨a * (.C (rat S ω₀.y i) + .C ((p : ℂ_[p]) ^ k) * .X i), by
        simp only [RingHom.map_add, RingHom.map_mul, h, ev_X, MvPolynomial.eval_C, MvPolynomial.eval_X, implies_true]⟩
  choose G hG using this
  refine ⟨fun u => (((p : ℂ_[p]) ^ n)⁻¹ * (p : ℂ_[p]) ^ k) • G (Q u), fun u => mv_le fun t ht => ?_, fun ω h => ?_⟩
  · rw [MvPolynomial.smul_eval, hG, mul_assoc, norm_mul, norm_inv, norm_prime_pow_padicComplex₂]
    exact inv_mul_le_one_of_le₀ (l ω₀ b t ht u) (by positivity)
  · simp only [MvPolynomial.smul_eval, hG, mul_div_cancel₀ _ (prime_pow_ne_zero₅ k), add_sub_cancel, mul_assoc, ← Finset.mul_sum, ← h, ← e ω _ rfl]
    rw [mul_left_comm _⁻¹, inv_mul_cancel_left₀ (prime_pow_ne_zero₅ n)]

theorem series : ∃ k : ℕ, ∀ S, ∀ g ∈ polys (K := K) s 𝒱 S, (∀ ω, ‖g ω‖ ≤ 1) → ∃ Q : (Emb p K → 𝒱.d) → MvPolynomial (SeriesCoordinateIndex N S) (NormalClosureIntegers K)[X], ∀ ω : AffinoidPoint K N,
    (p : ℂ_[p]) ^ k * g ω = ∑ u, (Q u).eval₂ (Polynomial.aeval ω.w).toRingHom (fun i => rat S ω.y i / (p : ℂ_[p]) ^ k) * gen s 𝒱 u 0 ω.w (clear S ω.y) := by
  refine (form K s 𝒱 hp).imp fun k H S g hg b => ?_
  obtain ⟨n, Q, e, l⟩ := H S g hg
  have key (u) : ∃ G, ∀ w t, (p : ℂ_[p]) ^ n * ev w t G = (p : ℂ_[p]) ^ k * ev w (fun i => (p : ℂ_[p]) ^ k * t i) (Q u) := by
    obtain ⟨G, hG⟩ : ∃ G, ∀ w t, ev w t G = (p : ℂ_[p]) ^ k * ev w (fun i => (p : ℂ_[p]) ^ k * t i) (Q u) :=
      (exists_dil ℂ_[p] (p ^ k) (Q u)).imp fun G h w t => by rw [← Nat.cast_pow]; exact h _ t
    obtain ⟨G', rfl⟩ := (CompatibilityTheory.MvPolynomial.C_dvd_iff_dvd_coeff ((p : (NormalClosureIntegers K)[X]) ^ n) G).2 fun m => by
      rw [← sub_zero (G.coeff m)]
      refine WeightCharacter.near_dvd (WeightCharacter.near_poly n _) fun w hw => ?_
      have := mv_le (r := (p : ℝ)⁻¹ ^ n) (Q := G.map (Polynomial.aeval w).toRingHom) (fun t ht => ?_) m
      · rw [CompatibilityTheory.MvPolynomial.coeff_map] at this; rwa [Polynomial.aeval_zero, sub_zero]
      have z (i : SeriesCoordinateIndex N S) : rat S ((Lam.zero (K := K)).pt hw).y i = 0 := by simp [rat, Lam.pt, i.2.2]
      have := l (Lam.zero.pt hw) (fun ω _ => b ω) t ht u
      simp only [z, zero_add, ← hG] at this
      rwa [MvPolynomial.eval_map]
    exact ⟨G', fun w t => by rw [← hG, RingHom.map_mul, ev_C, map_pow, map_natCast]⟩
  choose G hG using key
  refine ⟨G, fun ω => mul_left_cancel₀ (prime_pow_ne_zero₅ n) ?_⟩
  rw [mul_left_comm, e ω _ (clear_clear ω), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  have := hG u ω.w fun i => rat S ω.y i / (p : ℂ_[p]) ^ k
  simp only [mul_div_cancel₀ _ (prime_pow_ne_zero₅ k)] at this
  rw [← mul_assoc, ← this, mul_assoc]; rfl

variable {K s 𝒱} {f : Crit K s 𝒱} {ε : ℝ}

omit hp in
theorem crit_approx (f : Crit K s 𝒱) (e : 0 < ε) : ∃ g ∈ polys s 𝒱 (cmType K !s), (∀ ω, ‖g ω‖ ≤ 1) ∧ ∀ ω, ‖f ω - g ω‖ ≤ ε := approx f e
theorem fil_approx {S} (h : f ∈ Crit.fil s 𝒱 S) (e : 0 < ε) : ∃ g ∈ polys s 𝒱 S, (∀ ω, ‖g ω‖ ≤ 1) ∧ ∀ ω : AffinoidPoint K N, ω.w = 0 → ‖f ω - g ω‖ ≤ ε := by
  obtain ⟨g, m, l⟩ := Crit.mem_fil.1 h _ (lt_min e one_pos)
  simp only [le_min_iff] at l
  obtain ⟨a, ha, b, -, le, eq⟩ := split hp m fun ω z => norm_le_of_norm_sub_le (crit_le f ω) (l ω z).2
  exact ⟨a, ha, le, fun ω z => by simpa only [eq, z, zero_mul, zero_add] using (l ω z).1⟩

theorem eq_zero (a j h : ℕ) (z : ∀ (n : ℕ) (ω : AffinoidPoint K N), ∀ x ∈ lev K N h, ω.w = (a + p ^ j * n : ℕ) → ω.y = mats x.val → f ω = 0) : f = 0 := eq_zero' hp a j h z

end ArtinAllFields.EF.An.RatioSeries
