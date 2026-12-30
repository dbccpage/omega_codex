import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.HomogeneousElement
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.VariableIdeal
import Gln.AnabelianGeometry.Foundations.Algebra.SmoothFactoriality.Nakayama

noncomputable section
open Classical MvPolynomial

namespace PadicSections.G.FunctionFieldLanglands.HomogeneousEvaluation

variable {k : Type} [Field k] {d : ℕ}

theorem hom_eval {B T : Type} [CommRing B] [CommRing T] (φ : B →+* T) (q : Polynomial B)
    (s r0 : B) (ρ : T) (hρ : ρ * φ s = φ r0) (N : ℕ) (hN : q.natDegree < N + 1) :
    φ s ^ N * (q.map φ).eval ρ =
      φ (∑ i ∈ Finset.range (N + 1), q.coeff i * r0 ^ i * s ^ (N - i)) := by
  rw [Polynomial.eval_eq_sum_range' (lt_of_le_of_lt Polynomial.natDegree_map_le hN),
    Finset.mul_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hsplit : φ s ^ N = φ s ^ i * φ s ^ (N - i) := by rw [← pow_add, Nat.add_sub_cancel' hi']
  rw [Polynomial.coeff_map, map_mul, map_mul, map_pow, map_pow, ← hρ, hsplit, mul_pow]
  ring

theorem core (T : Type) [CommRing T] [IsDomain T] [IsLocalRing T]
    (π : MvPolynomial (Fin (d + 1)) k →+* T)
    [Algebra (MvPolynomial (Fin d) k) T]
    (halg : ∀ b, algebraMap (MvPolynomial (Fin d) k) T b = π (rename Fin.succ b))
    [Module.Flat (MvPolynomial (Fin d) k) T]
    (hunit : ∀ a, eval 0 a ≠ 0 → IsUnit (π a))
    (hsurj : ∀ t, ∃ a s, eval 0 s ≠ 0 ∧ π a = t * π s)
    (F : MvPolynomial (Fin (d + 1)) k) (hF : π F = 0) (hmon : (finSuccEquiv k d F).Monic)
    (hF1 : ((finSuccEquiv k d F).map (eval (0 : Fin d → k))).coeff 1 ≠ 0)
    (P : Ideal T) [hP : P.IsPrime] (hht : P.height = 1)
    (hX : (X 0 : MvPolynomial (Fin (d + 1)) k) ∈ P.comap π ⊔ PadicSections.G.FunctionFieldLanglands.AugmentationIdealMembership.J k d) :
    ∃ b : T, P = Ideal.span {b} := by
  have hP'F : F ∈ P.comap π := by rw [Ideal.mem_comap, hF]; exact P.zero_mem
  obtain ⟨s, r0, hs1, hsr⟩ := PadicSections.G.FunctionFieldLanglands.QuotientNakayama.nakayama_exists_linear_relation (P.comap π) F hP'F hmon hX
  have hP'0 : ∀ a ∈ P.comap π, eval 0 a = 0 := by
    intro a ha
    by_contra h
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem _ ha (hunit a h))
  let φ := algebraMap (MvPolynomial (Fin d) k) T
  have evr : ∀ b : MvPolynomial (Fin d) k, eval 0 (rename Fin.succ b) = eval 0 b := by
    intro b; rw [eval_rename]; rfl
  have hsu : IsUnit (φ s) := by
    rw [halg]; apply hunit; rw [evr, hs1]; exact one_ne_zero
  let x := π (X 0)
  let ρ := φ r0 * ↑(hsu.unit⁻¹)
  have hρ : ρ * φ s = φ r0 := by
    simp only [ρ, mul_assoc]
    rw [show (↑(hsu.unit⁻¹) : T) * φ s = 1 from hsu.val_inv_mul, mul_one]
  have hr0 : eval 0 r0 = 0 := by
    have := hP'0 _ hsr
    simp only [map_sub, map_mul, evr, eval_X] at this
    simpa using this
  have hxρ : x - ρ ∈ P := by
    have h1 : (x - ρ) * φ s ∈ P := by
      have : (x - ρ) * φ s = π (X 0 * rename Fin.succ s - rename Fin.succ r0) := by
        rw [sub_mul, hρ, map_sub, map_mul, halg, halg]
      rw [this]; exact hsr
    rcases hP.mem_or_mem h1 with h | h
    · exact h
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ h hsu) hP.ne_top
  have hevalx : ∀ a, ((finSuccEquiv k d a).map φ).eval x = π a := by
    intro a
    rw [Polynomial.eval_map, PadicSections.G.FunctionFieldLanglands.HomogeneousComponentCoeff.eval₂_finSuccEquiv, ← PadicSections.G.FunctionFieldLanglands.QuotientNakayama.eval₂_mk π a]
    congr 1
    · ext c; simp [φ, halg]
    · funext j
      cases j using Fin.cases with
      | zero => rfl
      | succ i => simp [φ, halg]
  have hnum : ∀ (q : Polynomial (MvPolynomial (Fin d) k)) (N : ℕ), q.natDegree < N + 1 →
      (q.map φ).eval ρ ∈ P →
      ∑ i ∈ Finset.range (N + 1), q.coeff i * r0 ^ i * s ^ (N - i) ∈ P.comap φ := by
    intro q N hN hq
    rw [Ideal.mem_comap, ← hom_eval φ q s r0 ρ hρ N hN]
    exact Ideal.mul_mem_left _ _ hq
  have hback : ∀ (q : Polynomial (MvPolynomial (Fin d) k)) (N : ℕ) (b : MvPolynomial (Fin d) k),
      q.natDegree < N + 1 →
      b ∣ ∑ i ∈ Finset.range (N + 1), q.coeff i * r0 ^ i * s ^ (N - i) →
      (q.map φ).eval ρ ∈ Ideal.span {φ b} := by
    intro q N b hN ⟨c, hc⟩
    have h1 := hom_eval φ q s r0 ρ hρ N hN
    rw [hc, map_mul] at h1
    have : (q.map φ).eval ρ = ↑(hsu.unit⁻¹) ^ N * (φ b * φ c) := by
      rw [← h1, ← mul_assoc, ← mul_pow]
      rw [show (↑(hsu.unit⁻¹) : T) * φ s = 1 from hsu.val_inv_mul, one_pow, one_mul]
    rw [this, Ideal.mem_span_singleton]
    exact Dvd.dvd.mul_left (dvd_mul_right _ _) _
  let p := P.comap φ
  have hP0 : P ≠ ⊥ := Ideal.ne_bot_of_height_eq_one hht
  have hp0 : p ≠ ⊥ := by
    obtain ⟨t, ht, ht0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP0
    obtain ⟨a, s', hs', ha⟩ := hsurj t
    have hπa : π a ∈ P := by rw [ha]; exact Ideal.mul_mem_right _ _ ht
    have hπa0 : π a ≠ 0 := by rw [ha]; exact mul_ne_zero ht0 (hunit s' hs').ne_zero
    let S := Algebra.adjoin (MvPolynomial (Fin d) k) {x}
    have hxint : IsIntegral (MvPolynomial (Fin d) k) x :=
      ⟨finSuccEquiv k d F, hmon, by rw [← Polynomial.eval_map, hevalx, hF]⟩
    have hmemS : π a ∈ S := by
      rw [← hevalx a, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact Polynomial.aeval_mem_adjoin_singleton _ x
    have hintT : IsIntegral (MvPolynomial (Fin d) k) (π a) :=
      IsIntegral.of_mem_of_fg S hxint.fg_adjoin_singleton _ hmemS
    have hint : IsIntegral (MvPolynomial (Fin d) k) (⟨π a, hmemS⟩ : S) :=
      (isIntegral_algHom_iff S.val Subtype.val_injective).1 hintT
    have hne := CompatibilityTheory.Ideal.comap_ne_bot_of_integral_mem (I := P.comap S.val)
      (x := (⟨π a, hmemS⟩ : S)) (fun h => hπa0 (congrArg Subtype.val h)) hπa hint
    intro hpb
    apply hne
    have : Ideal.comap (algebraMap (MvPolynomial (Fin d) k) S) (Ideal.comap S.val P) = p := by
      ext c; simp [p, Ideal.mem_comap, φ]
    rw [this]; exact hpb
  haveI : p.IsPrime := Ideal.comap_isPrime φ P
  obtain ⟨b, hbp, hbprime⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot (inferInstance : p.IsPrime) hp0
  haveI hbP : (Ideal.span {b}).IsPrime := (Ideal.span_singleton_prime hbprime.ne_zero).2 hbprime
  haveI : P.LiesOver p := ⟨rfl⟩
  obtain ⟨Q, hQle, hQprime, hQover⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := Ideal.span {b})
    (q := p) P ((Ideal.span_singleton_le_iff_mem _).2 hbp)
  have hφinj : ∀ c : MvPolynomial (Fin d) k, c ≠ 0 → φ c ≠ 0 := by
    intro c hc h
    have hreg : IsSMulRegular T c := Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero hc)
    have : c • (1 : T) = c • (0 : T) := by rw [Algebra.smul_def, mul_one, h, smul_zero]
    exact one_ne_zero (hreg this)
  have hQ0 : Q ≠ ⊥ := by
    intro hQ
    have hb : b ∈ Q.comap φ := by
      rw [← Ideal.under_def, ← hQover.over]
      exact Ideal.subset_span rfl
    rw [hQ, Ideal.mem_comap, Ideal.mem_bot] at hb
    exact hφinj b hbprime.ne_zero hb
  have hQeq : Q = P := by
    by_contra hne
    have hlt : Q < P := lt_of_le_of_ne hQle hne
    haveI : P.FiniteHeight := ⟨Or.inr (by rw [hht]; exact ENat.one_ne_top)⟩
    have h1 := Ideal.height_strict_mono_of_isPrime_of_isPrime hlt
    rw [hht] at h1
    have h2 : Q.height = 0 := Order.lt_one_iff.1 h1
    exact hQ0 (Ideal.height_eq_zero_iff_eq_bot.1 h2)
  have hpb : p = Ideal.span {b} := by
    rw [hQover.over, hQeq]
  have hmemb : ∀ c, c ∈ p → b ∣ c := by
    intro c hc; rw [hpb, Ideal.mem_span_singleton] at hc; exact hc
  set FB := finSuccEquiv k d F
  have hFρ : (FB.map φ).eval ρ ∈ P := by
    have hd := Polynomial.sub_dvd_eval_sub x ρ (FB.map φ)
    rw [hevalx, hF, zero_sub] at hd
    obtain ⟨c, hc⟩ := hd
    have : (FB.map φ).eval ρ = -((x - ρ) * c) := by rw [← hc, neg_neg]
    rw [this]; exact P.neg_mem (Ideal.mul_mem_right _ _ hxρ)
  have hFρb : (FB.map φ).eval ρ ∈ Ideal.span {φ b} :=
    hback FB FB.natDegree b (Nat.lt_succ_self _)
      (hmemb _ (hnum FB FB.natDegree (Nat.lt_succ_self _) hFρ))
  have hder : IsUnit ((FB.derivative.map φ).eval ρ) := by
    set N := FB.derivative.natDegree
    have h1 := hom_eval φ FB.derivative s r0 ρ hρ N (Nat.lt_succ_self _)
    have hu : IsUnit (φ (∑ i ∈ Finset.range (N + 1), FB.derivative.coeff i * r0 ^ i * s ^ (N - i))) := by
      rw [halg]; apply hunit; rw [evr, map_sum]
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, Nat.sub_zero, map_mul, map_pow, hs1, one_pow]
        rw [Polynomial.coeff_derivative]
        simpa [Polynomial.coeff_map] using hF1
      · intro i _ hi
        rw [map_mul, map_mul, map_pow, hr0, zero_pow hi, mul_zero, zero_mul]
      · intro h; simp at h
    rw [← h1] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hxρb : x - ρ ∈ Ideal.span {φ b} := by
    let G := Polynomial.taylor ρ (FB.map φ)
    have hG : (FB.map φ).eval x = G.eval (x - ρ) := by
      rw [Polynomial.taylor_eval, sub_add_cancel]
    have e1 : G = Polynomial.C (G.coeff 0) + Polynomial.X * G.divX := by
      rw [add_comm, mul_comm]; exact (Polynomial.divX_mul_X_add G).symm
    have e2 : G.divX = Polynomial.C (G.divX.coeff 0) + Polynomial.X * G.divX.divX := by
      rw [add_comm, mul_comm]; exact (Polynomial.divX_mul_X_add G.divX).symm
    have hc0 : G.coeff 0 = (FB.map φ).eval ρ := Polynomial.taylor_coeff_zero _ _
    have hc1 : G.divX.coeff 0 = (FB.derivative.map φ).eval ρ := by
      rw [Polynomial.coeff_divX, zero_add, Polynomial.taylor_coeff_one, Polynomial.derivative_map]
    set U := G.divX.eval (x - ρ)
    have hU : U = (FB.derivative.map φ).eval ρ + (x - ρ) * G.divX.divX.eval (x - ρ) := by
      simp only [U]
      conv_lhs => rw [e2]
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, hc1]
    have hUu : IsUnit U := by
      by_contra hnu
      have hm : U ∈ IsLocalRing.maximalIdeal T := hnu
      have hm2 : (x - ρ) * G.divX.divX.eval (x - ρ) ∈ IsLocalRing.maximalIdeal T :=
        Ideal.mul_mem_right _ _ (IsLocalRing.le_maximalIdeal hP.ne_top hxρ)
      have : (FB.derivative.map φ).eval ρ ∈ IsLocalRing.maximalIdeal T := by
        have := Ideal.sub_mem _ hm hm2
        rwa [hU, add_sub_cancel_right] at this
      exact this hder
    have h0 : (FB.map φ).eval ρ + (x - ρ) * U = 0 := by
      rw [← hF, ← hevalx F, hG]
      conv_rhs => rw [e1]
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, hc0]
    have : x - ρ = -((FB.map φ).eval ρ) * ↑(hUu.unit⁻¹) := by
      have h3 : (x - ρ) * U = -((FB.map φ).eval ρ) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
      rw [← h3, mul_assoc, show U * ↑(hUu.unit⁻¹) = 1 from hUu.mul_val_inv, mul_one]
    rw [this]
    exact Ideal.mul_mem_right _ _ ((Ideal.neg_mem_iff _).2 hFρb)
  refine ⟨φ b, le_antisymm ?_ ?_⟩
  · intro t ht
    obtain ⟨a, s', hs', ha⟩ := hsurj t
    have hπa : π a ∈ P := by rw [ha]; exact Ideal.mul_mem_right _ _ ht
    set A' := finSuccEquiv k d a
    obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub x ρ (A'.map φ)
    rw [hevalx] at hc
    have haρ : (A'.map φ).eval ρ ∈ P := by
      have : (A'.map φ).eval ρ = π a - (x - ρ) * c := by rw [← hc]; ring
      rw [this]; exact P.sub_mem hπa (Ideal.mul_mem_right _ _ hxρ)
    have haρb : (A'.map φ).eval ρ ∈ Ideal.span {φ b} :=
      hback A' A'.natDegree b (Nat.lt_succ_self _)
        (hmemb _ (hnum A' A'.natDegree (Nat.lt_succ_self _) haρ))
    have hπab : π a ∈ Ideal.span {φ b} := by
      have : π a = (A'.map φ).eval ρ + (x - ρ) * c := by rw [← hc]; ring
      rw [this]; exact Ideal.add_mem _ haρb (Ideal.mul_mem_right _ _ hxρb)
    have hsu' := hunit s' hs'
    have : t = π a * ↑(hsu'.unit⁻¹) := by
      rw [ha, mul_assoc, show π s' * ↑(hsu'.unit⁻¹) = 1 from hsu'.mul_val_inv, mul_one]
    rw [this]; exact Ideal.mul_mem_right _ _ hπab
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hbp

end PadicSections.G.FunctionFieldLanglands.HomogeneousEvaluation
