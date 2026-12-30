import Gln.AbelianVarieties.MumfordTate.TateForms.Curves.Sheets.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Parts.Part03

noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG IntermediateField

def oPres_T : Polynomial ℤ →ₐ[ℤ] MvPolynomial Bool ℤ := Polynomial.aeval (MvPolynomial.X false)

theorem oPres_two (d : ℕ) : d + 1 ≤ 2 ^ d := by
  induction d with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

theorem oPres_T_sum (Q : Polynomial ℤ) (d : ℕ) (hd : Q.natDegree < d) :
    oPres_T Q = ∑ k ∈ Finset.range d, MvPolynomial.monomial (Finsupp.single false k) (Q.coeff k) := by
  conv_lhs => rw [Q.as_sum_range' d hd]
  simp only [map_sum, oPres_T, Polynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul_X_pow_eq_monomial]

theorem oPres_coeff (Q : Polynomial ℤ) (k : ℕ) :
    (oPres_T Q).coeff (Finsupp.single false k) = Q.coeff k := by
  rw [oPres_T_sum Q (max (Q.natDegree + 1) (k + 1)) (by omega)]
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, (Finsupp.single_injective false).eq_iff]
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.2 (by omega))]

theorem oPres_T_Sz (Q : Polynomial ℤ) (d m : ℕ) (hd : Q.natDegree ≤ d) (hc : ∀ k, |Q.coeff k| ≤ 2 ^ m) :
    PartsDef16 (oPres_T Q) d (m + d) := by
  rw [oPres_T_sum Q (d + 1) (by omega)]
  refine parts_lemma31 _ _ (by simpa using oPres_two d) fun k hk => ?_
  have hk' : k ≤ d := by simp at hk; omega
  rw [← MvPolynomial.C_mul_X_pow_eq_monomial]
  have hC : (Q.coeff k).natAbs ≤ 2 ^ m := by
    have := hc k
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this
  exact parts_lemma23 (by omega) (by omega)
    (parts_lemma24 (parts_lemma18 hC) (parts_lemma28 (parts_lemma20 false) k))

theorem oPres_T_back (Q : Polynomial ℤ) (d m : ℕ) (h : PartsDef16 (oPres_T Q) d m) :
    Q.natDegree ≤ d ∧ ∀ k, |Q.coeff k| ≤ 2 ^ m := by
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => ?_, fun k => ?_⟩
  · by_contra h0
    have hmem : Finsupp.single false N ∈ (oPres_T Q).support := by
      rw [MvPolynomial.mem_support_iff, oPres_coeff]
      exact h0
    have h1 := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_single_index rfl] at h1
    have h2 := h.1
    omega
  · have h1 := parts_lemma34 (oPres_T Q) (Finsupp.single false k)
    rw [oPres_coeff] at h1
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h.2

theorem oPres_eval {p : ℕ} [Fact p.Prime] (ϑ x : ℂ_[p]) (Q : Polynomial ℤ) :
    MvPolynomial.aeval (cond · ϑ x) (oPres_T Q) = Polynomial.aeval x Q := by
  rw [oPres_T, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

theorem oPres_any {σ : Type} (P : MvPolynomial σ ℤ) :
    PartsDef16 P (P.totalDegree + PartsDef18 P) (P.totalDegree + PartsDef18 P) :=
  ⟨by omega, (Nat.le_succ _).trans ((oPres_two _).trans (Nat.pow_le_pow_right (by norm_num) (by omega)))⟩

theorem oPres_fin {σ ι : Type} [Fintype ι] (R : ι → MvPolynomial σ ℤ) : ∃ r, ∀ i, PartsDef16 (R i) r r := by
  classical
  refine ⟨∑ i, ((R i).totalDegree + PartsDef18 (R i)), fun i => ?_⟩
  have h := Finset.single_le_sum (f := fun i => (R i).totalDegree + PartsDef18 (R i))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  exact parts_lemma23 h h (oPres_any _)

theorem oPres_free {p : ℕ} [Fact p.Prime] {x : ℂ_[p]} {s s' ρ : ℕ} (h : Free x s ρ) (hs : s' ≤ s) :
    Free x s' ρ :=
  fun P hP hd hc => h P hP (hd.trans hs) fun k => (hc k).trans (pow_le_pow_right₀ (by norm_num) hs)

theorem presentation_degree_sum_le_mul_succ (av C₀ r m Cc s : ℕ) :
    s * av + C₀ * (s + 1) + C₀ * (s + 1) + r + m ≤ (av + 2 * C₀ + r + m + Cc * (av + 2 * C₀ + 1)) * (s + 1) := by
  nlinarith [Nat.zero_le (Cc * (av + 2 * C₀ + 1) * (s + 1)), Nat.zero_le (r * s), Nat.zero_le (m * s),
    Nat.zero_le av]

theorem presentation_constant_mul_le_mul_succ (av C₀ r m Cc s : ℕ) :
    Cc * ((av + 2 * C₀) * (s + 1) + 1) ≤ (av + 2 * C₀ + r + m + Cc * (av + 2 * C₀ + 1)) * (s + 1) := by
  nlinarith [Nat.zero_le ((av + 2 * C₀ + r + m) * (s + 1)), Nat.zero_le (Cc * s)]

set_option maxHeartbeats 1000000 in
theorem oPres (a : SheetAuxiliaryProperty) (b : SheetPrimitiveElement) (c : SheetNormStatement) : SmallPolynomialPresentation := by
  unfold SmallPolynomialPresentation AllF
  intro K₀ n g l _ Φ K hF hK hfin he _ p _ io φ₀ x L hxr hx1 hxt htr hLf
  obtain ⟨L', hL'f, hLL⟩ := a K₀ n g l Φ K hF hK hfin he p φ₀ x L hxr hxt htr hLf
  have hmem : ∀ f, φ₀ f ∈ L' := fun f => (hLL _).2
    (L.algebraMap_mem ⟨φ₀ f, IntermediateField.subset_adjoin _ _ ⟨f, rfl⟩⟩)
  obtain ⟨u₀, C₀, ω, hu₀, hcur⟩ := functionFieldCurve_holds K₀ n g l Φ K hF hK hfin he p φ₀ x L' hxt hL'f hmem
  obtain ⟨ϑ, hϑ, f, hf, v, R, hv, hR⟩ := b K p io x L' _ ω hx1 hxt hL'f
  obtain ⟨Cc, hCc⟩ := c p x L' _ ω hx1 hxt
  have hinj : Function.Injective (Polynomial.aeval (R := ℤ) x) :=
    transcendental_iff_injective.mp (hxt.restrictScalars (R := ℤ) (fun a b h => Int.cast_injective h))
  obtain ⟨av, hvS⟩ : ∃ av, PartsDef16 (oPres_T v) av av := ⟨_, oPres_any _⟩
  obtain ⟨r, hRS⟩ := oPres_fin R
  refine ⟨ϑ, (hLL ϑ).1 hϑ, f, hf, u₀ * v,
    av + 2 * C₀ + r + Module.finrank ℚ⟮x⟯ L' + Cc * (av + 2 * C₀ + 1), mul_ne_zero hu₀ hv, ?_⟩
  intro N X φ s F hφ hs hFL
  let W : L' := ⟨φ F, (hLL _).2 hFL⟩
  choose P hPe hPd hPc using fun i => hcur N X φ s F W hφ hs rfl i
  have hsum : φ F = ∑ i, ((ω.repr W i : ℚ⟮x⟯) : ℂ_[p]) * (ω i : ℂ_[p]) := by
    have h1 := congrArg (fun z : L' => (z : ℂ_[p])) (ω.sum_repr W)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def,
      IntermediateField.algebraMap_apply] at h1
    exact h1.symm
  have hux : Polynomial.aeval x (u₀ * v) ^ (s + 1) * φ F =
      ∑ i, Polynomial.aeval x (v ^ (s + 1) * P i) * (ω i : ℂ_[p]) := by
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [map_mul, map_pow, hPe i]
    ring
  have hTP : ∀ i, PartsDef16 (oPres_T (P i)) (C₀ * (s + 1)) (C₀ * (s + 1) + C₀ * (s + 1)) :=
    fun i => oPres_T_Sz _ _ _ (hPd i) (hPc i)
  refine ⟨⟨∑ i, oPres_T (v ^ s * P i) * R i, ?_, ?_⟩, fun ρ hF0 hfree => ?_⟩
  · have hS := parts_lemma31 (Finset.univ : Finset (Fin (Module.finrank ℚ⟮x⟯ L')))
      (fun i => oPres_T (v ^ s * P i) * R i) (r := Module.finrank ℚ⟮x⟯ L')
      (by simpa using (Nat.le_succ _).trans (oPres_two (Module.finrank ℚ⟮x⟯ L')))
      (fun i _ => by
        rw [map_mul, map_pow]
        exact parts_lemma24 (parts_lemma24 (parts_lemma28 hvS s) (hTP i)) (hRS i))
    have har := presentation_degree_sum_le_mul_succ av C₀ r (Module.finrank ℚ⟮x⟯ L') Cc s
    refine ⟨hS.1.trans (by nlinarith), fun μ => ?_⟩
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (parts_lemma34 _ μ).trans (hS.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [hux, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, oPres_eval, ← hR i]
    simp only [map_mul, map_pow]
    ring
  · have hTQ : ∀ i, PartsDef16 (oPres_T (v ^ (s + 1) * P i)) ((av + 2 * C₀) * (s + 1)) ((av + 2 * C₀) * (s + 1)) :=
      fun i => by
        rw [map_mul, map_pow]
        exact parts_lemma23 (by nlinarith) (by nlinarith) (parts_lemma24 (parts_lemma28 hvS (s + 1)) (hTP i))
    have hne : (fun i => v ^ (s + 1) * P i) ≠ 0 := by
      intro h0
      have h3 : Polynomial.aeval x (u₀ * v) ^ (s + 1) * φ F = 0 := by
        rw [hux]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [show v ^ (s + 1) * P i = 0 from congrFun h0 i, map_zero, zero_mul]
      exact mul_ne_zero (pow_ne_zero _ fun h => mul_ne_zero hu₀ hv (hinj (h.trans (map_zero _).symm))) hF0 h3
    rw [hux]
    exact hCc _ ρ (fun i => v ^ (s + 1) * P i) (fun i => oPres_T_back _ _ _ (hTQ i))
      (oPres_free hfree (presentation_constant_mul_le_mul_succ av C₀ r (Module.finrank ℚ⟮x⟯ L') Cc s)) hne

end MumfordTateTateForms.LU
