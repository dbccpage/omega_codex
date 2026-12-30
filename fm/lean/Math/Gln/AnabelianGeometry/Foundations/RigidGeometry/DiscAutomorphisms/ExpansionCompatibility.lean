import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.TruncatedExpansion
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section O6E
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem coe_units_zpow_natCast (U : Kˣ) (n : ℕ) : ((U ^ (n : ℤ) : Kˣ) : K) = (U : K) ^ n := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

theorem norm_coeff_pow_mul_le {c : ℝ} (U : Kˣ) (hy : UnitZpowCoeffBounds C.toLr c U) (j : Fin (r + 1)) (Y : K) (B : ℝ) (hB : 0 ≤ B)
    (hneg : ∀ n < (0 : ℤ), C.co Y j n = 0) (hle : ∀ n, ‖C.co Y j n‖ ≤ B) (N : ℕ) (m : ℤ) :
    ‖C.co ((U : K) ^ N * Y) j m‖ ≤ B * c ^ ((N : ℤ) - m) := by
  refine norm_le_of_hasSum_of_forall_le₂ (mul_nonneg hB (zpow_nonneg hy.c0.le _)) (C.mu _ Y j m) (fun i' => ?_)
  by_cases h : m - i' < 0
  · rw [hneg _ h, mul_zero, norm_zero]; exact mul_nonneg hB (zpow_nonneg hy.c0.le _)
  · rw [norm_mul, mul_comm B]
    have h1 := hy.Pc N j i'
    rw [coe_units_zpow_natCast] at h1
    have h2 : c ^ ((N : ℤ) - i') ≤ c ^ ((N : ℤ) - m) := zpow_le_zpow_right_of_le_one₀ hy.c0 hy.c1.le (by omega)
    exact mul_le_mul (h1.trans h2) (hle _) (norm_nonneg _) (zpow_nonneg hy.c0.le _)

end O6E

section O6E2
variable {l : ℕ} [Fact l.Prime] {r : ℕ} {K : Type} [NormedCommRing K] {L : Lr r ℂ_[l] K}

theorem norm_sub_partialSum_coeff_zpow_le {c : ℝ} (U : Kˣ) (hy : UnitZpowCoeffBounds L c U) (j : Fin (r + 1)) (m : ℤ) (f : ℤ → ℂ_[l]) (x : ℂ_[l])
    (hf : HasSum (fun n : ℤ => f n * L.co ((U ^ n : Kˣ) : K) j m) x) (hneg : ∀ n < (0 : ℤ), f n = 0) (B : ℝ) (hB : 0 ≤ B)
    (hfB : ∀ n, ‖f n‖ ≤ B) (N : ℕ) :
    ‖x - ∑ k ∈ Finset.range N, f k * L.co ((U ^ (k : ℤ) : Kˣ) : K) j m‖ ≤ B * c ^ ((N : ℤ) - m) := by
  have h2 := hasSum_ite_lt_sum_range (f := fun n : ℤ => f n * L.co ((U ^ n : Kˣ) : K) j m) (fun n hn => by
    rw [hneg n hn, zero_mul]) N
  have h3 := hf.sub h2
  refine norm_le_of_hasSum_of_forall_le₂ (mul_nonneg hB (zpow_nonneg hy.c0.le _)) h3 (fun n => ?_)
  by_cases hn : n < N
  · simp only [if_pos hn, sub_self, norm_zero]; exact mul_nonneg hB (zpow_nonneg hy.c0.le _)
  · simp only [if_neg hn, sub_zero, norm_mul]
    have h4 : c ^ (n - m) ≤ c ^ ((N : ℤ) - m) := zpow_le_zpow_right_of_le_one₀ hy.c0 hy.c1.le (by omega)
    exact mul_le_mul (hfB n) ((hy.Pc n j m).trans h4) (norm_nonneg _) hB

end O6E2

section O6E3
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F}
  {k : FinitePadicSubfield l} {r : ℕ} {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K] {τ : Au l → ConstantPreservingAut₃ Ω F} {C : PolarGapLaurentChart D ℂ_[l] K}
  (X : ModelInDiscsAtInfinity M τ C)

theorem coeff_substitution_eq_coeff_expansion_map (s : ConstantPreservingAut₃ Ω F) (hs : OnK s 1) (i j : Fin (r + 1))
    (hreg : ∀ a, (∀ P, M.PlaceReducesTo₂ P (X.w i) → a ∈ P.1) → ∀ P, M.PlaceReducesTo₂ P (X.w j) → s.σ a ∈ P.1)
    (hV : ∀ a, a ∈ M.V (X.w i).1 → s.σ a ∈ M.V (X.w j).1)
    {c : ℝ} (U : Kˣ) (hy : UnitZpowCoeffBounds C.toLr c U) (hU : C.co (U : K) j = C.co (X.ex (s.σ (X.ta i))) j)
    (z : K) (a : F) (ha : ∀ n < (0 : ℤ), C.co (X.ex a) i n = 0)
    (hz : ∀ m, HasSum (fun n : ℤ => C.co (X.ex a) i n * C.co ((U ^ n : Kˣ) : K) j m) (C.co z j m)) :
    C.co z j = C.co (X.ex (s.σ a)) j := by
  have hsc : ∀ x : Ω, s.σ (algebraMap Ω F x) = algebraMap Ω F x := fun x => by simpa using hs x
  have hta := coeff_expansion_discParameter X i
  have hta0 := ne_zero_of_coeff_expansion_eq_single X i hta
  choose d hd using fun n : ℕ => exists_embedding_eq_coeff_expansion X a i n
  set B := ‖X.ex a‖ with hBdef
  obtain ⟨K0, hK0⟩ := pow_unbounded_of_one_lt B (show (1 : ℝ) < l by exact_mod_cast (Fact.out : l.Prime).one_lt)
  set e : Ω := ((l : Ω)⁻¹) ^ K0 with hedef
  have hje : ‖b.j e‖ = (l : ℝ) ^ K0 := by
    simp [hedef, map_pow, map_inv₀, map_natCast, norm_pow, norm_inv, padicComplex_norm_prime₁₀]
  have hCb0 : 0 < (l : ℝ) ^ K0 := pow_pos (by exact_mod_cast (Fact.out : l.Prime).pos) _
  have hBC : B ≤ (l : ℝ) ^ K0 := hK0.le
  have key : ∀ (N : ℕ) (m : ℤ), ‖C.co z j m - C.co (X.ex (s.σ a)) j m‖ ≤ (l : ℝ) ^ K0 * c ^ ((N : ℤ) - m) := by
    intro N m
    set aN := ExpansionRemainder₂ a (X.ta i) d N with haN
    have hcr := coeff_expansion_expansionRemainder X i (X.ta i) hta a ha d hd N
    have hregN : ∀ P, M.PlaceReducesTo₂ P (X.w i) → aN ∈ P.1 :=
      ((X.xp.2.2 aN).2.2.2 i).2.1.2 (fun n hn => by rw [hcr, if_pos hn])
    have hY0 : ∀ n < (0 : ℤ), C.co (X.ex (s.σ aN)) j n = 0 := ((X.xp.2.2 (s.σ aN)).2.2.2 j).2.1.1 (hreg aN hregN)
    have hYle : ∀ n, ‖C.co (X.ex (s.σ aN)) j n‖ ≤ (l : ℝ) ^ K0 := by
      have hmem : aN * algebraMap Ω F e⁻¹ ∈ M.V (X.w i).1 := by
        refine ((X.xp.2.2 _).2.2.2 i).1.2 (fun n => ?_)
        rw [map_mul, expansion_algebraMap, mul_comm (X.ex aN), coeff_const_mul_substitution C.toLr, norm_mul, map_inv₀, norm_inv, hje, hcr]
        split_ifs
        · simp
        · calc ((l : ℝ) ^ K0)⁻¹ * ‖C.co (X.ex a) i (n + N)‖ ≤ ((l : ℝ) ^ K0)⁻¹ * B := by
                gcongr; exact norm_laurentCoeff_le₂ C.toLr _ _ _
            _ ≤ 1 := by rw [inv_mul_le_iff₀ hCb0]; linarith
      have h2 := hV _ hmem
      rw [map_mul, hsc] at h2
      intro n
      have h3 := ((X.xp.2.2 _).2.2.2 j).1.1 h2 n
      rw [map_mul, expansion_algebraMap, mul_comm (X.ex (s.σ aN)), coeff_const_mul_substitution C.toLr, norm_mul, map_inv₀, norm_inv, hje] at h3
      rwa [inv_mul_le_iff₀ hCb0, mul_one] at h3
    have hdec : C.co (X.ex (s.σ a)) j m = (∑ k ∈ Finset.range N, C.co (X.ex a) i k * C.co ((U ^ (k : ℤ) : Kˣ) : K) j m) +
        C.co ((U : K) ^ N * X.ex (s.σ aN)) j m := by
      conv_lhs => rw [eq_truncatedExpansion_add_pow_mul_remainder (X.ta i) hta0 a d N]
      rw [map_add, map_add, map_add, Pi.add_apply, Pi.add_apply]
      congr 1
      · rw [TruncatedExpansion₂, map_sum, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_mul, map_pow, hsc, map_mul, map_pow, expansion_algebraMap, coeff_const_mul_substitution C.toLr, hd, coe_units_zpow_natCast,
          coeff_disc_pow_congr C.toLr j hU.symm]
      · rw [map_mul, map_pow, map_mul, map_pow]
        rw [coeff_disc_mul_congr C.toLr j (coeff_disc_pow_congr C.toLr j hU.symm N) rfl]
    have ht := norm_sub_partialSum_coeff_zpow_le U hy j m (fun n => C.co (X.ex a) i n) _ (hz m) ha B (norm_nonneg _)
      (fun n => norm_laurentCoeff_le₂ C.toLr _ _ _) N
    have hb1 := norm_coeff_pow_mul_le U hy j _ _ hCb0.le hY0 hYle N m
    rw [hdec]
    have e1 : C.co z j m - ((∑ k ∈ Finset.range N, C.co (X.ex a) i k * C.co ((U ^ (k : ℤ) : Kˣ) : K) j m) +
        C.co ((U : K) ^ N * X.ex (s.σ aN)) j m) = (C.co z j m - ∑ k ∈ Finset.range N, C.co (X.ex a) i k *
        C.co ((U ^ (k : ℤ) : Kˣ) : K) j m) - C.co ((U : K) ^ N * X.ex (s.σ aN)) j m := by ring
    rw [e1]
    refine (ultrametric_norm_sub_le_max₁₀ _ _).trans (max_le (ht.trans ?_) hb1)
    exact mul_le_mul_of_nonneg_right hBC (zpow_nonneg hy.c0.le _)
  funext m
  by_contra hne
  have hpos : 0 < ‖C.co z j m - C.co (X.ex (s.σ a)) j m‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨N0, hN0⟩ := exists_forall_zpow_le_of_lt_one hy.c0 hy.c1 (div_pos hpos (mul_pos two_pos hCb0))
  have h1 := key (N0 + m).toNat m
  have h2 := hN0 (((N0 + m).toNat : ℤ) - m) (by omega)
  have h3 : (l : ℝ) ^ K0 * c ^ (((N0 + m).toNat : ℤ) - m) ≤ ‖C.co z j m - C.co (X.ex (s.σ a)) j m‖ / 2 := by
    calc _ ≤ (l : ℝ) ^ K0 * (‖C.co z j m - C.co (X.ex (s.σ a)) j m‖ / (2 * (l : ℝ) ^ K0)) :=
          mul_le_mul_of_nonneg_left h2 hCb0.le
      _ = ‖C.co z j m - C.co (X.ex (s.σ a)) j m‖ / 2 := by field_simp
  linarith

end O6E3
end PadicSections.G.LocalCurveModels
