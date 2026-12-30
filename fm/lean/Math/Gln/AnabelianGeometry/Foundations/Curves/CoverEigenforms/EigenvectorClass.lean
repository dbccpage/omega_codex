import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.EigenvectorStatement
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.Part04
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.IsotypicPartStatements
import Gln.AnabelianGeometry.Foundations.Curves.CoverEigenforms.NormScaling

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

theorem divisorCutByEigenfunction_of (hClsL : EigenfunctionDivisorClassMultiple) : DivisorCutByEigenfunction := by
  intro p k Ω _ _ _ hp hU l _ hl C hC1 T₀ Φ d η i hJ hT₀ r T hT ι pr hPw hPwK ζ ι₀ Ψ hZt hTl c n hc0 hn πY hπY Δ G _ _ Cm j ρ χ s v X₀ hcard hCm hCov hs ho hX₀ hKx a E ha a₀ hcl
  have hl' : l.Prime := Fact.out
  have hN1 : 1 < l ^ s := Nat.one_lt_pow (by omega) hl'.one_lt
  have hone : Kx j ρ (χ ^ (l ^ s)) (0 : C.Dv) := by
    refine ⟨1, 0, one_ne_zero, fun g => ?_, fun W u hu => by simp, fun W V t u _ _ _ => by simp⟩
    rw [← ho, pow_orderOf_eq_one]; simp
  have hcls := hClsL p k Ω hp hU C Cm hC1.1 hCm.1 G j ρ hCov (χ ^ (l ^ s)) χ (l ^ s) 0 (i X₀ : C.Dv)
    rfl hone hKx
  have hP : ((i (l ^ s • X₀)) : C.Dv) ∈ B.Prin Ω C.F := by
    rw [map_nsmul, AddSubgroup.coe_nsmul]
    simpa using (B.Prin Ω C.F).neg_mem hcls
  have hΛ := (hJ.2.2.2.2.1 _).2 hP
  have hint : ∀ q, ‖((l ^ s : ℕ) • v) q‖ ≤ 1 := by
    rw [← hTl.1, map_nsmul, ← hX₀]
    have h0 : ((l ^ s • X₀ : T₀.M) : T₀.M ⧸ T₀.Λ) = 0 := (QuotientAddGroup.eq_zero_iff _).2 hΛ
    rw [QuotientAddGroup.mk_nsmul] at h0
    exact h0
  have hcop : Nat.Coprime (p ^ E) (l ^ s) := by
    apply Nat.Coprime.pow
    exact (Nat.coprime_primes hp hl').2 (Ne.symm hl)
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hN1
  set a' := a * m with ha'
  have hmod : a' * p ^ E % (l ^ s) = a % (l ^ s) := by
    rw [ha', mul_assoc, mul_comm m, Nat.mul_mod, hm, mul_one, Nat.mod_mod]
  refine ⟨χ ^ a', ?_, ?_⟩
  · rw [← pow_mul, pow_eq_pow_iff_modEq, ho]
    exact hmod
  obtain ⟨kk, hkk⟩ : ∃ kk : ℤ, (a : ℤ) - (a' : ℤ) * (p : ℤ) ^ E = (l : ℤ) ^ s * kk := by
    have : ((a' * p ^ E : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD ((l ^ s : ℕ) : ℤ)] := by
      exact_mod_cast hmod
    obtain ⟨kk, hk⟩ := (Int.ModEq.dvd this)
    exact ⟨kk, by push_cast at hk; linarith⟩
  have hpn : ‖(p : ℚ_[l])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((Nat.Prime.coprime_iff_not_dvd hl').mpr
      (fun h => hl ((Nat.prime_dvd_prime_iff_eq hl' hp).mp h)))
  have hzero : ι₀ (n • (((a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) - a' • v) = 0 := by
    rw [hTl.1]
    intro q
    have hn' : (n : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hp' : ((p : ℚ_[l]) ^ E) ≠ 0 := pow_ne_zero _ (by
      intro h; rw [h, norm_zero] at hpn; exact zero_ne_one hpn)
    have e1 : (n • (((a : ℚ_[l]) * ((p : ℚ_[l]) ^ E)⁻¹ * ((n : ℚ_[l]))⁻¹) • v) - a' • v) q =
        ((p : ℚ_[l]) ^ E)⁻¹ * (kk : ℚ_[l]) * (((l ^ s : ℕ) • v) q) := by
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp only [smul_eq_mul, nsmul_eq_mul]
      have hkq : ((a : ℚ_[l]) - (a' : ℚ_[l]) * (p : ℚ_[l]) ^ E) = (l : ℚ_[l]) ^ s * kk := by
        exact_mod_cast hkk
      field_simp
      push_cast
      linear_combination (v q) * hkq
    rw [e1, norm_mul, norm_mul, norm_inv, norm_pow, hpn, one_pow, inv_one, one_mul]
    calc ‖(kk : ℚ_[l])‖ * ‖((l ^ s : ℕ) • v) q‖ ≤ 1 * 1 :=
          mul_le_mul (Padic.norm_int_le_one kk) (hint q) (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hΛ2 : n • a₀ - a' • X₀ ∈ T₀.Λ := by
    rw [← QuotientAddGroup.eq_zero_iff]
    have hcl' : ((a₀ : T₀.M) : T₀.M ⧸ T₀.Λ) = _ := hcl
    have hX₀' : ((X₀ : T₀.M) : T₀.M ⧸ T₀.Λ) = _ := hX₀
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, hcl', hX₀',
      ← map_nsmul, ← map_nsmul, ← map_sub]
    exact hzero
  have hP2 := (hJ.2.2.2.2.1 _).1 hΛ2
  rw [map_sub, map_nsmul, map_nsmul, AddSubgroup.coe_sub, AddSubgroup.coe_nsmul,
    AddSubgroup.coe_nsmul] at hP2
  obtain ⟨f, hf0, hfd⟩ := hP2
  have := coverEigenforms_lemma2 j ρ hCov hCm.1.1 (coverEigenforms_lemma1 hKx a') hf0 hfd
  rwa [add_sub_cancel] at this

end PadicSections.G.Mv
