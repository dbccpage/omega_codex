import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.KummerSelmerCount.DivisorCongruences

noncomputable section

open scoped Classical

namespace PadicSections
namespace G

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {M : Finset (B.HPlace ka K)} {n : ℕ}

theorem selmerCountMap_surjective (hB : FunctionFieldLFunctionRoots.FunctionFieldBasicProperties ka K) (hn0 : 0 < n) (d : SelmerCountData ka K M n)
    (hgen : ∀ x : kaˣ, x ∈ Subgroup.zpowers d.g) (P0 : B.HPlace ka K) (hP0 : P0.deg = 1)
    (hMS : ∀ v ∈ M, v ∈ d.S ∨ v = P0) :
    Function.Surjective (SelmerCountMap d) := by
  have hu := hB.1
  have hex := hB.2.2.2.2.1
  have hdeg := hB.2.2.2.2.2.1
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast hn0.ne'
  intro z
  induction z using QuotientGroup.induction_on with
  | H h =>
  obtain ⟨D, hD, hDn⟩ := h.2
  have hlt : ∀ P : d.S, (D P % (n : ℤ)).toNat < n := fun P => by
    have h1 := Int.emod_nonneg (D P) hnz
    have h2 := Int.emod_lt_of_pos (D P) (by exact_mod_cast hn0 : (0 : ℤ) < n)
    omega
  set e : d.S → Fin n := fun P => ⟨(D P % (n : ℤ)).toNat, hlt P⟩ with he_def
  have he : ∀ P, ((e P : ℕ) : ℤ) = D P % (n : ℤ) := fun P => by
    simp only [he_def]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hnz)
  set A : Kˣ := ∏ P, d.a P ^ (e P : ℕ) with hAdef
  set DA : B.HDiv ka K := ∑ P, ((e P : ℕ) : ℤ) • d.Da P with hDAdef
  have hA : B.IsDivOf ka K (A : K) DA := by
    rw [hAdef, Units.coe_prod]
    refine isDivOf_prod₃ _ _ _ fun P _ => ?_
    have := isDivOf_pow₈ (d.hDa P) (e P : ℕ)
    simpa using this
  set h1 : Kˣ := (h : Kˣ) * A⁻¹ with hh1
  have hD1 : B.IsDivOf ka K (h1 : K) (D - DA) := by
    rw [hh1, Units.val_mul, Units.val_inv_eq_inv_val, sub_eq_add_neg]
    exact isDivOf_mul₉ hD (isDivOf_inv₁₀ hA)
  have hoff : ∀ v, v ≠ P0 → (n : ℤ) ∣ (D - DA) v := by
    intro v hv
    rw [Finsupp.sub_apply]
    by_cases hvM : v ∈ M
    · rcases hMS v hvM with hvS | hvP
      · have s1 := selmerCountData_dvd_sum_smul_apply_sub d e ⟨v, hvS⟩
        have s2 : (n : ℤ) ∣ D v - ((e ⟨v, hvS⟩ : ℕ) : ℤ) := by
          rw [he, Int.emod_def]; exact ⟨D v / (n : ℤ), by ring⟩
        have e3 : D v - DA v = (D v - ((e ⟨v, hvS⟩ : ℕ) : ℤ)) -
            (DA v - ((e ⟨v, hvS⟩ : ℕ) : ℤ)) := by ring
        rw [e3]
        exact dvd_sub s2 s1
      · exact absurd hvP hv
    · refine dvd_sub (hDn v hvM) ?_
      rw [hDAdef]
      simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
      exact Finset.dvd_sum fun P _ => dvd_mul_of_dvd_right (d.hoff P v hvM) _
  have hP0d : (n : ℤ) ∣ (D - DA) P0 :=
    dvd_apply_of_deg_eq_one_of_degHom_eq_zero _ P0 hP0 _ hoff (hdeg _ _ h1.ne_zero hD1)
  have hall : ∀ v, (n : ℤ) ∣ (D - DA) v := fun v => by
    by_cases hv : v = P0
    · subst hv; exact hP0d
    · exact hoff v hv
  set E : B.HDiv ka K := (D - DA).mapRange (fun z => z / (n : ℤ)) (Int.zero_ediv _) with hEdef
  have hE : D - DA = (n : ℤ) • E := finsupp_eq_smul_of_forall_dvd _ _ hall
  have hE0 : E ∈ B.DegreeZeroDivisors ka K := by
    have := hdeg _ _ h1.ne_zero hD1
    change B.degHom ka K E = 0
    have h2 : B.degHom ka K (D - DA) = 0 := this
    rw [hE, map_zsmul, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hnz
  have hprin : (n : ℤ) • E ∈ B.Prin ka K := hE ▸ ⟨(h1 : K), h1.ne_zero, hD1⟩
  have hxt : (QuotientAddGroup.mk (⟨E, hE0⟩ : B.DegreeZeroDivisors ka K) : B.PicardZero ka K) ∈ B.Pic0Tors ka K n := by
    change n • (QuotientAddGroup.mk (⟨E, hE0⟩ : B.DegreeZeroDivisors ka K) : B.PicardZero ka K) = 0
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    have e4 : ((n • (⟨E, hE0⟩ : B.DegreeZeroDivisors ka K) : B.DegreeZeroDivisors ka K) : B.HDiv ka K) = (n : ℤ) • E := by
      rw [AddSubgroup.coe_nsmul, natCast_zsmul]
    rw [e4]; exact hprin
  set x : B.Pic0Tors ka K n := ⟨_, hxt⟩ with hxdef
  obtain ⟨k0, hk0, hDk⟩ : (E - (d.Dx x : B.HDiv ka K)) ∈ B.Prin ka K := by
    have h5 := d.hDx x
    rw [hxdef] at h5
    have h6 := QuotientAddGroup.eq.1 h5
    rw [AddSubgroup.mem_addSubgroupOf] at h6
    have e5 : ((-d.Dx x + ⟨E, hE0⟩ : B.DegreeZeroDivisors ka K) : B.HDiv ka K) = E - d.Dx x := by
      push_cast; abel
    rw [← e5]; exact h6
  set k : Kˣ := Units.mk0 k0 hk0 with hkdef
  have hq : B.IsDivOf ka K ((h1 * (d.hx x * k ^ n)⁻¹ : Kˣ) : K) 0 := by
    have := isDivOf_mul₉ hD1 (isDivOf_inv₁₀ (isDivOf_mul₉ (d.hhx x) (isDivOf_pow₈ hDk n)))
    have e6 : D - DA + -((n : ℤ) • (d.Dx x : B.HDiv ka K) + n • (E - d.Dx x)) = 0 := by
      rw [hE, ← natCast_zsmul, smul_sub]; abel
    rw [e6] at this
    simpa [hkdef] using this
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_of_isDivOf_zero₂ hB hq
  have hc0 : c ≠ 0 := by
    rintro rfl; rw [map_zero] at hc; exact (Units.ne_zero _) hc.symm
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hgen (Units.mk0 c hc0))
  set G : Kˣ := Units.map (algebraMap ka K).toMonoidHom d.g with hGdef
  have hmK : (Units.map (algebraMap ka K).toMonoidHom (Units.mk0 c hc0) : Kˣ) = G ^ m := by
    rw [← hm, map_zpow]
  have hi : (m % (n : ℤ)).toNat < n := by
    have h1 := Int.emod_nonneg m hnz
    have h2 := Int.emod_lt_of_pos m (by exact_mod_cast hn0 : (0 : ℤ) < n)
    omega
  have hmi : m = ((m % (n : ℤ)).toNat : ℤ) + (m / (n : ℤ)) * (n : ℤ) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hnz), Int.emod_def]; ring
  have hGm : G ^ m = G ^ (m % (n : ℤ)).toNat * (G ^ (m / (n : ℤ))) ^ n := by
    conv_lhs => rw [hmi]
    rw [zpow_add, zpow_natCast, zpow_mul, zpow_natCast]
  refine ⟨(x, ⟨(m % (n : ℤ)).toNat, hi⟩, e), ?_⟩
  simp only [SelmerCountMap]
  rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
  refine ⟨k * G ^ (m / (n : ℤ)), ?_⟩
  change (k * G ^ (m / (n : ℤ))) ^ n = (SelmerCountElement d (x, ⟨(m % (n : ℤ)).toNat, hi⟩, e))⁻¹ * h
  have hq' : h1 * (d.hx x * k ^ n)⁻¹ = G ^ m := by
    rw [← hmK]; apply Units.ext; rw [← hc]; rfl
  have h1eq : h1 = G ^ m * (d.hx x * k ^ n) := mul_inv_eq_iff_eq_mul.1 hq'
  have hhA : (h : Kˣ) = h1 * A := by rw [hh1, inv_mul_cancel_right]
  rw [eq_inv_mul_iff_mul_eq, hhA, h1eq, hGm]
  simp only [SelmerCountElement]
  rw [← hGdef, ← hAdef, mul_pow]
  have hac : ∀ a b c d e : Kˣ, a * b * c * (d * e) = b * e * (a * d) * c := by
    intros; ac_rfl
  exact hac _ _ _ _ _

end G
end PadicSections
