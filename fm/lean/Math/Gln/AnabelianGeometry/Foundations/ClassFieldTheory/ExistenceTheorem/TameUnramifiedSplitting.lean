import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ExistenceTheorem.HeckeCharacterPowers

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

def TameClassFieldExistence : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (M : Finset (B.HPlace ka K)) (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0 ∉ M → x0.deg = 1 → IsHecke M ch → TrivAt x0 ch →
    (∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ x, ch x ^ n = 1) →
    ∃ et : HE.GK K →* (PadicAlgCl l)ˣ, GalOf pi M ch et ∧
      ∃ n : ℕ, 0 < n ∧ ¬ p ∣ n ∧ ∀ g, et g ^ n = 1

def UnramifiedPClassFieldExistence : Prop :=
  ∀ (l p : ℕ) [Fact l.Prime], p.Prime → l ≠ p →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K], B.IsFunField ka K →
  ∀ (pi : B.HPlace ka K → Kˣ), (∀ V, B.IsUnif V (pi V : K)) →
  ∀ (x0 : B.HPlace ka K) (ch : Ide ka K →* (PadicAlgCl l)ˣ),
    x0.deg = 1 → IsHecke ∅ ch → TrivAt x0 ch → (∃ k : ℕ, ∀ x, ch x ^ (p ^ k) = 1) →
    ∃ et : HE.GK K →* (PadicAlgCl l)ˣ, GalOf pi ∅ ch et

theorem isHecke_empty_powMonoidHom_comp {ka K : Type} [Field ka] [Field K] [Algebra ka K] (p : ℕ) (hp : p.Prime)
    [Finite ka] [CharP ka p] (hK : B.IsFunField ka K) {R : Type} [CommMonoid R]
    {M : Finset (B.HPlace ka K)} {ch : Ide ka K →* Rˣ} (h : IsHecke M ch) (e k : ℕ)
    (hk : ∀ x, ch x ^ (e * p ^ k) = 1) : IsHecke ∅ ((powMonoidHom e).comp ch) := by
  refine ⟨(isHecke_powMonoidHom_comp h e).1, (isHecke_powMonoidHom_comp h e).2.1, fun x hx _ => ?_⟩
  let Nf : B.HPlace ka K → ℕ := fun v => Classical.choose (exists_not_dvd_valuation_pow_sub_one_lt_one p hp hK v)
  have hNf := fun v => Classical.choose_spec (exists_not_dvd_valuation_pow_sub_one_lt_one p hp hK v)
  let N := ∏ v ∈ M, Nf v
  have hNp : ¬ p ∣ N := by
    intro hd
    obtain ⟨v, -, hv⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hd
    exact (hNf v).2.1 hv
  have hxN : ch (x ^ N) = 1 := by
    refine h.2.2 _ (fun v => ?_) (fun v hv => ?_)
    · simp only [SubgroupClass.coe_pow, Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow, hx v,
        one_pow]
    · obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem Nf hv
      simp only [SubgroupClass.coe_pow, Pi.pow_apply, Units.val_pow_eq_pow_val]
      change v.1.valuation (((x : B.HPlace ka K → Kˣ) v : K) ^ N - 1) < 1
      rw [show N = Nf v * m from hm]
      exact (hNf v).2.2 _ (hx v) m
  have h1 : ((powMonoidHom e).comp ch) x ^ N = 1 := by
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    rw [← pow_mul, mul_comm, pow_mul, ← map_pow, hxN, one_pow]
  have h2 : ((powMonoidHom e).comp ch) x ^ (p ^ k) = 1 := by
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    rw [← pow_mul, hk x]
  have co : Nat.Coprime N (p ^ k) := ((hp.coprime_iff_not_dvd.2 hNp).symm).pow_right k
  have := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rwa [co.gcd_eq_one, pow_one] at this

theorem heckeCharacterHasGaloisCharacter_of_tame_unramified (hT : TameClassFieldExistence) (hU : UnramifiedPClassFieldExistence) : HeckeCharacterHasGaloisCharacter := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK pi hpi M x0 ch hx0 hdeg hH hT0
  obtain ⟨n, hn, hnch⟩ := hH.1
  obtain ⟨k, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hn'0 : 0 < n' := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have co : Nat.Coprime (p ^ k) n' := Nat.Coprime.pow_left k (hp.coprime_iff_not_dvd.2 hn')
  obtain ⟨e1, h1a, h1b⟩ := Nat.chineseRemainder co 0 1
  obtain ⟨e2, h2a, h2b⟩ := Nat.chineseRemainder co 1 0
  have hsum : ∀ x, ch x = ((powMonoidHom e1).comp ch) x * ((powMonoidHom e2).comp ch) x := by
    intro x
    simp only [MonoidHom.comp_apply, powMonoidHom_apply, ← pow_add]
    have hm : e1 + e2 ≡ 1 [MOD p ^ k * n'] :=
      (Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨by simpa using h1a.add h2a, by simpa using h1b.add h2b⟩
    rw [pow_eq_pow_mod_of_pow_eq_one₁₀ (ch x) (p ^ k * n') (e1 + e2) (hnch x),
      show (e1 + e2) % (p ^ k * n') = 1 % (p ^ k * n') from hm,
      ← pow_eq_pow_mod_of_pow_eq_one₁₀ (ch x) _ 1 (hnch x), pow_one]
  obtain ⟨c, hc⟩ := (Nat.modEq_zero_iff_dvd.1 h1a)
  obtain ⟨d, hd⟩ := (Nat.modEq_zero_iff_dvd.1 h2b)
  have hord1 : ∀ x, ((powMonoidHom e1).comp ch) x ^ n' = 1 := by
    intro x
    simp only [MonoidHom.comp_apply, powMonoidHom_apply]
    rw [← pow_mul, hc, show p ^ k * c * n' = p ^ k * n' * c by ring, pow_mul, hnch x, one_pow]
  have hordp : ∀ x, ch x ^ (e2 * p ^ k) = 1 := by
    intro x
    rw [hd, show n' * d * p ^ k = p ^ k * n' * d by ring, pow_mul, hnch x, one_pow]
  obtain ⟨et1, hG1, m1, hm1, hpm1, hm1e⟩ := hT l p hp hlp ka K hK pi hpi M x0
    ((powMonoidHom e1).comp ch) hx0 hdeg (isHecke_powMonoidHom_comp hH e1) (trivAt_powMonoidHom_comp hT0 e1)
    ⟨n', hn'0, hn', hord1⟩
  obtain ⟨etp, hGp⟩ := hU l p hp hlp ka K hK pi hpi x0 ((powMonoidHom e2).comp ch) hdeg
    (isHecke_empty_powMonoidHom_comp p hp hK hH e2 k hordp) (trivAt_powMonoidHom_comp hT0 e2)
    ⟨k, fun x => by simp only [MonoidHom.comp_apply, powMonoidHom_apply]; rw [← pow_mul, hordp x]⟩
  refine ⟨et1 * etp, et1, etp, ⟨?_, ?_, ?_⟩, rfl, hG1.1, ⟨m1, hm1, hpm1, hm1e⟩, hGp.1,
    fun w hw i hi => hGp.2.1 w hw (by simp) i hi⟩
  · refine Subgroup.isOpen_mono (H₁ := et1.ker ⊓ etp.ker) ?_ ?_
    · intro g hg
      rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hg
      rw [MonoidHom.mem_ker, MonoidHom.mul_apply, hg.1, hg.2, one_mul]
    · rw [Subgroup.coe_inf]
      exact hG1.1.inter hGp.1
  · intro w hw hM i hi
    rw [MonoidHom.mul_apply, hG1.2.1 w hw hM i hi, hGp.2.1 w hw (by simp) i hi, one_mul]
  · intro x hx g hg
    rw [MonoidHom.mul_apply, hG1.2.2 x hx g hg, hGp.2.2 x (by simp) g hg, ← hsum]

end FunctionFieldLFunctionRoots
end G
end PadicSections
