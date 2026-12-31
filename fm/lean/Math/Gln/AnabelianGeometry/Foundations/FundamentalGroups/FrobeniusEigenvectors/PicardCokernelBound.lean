import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.FiniteGroupCokernel
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion

noncomputable section

namespace PadicSections
namespace G

open B PadicSections.O

theorem exists_pow_smul_eq_smul_sub_push_of_torsion {k F : Type} [Field k] [Field F] [Algebra k F] (hk : IsAlgClosed k)
    (hF : IsFunField k F) (hd : PlaceDegreeAutInvariant.{0}) {q : ℕ} (s : ConstantPreservingAut₃ k F)
    (hq : ∃ d : ℕ, 1 ≤ d ∧ q = ringChar k ^ d)
    (hs : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F c ^ q)
    (ho : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite) {l : ℕ} (hl : l.Prime)
    (hlk : (l : k) ≠ 0) :
    ∃ E : ℕ, ∀ c : ℕ, ∀ x : PicardZero k F, l ^ c • x = 0 →
      ∃ y : PicardZero k F, l ^ c • y = 0 ∧ l ^ E • x = q • y - PicardZero.push hd s y := by
  have : IsAlgClosed k := hk
  have hp := ringChar_prime_of_frobenius s hq hs
  have hSc : PadicSections.V.IsCharZeroOrAlgOverFinite k := isCharZeroOrAlgOverFinite_of_pow_eq_self (ringChar k) hp (exists_pow_ringChar_pow_eq_self s hq hs ho)
  obtain ⟨hfin, hkill⟩ := picZero_frobenius_eigenvector_bound k F hk hF hd q s hq hs ho
  set h := Nat.card {y : PicardZero k F // PicardZero.push hd s y = y} with hh
  have : Finite {y : PicardZero k F // PicardZero.push hd s y = y} := hfin.to_subtype
  have : Nonempty {y : PicardZero k F // PicardZero.push hd s y = y} := ⟨⟨0, map_zero _⟩⟩
  have hh0 : h ≠ 0 := Nat.card_pos.ne'
  obtain ⟨e0, r0, hr0, hhr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hh0 l hl.ne_one
  have hcop0 : ∀ c : ℕ, Nat.Coprime r0 (l ^ c) := fun c =>
    Nat.Coprime.pow_right c ((Nat.Prime.coprime_iff_not_dvd hl).2 hr0).symm
  have hcast : ∀ c : ℕ, ((l ^ c : ℕ) : k) ≠ 0 := fun c => by
    rw [Nat.cast_pow]; exact pow_ne_zero _ hlk
  have hone : ∀ c : ℕ, 1 ≤ l ^ c := fun c => Nat.one_le_pow _ _ hl.pos
  have : Finite (Pic0Tors k F (l ^ e0)) :=
    PadicSections.K.picTorsionFiniteCharZeroOrFinite_holds₂ k F hSc hF (l ^ e0) (hone e0) (hcast e0)
  set M := Nat.card (Pic0Tors k F (l ^ e0)) with hM
  have hM0 : M ≠ 0 := Nat.card_pos.ne'
  obtain ⟨E, r1, hr1, hMr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hM0 l hl.ne_one
  have hcop1 : ∀ c : ℕ, Nat.Coprime r1 (l ^ c) := fun c =>
    Nat.Coprime.pow_right c ((Nat.Prime.coprime_iff_not_dvd hl).2 hr1).symm
  refine ⟨E, fun c x hx => ?_⟩
  have : Finite (Pic0Tors k F (l ^ c)) :=
    PadicSections.K.picTorsionFiniteCharZeroOrFinite_holds₂ k F hSc hF (l ^ c) (hone c) (hcast c)
  let φ : Pic0Tors k F (l ^ c) →+ Pic0Tors k F (l ^ c) :=
    (q • AddMonoidHom.id _) - Pic0Tors.push hd s (l ^ c)
  have hφ : ∀ y : Pic0Tors k F (l ^ c), ((φ y : Pic0Tors k F (l ^ c)) : PicardZero k F) =
      q • (y : PicardZero k F) - PicardZero.push hd s y := fun y => rfl
  have hker : φ.ker.map (Pic0Tors k F (l ^ c)).subtype ≤ Pic0Tors k F (l ^ e0) := by
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : q • (y : PicardZero k F) - PicardZero.push hd s y = 0 := by
      rw [← hφ]; exact congrArg Subtype.val hy
    have hPy : Pic0Tors.push hd s (l ^ c) y = q • y :=
      Subtype.ext (by
        show PicardZero.push hd s y = q • (y : PicardZero k F)
        exact (sub_eq_zero.1 hy0).symm)
    have hky := congrArg Subtype.val (hkill (l ^ c) (hcast c) y hPy)
    have h1 : (l ^ e0 * r0) • (y : PicardZero k F) ∈ (⊥ : AddSubgroup (PicardZero k F)) := by
      rw [← hhr]; exact hky
    have h2 : (l ^ c) • (y : PicardZero k F) ∈ (⊥ : AddSubgroup (PicardZero k F)) := y.2
    exact smul_mem_of_coprime_of_mul_smul_mem ⊥ (hcop0 c) h1 h2
  have hdvd : Nat.card φ.ker ∣ M := by
    have := AddSubgroup.card_dvd_of_le hker
    rwa [AddSubgroup.card_map_of_injective Subtype.val_injective] at this
  obtain ⟨t, ht⟩ := hdvd
  let xx : Pic0Tors k F (l ^ c) := ⟨x, hx⟩
  have hmem := card_ker_smul_mem_range φ xx
  have h1 : (l ^ E * r1) • xx ∈ φ.range := by
    rw [← hMr, ht, mul_nsmul]
    exact φ.range.nsmul_mem hmem t
  have h2 : (l ^ c) • xx ∈ φ.range := by
    have : (l ^ c) • xx = 0 := Subtype.ext hx
    rw [this]; exact φ.range.zero_mem
  obtain ⟨y, hy⟩ := smul_mem_of_coprime_of_mul_smul_mem φ.range (hcop1 c) h1 h2
  refine ⟨y, y.2, ?_⟩
  have := congrArg Subtype.val hy
  rw [hφ] at this
  exact this.symm

end G
end PadicSections

end
