import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenStabilizers
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.ResiduesOfRoots
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenusZeroUniqueness.KummerCharacterContinuity

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem exists_eq_some_of_normalized_of_ne_two {k' : Type} [Field k'] {n : ℕ} {a : Fin n → Option k'} (ha : HR.PtNorm a)
    (m : Fin n) (hm2 : m.1 ≠ 2) : ∃ am, a m = some am := by
  rcases hsome : a m with _ | am
  · exfalso
    by_cases h0 : m.1 = 0
    · have := (ha.2 m).1 h0; rw [hsome] at this; exact Option.some_ne_none _ this.symm
    by_cases h1 : m.1 = 1
    · have := (ha.2 m).2.1 h1; rw [hsome] at this; exact Option.some_ne_none _ this.symm
    have hmn := m.2
    have h2n : 2 < n := by omega
    have h2 := (ha.2 ⟨2, h2n⟩).2.2 rfl
    have := ha.1 (hsome.trans h2.symm)
    exact hm2 (congrArg Fin.val this)
  · exact ⟨am, rfl⟩

theorem inertiaFixesKummerRootOtherPoint_holds : InertiaFixesKummerRootOtherPoint := by
  intro K _ l n a hl _ ha i m ai hai hmi hm2 c y hy W hW σ hσ
  obtain ⟨am, ham⟩ := exists_eq_some_of_normalized_of_ne_two ha m hm2
  rw [ham] at hW
  have hN : 0 < l ^ c := pow_pos hl.pos c
  have hy0 : y ≠ 0 := KummerCharacterContinuity.root_ne hN.ne' y ai hy
  have hσt : σ (HR.tM l a) = HR.tM l a := σ.commutes _
  have hσc : ∀ x : HE.Cl K, σ (HR.cM l a x) = HR.cM l a x := fun x => KummerCharacterContinuity.sig_cM σ x
  have hr : (σ y / y) ^ (l ^ c) = 1 := by
    rw [div_pow, ← map_pow, hy, map_sub, hσt, hσc, div_self]
    rw [← hy]; exact pow_ne_zero _ hy0
  obtain ⟨ζ, -, hζ⟩ := towerRootsOfUnityConstant_holds K l n a hl ‹_› c _ hr
  have hσy : σ y = HR.cM l a ζ * y := by rw [← hζ, div_mul_cancel₀ _ hy0]
  obtain ⟨rh, hrh, hg⟩ := CrossRatioResidues.resid W hW hN y hy σ.toRingEquiv (fun x => hσ x) id
    (fun x => hσc x) ζ hσy
  have hne : am ≠ ai := by
    intro h; apply hmi; apply ha.1; rw [ham, hai, h]
  have hrh0 : rh ≠ 0 := by
    rintro rfl; rw [zero_pow hN.ne'] at hrh; exact hne (sub_eq_zero.1 hrh.symm)
  have hz1 : ζ = 1 := by
    have : (ζ - 1) * rh = 0 := by simp only [id] at hg; rw [sub_mul, ← hg]; ring
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hrh0)
  rw [hσy, hz1, KummerCharacterContinuity.cM_one, one_mul]

end GenusZeroPrimeToP
end G
end PadicSections
