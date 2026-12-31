import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.DualCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.Abelianization
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.KummerCharacters.OpenStabilizers
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.RootStabilizer
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AdicCharacters.DualFamily
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace GenusZeroPrimeToP

theorem padicDualCharacters_holds : PadicDualCharacters := by
  intro K _ l n _ a hl0 hn ha x hx
  have hl : l.Prime := Fact.out
  have hAb := dualCharactersModPrimePower_holds K l n a hl hl0 hn ha x hx
  have Dex : ∀ c : ℕ, ∃ δ : Fin n → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1)))),
      (∀ i, Continuous (δ i)) ∧ ∀ i m : Fin n, i.1 ≠ 2 → m.1 ≠ 2 →
        δ i (x m) = Multiplicative.ofAdd (if i = m then (1 : ZMod (l ^ (c + 1))) else 0) :=
    fun c => (hAb (c + 1) (by omega)).1
  choose D hDc hDx using Dex
  have huniq : ∀ c : ℕ, ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1))),
      Continuous χ → Continuous χ' → (∀ m : Fin n, m.1 ≠ 2 → χ (x m) = χ' (x m)) → χ = χ' :=
    fun c => (hAb (c + 1) (by omega)).2
  let xs : {m : Fin n // m.1 ≠ 2} → HR.MarkedLineGaloisGroup l a := fun m => x m.1
  let Ds : (c : ℕ) → {m : Fin n // m.1 ≠ 2} → (HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1)))) :=
    fun c i => D c i.1
  have hDsc : ∀ c i, Continuous (Ds c i) := fun c i => hDc c i.1
  have hDsx : ∀ c i m, Ds c i (xs m) = Multiplicative.ofAdd (if i = m then 1 else 0) := by
    intro c i m
    show D c i.1 (x m.1) = _
    rw [hDx c i.1 m.1 i.2 m.2]
    by_cases h : i = m
    · rw [if_pos h, if_pos (congrArg Subtype.val h)]
    · rw [if_neg h, if_neg (fun e => h (Subtype.ext e))]
  have hsuniq : ∀ c, ∀ χ χ' : HR.MarkedLineGaloisGroup l a →* Multiplicative (ZMod (l ^ (c + 1))), Continuous χ →
      Continuous χ' → (∀ m, χ (xs m) = χ' (xs m)) → χ = χ' :=
    fun c χ χ' h1 h2 h3 => huniq c χ χ' h1 h2 (fun m hm => h3 ⟨m, hm⟩)
  haveI : CompactSpace (HR.MarkedLineGaloisGroup l a) := (compact_totallyDisconnected_towerGroup _ _ _ l _).1
  haveI : TotallyDisconnectedSpace (HR.MarkedLineGaloisGroup l a) := (compact_totallyDisconnected_towerGroup _ _ _ l _).2
  have hpro : ∀ N : Subgroup (HR.MarkedLineGaloisGroup l a), N.Normal → IsOpen (N : Set (HR.MarkedLineGaloisGroup l a)) →
      ∃ b : ℕ, N.index = l ^ b :=
    fun N hN ho => towerGroup_open_normal_index_eq_pow (HE.Cl K) (RatFunc (HE.Cl K)) (AlgebraicClosure (RatFunc (HE.Cl K))) l
      (HR.ptS a) hl N hN ho
  refine ⟨DualCharactersPadicLimit.chF xs Ds hDsc hDsx hsuniq, DualCharactersPadicLimit.chF_isDualCharacterFamily hpro xs Ds hDsc hDsx hsuniq, ?_⟩
  intro i σ τ hστ
  have hai : ∃ ai, a i.1 = some ai := by
    cases h : a i.1 with
    | some ai => exact ⟨ai, rfl⟩
    | none =>
      exfalso
      have h2 : a ⟨2, by omega⟩ = none := (ha.2 ⟨2, by omega⟩).2.2 rfl
      have := ha.1 (h.trans h2.symm)
      exact i.2 (congrArg Fin.val this)
  obtain ⟨ai, hai⟩ := hai
  refine Multiplicative.toAdd.injective (AdicLimitOfResidues.eq_of_toZModPow_succ l fun c => ?_)
  rw [DualCharactersPadicLimit.toZModPow_chF_eq, DualCharactersPadicLimit.toZModPow_chF_eq]
  obtain ⟨y, hy⟩ := exists_kummer_root_in_tower K l n a hl hl0 hn ha i.1 ai hai (c + 1)
  have h1 : σ y = τ y := hστ (c + 1) y (by rw [hy, hai]; rfl)
  have hρ : (τ⁻¹ * σ) y = y := by
    rw [AlgEquiv.mul_apply, h1, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
  have hk := inertiaDualCharacter_ker K l n a hl0 ha x hx c i.1 i.2 ai hai y hy (D c i.1) (hDc c i.1)
    (fun m hm => hDx c i.1 m i.2 hm) (huniq c) (τ⁻¹ * σ) hρ
  have hs : σ = τ * (τ⁻¹ * σ) := by group
  show Multiplicative.toAdd (D c i.1 σ) = Multiplicative.toAdd (D c i.1 τ)
  rw [hs, map_mul, hk, mul_one]

end GenusZeroPrimeToP
end G
end PadicSections
