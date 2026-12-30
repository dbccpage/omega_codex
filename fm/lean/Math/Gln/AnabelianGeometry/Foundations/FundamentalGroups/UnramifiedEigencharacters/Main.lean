import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedEigencharacters.PicardInjection
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UnramifiedEigencharacters.SubgroupOrder
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspidalInertia.FrobeniusFiniteOrbit
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusEigenvectors.PicardTorsion
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.Reduction
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerLayers.Main
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerator.Main

noncomputable section

namespace PadicSections
namespace G

open B

theorem unramified_eigenchar_card_dvd : UnramifiedEigencharBound := by
  intro k L A _ _ _ _ _ l S hb _ Q ph hF H hH hst
  obtain ⟨hk, hLf, hA, hAlg, hl, hl0⟩ := id hb
  haveI := hk
  letI := layerConstantAlgebra H
  have hQ : 0 < Q := by
    rcases Nat.eq_zero_or_pos Q with h0 | h0
    · exfalso
      have h1 := hF.2.2.2.1 0
      rw [h0, pow_zero, map_zero, map_zero, map_zero] at h1
      exact zero_ne_one h1
    · exact h0
  obtain ⟨z, hz⟩ := exists_compatible_roots_of_unity₂ (k := k) l hl hl0
  have hFH : IsFunField k (towerLayerField H) := isFunField_openLayer hk hLf H hH
  set s := layerRestrictAut H ph hst Q hQ hF.2.2.2.1 with hs
  have hsk : ∀ c : k, s.σ (algebraMap k (towerLayerField H) c) = algebraMap k (towerLayerField H) c ^ Q := by
    intro c
    apply Subtype.ext
    show ph (algebraMap L _ (algebraMap k L c)) = (algebraMap L _ (algebraMap k L c)) ^ Q
    exact hF.2.2.2.1 c
  have hit : ∀ (x : towerLayerField H) (m : ℕ),
      (((⇑s.σ)^[m] x : towerLayerField H) : twT k L A l S) = (⇑ph)^[m] (x : twT k L A l S) := by
    intro x m
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]; rfl
  have horb : ∀ x : towerLayerField H, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite := by
    intro x
    refine ((finite_orbit_of_finite_orbit_algebraMap hAlg ph hF.2.2.2.2.1 (x : twT k L A l S)).preimage
      Subtype.val_injective.injOn).subset ?_
    rintro y ⟨m, rfl⟩
    exact ⟨m, (hit x m).symm⟩
  have hPic := picZero_frobenius_eigenvector_bound k (towerLayerField H) hk hFH placeDegreeAutInvariant_holds Q s hF.1 hsk horb
  haveI : Finite {y : PicardZero k (towerLayerField H) // PicardZero.push placeDegreeAutInvariant_holds s y = y} :=
    hPic.1.to_subtype
  refine ⟨Nat.card {y : PicardZero k (towerLayerField H) // PicardZero.push placeDegreeAutInvariant_holds s y = y}, fun c => ?_⟩
  obtain ⟨Φ, hΦ⟩ := exists_injective_to_fixed_pic0 (towerKummerTheory_of_layerTowerEqTower twLayer) canonical_inertia_generators hb z hz Q ph hF H hH hst hQ c
  let E : Subgroup (H →* Multiplicative (ZMod (l ^ c))) :=
    { carrier := {ch | IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch ∧
        ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) → ch g' = ch g ^ Q}
      one_mem' := ⟨by rw [MonoidHom.ker_one, Subgroup.coe_top]; exact isOpen_univ,
        fun _ _ _ => rfl, fun _ _ _ => by simp only [MonoidHom.one_apply, one_pow]⟩
      mul_mem' := by
        rintro a b ⟨ha1, ha2, ha3⟩ ⟨hb1, hb2, hb3⟩
        refine ⟨Subgroup.isOpen_mono (H₁ := a.ker ⊓ b.ker) (fun x hx => ?_)
            (by rw [Subgroup.coe_inf]; exact ha1.inter hb1), fun W g hg => ?_,
          fun g g' hc => ?_⟩
        · rw [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mem_ker] at hx
          rw [MonoidHom.mem_ker, MonoidHom.mul_apply, hx.1, hx.2, one_mul]
        · rw [MonoidHom.mul_apply, ha2 W g hg, hb2 W g hg, one_mul]
        · rw [MonoidHom.mul_apply, MonoidHom.mul_apply, ha3 g g' hc, hb3 g g' hc, mul_pow]
      inv_mem' := by
        rintro a ⟨h1, h2, h3⟩
        refine ⟨Subgroup.isOpen_mono (H₁ := a.ker) (fun x hx => ?_) h1, fun W g hg => ?_,
          fun g g' hc => ?_⟩
        · rw [MonoidHom.mem_ker] at hx
          rw [MonoidHom.mem_ker, MonoidHom.inv_apply, hx, inv_one]
        · rw [MonoidHom.inv_apply, h2 W g hg, inv_one]
        · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, h3 g g' hc, inv_pow] }
  have eqv : {ch : H →* Multiplicative (ZMod (l ^ c)) // IsOpen (ch.ker : Set H) ∧ IsUnramifiedTowerCharacter H ch ∧
      ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) → ch g' = ch g ^ Q} ≃ E :=
    Equiv.subtypeEquivRight (fun _ => Iff.rfl)
  haveI : Finite {ch : H →* Multiplicative (ZMod (l ^ c)) // IsOpen (ch.ker : Set H) ∧
      IsUnramifiedTowerCharacter H ch ∧ ∀ g g' : H, twIsConj ph (g : towerGaloisGroup₂ k L A l S) (g' : towerGaloisGroup₂ k L A l S) →
        ch g' = ch g ^ Q} := Finite.of_injective Φ hΦ
  haveI : Finite E := Finite.of_equiv _ eqv
  have hle := Nat.card_le_card_of_injective Φ hΦ
  rw [Nat.card_congr eqv] at hle ⊢
  exact card_subgroup_dvd_prime_pow_of_le hl c (fun g => monoidHom_zmod_pow_eq_one (l ^ c) g) E _ hle

end G
end PadicSections

end
