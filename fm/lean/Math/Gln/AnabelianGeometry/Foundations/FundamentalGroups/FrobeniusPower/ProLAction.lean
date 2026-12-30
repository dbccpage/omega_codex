import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AddingPlace.Statement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusPower.FiniteCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusPower.PowerFixesCharacters
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionCount.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.AutomorphismOrder

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem twIsConj_right_unique {ph : twT k L A l S ≃+* twT k L A l S} {g g1 g2 : towerGaloisGroup₂ k L A l S}
    (h1 : twIsConj ph g g1) (h2 : twIsConj ph g g2) : g1 = g2 :=
  AlgEquiv.ext fun x => (h1 x).trans (h2 x).symm

theorem twIsConj_pow_iterate_continuousMulEquiv {ph : twT k L A l S ≃+* twT k L A l S}
    (c : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S) (hc : ∀ g, twIsConj ph g (c g)) (n : ℕ)
    (g : towerGaloisGroup₂ k L A l S) : twIsConj (ph ^ n) g ((⇑c)^[n] g) := by
  induction n generalizing g with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    rw [Function.iterate_succ_apply, ih (c g) x, hc g, pow_succ]
    rfl

theorem coe_toMulEquiv_pow_eq_iterate (c : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k L A l S) (n : ℕ) :
    ⇑(c.toMulEquiv ^ n) = (⇑c)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext g
    rw [pow_succ', MulAut.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem frobenius_pow_acts_pro_l (hK : TowerKummerTheory) : frobeniusPowActsProL := by
  intro k L A _ _ _ _ _ l S Q ph hT hF
  obtain ⟨c, hc⟩ := stepgluConj_holds k L A l S Q ph hT hF
  obtain ⟨hk, hCI, hFu, hA, halg, hl, hl0, hHS⟩ := hT
  have hB : twBase k L A l := ⟨hk, hFu, hA, halg, hl, hl0⟩
  obtain ⟨-, hCpt, hTD, hPro⟩ := galois_towerGroup_isProL k L A l S hB
  obtain ⟨d, hd1, hd⟩ := exists_pow_fixes_all_chars c.toMulEquiv c.continuous
    (finite_continuous_chars_tower_group hK ⟨hk, hCI, hFu, hA, halg, hl, hl0, hHS⟩)
  refine ⟨d, hd1, fun t _ N hN hNo hNc => ?_⟩
  have hσ := coe_toMulEquiv_pow_eq_iterate c (d * t)
  have hσc : Continuous (c.toMulEquiv ^ (d * t)) := by
    rw [hσ]; exact c.continuous.iterate _
  have hσN : N ≤ N.comap (c.toMulEquiv ^ (d * t)).toMonoidHom := by
    intro g hg
    show (c.toMulEquiv ^ (d * t)) g ∈ N
    rw [hσ]
    exact (hNc g _ (twIsConj_pow_iterate_continuousMulEquiv c hc (d * t) g)).1 hg
  have hχ : ∀ χ : CgChar l (⊤ : Subgroup (towerGaloisGroup₂ k L A l S)), ∀ g : towerGaloisGroup₂ k L A l S,
      χ.1 ⟨(c.toMulEquiv ^ (d * t)) g, Subgroup.mem_top _⟩ = χ.1 ⟨g, Subgroup.mem_top _⟩ := by
    intro χ g
    rw [hσ]
    exact hd t χ g
  obtain ⟨a, ha⟩ := cgAutOrd_holds l (towerGaloisGroup₂ k L A l S) hl hPro _ hσc hχ N hN hNo hσN
  refine ⟨a, fun g g' hg => ?_⟩
  have e1 : g' = (⇑c)^[d * t * l ^ a] g :=
    twIsConj_right_unique hg (twIsConj_pow_iterate_continuousMulEquiv c hc _ g)
  have h := ha g
  rw [hσ, ← Function.iterate_mul, ← e1] at h
  have h2 := hN.conj_mem _ (N.inv_mem h) g
  convert h2 using 1
  group

end G
end PadicSections

end
