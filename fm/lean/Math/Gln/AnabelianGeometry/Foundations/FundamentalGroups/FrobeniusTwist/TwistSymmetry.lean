import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusTwist.FrobeniusPowerOnTower

noncomputable section

namespace PadicSections
namespace G

open B

section MatchTwistSymmetry

variable {k L A k' L' A' : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A]
  [Field k'] [Field L'] [Algebra k' L'] [Field A'] [Algebra L' A'] {l : ℕ}

theorem exists_isConj_pow_of_match {S : Set (HPlace k L)} {S' : Set (HPlace k' L')}
    (ph : twT k L A l S ≃+* twT k L A l S) (ps : twT k' L' A' l S' ≃+* twT k' L' A' l S')
    (al : towerGaloisGroup₂ k L A l S ≃ₜ* towerGaloisGroup₂ k' L' A' l S')
    (h3 : ∀ x : L, ∃ y : L, ph.symm (algebraMap L _ x) = algebraMap L _ y)
    (hC : ∀ g g', twIsConj ph g g' → twIsConj ps (al g) (al g')) :
    ∀ (n : ℕ) (g : towerGaloisGroup₂ k L A l S), ∃ h : towerGaloisGroup₂ k L A l S,
      twIsConj (ph ^ n) g h ∧ twIsConj (ps ^ n) (al g) (al h) := by
  intro n
  induction n with
  | zero => intro g; exact ⟨g, fun x => rfl, fun x => rfl⟩
  | succ n ih =>
    intro g
    obtain ⟨h₀, hh₀, hh₀'⟩ := ih g
    obtain ⟨h, hh⟩ := exists_towerIsConj ph h3 h₀
    refine ⟨h, ?_, ?_⟩
    · exact towerIsConj_congr (fun x => by rw [pow_succ', RingAut.mul_apply]; rfl)
        (towerIsConj_trans hh₀ hh)
    · exact towerIsConj_congr (fun x => by rw [pow_succ', RingAut.mul_apply]; rfl)
        (towerIsConj_trans hh₀' (hC _ _ hh))

theorem matchTwistStableAt_holds : matchTwistStableAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A')
    (l := l) := by
  intro S S' Q ph ps al hm ga s hs
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, hf, hf', hI, hC⟩ := hm
  refine ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
    frobenius_pow_trans_galois Q ph hf ga s hs, frobenius_pow_trans_galois Q ps hf' (al ga) s hs, hI, ?_⟩
  intro g g' hg
  obtain ⟨h, hP, hP'⟩ := exists_isConj_pow_of_match ph ps al hf.2.2.1 hC s g
  have e : g' = ga * h * ga⁻¹ :=
    towerIsConj_unique hg (towerIsConj_trans hP (towerIsConj_inner ga h))
  have e' : al g' = al ga * al h * (al ga)⁻¹ := by rw [e, map_mul, map_mul, map_inv]
  rw [e']
  exact towerIsConj_trans hP' (towerIsConj_inner (al ga) (al h))

theorem matchSymmetricAt_holds : matchSymmetricAt (k := k) (L := L) (A := A) (k' := k') (L' := L') (A' := A')
    (l := l) := by
  intro S S' Q ph ps al hm
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, hf, hf', hI, hC⟩ := hm
  refine ⟨a2, a1, a4, a3, a7, a8, a5, a6, a10, a9, a11, a13, a12, a15, a14, hf', hf, ?_, ?_⟩
  · intro I
    have hid : (al.toMulEquiv.toMonoidHom).comp (al.symm.toMulEquiv.toMonoidHom) =
        MonoidHom.id _ := by
      refine MonoidHom.ext fun x => ?_
      exact al.apply_symm_apply x
    rw [hI, Subgroup.map_map, hid, Subgroup.map_id]
  · intro g g' hg
    obtain ⟨h, hh⟩ := exists_towerIsConj ph hf.2.2.1 (al.symm g)
    have h1 := hC _ _ hh
    rw [ContinuousMulEquiv.apply_symm_apply] at h1
    have e : g' = al h := towerIsConj_unique hg h1
    rw [e, ContinuousMulEquiv.symm_apply_apply]
    exact hh

end MatchTwistSymmetry

end G
end PadicSections

end
