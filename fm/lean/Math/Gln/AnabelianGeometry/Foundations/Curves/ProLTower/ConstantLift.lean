import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.ConstantClosure
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.AutomorphismExtension
import Gln.AnabelianGeometry.Foundations.Curves.ProLTower.PrimitiveElement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.B

namespace ConstantLiftProof

open TowerGroupFixesBase ConstantClosureFixed TowerAutomorphismExtension₂ TowerPrimitiveElement

def coeffFinsetUpToDegree {F : Type} [Field F] (P : Polynomial F) : Finset F :=
  (Finset.range (P.natDegree + 1)).image P.coeff

theorem map_fix {F : Type} [Field F] (s : F →+* F) (P : Polynomial F)
    (hs : ∀ x ∈ coeffFinsetUpToDegree P, s x = x) : P.map s = P := by
  ext n
  rw [Polynomial.coeff_map]
  by_cases hn : n ≤ P.natDegree
  · exact hs _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_of_le hn), rfl⟩)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hn), map_zero]

theorem constantAutomorphismLift_of (hG : PadicSections.G.GaloisTowerGroupIsProL) : ConstantAutomorphismLift := by
  intro p l _ _ K _ _ k _ _ _ F _ _ F₀ A _ _ hlp hK hb hKf J
  obtain ⟨hk, hFF, hA, hAlg, hl, hl0⟩ := hb
  have hgal : IsGalois F (TT k A F l) := (hG k F A l ∅ ⟨hk, hFF, hA, hAlg, hl, hl0⟩).1
  obtain ⟨θ, hθ, hQ⟩ := prim (F := F) (T := TT k A F l) J
  choose Q hQ' using hQ
  let S : Finset F := coeffFinsetUpToDegree (minpoly F θ) ∪ J.attach.biUnion (fun x => coeffFinsetUpToDegree (Q x.1 x.2))
  obtain ⟨C, hC⟩ := fin_cst_set F₀ hKf.2.1 S
  refine ⟨IntermediateField.adjoin K (C : Set k), ?_, fun σ hσ => ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin
      (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  obtain ⟨s, hs0, hsc⟩ := hKf.2.2 σ
  have hsC : ∀ y ∈ S, s.σ y = y := by
    intro y hy
    refine fix_cl F₀ C s.σ.toRingHom (RingHom.id F) (fun x hx => hs0 x hx) (fun c hc => ?_) y
      (hC y hy)
    show s.σ (algebraMap k F c) = algebraMap k F c
    rw [hsc c, hσ c (IntermediateField.subset_adjoin K _ hc)]
  obtain ⟨g₀, hg₀⟩ := ext_T (k := k) (A := A) (l := l) hl s
  have hcomp : g₀.toRingHom.comp (algebraMap F (TT k A F l)) =
      (algebraMap F (TT k A F l)).comp s.σ.toRingHom := RingHom.ext fun x => hg₀ x
  have hev : ∀ (P : Polynomial F), (∀ y ∈ coeffFinsetUpToDegree P, s.σ y = y) → ∀ z : TT k A F l,
      g₀ (Polynomial.aeval z P) = Polynomial.aeval (g₀ z) P := by
    intro P hP z
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    show g₀.toRingHom (Polynomial.eval₂ (algebraMap F _) z P) = _
    rw [Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, map_fix s.σ.toRingHom P hP]
    rfl
  have hroot : Polynomial.aeval (g₀ θ) (minpoly F θ) = 0 := by
    rw [← hev _ (fun y hy => hsC y (Finset.mem_union_left _ hy)), minpoly.aeval, map_zero]
  have hmin : minpoly F (g₀ θ) = minpoly F θ :=
    (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hθ) hroot (minpoly.monic hθ)).symm
  obtain ⟨h, hh⟩ := MulAction.mem_orbit_iff.1 ((Normal.minpoly_eq_iff_mem_orbit (TT k A F l)).1 hmin)
  have hh' : h θ = g₀ θ := hh
  let g : RingAut (TT k A F l) := h.symm.toRingEquiv * g₀
  have hgx : ∀ x : F, g (aT k A l x) = aT k A l (s.σ x) := by
    intro x
    show h.symm (g₀ (aT k A l x)) = _
    rw [hg₀]
    exact h.symm.commutes _
  have hgθ : h.symm (g₀ θ) = θ := by
    rw [← hh']
    exact h.symm_apply_apply θ
  refine ⟨⟨g, (mem_fixingGroup_iff g).2 fun x hx => by rw [hgx, hs0 x hx]⟩, fun c => ?_, fun x hx => ?_⟩
  · show g (aT k A l (algebraMap k F c)) = aT k A l (algebraMap k F (σ c))
    rw [hgx, hsc]
  · show h.symm (g₀ x) = x
    rw [← hQ' x hx, hev _ (fun y hy => hsC y (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, hy⟩)))]
    calc h.symm (Polynomial.aeval (g₀ θ) (Q x hx))
        = Polynomial.aeval (h.symm.toAlgHom (g₀ θ)) (Q x hx) :=
          (Polynomial.aeval_algHom_apply h.symm.toAlgHom _ _).symm
      _ = Polynomial.aeval θ (Q x hx) := by
          rw [show h.symm.toAlgHom (g₀ θ) = θ from hgθ]

end ConstantLiftProof

end PadicSections.G.Mv
