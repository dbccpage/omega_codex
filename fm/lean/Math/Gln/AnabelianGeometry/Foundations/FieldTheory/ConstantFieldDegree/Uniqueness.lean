import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.Statement

noncomputable section

namespace PadicSections
namespace G

theorem galoisField_pow_prime_pow_eq_self (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) (y : GaloisField p n) :
    y ^ (p ^ n) = y := by
  classical
  letI := Fintype.ofFinite (GaloisField p n)
  have h := FiniteField.pow_card y
  rwa [Fintype.card_eq_nat_card, GaloisField.card p n hn] at h

theorem constantDegreeUnique_holds : ConstantDegreeUnique := by
  intro p _ E _ _ g a b ha hb
  haveI : CharP (HE.Cl E) p := charP_of_injective_algebraMap (algebraMap E (HE.Cl E)).injective p
  letI : Algebra (ZMod p) (HE.Cl E) := ZMod.algebra _ p
  apply Subtype.ext
  funext n
  have hn0 : (n : ℕ) ≠ 0 := n.ne_zero
  let φ : GaloisField p n →ₐ[ZMod p] HE.Cl E := IsAlgClosed.lift
  have hφ : ∀ y : GaloisField p n, (φ y) ^ (p ^ (n : ℕ)) = φ y := fun y => by
    rw [← map_pow, galoisField_pow_prime_pow_eq_self p n hn0]
  have key : ∀ y : GaloisField p n, y ^ (p ^ (a.1 n).val) = y ^ (p ^ (b.1 n).val) := by
    intro y
    apply φ.injective
    have hc : φ y ∈ HE.kSet (K := E) p := ⟨n, PNat.one_le n, hφ y⟩
    rw [map_pow, map_pow]
    exact (ha n (φ y) hc (hφ y)).symm.trans (hb n (φ y) hc (hφ y))
  let F := FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) (GaloisField p n)
  have hF : F ^ (a.1 n).val = F ^ (b.1 n).val := by
    ext y
    rw [AlgEquiv.coe_pow, AlgEquiv.coe_pow,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]
    exact key y
  have hr := GaloisField.finrank p hn0
  have hi := (FiniteField.bijective_frobeniusAlgEquivOfAlgebraic_pow (ZMod p)
    (GaloisField p n)).1 (a₁ := ⟨(a.1 n).val, by rw [hr]; exact ZMod.val_lt _⟩)
    (a₂ := ⟨(b.1 n).val, by rw [hr]; exact ZMod.val_lt _⟩) hF
  exact ZMod.val_injective _ (Fin.mk.inj_iff.mp hi)

theorem openNormalSeparate_holds : OpenNormalSeparate := by
  intro E _ x hx
  by_contra hne
  obtain ⟨a, ha⟩ := DFunLike.exists_ne hne
  let P := minpoly E a
  let S : Set (HE.Cl E) := P.rootSet (HE.Cl E)
  have hP0 : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have hS : ∀ (σ : HE.GK E) s, s ∈ S → σ s ∈ S := by
    intro σ s hs
    rw [Polynomial.mem_rootSet] at hs ⊢
    refine ⟨hs.1, ?_⟩
    rw [Polynomial.aeval_algEquiv, AlgHom.comp_apply, hs.2, map_zero]
  let N : Subgroup (HE.GK E) :=
    { carrier := {g | ∀ s ∈ S, g s = s}
      one_mem' := fun s _ => rfl
      mul_mem' := fun {g h} hg hh s hs => by
        show g (h s) = s
        rw [hh s hs, hg s hs]
      inv_mem' := fun {g} hg s hs => by
        show g.symm s = s
        conv_lhs => rw [← hg s hs]
        exact g.symm_apply_apply s }
  have hfin : Finite S := (Polynomial.rootSet_finite P (HE.Cl E)).to_subtype
  haveI : FiniteDimensional E (IntermediateField.adjoin E S) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  have hO : IsOpen (N : Set (HE.GK E)) := by
    refine Subgroup.isOpen_mono ?_ (IntermediateField.fixingSubgroup_isOpen
      (IntermediateField.adjoin E S))
    intro g hg s hs
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hg s
      (IntermediateField.subset_adjoin E S hs)
  have hNn : N.Normal := by
    refine ⟨fun g hg c s hs => ?_⟩
    show c (g (c.symm s)) = s
    rw [hg _ (hS c.symm s hs)]
    exact c.apply_symm_apply s
  have haS : a ∈ S := by
    rw [Polynomial.mem_rootSet]
    exact ⟨hP0, minpoly.aeval E a⟩
  exact ha (hx N ⟨hO, hNn⟩ a haS)

end G
end PadicSections

end
