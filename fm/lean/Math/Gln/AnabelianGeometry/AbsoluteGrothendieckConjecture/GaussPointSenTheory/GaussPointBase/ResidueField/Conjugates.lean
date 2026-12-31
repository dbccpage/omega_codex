import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.CompletedUnramifiedField
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.GaloisPreliminaries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.GaloisAutomorphisms.FiniteExtensionAutomorphisms

namespace AbsoluteGrothendieck.GaussPointSenTheory.G

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Polynomial

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def padicComplexUnitBall (p : ℕ) [Fact p.Prime] : Subring ℂ_[p] where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_setOf_eq] at *
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem exists_padicInertia_smul_eq_of_root_minpoly (y r : ℂ_[p]) (hy : IsIntegral (completedMaxUnramified p) y)
    (hr : aeval r (minpoly (completedMaxUnramified p) y) = 0) : ∃ σ : padicInertiaSubgroup p, σ • y = r := by
  set B : IntermediateField (completedMaxUnramified p) ℂ_[p] := ⊥
  have hyB : IsIntegral B y := hy.tower_top
  have hirr : Irreducible ((minpoly (completedMaxUnramified p) y).map (algebraMap (completedMaxUnramified p) B)) := by
    let e : (completedMaxUnramified p) ≃+* B := (IntermediateField.botEquiv (completedMaxUnramified p) ℂ_[p]).symm.toRingEquiv
    have he : (e : (completedMaxUnramified p) →+* B) = algebraMap (completedMaxUnramified p) B := by
      exact RingHom.ext fun a => IntermediateField.botEquiv_symm (F := completedMaxUnramified p) (E := ℂ_[p]) a
    rw [← he, ← Polynomial.mapEquiv_apply]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv e)).2 (minpoly.irreducible hy)
  have hmin : minpoly B y = (minpoly (completedMaxUnramified p) y).map (algebraMap (completedMaxUnramified p) B) := by
    refine (minpoly.eq_of_irreducible_of_monic hirr ?_ ((minpoly.monic hy).map _)).symm
    rw [Polynomial.aeval_map_algebraMap, minpoly.aeval]
  have hrB : aeval r (minpoly B y) = 0 := by
    rw [hmin, Polynomial.aeval_map_algebraMap, hr]
  obtain ⟨σ, -, hσ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p B inferInstance y r hyB hrB
  exact ⟨σ, hσ⟩

end

end AbsoluteGrothendieck.GaussPointSenTheory.G
