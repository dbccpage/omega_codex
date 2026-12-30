import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.GaussPointBase.FixedFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.GaussPointBase.ResidueField

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.Base

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.GaussPointSenTheory.G AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.PB

noncomputable section

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField (completedMaxUnramified p) ℂ_[p])
  [FiniteDimensional (completedMaxUnramified p) K]

theorem exists_inertia_inducing_algEquiv (L : IntermediateField K ℂ_[p])
    (hL : FiniteDimensional K L) (e : L ≃ₐ[K] L) :
    ∃ τ : padicInertiaSubgroup p, (∀ x ∈ K, τ • x = x) ∧ ∀ y : L, τ • (y : ℂ_[p]) = (e y : ℂ_[p]) := by
  have hL0 : FiniteDimensional (completedMaxUnramified p) L := Module.Finite.trans K L
  obtain ⟨τ, hτF, hτ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Gal.relAutInducedByInertia_holds p K (L.restrictScalars (completedMaxUnramified p))
    (fun x hx => L.algebraMap_mem ⟨x, hx⟩) hL0 (e.restrictScalars (completedMaxUnramified p)) (fun y hy => by
      have h := e.commutes ⟨(y : ℂ_[p]), hy⟩
      have h2 : (algebraMap K L ⟨(y : ℂ_[p]), hy⟩) = y := Subtype.ext rfl
      rw [h2] at h
      exact congrArg Subtype.val h)
  exact ⟨τ, hτF, fun y => hτ y⟩

theorem exists_inertia_fixing_smul_ne (x : ℂ_[p]) (hx : IsAlgebraic K x)
    (hn : x ∉ K) :
    ∃ τ : padicInertiaSubgroup p, (∀ y ∈ K, τ • y = y) ∧ τ • x ≠ x := by
  classical
  have hi : IsIntegral K x := hx.isIntegral
  have hirr := minpoly.irreducible hi
  have hsep : (minpoly K x).Separable := hirr.separable
  have hdeg : (minpoly K x).natDegree ≠ 1 := fun h => hn (by
    obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 h
    rw [← hy]
    exact y.2)
  have hsplit : ((minpoly K x).map (algebraMap K ℂ_[p])).Splits :=
    IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree hsep hsplit
  obtain ⟨y, hyr, hyx⟩ : ∃ y ∈ (minpoly K x).rootSet ℂ_[p], y ≠ x := by
    by_contra hcon
    push Not at hcon
    have hsub : Subsingleton ((minpoly K x).rootSet ℂ_[p]) :=
      ⟨fun a b => Subtype.ext ((hcon a a.2).trans (hcon b b.2).symm)⟩
    have h1 : Fintype.card ((minpoly K x).rootSet ℂ_[p]) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.2 hsub
    have h2 : 0 < (minpoly K x).natDegree := minpoly.natDegree_pos hi
    omega
  have hy : Polynomial.aeval y (minpoly K x) = 0 :=
    Polynomial.aeval_eq_zero_of_mem_rootSet hyr
  obtain ⟨τ, hτF, hτ⟩ := AbsoluteGrothendieck.PadicGaloisTowers.Gal.conjugateInducedByInertia_holds p K inferInstance x y hi hy
  exact ⟨τ, hτF, by rw [hτ]; exact hyx⟩

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.Base
