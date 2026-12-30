import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
open CategoryTheory Limits AlgebraicGeometry Opposite EtaleCohomologyTheory
noncomputable section
namespace EtaleDuality
namespace AffineSpaceCharts
open HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

theorem chart_equiv (R : Type) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :
    ∃ e : MvPolynomial (Fin N) R ≃ₐ[R] Away (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) R) (MvPolynomial.X i),
      ∀ k, e (MvPolynomial.X k) = ProjSpace.ratio R N i (i.succAbove k) := by
  obtain ⟨ψ, hψ⟩ := ProjSpace.exists_algHom_away_apply_ratio_eq R N i
    (Fin.insertNth (α := fun _ => MvPolynomial (Fin N) R) i 1 MvPolynomial.X) (by simp)
  let φ := MvPolynomial.aeval (R := R) (fun k => ProjSpace.ratio R N i (i.succAbove k))
  have h1 : ψ.comp φ = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [φ, hψ]
  have h2 : φ.comp ψ = AlgHom.id R _ := by
    apply AlgHom.ext_of_adjoin_eq_top (ProjSpace.adjoin_range_ratio R N i)
    rintro _ ⟨l, rfl⟩
    simp only [AlgHom.coe_comp, Function.comp_apply, hψ, AlgHom.coe_id, id_eq]
    rcases Fin.eq_self_or_eq_succAbove i l with hl | ⟨k, hk⟩
    · subst hl; simp [ProjSpace.ratio_self]
    · subst hk; simp [φ]
  exact ⟨AlgEquiv.ofAlgHom φ ψ h2 h1, by simp [φ]⟩

theorem exists_chart_iso (R : Type) [CommRing R] (N : ℕ) (i : Fin (N + 1)) :
    ∃ u : Sp (MvPolynomial (Fin N) R) ⟶ PP R N, IsOpenImmersion u ∧
      u ≫ ProjSpace.π R N = specMapOfRingHom₂ (algebraMap R (MvPolynomial (Fin N) R)) ∧
      Set.range u = Set.range (Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R N i) one_pos) := by
  obtain ⟨e, -⟩ := chart_equiv R N i
  let v := Spec.map e.symm.toRingEquiv.toCommRingCatIso.hom
  have : IsIso v := inferInstance
  refine ⟨v ≫ Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R N i) one_pos, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, ProjSpace.awayι_comp_π, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro r
    simp
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨v y, by simp⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso v.base).2 y
      exact ⟨z, by simp⟩

theorem exists_chart_mem (R : Type) [CommRing R] (N : ℕ) (x : PP R N) :
    ∃ i : Fin (N + 1), x ∈ Set.range (Proj.awayι _ (MvPolynomial.X i) (ProjSpace.X_mem_one R N i) one_pos) :=
  ⟨_, (ProjSpace.affineOpenCover R N).openCover.covers x⟩

end AffineSpaceCharts
end EtaleDuality
