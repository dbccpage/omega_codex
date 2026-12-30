import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.ArtinInduction
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ArtinInduction.CosetRepresentatives
set_option autoImplicit false
open DworkFamily.St
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArtinInductionFamilies
theorem exists_tr (F K : Fld) [NumberField F] [NumberField K] (h : F ≤ K) :
    ∃ T : Finset AbsGaloisRat, Tr (Gal K) (Gal F) T ∧ T.card = (letI := ArtinGalois.Top.alg h; Module.finrank F K) := by
  letI := ArtinGalois.Top.alg h
  have hle : Gal K ≤ Gal F := by
    intro g hg x; exact hg ⟨x.1, h x.2⟩
  set H' := (Gal K).subgroupOf (Gal F)
  have hK : Module.finrank ℚ K = (Gal K).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb K
  have hF : Module.finrank ℚ F = (Gal F).index := IntermediateField.finrank_eq_fixingSubgroup_index Qb F
  haveI : IsScalarTower ℚ F K := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hFK : Module.finrank ℚ F * Module.finrank F K = Module.finrank ℚ K := Module.finrank_mul_finrank ℚ F K
  have hri := Subgroup.relIndex_mul_index hle
  have hFpos : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hrel : (Gal K).relIndex (Gal F) = Module.finrank F K := by
    rw [← hK, ← hF, ← hFK, mul_comm] at hri
    exact Nat.eq_of_mul_eq_mul_left hFpos (by rw [mul_comm] at hri; linarith [hri])
  have hfin : H'.index ≠ 0 := by
    show (Gal K).relIndex (Gal F) ≠ 0
    rw [hrel]; exact Module.finrank_pos.ne'
  haveI : H'.FiniteIndex := ⟨hfin⟩
  haveI : Finite (Gal F ⧸ H') := inferInstance
  haveI : Fintype (Gal F ⧸ H') := Fintype.ofFinite _
  refine ⟨Finset.univ.image fun q : Gal F ⧸ H' => ((q.out : Gal F) : AbsGaloisRat), ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ht
    exact (q.out).2
  · intro g hg
    refine ⟨(((QuotientGroup.mk ⟨g, hg⟩ : Gal F ⧸ H').out : Gal F) : AbsGaloisRat), ⟨Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩, ?_⟩
    · have := QuotientGroup.eq.1 (QuotientGroup.out_eq' (QuotientGroup.mk (s := H') ⟨g, hg⟩))
      simpa [H', Subgroup.mem_subgroupOf] using this
    · rintro t ⟨ht, ht'⟩
      obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 ht
      have e : (QuotientGroup.mk (q.out) : Gal F ⧸ H') = QuotientGroup.mk ⟨g, hg⟩ :=
        QuotientGroup.eq.2 (by simpa [H', Subgroup.mem_subgroupOf] using ht')
      rw [QuotientGroup.out_eq'] at e
      rw [e]
  · rw [Finset.card_image_of_injective _ (fun a b e => by
      have := Subtype.ext e
      rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, this])]
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
    exact hrel
theorem exists_lift (K : Fld) [NumberField K] {L : Type} [Field L] [Algebra ℚ L] (i : Qb →+* L) (σ : K →+* L) :
    ∃ t : AbsGaloisRat, ∀ y : K, i (t y) = σ y := by
  letI : Algebra Qb L := i.toAlgebra
  haveI : IsScalarTower ℚ Qb L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have hr : ∀ y : K, ∃ z : Qb, i z = σ y := by
    intro y
    have h1 : IsIntegral ℚ (σ y) := (Algebra.IsIntegral.isIntegral (R := ℚ) y).map σ.toRatAlgHom
    have h2 : IsIntegral Qb (σ y) := h1.tower_top
    have h3 := IsAlgClosed.degree_eq_one_of_irreducible Qb (minpoly.irreducible h2)
    obtain ⟨z, hz⟩ := minpoly.mem_range_of_degree_eq_one Qb (σ y) h3
    exact ⟨z, hz⟩
  choose τ hτ using hr
  let τh : K →+* Qb :=
    { toFun := τ
      map_one' := i.injective (by rw [hτ, map_one, map_one])
      map_mul' := fun a b => i.injective (by rw [hτ, map_mul, map_mul, hτ, hτ])
      map_zero' := i.injective (by rw [hτ, map_zero, map_zero])
      map_add' := fun a b => i.injective (by rw [hτ, map_add, map_add, hτ, hτ]) }
  let ψ : Qb →ₐ[ℚ] Qb := (τh.toRatAlgHom).liftNormal Qb
  refine ⟨AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ), fun y => ?_⟩
  have : ψ (algebraMap K Qb y) = algebraMap Qb Qb (τh.toRatAlgHom y) := AlgHom.liftNormal_commutes _ _ y
  simp only [AlgEquiv.ofBijective_apply]
  rw [show (y : Qb) = algebraMap K Qb y from rfl, this]
  exact hτ y
theorem exists_over (K : Fld) [NumberField K] (u : RamanujanSelberg.Pl K) : ∃ i : Qb →+* (LocalCorrespondence.lf u).Kb, RegularReciprocity.St.Over u i := by
  letI : Algebra K (LocalCorrespondence.lf u).Kb := ((algebraMap (LocalCorrespondence.lf u).K (LocalCorrespondence.lf u).Kb).comp (algebraMap K (LocalCorrespondence.lf u).K)).toAlgebra
  haveI : Module.IsTorsionFree K (LocalCorrespondence.lf u).Kb := DivisionSemiring.to_moduleIsTorsionFree
  haveI : Module.IsTorsionFree K Qb := DivisionSemiring.to_moduleIsTorsionFree
  refine ⟨(IsAlgClosed.lift (R := K) (S := Qb) (M := (LocalCorrespondence.lf u).Kb)).toRingHom, fun a => ?_⟩
  show (IsAlgClosed.lift (R := K) (S := Qb) (M := (LocalCorrespondence.lf u).Kb)) (algebraMap K Qb a) = _
  rw [AlgHom.commutes]; rfl
end ArtinGaloisProofs.ArtinInductionFamilies
