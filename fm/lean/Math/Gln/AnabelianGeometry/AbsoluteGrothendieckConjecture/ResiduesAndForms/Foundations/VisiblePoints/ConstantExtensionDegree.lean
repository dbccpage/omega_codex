import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtension

noncomputable section

open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

theorem ratFunc_ringHom_ext₂ {k L : Type*} [Field k] [Field L] (φ ψ : RatFunc k →+* L)
    (hC : ∀ c : k, φ (algebraMap k (RatFunc k) c) = ψ (algebraMap k (RatFunc k) c))
    (hX : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors k[X])
  apply Polynomial.ringHom_ext
  · intro c
    simpa [RingHom.comp_apply] using hC c
  · simpa [RingHom.comp_apply, RatFunc.algebraMap_X] using hX

theorem constExt_X (k k0 : Type*) [Field k] [Field k0] [Algebra k k0] :
    constExt k k0 RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_X, constExt, RatFunc.coe_mapRingHom_eq_coe_map]
  have h := RatFunc.map_apply_div (Polynomial.mapRingHom (algebraMap k k0))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap k k0).injective)) (X : k[X]) 1
  rw [map_one, div_one, map_one, map_one, div_one] at h
  rw [h, Polynomial.coe_mapRingHom, Polynomial.map_X]

set_option hygiene false in
local notation "𝔾" => IntermediateField.adjoin k (Set.range v)
set_option hygiene false in
local notation "𝔾₀" => IntermediateField.adjoin k0 (Set.range v)

theorem t1e_finrank_thm (k : Type) [Field k] [IsAlgClosed k] [CharZero k] (k0 : Type) [Field k0]
    (Ω : Type) [Field Ω] [Algebra k k0] [Algebra k0 Ω] [Algebra k Ω] [IsScalarTower k k0 Ω]
    {n : ℕ} (v : Fin n → Ω) (b : Fin n)
    [Algebra (RatFunc k) (IntermediateField.adjoin k (Set.range v))]
    [IsScalarTower k (RatFunc k) (IntermediateField.adjoin k (Set.range v))]
    [FiniteDimensional (RatFunc k) (IntermediateField.adjoin k (Set.range v))]
    (hX : (algebraMap (RatFunc k) (IntermediateField.adjoin k (Set.range v)) RatFunc.X : Ω) = v b)
    [Algebra (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))]
    [IsScalarTower k0 (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))]
    [FiniteDimensional (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v))]
    (hX0 : (algebraMap (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v)) RatFunc.X : Ω) = v b) :
    Module.finrank (RatFunc k0) (IntermediateField.adjoin k0 (Set.range v)) =
      Module.finrank (RatFunc k) (IntermediateField.adjoin k (Set.range v)) := by
  have : CharZero k0 := charZero_of_injective_algebraMap (algebraMap k k0).injective
  have hle0 : 𝔾 ≤ (𝔾₀).restrictScalars k :=
    IntermediateField.adjoin_le_iff.2 fun _ ⟨i, hi⟩ =>
      hi ▸ IntermediateField.subset_adjoin k0 _ ⟨i, rfl⟩
  let ι : 𝔾 →+* 𝔾₀ :=
    { toFun := fun y => ⟨y, hle0 y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hι : ∀ y : 𝔾, ((ι y : 𝔾₀) : Ω) = y := fun _ => rfl
  have hcompΩ : (𝔾₀).val.toRingHom.comp ((algebraMap (RatFunc k0) 𝔾₀).comp (constExt k k0)) =
      (𝔾).val.toRingHom.comp (algebraMap (RatFunc k) 𝔾) := by
    apply ratFunc_ringHom_ext₂
    · intro c
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [ext_constExt_C, ← IsScalarTower.algebraMap_apply k0 (RatFunc k0) 𝔾₀,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) 𝔾, AlgHom.commutes, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply k k0 Ω]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [constExt_X]
      exact hX0.trans hX.symm
  have hcomp : (algebraMap (RatFunc k0) 𝔾₀).comp (constExt k k0) =
      ι.comp (algebraMap (RatFunc k) 𝔾) := by
    ext g
    exact DFunLike.congr_fun hcompΩ g
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) 𝔾
  have hαint : IsIntegral (RatFunc k) pb.gen := IsIntegral.of_finite _ _
  have hβint : IsIntegral (RatFunc k0) (ι pb.gen) := IsIntegral.of_finite _ _
  have hroot : aeval (ι pb.gen) ((minpoly (RatFunc k) pb.gen).map (constExt k k0)) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hdvd := minpoly.dvd (RatFunc k0) (ι pb.gen) hroot
  have hge : (minpoly (RatFunc k0) (ι pb.gen)).natDegree ≤ pb.dim := by
    have h1 := natDegree_le_of_dvd hdvd ((minpoly.monic hαint).map _).ne_zero
    rwa [natDegree_map, pb.natDegree_minpoly] at h1
  have hιL : ∀ y : 𝔾, ι y ∈ IntermediateField.adjoin (RatFunc k0) ({ι pb.gen} : Set 𝔾₀) := by
    intro y
    obtain ⟨f, rfl⟩ := pb.exists_eq_aeval' y
    have e : ι (aeval pb.gen f) = aeval (ι pb.gen) (f.map (constExt k k0)) := by
      rw [aeval_def, hom_eval₂, ← hcomp, aeval_def, eval₂_map]
    rw [e]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  have hLtop : IntermediateField.adjoin (RatFunc k0) ({ι pb.gen} : Set 𝔾₀) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hsub : 𝔾₀ ≤ ((IntermediateField.adjoin (RatFunc k0) ({ι pb.gen} : Set 𝔾₀)).restrictScalars
        k0).map (𝔾₀).val := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have hvi : v i ∈ 𝔾 := IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
      exact ⟨ι ⟨v i, hvi⟩, hιL _, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hsub y.2
    have hzy' : z = y := Subtype.ext hzy
    rw [← hzy']
    exact hz
  let _ : Algebra (RatFunc k) (RatFunc k0) := (constExt k k0).toAlgebra
  have hcoef : ∀ i, (minpoly (RatFunc k0) (ι pb.gen)).coeff i ∈ Set.range (constExt k k0) := by
    intro i
    obtain ⟨P, hP, hPc⟩ := isIntegral_coeff_of_dvd (minpoly (RatFunc k) pb.gen)
      (minpoly (RatFunc k0) (ι pb.gen)) (minpoly.monic hαint) (minpoly.monic hβint) hdvd i
    exact disj_ratfunc _ ⟨P, hP, hPc⟩
  obtain ⟨g₀, hg₀map, hg₀deg, hg₀monic⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hβint)
  have hg₀α : aeval pb.gen g₀ = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, ← hcomp, ← eval₂_map, hg₀map, ← aeval_def, minpoly.aeval]
  have hle : pb.dim ≤ (minpoly (RatFunc k0) (ι pb.gen)).natDegree := by
    have h1 := natDegree_le_of_dvd (minpoly.dvd _ _ hg₀α) hg₀monic.ne_zero
    rw [natDegree_eq_of_degree_eq hg₀deg, pb.natDegree_minpoly] at h1
    exact h1
  calc Module.finrank (RatFunc k0) 𝔾₀
      = Module.finrank (RatFunc k0) (⊤ : IntermediateField (RatFunc k0) 𝔾₀) :=
        (IntermediateField.finrank_top').symm
    _ = Module.finrank (RatFunc k0)
        (IntermediateField.adjoin (RatFunc k0) ({ι pb.gen} : Set 𝔾₀)) := by rw [hLtop]
    _ = (minpoly (RatFunc k0) (ι pb.gen)).natDegree := IntermediateField.adjoin.finrank hβint
    _ = pb.dim := le_antisymm hge hle
    _ = Module.finrank (RatFunc k) 𝔾 := pb.finrank.symm

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
