import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Complexes
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Analysis.WeightCharacter.SmallLattice
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
namespace ArtinAllFields.EF
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime] (W₀ : Type) [CommRing W₀] [Algebra ℤ_[p] W₀] [IsCoef p W₀] (E : PField p) [FiniteDimensional ℚ_[p] E]

structure Scalars where
  W : Type
  [ring : CommRing W] [scal : IsScal p W] [alg : Algebra ℤ_[p] W] [alg₀ : Algebra W₀ W] [tower : IsScalarTower ℤ_[p] W₀ W]
  [finite : Module.Finite W₀ W] [free : Module.Free W₀ W]
  j : An.NormalClosureIntegers E →+* W
attribute [instance] Scalars.ring Scalars.scal Scalars.alg Scalars.alg₀ Scalars.tower Scalars.finite Scalars.free

open IsLocalRing in
theorem IsScal.of_finite (W : Type) [CommRing W] [IsDedekindDomain W] [CharZero W] [Algebra W₀ W] [FaithfulSMul W₀ W] [Module.Finite W₀ W] : IsScal p W := by
  have := CA.isCNL_of_finite_of_isDomain (algebraMap W₀ W) (RingHom.finite_algebraMap.2 inferInstance)
  have m : (p : W) ∈ maximalIdeal W := map_natCast (algebraMap W₀ W) p ▸ map_nonunit (algebraMap W₀ W) _ (PComplete.mem_maximalIdeal p W₀)
  have : IsDiscreteValuationRing W := { not_a_field' := fun e => by simp [e, NeZero.ne p] at m }
  have : IsAlgClosed (ResidueField W) := .of_ringEquiv (ResidueField W₀) _ (.ofBijective _ IsAlgClosed.algebraMap_bijective_of_isIntegral)
  exact { p_mem := m }

theorem Scalars.isIntegral {z : PadicAlgCl p} (h : ‖z‖ ≤ 1) : IsIntegral ℤ_[p] z := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) z)
  obtain ⟨P, e, -, k⟩ := Polynomial.lifts_and_degree_eq_and_monic (f := algebraMap ℤ_[p] ℚ_[p])
    ((Polynomial.lifts_iff_coeff_lifts (minpoly ℚ_[p] z)).2 fun n => ⟨⟨_, (spectralValue_le_one_iff m).1 h n⟩, rfl⟩) m
  exact ⟨P, k, by rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap ℚ_[p], e, minpoly.aeval]⟩

theorem Scalars.of_field (K M : Type) [Field K] [Algebra W₀ K] [IsFractionRing W₀ K] [CharZero K] [Field M] [Algebra K M] [Module.Finite K M]
    (f : IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p) →+* M) (h : ∀ a : ℤ_[p], f (algebraMap _ _ a) = algebraMap K M (algebraMap W₀ K (algebraMap _ _ a))) :
    Nonempty (Scalars W₀ E) := by
  let : Algebra W₀ M := ((algebraMap K M).comp (algebraMap W₀ K)).toAlgebra
  let : Algebra ℤ_[p] M := ((algebraMap W₀ M).comp (algebraMap _ W₀)).toAlgebra
  have : IsScalarTower W₀ K M := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ_[p] W₀ M := .of_algebraMap_eq' rfl
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have pr : (IsLocalRing.maximalIdeal W₀).IsPrincipal := ⟨_, IsCoef.maximalIdeal_eq⟩
  have : IsPrincipalIdealRing W₀ := ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain W₀).out 1 5).2 pr
  have : FaithfulSMul W₀ M := .trans W₀ K M
  have : FaithfulSMul W₀ (integralClosure W₀ M) := .tower_bot _ _ M
  have := IsIntegralClosure.finite W₀ K M (integralClosure W₀ M)
  have := integralClosure.isDedekindDomain W₀ K M
  let L := IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p)
  let i : An.NormalClosureIntegers E →+* L := (An.NormalClosureIntegers E).subtype.codRestrict L fun a => a.2.1
  have int (a : An.NormalClosureIntegers E) : IsIntegral W₀ (f (i a)) := (((isIntegral_algHom_iff (x := i a) (L.val.restrictScalars ℤ_[p]) Subtype.val_injective).1
    (isIntegral (An.WeightCharacter.mem_OK_iff.1 a.2).2)).map (⟨f, h⟩ : L →ₐ[ℤ_[p]] M)).tower_top
  exact ⟨{ W := integralClosure W₀ M, scal := .of_finite W₀ _, free := IsIntegralClosure.module_free W₀ K M _, j := (f.comp i).codRestrict (integralClosure W₀ M) int }⟩

theorem Scalars.exists_field (Q K L : Type) [Field Q] [Field K] [Field L] [Algebra Q L] [Module.Finite Q L] (g : Q →+* K) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra K M) (_ : Module.Finite K M) (f : L →+* M), ∀ a, f (algebraMap Q L a) = algebraMap K M (g a) := by
  let := g.toAlgebra
  obtain ⟨I, _⟩ := Ideal.exists_maximal (TensorProduct Q K L)
  let f := (Ideal.Quotient.mkₐ Q I).comp Algebra.TensorProduct.includeRight
  exact ⟨_ ⧸ I, Ideal.Quotient.field I, Ideal.Quotient.algebra K, Module.Finite.quotient K I, f.toRingHom, f.commutes⟩

theorem Scalars.nonempty : Nonempty (Scalars W₀ E) := by
  have inj : Function.Injective (algebraMap ℤ_[p] W₀) := (injective_iff_map_eq_zero _).2 fun a z => by_contra fun n => by
    rw [PadicInt.unitCoeff_spec n, map_mul, ((Units.isUnit _).map _).mul_right_eq_zero] at z
    simp [NeZero.ne p] at z
  replace inj : Function.Injective ((algebraMap W₀ (FractionRing W₀)).comp (algebraMap ℤ_[p] W₀)) := (IsFractionRing.injective W₀ (FractionRing W₀)).comp inj
  obtain ⟨M, _, _, _, f, h⟩ := exists_field ℚ_[p] _ (IntermediateField.normalClosure ℚ_[p] E (PadicAlgCl p)) (IsFractionRing.lift inj)
  exact of_field W₀ E (FractionRing W₀) M f fun a => (h (algebraMap _ _ a)).trans (by rw [IsFractionRing.lift_algebraMap]; rfl)

variable {E} in
theorem exists_compatible_scalar_data {W : Type} [CommRing W] [IsScal p W] (j : An.NormalClosureIntegers E →+* W) {D : Setting p} {𝔫} (V : An.Block D 𝔫)
    (h : ∀ u, IntermediateField.normalClosure ℚ_[p] (V.𝒦 u) (PadicAlgCl p) ≤ E) :
    ∃ 𝔱 : RankInduction₂.ComplexChoices W D, 𝔱.𝔫 = 𝔫 ∧ HEq 𝔱.V V ∧ ∀ u a b, a.1 = b.1 → 𝔱.j u a = j b := by
  obtain ⟨i, e⟩ : ∃ i : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* An.NormalClosureIntegers E, ∀ u a, (i u a).1 = a.1 :=
    ⟨fun u => Subring.inclusion fun _ m => An.WeightCharacter.mem_OK_iff.2 ((An.WeightCharacter.mem_OK_iff.1 m).imp_left fun k => IntermediateField.le_normalClosure E (h u k)),
      fun _ => Subring.coe_inclusion _⟩
  obtain ⟨k, hk⟩ : ∃ k : ∀ u, An.NormalClosureIntegers (V.𝒦 u) →+* W, ∀ u a b, a.1 = b.1 → k u a = j b :=
    ⟨fun u => j.comp (i u), fun u a b k => (RingHom.comp_apply _ _ _).trans (congrArg j (Subtype.ext ((e u a).trans k)))⟩
  exact ⟨⟨𝔫, V, k, fun u u' a a' q => (hk u a _ (q.trans (e u' a').symm)).trans (hk u' a' _ (e u' a').symm).symm, fun _ _ => Classical.arbitrary _⟩, rfl, .rfl, hk⟩

end ArtinAllFields.EF
