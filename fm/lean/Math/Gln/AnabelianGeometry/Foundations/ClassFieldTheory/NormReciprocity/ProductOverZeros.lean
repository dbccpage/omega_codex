import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.RelativeResidueNorm
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.NormReciprocity.DeterminantMap
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.BasisIndependence
import Gln.AnabelianGeometry.Foundations.Curves.NormDeterminant.ReducedBlockProduct
import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.Main
import Gln.AnabelianGeometry.Foundations.Valuations.AdaptedBasis.Discreteness
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.Main
import Gln.AnabelianGeometry.Foundations.Curves.ZeroDivisorDegree.FundamentalIdentity
import Gln.AnabelianGeometry.Foundations.Valuations.TraceAtPlace.ResidueFieldTower
import Gln.AnabelianGeometry.Foundations.FunctionFields.DivisorNorm.DiscreteValuationRing

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem exists_poly_eval_eq_prod_zeros_norm {ka K k : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] [Field k] [IsAlgClosed k]
    [Algebra ka k] (T : UnitRootTestData ka K k) {R : Type} [CommRing R] [Algebra k R] (γ : Fin T.m → R)
    (hK : B.IsFunField ka K) (a : K) (ha : Transcendental ka a) (D : B.HDiv ka K) (hD : B.IsDivOf ka K a D)
    (x0 : B.HPlace ka K) (hx0 : 0 < D x0) (he : ∀ i (x : B.HPlace ka K), 0 < D x → T.e i ∈ x.1)
    {ι' : Type} [Fintype ι'] [DecidableEq ι'] (b' : Module.Basis ι' (IntermediateField.adjoin ka ({a} : Set K)) K) :
    ∃ P : MvPolynomial (Fin T.m) k,
      ∏ x ∈ D.support.filter (fun x => 0 < D x), T.NormOnePlusAtPlace γ x ^ (D x).toNat = MvPolynomial.aeval γ P ∧
      ∀ (α : Fin T.m →₀ ℕ) (κ : ka), algebraMap (IntermediateField.adjoin ka ({a} : Set K)) K
        ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b' (T.e i))).det.coeff α) = algebraMap ka K κ →
        P.coeff α = algebraMap ka k κ := by
  have hD0 : B.IsDivOf ka K (a - algebraMap ka K 0) D := by rwa [map_zero, sub_zero]
  obtain ⟨hfin, ht1, htu, hiff, hres, hnt, hsum⟩ := rationalPlaceBelowZero_of_zerosDegreeEqFinrank zerosDegreeEqFinrank_holds ka K hK a ha 0 D hD0 x0 hx0
  let F' := IntermediateField.adjoin ka ({a} : Set K)
  let A : ValuationSubring F' := x0.1.comap (algebraMap F' K)
  have hbase := base_holds ka K hK
  have hka : ∀ V : ValuationSubring K, V.comap (algebraMap F' K) = A → ∀ c', algebraMap ka K c' ∈ V := by
    intro V hV c'
    have h1 : algebraMap ka F' c' ∈ A := by
      show algebraMap F' K (algebraMap ka F' c') ∈ x0.1
      rw [← IsScalarTower.algebraMap_apply]; exact x0.2.1 c'
    rw [← hV] at h1
    have h2 : algebraMap F' K (algebraMap ka F' c') ∈ V := h1
    rwa [← IsScalarTower.algebraMap_apply] at h2
  have hmf : ∀ x, x ∈ D.support.filter (fun x => 0 < D x) ↔ 0 < D x := by
    intro x
    simp only [Finset.mem_filter, Finsupp.mem_support_iff]
    exact ⟨fun h => h.2, fun h => ⟨h.ne', h⟩⟩
  set S : Finset (ValuationSubring K) := (D.support.filter (fun x => 0 < D x)).image Subtype.val
    with hSdef
  have hS : ∀ O', O' ∈ S ↔ O'.comap (algebraMap F' K) = A := by
    intro O'
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      exact (hiff x).1 ((hmf x).1 hx)
    · intro h
      let x : B.HPlace ka K := ⟨O', hka O' h, hnt O' h⟩
      have hx : 0 < D x := (hiff x).2 h
      exact Finset.mem_image.mpr ⟨x, (hmf x).2 hx, rfl⟩
  let e : ValuationSubring K → ℕ := fun O' =>
    if h : (∀ c' : ka, algebraMap ka K c' ∈ O') ∧ O' ≠ ⊤ then (D ⟨O', h⟩).toNat else 0
  have he' : ∀ x : B.HPlace ka K, e x.1 = (D x).toNat := fun x => by
    simp only [e, dif_pos x.2]
    rfl
  have hA : ∀ c' : ka, algebraMap ka F' c' ∈ A := fun c' => by
    show algebraMap F' K (algebraMap ka F' c') ∈ x0.1
    rw [← IsScalarTower.algebraMap_apply]; exact x0.2.1 c'
  have htK : algebraMap F' K (adjoinGenSubConst a (0 : ka)) = a := by
    simp [adjoinGenSubConst]
  have ht0 : adjoinGenSubConst a (0 : ka) ≠ 0 := by
    intro h0
    apply ha
    have h1 : a = 0 := by rw [← htK, h0, map_zero]
    rw [h1]
    exact isAlgebraic_zero
  have hunif : ∀ O' ∈ S, ∃ π : K, O'.valuation π < 1 ∧
      (∀ y : K, O'.valuation y < 1 → O'.valuation y ≤ O'.valuation π) ∧
      O'.valuation (algebraMap F' K (adjoinGenSubConst a (0 : ka))) = O'.valuation π ^ e O' := by
    intro O' hO'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO'
    have hxD := (hmf x).1 hx
    obtain ⟨π, hπ⟩ := hbase.1 x
    refine ⟨π, hπ.1, hπ.2, ?_⟩
    rw [htK, hD x π hπ, he' x, ← zpow_natCast, Int.toNat_of_nonneg hxD.le]
  have hfd : ∀ O' (h : O' ∈ S), letI := (residueFieldMapOver₂ A O' ((hS O').1 h)).toAlgebra
      FiniteDimensional (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField O') := by
    intro O' hO'
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hO'
    letI := (residueFieldMapOver₂ A x.1 ((hS x.1).1 hO')).toAlgebra
    haveI := finite_residueField_place hbase x
    exact Module.Finite.of_finite
  have hsum' : ∑ O' ∈ S.attach, e O'.1 * residueDegreeOver A O'.1 ((hS O'.1).1 O'.2) =
      Module.finrank F' K := by
    have h1 : ∑ O' ∈ S.attach, e O'.1 * residueDegreeOver A O'.1 ((hS O'.1).1 O'.2) =
        ∑ O' ∈ S, (fun O' => if h : O'.comap (algebraMap F' K) = A then
          e O' * residueDegreeOver A O' h else 0) O' := by
      rw [← Finset.sum_attach S]
      refine Finset.sum_congr rfl (fun O' _ => ?_)
      rw [dif_pos ((hS O'.1).1 O'.2)]
    rw [h1, hSdef]
    refine (Finset.sum_image (fun x _ y _ h => Subtype.ext h)).trans ?_
    have h2 : ∀ x ∈ D.support.filter (fun x => 0 < D x),
        (if h : x.1.comap (algebraMap F' K) = A then e x.1 * residueDegreeOver A x.1 h else 0) =
          (D x).toNat * x.deg := by
      intro x hx
      rw [dif_pos ((hiff x).1 ((hmf x).1 hx)), he' x, residueDegreeOver_eq_deg A hA hres x _]
    refine (Finset.sum_congr rfl h2).trans ?_
    apply Nat.cast_injective (R := ℤ)
    rw [← hsum]
    push_cast
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Int.toNat_of_nonneg ((hmf x).1 hx).le]
  obtain ⟨n, b, blk, o, hint, ho, hcard, hbt, hblk⟩ :=
    discreteValuationBlockMatrixForm_holds F' K hfin A (adjoinGenSubConst a (0 : ka)) S hS e (discreteValuationBelow_holds F' K x0.1 (PadicSections.H.place_isDiscreteValuationRing₂ hK x0) (adjoinGenSubConst a (0 : ka)) ht0 ht1 htu)
      (fun O' hO' => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hO'
        exact PadicSections.H.place_isDiscreteValuationRing₂ hK x) ht0 ht1 htu hunif hfd hsum'
  have hsS : ∀ i, ∀ O' ∈ S, T.e i ∈ O' := by
    intro i O' hO'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hO'
    exact he i x ((hmf x).1 hx)
  let M : Fin T.m → Matrix (Fin n) (Fin n) F' := fun i => Algebra.leftMulMatrix b (T.e i)
  have hM : ∀ i p q, M i p q ∈ A := fun i p q => hint (T.e i) (hsS i) p q
  let ψ : IsLocalRing.ResidueField A →+* ka := (baseResidueEquivConstants A hA hres : IsLocalRing.ResidueField A →+* ka)
  let f : IsLocalRing.ResidueField A →+* k := (algebraMap ka k).comp ψ
  let Q : MvPolynomial (Fin T.m) (IsLocalRing.ResidueField A) := ∏ m ∈ Finset.univ.image blk,
    (oneAddGenericMatrix (fun i => ((M i).map (residueOrZero₂ A)).toSquareBlock blk m)).det
  refine ⟨MvPolynomial.map f Q, ?_, ?_⟩
  swap
  · intro α κ hκ
    obtain ⟨h, hr⟩ := residue_det_oneAddGenericMatrix_eq_prod_block A M hM blk (fun i => hbt (T.e i) (hsS i)) α
    have hr' : Q.coeff α = IsLocalRing.residue A ⟨_, h⟩ := hr.symm
    rw [CompatibilityTheory.MvPolynomial.coeff_map, hr']
    have h1 : (oneAddGenericMatrix M).det.coeff α = algebraMap ka F' κ := by
      apply (algebraMap F' K).injective
      show algebraMap F' K ((oneAddGenericMatrix (fun i => Algebra.leftMulMatrix b (T.e i))).det.coeff α) = _
      rw [← IsScalarTower.algebraMap_apply, ← hκ, det_oneAddGenericMatrix_basis_indep b b' T.e]
    have h2 : (⟨_, h⟩ : A) = constantsToBaseRing A hA κ := Subtype.ext h1
    rw [h2]
    show algebraMap ka k (baseResidueEquivConstants A hA hres _) = _
    rw [baseResidueEquivConstants_j]
  let w : ValuationSubring K → R := fun O' =>
    if h : (∀ c' : ka, algebraMap ka K c' ∈ O') ∧ O' ≠ ⊤ then T.NormOnePlusAtPlace γ ⟨O', h⟩ else 1
  have hblock : ∀ m ∈ Finset.univ.image blk, MvPolynomial.aeval γ (MvPolynomial.map f
      (oneAddGenericMatrix (fun i => ((M i).map (residueOrZero₂ A)).toSquareBlock blk m)).det) = w (o m) := by
    intro m hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
    have hoS := ho i
    have hcm := (hS _).1 hoS
    obtain ⟨β, hβ⟩ := hblk i hoS
    let x' : B.HPlace ka K := ⟨o (blk i), hka _ hcm, hnt _ hcm⟩
    haveI := finite_residueField_place hbase x'
    have hw : w (o (blk i)) = T.NormOnePlusAtPlace γ x' := dif_pos x'.2
    rw [hw, NG_eq_aeval_det_relative_basis T γ A hA hres x' hcm β, map_det_oneAddGenericMatrix]
    have hfun : (fun j => (((M j).map (residueOrZero₂ A)).toSquareBlock blk (blk i)).map f) =
        (fun j => (@Algebra.leftMulMatrix (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField x'.1) _ _
          (residueFieldMapOver₂ A x'.1 hcm).toAlgebra _ _ _ β (residueOrZero₂ x'.1 (T.e j))).map
          ((algebraMap ka k).comp ψ)) :=
      funext fun j => congrArg (fun N => Matrix.map N f) (hβ (T.e j) (hsS j))
    rw [hfun]
  have himg : (Finset.image blk Finset.univ).image o = S := by
    ext O'
    constructor
    · intro h
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hm
      exact ho i
    · intro h
      have h1 := hcard O' h
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
      have h2 : 0 < e x.1 := by rw [he' x]; have := (hmf x).1 hx; omega
      rw [← h1] at h2
      obtain ⟨m, hm⟩ := Finset.card_pos.1 h2
      rw [Finset.mem_filter] at hm
      exact Finset.mem_image.mpr ⟨m, hm.1, hm.2⟩
  have hR : ∏ m ∈ Finset.univ.image blk, w (o m) = ∏ x ∈ D.support.filter (fun x => 0 < D x),
      T.NormOnePlusAtPlace γ x ^ (D x).toNat := by
    conv_lhs => rw [Finset.prod_comp w o, himg]
    conv_lhs => rw [Finset.prod_congr rfl (fun O' hO' => by rw [hcard O' hO'])]
    conv_lhs => rw [hSdef]
    refine (Finset.prod_image (f := fun O' => w O' ^ e O') (fun x _ y _ h => Subtype.ext h)).trans ?_
    refine Finset.prod_congr rfl (fun (x : B.HPlace ka K) _ => ?_)
    show w x.1 ^ e x.1 = _
    rw [he' x]
    congr 1
    exact dif_pos x.2
  simp only [Q, map_prod]
  rw [Finset.prod_congr rfl hblock, hR]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
