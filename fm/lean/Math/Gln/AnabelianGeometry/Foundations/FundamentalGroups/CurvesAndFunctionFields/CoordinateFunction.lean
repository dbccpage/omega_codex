import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.FrobeniusPower
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CurvesAndFunctionFields.OpenSubcurve
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.Descent.GeometricSubgroup
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.MinimalPolynomialDegree
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CliffordTheory.ClosureAutomorphism
import Gln.AnabelianGeometry.Foundations.Valuations.Specialization.TraceDecomposition
import Gln.AnabelianGeometry.Foundations.FreeProPGroup.IntegralExtensionHomomorphism
import Gln.AnabelianGeometry.Foundations.Curves.TrisecantLemma.DerivationsRankOne
noncomputable section
open Classical TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.CoordinateFunction
open HE LocalSystemEquidistribution TestFunctionExceptionalSet IsCompactTestForm TestFunctionFixedPoints FrobeniusPower
theorem cont {L A H : Type} [Field L] [Field A] [Algebra L A] [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (π : H →* (A ≃ₐ[L] A))
    (hop : ∀ x, IsOpen {h | π h x = x}) : Continuous π := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro U hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff L A U).1 hU
  let b := Module.finBasis L E
  have : (⋂ i, {h | π h (b i) = b i}) ∈ nhds (1 : H) :=
    (isOpen_iInter_of_finite fun i => hop _).mem_nhds (by simp)
  refine Filter.mem_map.2 (Filter.mem_of_superset this fun h hh => hEU ?_)
  simp only [Set.mem_iInter, Set.mem_setOf_eq] at hh
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  have := congrArg Subtype.val (b.sum_repr ⟨x, hx⟩)
  simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] at this
  rw [← this, map_sum]
  simp [hh]
theorem rt {k M : Type} [Field k] [Field M] (f : k →+* M) {N : ℕ} (hN : 1 < N) (hs : (Polynomial.X ^ N - Polynomial.X : Polynomial k).Splits) {x : M} (hx : x ^ N = x) : ∃ c, f c = x :=
  hs.mem_range_of_isRoot (FiniteField.X_pow_card_sub_X_ne_zero k hN) (by simp [hx])
variable {ka kb ka' K : Type} [Field ka] [Field kb] [Field ka'] [Field K] [Algebra ka K] [Algebra ka kb] [Algebra ka ka'] [IsAlgClosure ka kb]
  {C : FunctionFieldLanglands.CoordinateChart K} {S : ValuationSubringSet K} (h : IsAdmissibleCurveCoordinates C ka S) (j : kb →ₐ[ka] Cl K) {c : ℕ}
include h
theorem jr {x : Cl K} : x ∈ kSet (K := K) C.p ↔ ∃ c, j c = x := by
  have := h.2.2.1
  have := IsAlgClosure.isAlgClosed ka (K := kb)
  refine ⟨fun ⟨n, a, b⟩ => rt j.toRingHom (Nat.one_lt_pow (by omega) h.1.one_lt) (IsAlgClosed.splits _) b, ?_⟩
  rintro ⟨c, rfl⟩
  let M := IntermediateField.adjoin ka {c}
  have : FiniteDimensional ka M := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral c)
  have : Finite M := Module.finite_of_finite ka
  have := Fintype.ofFinite M
  refine ⟨C.f * Module.finrank ka M, Nat.mul_pos (f_pos h) Module.finrank_pos, ?_⟩
  rw [← map_pow, pow_mul, ← h.2.1, ← Module.natCard_eq_pow_finrank, Nat.card_eq_fintype_card]
  exact congrArg (fun y : M => j y.1) (FiniteField.pow_card ⟨c, IntermediateField.mem_adjoin_simple_self ka c⟩)
theorem resid {s : ValuationSubring (Cl K)} (hs : s ≠ ⊤) : ∃ ρ : s →+* kb, ∀ (x : s) c, ρ x = c ↔ s.valuation (x - j c) < 1 := by
  obtain ⟨l, h1, h2⟩ := Nat.exists_infinite_primes (C.p + 1)
  have := Fact.mk h2
  have := Fact.mk h.1
  have := h.2.2.1
  have := cK h
  have := cp (p := C.p) (K := K)
  obtain ⟨r', hr', -⟩ := (FermatCoverSystems.pc_holds₂ C.p l (by omega) ka K h.2.2.2.1 ⟨⊥, ∅⟩ s inferInstance hs).1
  obtain ⟨r, hr⟩ := res (p := C.p) (l := l) (by omega) h.2.2.2.1 s hs
  choose ρ e using fun x => (jr h j).1 (show r x ∈ _ from (hr x _ (LabelledCurveModuli.mem_constants_of_mem_constantField (r' x).2)).2 (hr' x) ▸ LabelledCurveModuli.mem_constants_of_mem_constantField (r' x).2)
  refine ⟨⟨⟨⟨ρ, j.injective ?_⟩, fun a b => j.injective ?_⟩, j.injective ?_, fun a b => j.injective ?_⟩, fun x c => ?_⟩
  iterate 4 simp [e]
  rw [← hr _ _ ((jr h j).2 ⟨c, rfl⟩), ← e x]; exact j.injective.eq_iff.symm
omit j
theorem card (hc : 1 ≤ c) (hr : Module.finrank ka ka' = c) : Nat.card ka' = C.p ^ (C.f * c) := by
  have := Module.finite_of_finrank_pos (hr ▸ hc : 0 < Module.finrank ka ka')
  rw [Module.natCard_eq_pow_finrank (K := ka), hr, h.2.1, pow_mul]
theorem frobenius_fixed_iff_mem_range (hc : 1 ≤ c) (hq : Nat.card ka' = C.p ^ (C.f * c)) [Finite ka'] (J : ka' →+* Cl K) {x} : Fx C c x ↔ ∃ k, J k = x := by
  have := Fintype.ofFinite ka'
  rw [Fx, ← hq, Nat.card_eq_fintype_card]
  refine ⟨rt J Fintype.one_lt_card (by simpa using (FiniteField.isSplittingField_sub ka' ka').splits), ?_⟩
  rintro ⟨k, rfl⟩; rw [← map_pow, FiniteField.pow_card]
theorem tensorProduct_productMap_injective [FiniteDimensional ka ka'] (J : ka' →ₐ[ka] Cl K) (R : Subalgebra ka K) :
    Function.Injective (Algebra.TensorProduct.productMap J ((IsScalarTower.toAlgHom ka K (Cl K)).comp R.val)) := by
  have := h.2.2.1
  let pb := Field.powerBasisOfFiniteOfSeparable ka ka'
  have li := linearIndependent_pow (K := K) (J pb.gen)
  rw [PuncturedLineFrobeniusOrbits.natDegree_minpoly_eq_of_algClosed_in h.2.2.2.1.2.2 (pb.isIntegral_gen.map J), minpoly.algHom_eq J J.injective, pb.natDegree_minpoly] at li
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨a, rfl⟩ := TensorProduct.eq_repr_basis_left pb.basis x
  rw [Finsupp.sum_fintype _ _ (by simp)] at hx ⊢
  have := Fintype.linearIndependent_iff.1 li (fun i => (a i).1) (by simpa [Algebra.smul_def, mul_comm] using hx)
  exact Finset.sum_eq_zero fun i _ => by rw [show a i = 0 from Subtype.ext (this i), tmul_zero]
include j
theorem cut {S' : ValuationSubringSet K} {v : MvPolynomial (Fin C.m) ka} (hv : Cut C S' v) {V : ValuationSubring K} (hV : V ≠ ⊤) (ht : ∀ i, C.t i ∈ V) :
    V ∈ S' ↔ V.valuation (MvPolynomial.aeval C.t v) < 1 := by
  obtain ⟨s, hs, rfl⟩ := FunctionFieldLFunctionRoots₂.exists_valuationSubring_closure_above V hV
  obtain ⟨ρ, e⟩ := resid h j hs
  have hz : ValuationLiesOverPoint C s fun i => j (ρ ⟨_, ht i⟩) := ⟨hs, fun i => ⟨(jr h j).2 ⟨_, rfl⟩, (e ⟨_, ht i⟩ _).1 rfl⟩⟩
  rw [← aeval_eq_zero_iff_below_valuation_lt_one h hz]; exact (not_iff_not.1 (hv s _ hz)).symm
theorem nice0 {S' : ValuationSubringSet K} {v : MvPolynomial (Fin C.m) ka} (hS : S ⊆ S') (hf : S'.Finite) (hv : Cut C S' v) (a : Algebra.adjoin ka (Set.range C.t)) (ha : a.1 = MvPolynomial.aeval C.t v) :
    Nice ka _ a := by
  have hm : ∀ P : MvPolynomial (Fin C.m) ka, MvPolynomial.aeval C.t P ∈ Algebra.adjoin ka (Set.range C.t) := fun P => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨P, rfl⟩
  have h0 : a.1 ≠ 0 := fun e => by
    obtain ⟨V, h1, h2⟩ := (GoodPlacesInfinite.good_infinite h.2.2.2.1 (RingHom.id K) S' hf).nonempty
    exact h2 ((cut h j hv h1 (h.2.2.2.2.2.1 V fun e => h2 (hS e)).1).2 (by rw [← ha, e]; simp))
  have h0' : a ≠ 0 := fun e => h0 (congrArg _ e)
  refine ⟨h0', (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩), ?_⟩
  let R := Algebra.adjoin ka (Set.range C.t)
  have fr : ∀ x : K, ∃ b c : R, c.1 ≠ 0 ∧ x * c = b := fun x => by
    by_cases hx : x = 0
    · exact ⟨0, 1, by simp, by simp [hx]⟩
    obtain ⟨b, c, h1, h2⟩ := frac h x hx
    exact ⟨⟨_, hm b⟩, ⟨_, hm c⟩, h1, h2⟩
  have : IsFractionRing R K := IsFractionRing.of_field _ _ fun x => by
    obtain ⟨b, c, h1, h2⟩ := fr x
    exact ⟨b, c, (eq_div_iff h1).2 h2⟩
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors h0'
  have := IsLocalization.isDomain_localization hle
  let L := Localization.Away a
  let _ : Algebra L K := (IsLocalization.Away.lift a (g := algebraMap R K) (Ne.isUnit h0)).toAlgebra
  have : IsScalarTower R L K := .of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq a _ x).symm
  have : IsFractionRing L K := IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (.powers a) L K
  rw [isIntegrallyClosed_iff K]
  intro x hx
  by_contra hn
  let I : Ideal L := (LinearMap.range (Algebra.linearMap L K)).comap (LinearMap.toSpanSingleton L K x)
  obtain ⟨V, h1, h2⟩ := dom (algebraMap L K) (IsFractionRing.injective L K) I (by rw [Ideal.ne_top_iff_one]; simpa [I] using hn)
  have h3 : ∀ b c : R, x * c = b → V.valuation c.1 < 1 := fun b c e => by
    have := h2 (algebraMap R L c) ⟨algebraMap R L b, by simp [← IsScalarTower.algebraMap_apply, Algebra.smul_def, ← e, mul_comm]⟩
    rwa [← IsScalarTower.algebraMap_apply] at this
  have h4 : ∀ y : K, y ≠ 0 → y⁻¹ ∈ V → ¬ V.valuation y < 1 := fun y y0 e => by
    rwa [← V.valuation_le_one_iff, map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 y0), ← not_lt] at e
  have hV : V ≠ ⊤ := by
    rintro rfl
    obtain ⟨b, c, e1, e2⟩ := fr x
    exact h4 _ e1 trivial (h3 _ _ e2)
  have h5 : V ∉ S := fun e => h4 _ h0 (by
      convert h1 (IsLocalization.Away.invSelf a)
      refine inv_eq_of_mul_eq_one_right ?_
      rw [show a.1 = algebraMap L K (algebraMap R L a) from IsScalarTower.algebraMap_apply R L K a, ← map_mul, IsLocalization.Away.mul_invSelf, map_one])
    (ha ▸ (cut h j hv hV fun i => by
      have := h1 (algebraMap R L ⟨_, Algebra.subset_adjoin ⟨i, rfl⟩⟩)
      rwa [← IsScalarTower.algebraMap_apply] at this).1 (hS e))
  obtain ⟨b, hb, c, hc, e1, e2⟩ := (h.2.2.2.2.2.1 V h5).2 x
    (ValConjDet.mem_of_int _ V le_rfl (hx.map_of_comp_eq ((algebraMap L K).codRestrict V.toSubring h1) (RingHom.id K) rfl))
  exact (h3 ⟨b, hb⟩ ⟨c, hc⟩ e2).ne e1
end PadicSections.G.FunctionFieldLanglands.CoordinateFunction
