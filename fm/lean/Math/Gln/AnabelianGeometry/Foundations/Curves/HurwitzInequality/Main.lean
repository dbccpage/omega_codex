import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.Statement
import Gln.AnabelianGeometry.Foundations.Curves.HurwitzInequality.CoordinateBound
import Gln.AnabelianGeometry.Foundations.Curves.FunctionDegree.EffectiveDivisors
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.PoleDegree
import Gln.AnabelianGeometry.Foundations.Curves.Curves.RiemannRoch.Main02
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.RiemannRochBound
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PrincipalDegreeZero
import Gln.AnabelianGeometry.Foundations.Curves.Curves.WeilDifferentials.RiemannRoch

noncomputable section

namespace PadicSections
namespace G

open B

theorem finrank_adjoin_simple_tower {k F E : Type} [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
    [Algebra k E] [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank (IntermediateField.adjoin k {x}) F * Module.finrank F E := by
  let K := IntermediateField.adjoin k {x}
  let f : F →ₐ[k] E := IsScalarTower.toAlgHom k F E
  have hK : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  let i : K ≃+* IntermediateField.adjoin k {algebraMap F E x} :=
    ((IntermediateField.equivMap K f).trans (IntermediateField.equivOfEq hK)).toRingEquiv
  have h1 : Module.finrank K E = Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E :=
    Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl E) (by ext a; rfl)
  rw [← h1, ← Module.finrank_mul_finrank K F E]

theorem hurwitzGenusInequality_holds : HurwitzGenusInequality := by
  intro k F E _ _ _ _ _ _ _ _ hF hE hfin hsep gF gE hgF hgE
  classical
  have := hfin
  have := hsep
  obtain ⟨⟨gF', hgF'⟩, huF, hdF, -, -, -, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨⟨gE', hgE'⟩, huE, hdE, -, -, -, -⟩ := PadicSections.V.CBaseT_base k E hE
  have eF : gF = gF' := isGenus_unique₇ hgF hgF'
  have eE : gE = gE' := isGenus_unique₇ hgE hgE'
  subst eF eE
  obtain ⟨x, hxt, -⟩ := hF.2.1
  have hx0 : x ≠ 0 := by rintro rfl; exact hxt isAlgebraic_zero
  have hxEt : Transcendental k (algebraMap F E x) :=
    (transcendental_algebraMap_iff (algebraMap F E).injective).2 hxt
  obtain ⟨⟨Dx, hDx⟩, hPF⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k F hF x hxt
  obtain ⟨⟨DxE, isAddHaarMeasureExtensionField⟩, hPE⟩ := PadicSections.K.poleDegreeEqFieldDegree_holds k E hE _ hxEt
  obtain ⟨hfdF, hdF'⟩ := hPF Dx hDx
  obtain ⟨-, hdE'⟩ := hPE DxE isAddHaarMeasureExtensionField
  have hDdeg : (DivisorPolePart Dx).deg = (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ) :=
    hdF'.symm
  have hDEdeg : (DivisorPolePart DxE).deg =
      (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ) * Module.finrank F E := by
    rw [← Nat.cast_mul, ← finrank_adjoin_simple_tower x]; exact hdE'.symm
  have ha : 0 < Module.finrank (IntermediateField.adjoin k {x}) F := Module.finrank_pos
  obtain ⟨n, bs, A, Dd, hn, hDd, h2A, hA⟩ := exists_divisors_bound_integral_coords hdF huF (E := E)
  subst hn
  have hsumA : ∑ i, (A i).deg ≤ 0 := by
    have h0 : Dd.deg = 0 := PadicSections.V.principalDegreeZeroOfBaseFacts_holds PadicSections.V.CBaseT_base PadicSections.K.riemannRoch_by_repartitions k F hF Dd hDd
    have hle : ((2 : ℤ) • ∑ i, A i).deg ≤ Dd.deg := UltralimitFunctionField.divisor_deg_mono₂ fun P => by
      rw [Finsupp.smul_apply, Finsupp.finsetSum_apply, smul_eq_mul]; exact h2A P
    rw [UltralimitFunctionField.divisor_deg_zsmul₇, h0] at hle
    have hs : (∑ i, A i).deg = ∑ i, (A i).deg := map_sum (degHom k F) A Finset.univ
    rw [hs] at hle
    linarith
  set a : ℕ := Module.finrank (IntermediateField.adjoin k {x}) F with ha_def
  set m : ℕ := (∑ i, ((A i).deg).natAbs) + 2 * gF' + 1 with hm
  have hAi : ∀ i, |(A i).deg| ≤ (∑ j, ((A j).deg).natAbs : ℕ) := fun i => by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast Finset.single_le_sum (f := fun j => ((A j).deg).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have : ∀ i, FiniteDimensional k (LSp ((m : ℤ) • DivisorPolePart Dx + A i)) := fun i =>
    (hgF'.1 _).1
  have : FiniteDimensional k (LSp ((m : ℤ) • DivisorPolePart DxE)) := (hgE'.1 _).1
  have hcount := finrank_le_sum_finrank_of_repr_mem bs (LSp ((m : ℤ) • DivisorPolePart DxE))
    (fun i => LSp ((m : ℤ) • DivisorPolePart Dx + A i)) fun i z hz ht =>
      (mem_riemannRochSpace_iff₂ _ _).2 (coordinate_mem_riemannRoch_bound hdF huF hdE huE bs A hA hx0 hDx isAddHaarMeasureExtensionField m i z
        ((mem_riemannRochSpace_iff₂ _ _).1 hz) ht)
  have hlow := (hgE'.1 ((m : ℤ) • DivisorPolePart DxE)).2
  rw [UltralimitFunctionField.divisor_deg_zsmul₇, hDEdeg] at hlow
  have hup : ∀ i, (Module.finrank k (LSp ((m : ℤ) • DivisorPolePart Dx + A i)) : ℤ) ≤
      (m : ℤ) * a + (A i).deg + 1 - gF' := fun i => by
    have hdeg : ((m : ℤ) • DivisorPolePart Dx + A i).deg = (m : ℤ) * a + (A i).deg := by
      rw [PadicSections.V.CPMove_deg_add, UltralimitFunctionField.divisor_deg_zsmul₇, hDdeg]
    have := PadicSections.O.riemannRochLargeDegree_of_canonicalDivisor PadicSections.V.CBaseT_base PadicSections.V.riemannRoch_form_divisor k F hF gF' hgF' _ (by
      rw [hdeg]
      have h1 : (m : ℤ) ≤ (m : ℤ) * a := by
        have : (1 : ℤ) ≤ a := by exact_mod_cast ha
        nlinarith
      have h2 := hAi i
      have h3 := neg_abs_le ((A i).deg)
      have hmZ : (m : ℤ) = ((∑ j, ((A j).deg).natAbs : ℕ) : ℤ) + 2 * gF' + 1 := by
        simp only [hm, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith)
    rwa [hdeg] at this
  have hcountZ : (Module.finrank k (LSp ((m : ℤ) • DivisorPolePart DxE)) : ℤ) ≤
      ∑ i, (Module.finrank k (LSp ((m : ℤ) • DivisorPolePart Dx + A i)) : ℤ) := by
    exact_mod_cast hcount
  have hsum : ∑ i : Fin (Module.finrank F E), ((m : ℤ) * a + (A i).deg + 1 - gF') =
      (Module.finrank F E : ℤ) * ((m : ℤ) * a + 1 - gF') + ∑ i, (A i).deg := by
    have : ∀ i : Fin (Module.finrank F E), ((m : ℤ) * a + (A i).deg + 1 - gF') = ((m : ℤ) * a + 1 - gF') + (A i).deg :=
      fun i => by ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hall := (hcountZ.trans (Finset.sum_le_sum fun i _ => hup i))
  rw [hsum] at hall
  nlinarith [hlow, hall, hsumA]

end G
end PadicSections
