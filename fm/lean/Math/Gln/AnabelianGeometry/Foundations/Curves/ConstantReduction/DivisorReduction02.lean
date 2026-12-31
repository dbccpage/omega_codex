import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main02
import Gln.AnabelianGeometry.Foundations.Curves.DivisorSpecialisation.Statement
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Specialization.FunctionFieldFinite
noncomputable section
open Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
namespace DivisorConstantReduction
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {K L : Type} [Field K] [Field L] [Algebra K L]
theorem div_uniq [IsAlgClosed K] (hL : IsFunField K L) {f : L} {D D' : HDiv K L} (h : IsDivOf K L f D) (h' : IsDivOf K L f D') :
    D = D' := by
  ext R
  obtain ⟨π, hπ⟩ := (PadicSections.V.CBaseT_base K L hL).2.1 R
  exact PadicSections.G.Mv.valuation_uniformizer_zpow_injective₂ R hπ ((h R π hπ).symm.trans (h' R π hπ))
theorem div_mul {f g : L} {D E : HDiv K L} (h : IsDivOf K L f D) (h' : IsDivOf K L g E) : IsDivOf K L (f * g) (D + E) := by
  intro V t ht
  rw [map_mul, h V t ht, h' V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]
theorem div_inv {f : L} {D : HDiv K L} (h : IsDivOf K L f D) : IsDivOf K L f⁻¹ (-D) := by
  intro V t ht
  rw [map_inv₀, h V t ht, Finsupp.neg_apply, zpow_neg]
theorem div_const {c : K} (hc : c ≠ 0) : IsDivOf K L (algebraMap K L c) 0 := by
  intro V t ht
  rw [Finsupp.zero_apply, zpow_zero, CompositePlace.cunit V.1 V.2.1 hc]
end DivisorConstantReduction

namespace DivisorConstantReduction
theorem scale {k K F : Type} [Field k] [Field K] [Field F] [Algebra k K] [Algebra k F] (V : ValuationSubring K)
    (hU : ∀ c : k, algebraMap k K c ∈ V) (hres : ∀ a ∈ V, ∃ c : k, V.valuation (a - algebraMap k K c) < 1)
    {n : ℕ} (w : Fin n → F) (hw : LinearIndependent k w) (A : Fin n → K) (hA : ∃ p, A p ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ (A' : Fin n → K) (v : Fin n → k), (∀ p, A p = c * A' p) ∧
      (∀ p, V.valuation (A' p - algebraMap k K (v p)) < 1) ∧ ∑ p, v p • w p ≠ 0 := by
  obtain ⟨p1, hp1⟩ := hA
  obtain ⟨p0, -, hp0⟩ := Finset.exists_max_image Finset.univ (fun p => V.valuation (A p)) ⟨p1, Finset.mem_univ _⟩
  have hc : A p0 ≠ 0 := by
    intro h0
    have := hp0 p1 (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this; exact hp1 this
  have hvc : V.valuation (A p0) ≠ 0 := by rw [Ne, Valuation.zero_iff]; exact hc
  have hmem : ∀ p, A p / A p0 ∈ V := fun p => by
    rw [← V.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ (hp0 p (Finset.mem_univ _)) zero_le
  refine ⟨A p0, hc, fun p => A p / A p0, fun p => ResidueRingHomRoots.rs V hres ⟨_, hmem p⟩, fun p => by field_simp,
    fun p => ResidueRingHomRoots.valuation_sub_rs_lt_one V hres ⟨_, hmem p⟩, ?_⟩
  intro h0
  have h1 := Fintype.linearIndependent_iff.1 hw _ h0 p0
  have h2 : ResidueRingHomRoots.rs V hres ⟨_, hmem p0⟩ = 1 := ResidueRingHomRoots.rs_eq_of_valuation_lt_one V hU hres (by
    show V.valuation (A p0 / A p0 - algebraMap k K 1) < 1
    rw [div_self hc, map_one, sub_self, map_zero]; exact zero_lt_one)
  rw [h2] at h1; exact one_ne_zero h1
end DivisorConstantReduction

namespace DivisorConstantReduction
open PadicSections.B
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L]
theorem frac_rep (hF : IsFunField k F) (hE : PadicSections.V.IsConstantFieldExtension k F K L)
    (hc : ∀ c, algebraMap F L (algebraMap k F c) = algebraMap K L (algebraMap k K c)) (g : L) :
    ∃ (n1 : ℕ) (w1 : Fin n1 → F) (A1 : Fin n1 → K) (n2 : ℕ) (w2 : Fin n2 → F) (A2 : Fin n2 → K),
      LinearIndependent k w1 ∧ LinearIndependent k w2 ∧ (∑ p, A2 p • algebraMap F L (w2 p)) ≠ 0 ∧
      g * (∑ p, A2 p • algebraMap F L (w2 p)) = ∑ p, A1 p • algebraMap F L (w1 p) := by
  classical
  obtain ⟨x, hx, -⟩ := hF.2.1
  obtain ⟨-, hfd⟩ := PadicSections.G.HR.of_transc hF hx
  obtain ⟨d, b⟩ : Σ d, Module.Basis (Fin d) k⟮x⟯ F := ⟨_, Module.finBasis k⟮x⟯ F⟩
  obtain ⟨bu, hbu⟩ : ∃ bu : Module.Basis (Fin d) K⟮algebraMap F L x⟯ L, ∀ i, bu i = algebraMap F L (b i) :=
    ⟨BasisBaseChange.bup hc hE x hx b, BasisBaseChange.basisBaseChange_apply hc hE x hx b⟩
  have hu : Transcendental K (algebraMap F L x) := PadicSections.G.ConstantExtensionFunctionField₂.trans_map hE x hx
  choose r s hs hrs using fun i => BasisBaseChange.rep hu (bu.repr g i).2
  set S := ∏ j, s j
  set R := fun i => r i * ∏ j ∈ Finset.univ.erase i, s j
  have hS : aeval (algebraMap F L x) S ≠ 0 := fun h => hu ⟨S, Finset.prod_ne_zero_iff.2 fun j _ => hs j, h⟩
  have hgS : g * aeval (algebraMap F L x) S = ∑ i, aeval (algebraMap F L x) (R i) * algebraMap F L (b i) := by
    conv_lhs => rw [← bu.sum_repr g]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hbu i, Algebra.smul_def, IntermediateField.algebraMap_apply]
    simp only [S, R, ← Finset.mul_prod_erase Finset.univ s (Finset.mem_univ i), map_mul, ← hrs i]
    ring
  set N := max (Finset.univ.sup fun i => (R i).natDegree) S.natDegree + 1
  have hN : ∀ i, (R i).natDegree < N := fun i => Nat.lt_succ_of_le (le_max_of_le_left
    (Finset.le_sup (f := fun i => (R i).natDegree) (Finset.mem_univ i)))
  have hNS : S.natDegree < N := Nat.lt_succ_of_le (le_max_right _ _)
  let e1 := (Fintype.equivFin (Fin d × Fin N)).symm
  refine ⟨_, fun p => x ^ ((e1 p).2 : ℕ) * b (e1 p).1, fun p => (R (e1 p).1).coeff (e1 p).2, N, fun j => x ^ (j : ℕ),
    fun j => S.coeff j, ?_, PadicSections.G.ConstantExtensionFunctionField₂.linearIndependent_pow_of_transcendental₁₄ x hx N, ?_, ?_⟩
  · exact (BasisBaseChange.linearIndependent_pow_mul_basis x hx b N).comp _ e1.injective
  · have e : ∑ p : Fin N, S.coeff p • algebraMap F L (x ^ (p : ℕ)) = aeval (algebraMap F L x) S := by
      rw [aeval_eq_sum_range' hNS, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_pow, Algebra.smul_def]
    rw [e]; exact hS
  · have e : ∑ p : Fin N, S.coeff p • algebraMap F L (x ^ (p : ℕ)) = aeval (algebraMap F L x) S := by
      rw [aeval_eq_sum_range' hNS, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_pow, Algebra.smul_def]
    rw [e, hgS, Equiv.sum_comp e1 (fun p => (R p.1).coeff p.2 • algebraMap F L (x ^ (p.2 : ℕ) * b p.1)), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_eq_sum_range' (hN i), Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Algebra.smul_def, Algebra.smul_def]; ring
end DivisorConstantReduction

namespace DivisorConstantReduction
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
open Classical
theorem sum_sup {K L : Type} [Field K] [Field L] [Algebra K L] (E : HDiv K L) (S : Finset (HPlace K L)) (hS : E.support ⊆ S)
    (p : HPlace K L → Prop) : ∑ R ∈ E.support.filter p, E R = ∑ R ∈ S.filter p, E R :=
  Finset.sum_subset (Finset.filter_subset_filter _ hS) fun R hR hR' => by
    by_contra h0
    exact hR' (Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h0, (Finset.mem_filter.1 hR).2⟩)
variable {k F K L : Type} [Field k] [Field F] [Field K] [Field L] [Algebra k F] [Algebra k K] [Algebra K L] [Algebra F L]
theorem red_one (hk : IsAlgClosed k) (hK : IsAlgClosed K) (hF : IsFunField k F) (hL : IsFunField K L) (hE : PadicSections.V.IsConstantFieldExtension k F K L)
    (hc : ∀ c, algebraMap F L (algebraMap k F c) = algebraMap K L (algebraMap k K c)) (V : ValuationSubring K) (hV : V ≠ ⊤)
    (hU : ∀ c : k, algebraMap k K c ∈ V) (hres : ∀ a ∈ V, ∃ c : k, V.valuation (a - algebraMap k K c) < 1)
    {n : ℕ} (w : Fin n → F) (hw : LinearIndependent k w) (A : Fin n → K) (hx : ∑ p, A p • algebraMap F L (w p) ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ (x' : L) (Dx : HDiv K L) (xb : F) (Dxb : HDiv k F), ∑ p, A p • algebraMap F L (w p) = algebraMap K L c * x' ∧
      IsPrincipalDivisorOf x' Dx ∧ IsPrincipalDivisorOf xb Dxb ∧ IsDivisorReduction₂ V Dx Dxb := by
  have hA : ∃ p, A p ≠ 0 := by
    by_contra h; push Not at h; apply hx; exact Finset.sum_eq_zero fun p _ => by rw [h p, zero_smul]
  obtain ⟨c, hc0, A', v, hAc, hav, hxb⟩ := scale V hU hres w hw A hA
  have he : ∑ p, A p • algebraMap F L (w p) = algebraMap K L c * ∑ p, A' p • algebraMap F L (w p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [hAc p, Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  have hx' : ∑ p, A' p • algebraMap F L (w p) ≠ 0 := fun h0 => hx (by rw [he, h0, mul_zero])
  obtain ⟨Dx, hDx⟩ := (PadicSections.V.CBaseT_base K L hL).2.2.1 _ hx'
  obtain ⟨Dxb, hDxb⟩ := (PadicSections.V.CBaseT_base k F hF).2.2.1 _ hxb
  exact ⟨c, hc0, _, Dx, _, Dxb, he, ⟨hx', hDx⟩, ⟨hxb, hDxb⟩,
    (constantReductionOfDivisors_holds k K F L hk hK hF hL hE hc V hV hU hres).2 n A' v w Dx Dxb hav ⟨hx', hDx⟩ ⟨hxb, hDxb⟩⟩
end DivisorConstantReduction
open PadicSections.B Classical in
theorem divisor_reduction_holds : DivisorOfReduction := by
  intro k F K L _ _ _ _ _ _ _ _ hHy V hOk g D hD
  obtain ⟨hk, hK, hF, hL, hE, hc, -, -⟩ := hHy
  obtain ⟨hV, hU, hres⟩ := hOk
  obtain ⟨n1, w1, A1, n2, w2, A2, hw1, hw2, hy0, hgy⟩ := DivisorConstantReduction.frac_rep hF hE hc g
  have hx0 : ∑ p, A1 p • algebraMap F L (w1 p) ≠ 0 := by rw [← hgy]; exact mul_ne_zero hD.1 hy0
  obtain ⟨c1, hc1, x', Dx, xb, Dxb, hxe, hDx, hDxb, hRx⟩ := DivisorConstantReduction.red_one hk hK hF hL hE hc V hV hU hres w1 hw1 A1 hx0
  obtain ⟨c2, hc2, y', Dy, yb, Dyb, hye, hDy, hDyb, hRy⟩ := DivisorConstantReduction.red_one hk hK hF hL hE hc V hV hU hres w2 hw2 A2 hy0
  refine ⟨xb * yb⁻¹, Dxb + -Dyb, ⟨mul_ne_zero hDxb.1 (inv_ne_zero hDyb.1), DivisorConstantReduction.div_mul hDxb.2 (DivisorConstantReduction.div_inv hDyb.2)⟩, ?_⟩
  have hc2' : algebraMap K L c2 ≠ 0 := (_root_.map_ne_zero _).2 hc2
  have hg : g = algebraMap K L (c1 * c2⁻¹) * (x' * y'⁻¹) := by
    rw [hxe, hye] at hgy
    have hy' : y' ≠ 0 := hDy.1
    rw [map_mul, map_inv₀]
    field_simp
    linear_combination hgy
  have hDg : IsDivOf K L g (Dx + -Dy) := by
    have := DivisorConstantReduction.div_mul (DivisorConstantReduction.div_const (L := L) (mul_ne_zero hc1 (inv_ne_zero hc2))) (DivisorConstantReduction.div_mul hDx.2 (DivisorConstantReduction.div_inv hDy.2))
    rw [zero_add] at this; rw [hg]; exact this
  have hDe : D = Dx + -Dy := @DivisorConstantReduction.div_uniq K L _ _ _ hK hL _ _ _ hD.2 hDg
  intro P
  rw [hDe, Finsupp.add_apply, Finsupp.neg_apply, hRx P, hRy P]
  have hsub : (Dx + -Dy).support ⊆ Dx.support ∪ Dy.support := by
    intro R hR; rw [Finsupp.mem_support_iff] at hR
    by_contra h; simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at h
    apply hR; rw [Finsupp.add_apply, Finsupp.neg_apply, h.1, h.2, neg_zero, add_zero]
  rw [DivisorConstantReduction.sum_sup Dx (Dx.support ∪ Dy.support) Finset.subset_union_left, DivisorConstantReduction.sum_sup Dy (Dx.support ∪ Dy.support)
    Finset.subset_union_right, DivisorConstantReduction.sum_sup (Dx + -Dy) _ hsub, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun R _ => ?_
  rw [Finsupp.add_apply, Finsupp.neg_apply]
end PadicSections.G.LocalCurveModels
