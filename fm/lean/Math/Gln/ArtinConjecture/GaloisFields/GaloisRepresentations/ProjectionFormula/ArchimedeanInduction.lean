import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.ProjectionFormula.InfinitePlaces

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open NumberField
open ArtinGalois.Aut (orient)
open ArtinGalois.Par
open AutomorphicRepresentationsGL (restrictRealParameterToComplex weilInductionComplexReal)
open scoped Classical

noncomputable section
namespace ArtinGaloisProofs.WeilDeligneProjectionFormula

theorem re_eq {F : Type} [Field F] [NumberField F] (φ : Fam F) {a b : InfinitePlace F} (h : a = b) (ha : a.IsReal) (hb : b.IsReal) :
    φ.re a ha = φ.re b hb := by subst h; rfl
theorem co_eq {F : Type} [Field F] [NumberField F] (φ : Fam F) {a b : InfinitePlace F} (h : a = b) (ha : a.IsComplex)
    (hb : b.IsComplex) : φ.co a ha = φ.co b hb := by subst h; rfl

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem real_up {v : InfinitePlace F} {u : InfinitePlace K} (h : u.comap (algebraMap F K) = v) (hu : u.IsReal) :
    v.IsReal := h ▸ hu.comap _

theorem cplx_up {v : InfinitePlace F} {u : InfinitePlace K} (h : u.comap (algebraMap F K) = v) (hv : v.IsComplex) :
    u.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 fun hu =>
  InfinitePlace.not_isReal_iff_isComplex.2 hv (real_up h hu)

theorem tensor_real_sum {ι : Type} (s : Finset ι) (P : Multiset (SymmetricPowerDeduction.RI × ℝ)) (f : ι → Multiset (SymmetricPowerDeduction.RI × ℝ)) :
    tensorReal P (∑ i ∈ s, f i) = ∑ i ∈ s, tensorReal P (f i) :=
  map_sum (⟨⟨tensorReal P, real_tensor_parameter_zero_right P⟩, real_tensor_parameter_add_right P⟩ : Multiset (SymmetricPowerDeduction.RI × ℝ) →+ Multiset (SymmetricPowerDeduction.RI × ℝ)) f s

theorem tensor_complex_sum {ι : Type} (s : Finset ι) (P : Multiset (ℤ × ℂ)) (f : ι → Multiset (ℤ × ℂ)) :
    tensorComplex P (∑ i ∈ s, f i) = ∑ i ∈ s, tensorComplex P (f i) :=
  map_sum (⟨⟨tensorComplex P, tensor_complex_zero P⟩, complex_tensor_parameter_add_right P⟩ : Multiset (ℤ × ℂ) →+ Multiset (ℤ × ℂ)) f s

theorem weilInductionComplexReal_sum {ι : Type} (s : Finset ι) (f : ι → Multiset (ℤ × ℂ)) : weilInductionComplexReal (∑ i ∈ s, f i) = ∑ i ∈ s, weilInductionComplexReal (f i) :=
  map_sum (⟨⟨weilInductionComplexReal, Multiset.zero_bind _⟩, weilInductionComplexReal_add⟩ : Multiset (ℤ × ℂ) →+ Multiset (SymmetricPowerDeduction.RI × ℝ)) f s

theorem or_sum {ι : Type} (v : InfinitePlace F) (w : InfinitePlace K) (s : Finset ι) (f : ι → Multiset (ℤ × ℂ)) :
    orient v w (∑ i ∈ s, f i) = ∑ i ∈ s, orient v w (f i) :=
  map_sum (⟨⟨orient v w, or_zero v w⟩, or_add v w⟩ : Multiset (ℤ × ℂ) →+ Multiset (ℤ × ℂ)) f s

theorem proj_re {φ η θ : Fam F} {φ' ψ' η' : Fam K} (hR : Res φ φ') (hT : IsTensorFamily₃ φ' ψ' η') (hI : Ind ψ' θ) (hU : IsTensorFamily₃ φ θ η)
    (v : InfinitePlace F) (hv : v.IsReal) :
    η.re v hv = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      if h : w.1.IsReal then η'.re w.1 h else weilInductionComplexReal (η'.co w.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)) := by
  obtain ⟨-, -, r1, r2, r3⟩ := hR
  rw [hU.2.1 v hv, hI.2.1 v hv, tensor_real_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw' : (w.1.comap (algebraMap F K)).IsReal := by rw [w.2]; exact hv
  split_ifs with h
  · rw [hT.2.1 w.1 h, r1 w.1 h hw', re_eq φ w.2 hw' hv]
  · rw [projection_formula_real_place, hT.2.2 w.1 _, r2 w.1 _ hw', re_eq φ w.2 hw' hv]

theorem proj_co {φ η θ : Fam F} {φ' ψ' η' : Fam K} (hR : Res φ φ') (hT : IsTensorFamily₃ φ' ψ' η') (hI : Ind ψ' θ) (hU : IsTensorFamily₃ φ θ η)
    (v : InfinitePlace F) (hv : v.IsComplex) :
    η.co v hv = ∑ w : {w : InfinitePlace K // w.comap (algebraMap F K) = v},
      if h : w.1.IsComplex then orient v w.1 (η'.co w.1 h) else 0 := by
  obtain ⟨-, -, r1, r2, r3⟩ := hR
  rw [hU.2.2 v hv, hI.2.2 v hv, tensor_complex_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw' : (w.1.comap (algebraMap F K)).IsComplex := by rw [w.2]; exact hv
  rw [dif_pos (cplx_up w.2 hv), dif_pos (cplx_up w.2 hv), hT.2.2 w.1 _, r3 w.1 _ hw', orient_complex_tensor_parameter, co_eq φ w.2 hw' hv, w.2, or_or]

end

section
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Field M] [NumberField M]
  [Algebra F K] [Algebra K M] [Algebra F M] [IsScalarTower F K M]

theorem comap_two (x : InfinitePlace M) :
    (x.comap (algebraMap K M)).comap (algebraMap F K) = x.comap (algebraMap F M) := by
  rw [IsScalarTower.algebraMap_eq F K M]; rfl

theorem res_re {φ : Fam F} {ψ : Fam K} {η : Fam M} (h0 : Res φ ψ) (h1 : Res ψ η) (x : InfinitePlace M)
    (hx : x.IsReal) (hv : (x.comap (algebraMap F M)).IsReal) : η.re x hx = φ.re (x.comap (algebraMap F M)) hv := by
  obtain ⟨-, -, a1, -, -⟩ := h0
  obtain ⟨-, -, b1, -, -⟩ := h1
  have hu := hx.comap (algebraMap K M)
  rw [b1 x hx hu, a1 _ hu (hu.comap _)]
  exact re_eq φ (comap_two x) _ _

theorem res_rc {φ : Fam F} {ψ : Fam K} {η : Fam M} (h0 : Res φ ψ) (h1 : Res ψ η) (x : InfinitePlace M)
    (hx : x.IsComplex) (hv : (x.comap (algebraMap F M)).IsReal) :
    η.co x hx = restrictRealParameterToComplex (φ.re (x.comap (algebraMap F M)) hv) := by
  obtain ⟨-, -, a1, a2, -⟩ := h0
  obtain ⟨-, -, -, b2, b3⟩ := h1
  have hv' : ((x.comap (algebraMap K M)).comap (algebraMap F K)).IsReal := by rw [comap_two]; exact hv
  rcases InfinitePlace.isReal_or_isComplex (x.comap (algebraMap K M)) with hu | hu
  · rw [b2 x hx hu, a1 _ hu hv', re_eq φ (comap_two x) hv' hv]
  · rw [b3 x hx hu, a2 _ hu hv', or_res, re_eq φ (comap_two x) hv' hv]

theorem res_cc {φ : Fam F} {ψ : Fam K} {η : Fam M} (h0 : Res φ ψ) (h1 : Res ψ η) (x : InfinitePlace M)
    (hx : x.IsComplex) (hv : (x.comap (algebraMap F M)).IsComplex) :
    η.co x hx = orient (x.comap (algebraMap F M)) x (φ.co (x.comap (algebraMap F M)) hv) := by
  obtain ⟨-, -, -, -, a3⟩ := h0
  obtain ⟨-, -, -, -, b3⟩ := h1
  have hv' : ((x.comap (algebraMap K M)).comap (algebraMap F K)).IsComplex := by rw [comap_two]; exact hv
  have hu : (x.comap (algebraMap K M)).IsComplex := cplx_up rfl hv'
  rw [b3 x hx hu, a3 _ hu hv', co_eq φ (comap_two x) hv' hv, comap_two, or_trans (comap_two x) rfl hv]

def fibInf (v : InfinitePlace F) :
    (Σ u : {u : InfinitePlace K // u.comap (algebraMap F K) = v}, {x : InfinitePlace M // x.comap (algebraMap K M) = u.1}) ≃
      {x : InfinitePlace M // x.comap (algebraMap F M) = v} where
  toFun p := ⟨p.2.1, by rw [← comap_two (K := K) p.2.1, p.2.2, p.1.2]⟩
  invFun x := ⟨⟨x.1.comap (algebraMap K M), (comap_two x.1).trans x.2⟩, x.1, rfl⟩
  left_inv := by rintro ⟨⟨u, hu⟩, x, hx⟩; cases hx; rfl
  right_inv x := rfl

theorem ind_re {φ : Fam F} {ψ : Fam K} {η : Fam M} (h1 : Ind η ψ) (h0 : Ind ψ φ) (v : InfinitePlace F) (hv : v.IsReal) :
    φ.re v hv = ∑ x : {x : InfinitePlace M // x.comap (algebraMap F M) = v},
      if h : x.1.IsReal then η.re x.1 h else weilInductionComplexReal (η.co x.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)) := by
  rw [h0.2.1 v hv]
  refine Eq.trans ?_ ((fibInf (K := K) v).sum_comp fun x : {x : InfinitePlace M // x.comap (algebraMap F M) = v} =>
    if h : x.1.IsReal then η.re x.1 h else weilInductionComplexReal (η.co x.1 (InfinitePlace.not_isReal_iff_isComplex.1 h)))
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs with hu
  · exact h1.2.1 u.1 hu
  · rw [h1.2.2 u.1 _, weilInductionComplexReal_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hx : x.1.IsComplex := cplx_up x.2 (InfinitePlace.not_isReal_iff_isComplex.1 hu)
    rw [dif_pos hx, or_ind]
    exact Eq.symm (dif_neg (show ¬ ((fibInf (K := K) v) ⟨u, x⟩).1.IsReal from InfinitePlace.not_isReal_iff_isComplex.2 hx))

theorem ind_co {φ : Fam F} {ψ : Fam K} {η : Fam M} (h1 : Ind η ψ) (h0 : Ind ψ φ) (v : InfinitePlace F) (hv : v.IsComplex) :
    φ.co v hv = ∑ x : {x : InfinitePlace M // x.comap (algebraMap F M) = v},
      if h : x.1.IsComplex then orient v x.1 (η.co x.1 h) else 0 := by
  rw [h0.2.2 v hv]
  refine Eq.trans ?_ ((fibInf (K := K) v).sum_comp fun x : {x : InfinitePlace M // x.comap (algebraMap F M) = v} =>
    if h : x.1.IsComplex then orient v x.1 (η.co x.1 h) else 0)
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu : u.1.IsComplex := cplx_up u.2 hv
  rw [dif_pos hu, h1.2.2 u.1 hu, or_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : x.1.IsComplex := cplx_up x.2 hu
  rw [dif_pos hx]
  refine Eq.trans ?_ (dif_pos (show ((fibInf (K := K) v) ⟨u, x⟩).1.IsComplex from hx)).symm
  conv_lhs => rw [← or_or v x.1 (η.co x.1 hx)]
  rw [← or_trans u.2 x.2 hv, or_or, or_or]
  rfl

end
end ArtinGaloisProofs.WeilDeligneProjectionFormula
end
