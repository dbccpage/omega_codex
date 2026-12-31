import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TwoTwists
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar InfinitePlace
def shT {ι : Type} [Fintype ι] (a : ι → ℤ) (t : ι → ℝ) (X : ι → Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) :=
  ∑ i, (X i).map fun x => (x.1 + 2 * a i, x.2 + t i * Complex.I)
theorem yv_add_snd (x : ℤ × ℂ) (u : ℂ) : yv (x.1, x.2 + u) = yv x + u := by
  simp only [yv]; ring
section sep
variable {ι : Type} [Fintype ι]
theorem map_shiftedParameters_eq_sum {a : ι → ℤ} {t : ι → ℝ} {c : ι → ℝ} {f : ℤ × ℂ → ℂ} (Z : ι → Multiset (ℤ × ℂ))
    (hZ : ∀ j, ∀ x ∈ Z j, yv (x.1 + 2 * a j, x.2) = f x + c j) :
    (shT a t Z).map yv = ∑ j, (Z j).map fun x => f x + ((c j : ℂ) + t j * Complex.I) := by
  simp only [shT]
  rw [← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.coe_mapAddMonoidHom, Multiset.map_map]
  refine Multiset.map_congr rfl fun x hx => ?_
  simp only [Function.comp]
  rw [yv_add_snd (x.1 + 2 * a j, x.2), hZ j x hx]; ring
theorem helperT {X Y : ι → Multiset (ℤ × ℂ)} (a : ι → ℤ) (t : ι → ℝ) (c : ι → ℝ) (f : ℤ × ℂ → ℂ) (R : ℝ)
    (hyv : ∀ j x, x ∈ X j ∨ x ∈ Y j → yv (x.1 + 2 * a j, x.2) = f x + c j)
    (hR : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(f x).re| < R) (hc : ∀ i j, i ≠ j → 2 * R ≤ |c i - c j|)
    (H : (shT a t X).map yv = (shT a t Y).map yv) (i : ι) : (X i).map f = (Y i).map f := by
  rw [map_shiftedParameters_eq_sum X fun j x hx => hyv j x (.inl hx), map_shiftedParameters_eq_sum Y fun j x hx => hyv j x (.inr hx)] at H
  have w : ∀ Z : ι → Multiset (ℤ × ℂ), (∀ j x, x ∈ Z j → x ∈ X j ∨ x ∈ Y j) →
      ∀ j, ∀ y ∈ (Z j).map (fun x => f x + ((c j : ℂ) + t j * Complex.I)), |y.re - c j| < R := fun Z hZ j y hy => by
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
    simpa using hR j x (hZ j x hx)
  have := congrArg (Multiset.filter fun y => |y.re - c i| < R) H
  rw [filt _ c R (w X fun _ _ h => .inl h) hc, filt _ c R (w Y fun _ _ h => .inr h) hc] at this
  exact map_add_inj ((c i : ℂ) + t i * Complex.I) (by simpa [Multiset.map_map, Function.comp] using this)
theorem pq_multisets_eq_of_shiftedParameters_eq (X Y : ι → Multiset (ℤ × ℂ)) (hX : ∀ i, ∀ x ∈ X i, |x.2.re| < 1 / 2)
    (hY : ∀ i, ∀ x ∈ Y i, |x.2.re| < 1 / 2)
    (H : ∀ a : ι → ℤ, ∃ t : ι → ℝ, (shT a t X).map yv = (shT a t Y).map yv) (i : ι) :
    pz (X i) = pz (Y i) ∧ antiholomorphicExponents (X i) = antiholomorphicExponents (Y i) := by
  set L := gammaWeightBound X Y
  let e := Fintype.equivFin ι
  let c : ι → ℕ := fun j => (L + 2) * ((e j : ℕ) + 1)
  have hL : ∀ j x, x ∈ X j ∨ x ∈ Y j → x.1.natAbs ≤ 2 * c j := fun j x h => by
    have := natAbs_weight_le_bound (i := j) h
    have : L + 2 ≤ c j := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have hz : ∀ j x, x ∈ X j ∨ x ∈ Y j → |x.2.re| < 1 / 2 := fun j x h => h.elim (hX j x) (hY j x)
  have hl : ∀ j x, x ∈ X j ∨ x ∈ Y j → |(x.1 : ℝ)| ≤ L := fun j x h => by
    have h1 := natAbs_weight_le_bound (i := j) h
    have : |x.1| ≤ (L : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast h1
    exact_mod_cast this
  have hc : ∀ i j, i ≠ j → 2 * (((L : ℝ) + 1) / 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := fun i j hij => by
    have d : ((e i : ℕ) : ℤ) - (e j : ℕ) ≠ 0 := fun h => hij (e.injective (Fin.ext (by omega)))
    have h1 := Int.one_le_abs d
    have h2 : ((L : ℤ) + 2) ≤ |((c i : ℕ) : ℤ) - (c j : ℕ)| := by
      rw [show ((c i : ℕ) : ℤ) - (c j : ℕ) = ((L : ℤ) + 2) * (((e i : ℕ) : ℤ) - (e j : ℕ)) by
        simp only [c]; push_cast; ring, abs_mul, abs_of_pos (by positivity : (0 : ℤ) < L + 2)]
      nlinarith
    have h3 : ((L : ℝ) + 2) ≤ |((c i : ℕ) : ℝ) - (c j : ℕ)| := by exact_mod_cast h2
    linarith
  obtain ⟨t1, H1⟩ := H fun j => (c j : ℤ)
  obtain ⟨t2, H2⟩ := H fun j => -(c j : ℤ)
  refine ⟨helperT (fun j => (c j : ℤ)) t1 (fun j => (c j : ℝ)) (fun x => x.2 + (x.1 : ℂ) / 2) (((L : ℝ) + 1) / 2)
    (fun j x h => by simpa using gammaShift_add_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc H1 i,
    helperT (fun j => -(c j : ℤ)) t2 (fun j => (c j : ℝ)) (fun x => x.2 - (x.1 : ℂ) / 2) (((L : ℝ) + 1) / 2)
    (fun j x h => by simpa using gammaShift_sub_two_mul₂ x (c j) (hL j x h)) (fun j x h => ?_) hc H2 i⟩
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
  · have a := abs_lt.1 (hz j x h); have b := abs_le.1 (hl j x h)
    simp only [Complex.sub_re, Complex.div_ofNat_re, Complex.intCast_re]
    rw [abs_lt]; constructor <;> linarith
end sep
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem exists_unitary_heckeCharacter_even_weight (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (a : CP k → ℤ) : ∃ (μ : Hecke k) (t : CP k → ℝ), UH μ ∧
    ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y := by
  obtain ⟨r, χ, u, h⟩ := (hd k 0 fun w => 2 * a w).nonempty
  refine ⟨χ, r.2, u, fun w y => ?_⟩
  refine (h _).trans ?_
  refine (congrArg₂ (· * ·) (Finset.prod_eq_one fun w' _ => ?_)
    (Finset.prod_eq_single w (fun w' _ ne => ?_) (by simp))).trans ?_
  · simp [chR]
  · simp [Pi.mulSingle_eq_of_ne ne, chC]
  · simp
end UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction BaseChangeAndInduction.Ar InfinitePlace
open ComplexEmbedding (conjugate)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem abs_re_pairParameter_lt_half {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1))
    (hχ : ∀ w, ∀ c ∈ χ.parC w, c.2.re = 0) (hπ : ∀ w, ∀ y ∈ π.parC w, |y.2.re| < 1 / 2) :
    ∀ x ∈ Xpc π χ, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hw
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  simpa [hχ w c hc] using hπ w y hy
variable [IsTotallyComplex k] (h : k ≤ k')
theorem complexParameter_heckeCharCompNorm (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y) (w' : CP k') :
    (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp.parC w' =
      {(if Pos h w' then 2 * a (wb h w') else -(2 * a (wb h w')), t (wb h w') * Complex.I)} := by
  rw [← embeddingParam_embedding₂]
  let _ := (incl h).toAlgebra
  show (μ.nm k').cusp.parameterAtEmbedding _ = _
  rw [Hecke.hecke_norm_embeddingParam I]
  show μ.cusp.parameterAtEmbedding (φb h w') = _
  have hr : ¬ (InfinitePlace.mk (φb h w')).IsReal := not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  unfold Cusp.parameterAtEmbedding
  rw [dif_neg hr]
  have e := Hecke.complexParam_cusp_eq I μ (wb h w') (2 * a (wb h w')) _ (hμ _)
  by_cases p : Pos h w'
  · rw [if_pos p, if_pos (show φb h w' = (InfinitePlace.mk (φb h w')).embedding from p)]; exact e
  · rw [if_neg p, if_neg (show ¬ φb h w' = (InfinitePlace.mk (φb h w')).embedding from p)]
    exact (congrArg (Multiset.map _) e).trans (by simp)
theorem map_pairParameter_heckeCharCompNorm (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y)
    {n : ℕ} (π : Cusp k' (Fin n)) : (Xpc π (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp).map yv =
      (∑ w', (compatibleEmbeddingParameter h π w').map fun x => (x.1 + 2 * a (wb h w'), x.2 + t (wb h w') * Complex.I)).map yv := by
  unfold Xpc
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Multiset.coe_mapAddMonoidHom, complexParameter_heckeCharCompNorm h I μ a t hμ, Multiset.map_singleton,
    Multiset.bind_singleton, Multiset.map_map, compatibleEmbeddingParameter]
  by_cases p : Pos h w'
  · simp only [if_pos p]
  · simp only [if_neg p, negateWeights₃, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp, yv]
    congr 3
    rw [show -x.1 + 2 * a (wb h w') = -(x.1 + -(2 * a (wb h w'))) by ring, Int.natAbs_neg]
theorem map_bind_pairParameter_heckeCharCompNorm (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y)
    (A' : Isob k') : (A'.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp).map yv = (shT a t (ParameterSumOverPlace h A')).map yv := by
  rw [Multiset.map_bind]
  simp only [map_pairParameter_heckeCharCompNorm h I μ a t hμ]
  rw [← Multiset.map_bind, bind_sum]
  congr 1
  simp only [← Multiset.map_bind]
  rw [shT, ← Finset.sum_fiberwise Finset.univ (wb h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ParameterSumOverPlace, ← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  rw [(Finset.mem_filter.1 hw').2]; rfl
omit [IsTotallyComplex k] in
theorem bind_pairParameter_eq_shiftedParameters (A : Isob k) (χ : Cusp k (Fin 1)) (a : CP k → ℤ) (t : CP k → ℝ)
    (hχ : ∀ w, χ.parC w = {(2 * a w, t w * Complex.I)}) :
    A.bind (fun π => Xpc π.f χ) = shT a t (complexPlaceParameters A) := by
  simp only [Xpc, hχ, Multiset.map_singleton, Multiset.bind_singleton, bind_sum, shT, complexPlaceParameters, Multiset.map_bind]
theorem complexParameter_heckeCharCompNorm_refl (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (t : CP k → ℝ)
    (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) (t w * Complex.I) y)
    (w : CP k) : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) μ).cusp.parC w = {(2 * a w, t w * Complex.I)} := by
  have e1 : φb (le_refl k) w = w.1.embedding := rfl
  have e2 : wb (le_refl k) w = w := Subtype.ext (show InfinitePlace.mk (φb (le_refl k) w) = w.1 by rw [e1, mk_embedding])
  have p : Pos (le_refl k) w := by rw [Pos, e1, mk_embedding]
  rw [complexParameter_heckeCharCompNorm (le_refl k) I μ a t hμ w, if_pos p, e2]
theorem pq_multisets_weakInduction (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {A' : Isob k'} {B : Isob k}
    (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B) (hW : IsWeakAutomorphicInduction h A' B) (w : CP k) :
    pz (ParameterSumOverPlace h A' w) = pz (complexPlaceParameters B w) ∧ antiholomorphicExponents (ParameterSumOverPlace h A' w) = antiholomorphicExponents (complexPlaceParameters B w) := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  refine pq_multisets_eq_of_shiftedParameters_eq (ParameterSumOverPlace h A') (complexPlaceParameters B) (abs_re_parameterSumOverPlace_lt_half h I MS uA') (abs_re_isobaricComplexParam_lt_half I MS uB) (fun a => ?_) w
  obtain ⟨μ, t, hUH, hμ⟩ := exists_unitary_heckeCharacter_even_weight hd a
  refine ⟨t, ?_⟩
  obtain ⟨C, hC, e⟩ := gamma_identity_of_isWeakInduction₂ LG gl FE G h uA' uB hW μ hUH
  have cr := core (abs_re_lt_half_of_mem_bind fun b hb => abs_re_pairParameter_lt_half _ _ (fun w' c hc => by
      rw [complexParameter_heckeCharCompNorm h I μ a t hμ, Multiset.mem_singleton] at hc; rw [hc]; simp) (abs_re_complexParam_lt_half_of_unitary I MS b (uA' b hb)))
    (abs_re_lt_half_of_mem_bind fun b hb => abs_re_pairParameter_lt_half _ _ (fun w' c hc => by
      rw [complexParameter_heckeCharCompNorm_refl I μ a t hμ, Multiset.mem_singleton] at hc; rw [hc]; simp) (abs_re_complexParam_lt_half_of_unitary I MS b (uB b hb))) hC e
  rwa [map_bind_pairParameter_heckeCharCompNorm h I μ a t hμ A', bind_pairParameter_eq_shiftedParameters B _ a t (complexParameter_heckeCharCompNorm_refl I μ a t hμ)] at cr
theorem infinitesimalCharacter_eq_sum_of_isWeakInduction (hd : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense) (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty)
    {A' : Isob k'} {A : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uA : AutomorphicTensorProduct.Unit A) (hW : IsWeakAutomorphicInduction h A' A) (φ : k →+* ℂ) :
    isobaricInfinitesimalCharacter A φ = ∑ φ' ∈ Finset.univ.filter (fun φ' : k' →+* ℂ => φ'.comp (incl h) = φ), isobaricInfinitesimalCharacter A' φ' := by
  let _ := (incl h).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have hw := pq_multisets_weakInduction h hd LG gl FE G MS uA' uA hW (wOf φ)
  simp only [isobaricInfChar_eq_pPart]
  rw [← isobaricInfChar_eq_pPart, isobaricInfChar_eq_ite A φ]
  split_ifs with e
  · have e' : φ = (wOf φ).1.embedding := e
    rw [show (⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩ : CP k) = wOf φ from rfl, ← hw.1, ParameterSumOverPlace, pPart_sum₂]
    conv_rhs => rw [e']
    exact (sum_ext h (fun X => pz X) A' (wOf φ)).symm
  · have e' : φ = conjugate (wOf φ).1.embedding := by
      rcases embedding_mk_eq φ with e1 | e1
      · exact absurd e1.symm e
      · rw [show (wOf φ).1.embedding = conjugate φ from e1]; exact (ComplexEmbedding.involutive_conjugate k φ).symm
    rw [show (⟨_, IsTotallyComplex.isComplex (InfinitePlace.mk φ)⟩ : CP k) = wOf φ from rfl, ← hw.2, ParameterSumOverPlace, qPart_sum₂,
      ← sum_ext h (fun X => antiholomorphicExponents X) A' (wOf φ)]
    refine Finset.sum_nbij' conjugate conjugate (fun a ha => ?_) (fun a ha => ?_)
      (fun a _ => ComplexEmbedding.involutive_conjugate k' a) (fun a _ => ComplexEmbedding.involutive_conjugate k' a)
      (fun a _ => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; exact e'.symm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      rw [conj_comp, ha]; nth_rewrite 1 [e']; exact ComplexEmbedding.involutive_conjugate k _
    · simp only [isobaricEmbeddingParam_conjugate, pPart_negWeight]
end UnitaryConverseTheorem.SolubleBaseChangeInduction.CyclicInfinitesimalCharacter
end
end
