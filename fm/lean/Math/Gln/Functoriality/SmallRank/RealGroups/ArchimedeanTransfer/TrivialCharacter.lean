import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.CMCharacterTwists
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.ResidueDegrees
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp Cu dm IsGenericClass)
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem localComponentClass_heckeChar₂ (χ : Hecke k) (v : AutomorphicTensorProduct.Pl k) : localComponentClass χ.cusp v = ch (lch χ v) :=
  (LocalHarmonicAnalysis.ClassTwistDual.class_eq_of_iso ((LocalHarmonicAnalysis.locAll.1 k 1 χ.cusp v).2.2.1 _ (χ.isLoc v))).symm
theorem localChar_trivial (v : AutomorphicTensorProduct.Pl k) : lch (Hecke.one k) v = 1 :=
  MonoidHom.ext fun x => (Hecke.loc_apply (Hecke.one k) v x).trans rfl
theorem localClass_one₂ (v : AutomorphicTensorProduct.Pl k) : localComponentClass (Hecke.one k).cusp v = ch 1 := by rw [localComponentClass_heckeChar₂, localChar_trivial]
theorem sat_one (gl : Glob) (v : AutomorphicTensorProduct.Pl k) : sat ((Hecke.one k).cusp.loc v) = {1} := by
  have := (gl k 1 (Hecke.one k).cusp v one_pos).2.2.2.2.2.2.2.2.2.2.1 {0}
    (by rw [localClass_one₂, (cuspidal_charClass continuous_const).supp]; simp [nu_zero]) (by simp)
  rw [this.2]; simp
theorem tens_one (s : Multiset ℂ) : tens s {1} = s := by
  rw [tens]; simp only [Multiset.map_singleton, mul_one]; rw [Multiset.bind_singleton, Multiset.map_id']
theorem eulerPoly_bind_map {ι : Type*} (A : Multiset ι) (F : ι → Multiset ℂ) :
    eulerPolynomial₂ (A.bind F) = (A.map fun i => eulerPolynomial₂ (F i)).prod := by
  induction A using Multiset.induction_on with
  | empty => simp [eulerPolynomial₂]
  | cons a A ih => rw [Multiset.cons_bind, Multiset.map_cons, Multiset.prod_cons, ← ih]; simp [eulerPolynomial₂, Multiset.map_add]
def fam (h : k ≤ k') (A : Isob k') (uA : AutomorphicTensorProduct.Unit A) (i : Fin A.toList.length) : UnitaryCuspFormPair k where
  K := k'
  le := h
  a := A.toList[i.1]
  b := cf (Hecke.one k').cusp one_pos
  ua := uA _ (Multiset.mem_toList.1 (List.getElem_mem _))
  ub := one_unitary
theorem prod_fam {M : Type*} [CommMonoid M] (A : Isob k') (g : CF k' → M) :
    ∏ i : Fin A.toList.length, g A.toList[i.1] = (A.map g).prod := by
  rw [Fin.prod_univ_fun_getElem]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.prod_coe]
theorem family_eulerFactor_eq_prod_over (gl : Glob) (h : k ≤ k') (A : Isob k') (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) (i) :
    (fam h A uA i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (sat ((A.toList[i.1]).f.loc w))) := by
  show ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat ((A.toList[i.1]).f.loc w)) (sat ((Hecke.one k').cusp.loc w)))) = _
  simp only [sat_one gl, tens_one]
theorem fam_eul (gl : Glob) (h : k ≤ k') (A : Isob k') (uA : AutomorphicTensorProduct.Unit A) (v : AutomorphicTensorProduct.Pl k) :
    ∏ i, (fam h A uA i).eul v = ∏ w ∈ ov h v, expand ℂ (fd h w) (eulerPolynomial₂ (satI A w)) := by
  simp only [family_eulerFactor_eq_prod_over gl]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [prod_fam A (fun a => expand ℂ (fd h w) (eulerPolynomial₂ (sat (a.f.loc w)))), satI, eulerPoly_bind_map, map_multiset_prod,
    Multiset.map_map]; rfl
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter Polynomial
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem placeUnder_refl₄ (w : AutomorphicTensorProduct.Pl k) : und (le_refl k) w = w := by
  have e : RingOfIntegers.mapRingHom (incl (le_refl k)) = RingHom.id _ := by ext x; rfl
  rw [placeUnder_eq_iff_comap₂, e, Ideal.comap_id]
theorem placesOver_refl₃ (v : AutomorphicTensorProduct.Pl k) : ov (le_refl k) v = {v} := by
  ext w; rw [mem_placesOver₆, placeUnder_refl₄, Finset.mem_singleton]
theorem fd_refl (w : AutomorphicTensorProduct.Pl k) : fd (le_refl k) w = 1 := by
  rw [fd, placeUnder_refl₄]; simpa using Nat.log_pow (one_lt_absNorm w) 1
theorem fam_eul_refl (gl : Glob) (B : Isob k) (uB : AutomorphicTensorProduct.Unit B) (v : AutomorphicTensorProduct.Pl k) :
    ∏ j, (fam (le_refl k) B uB j).eul v = eulerPolynomial₂ (satI B v) := by
  rw [fam_eul gl, placesOver_refl₃, Finset.prod_singleton, fd_refl, expand_one]
theorem eulerFactor_eventually_eq_of_isWeakInduction (gl : Glob) (h : k ≤ k') {A' : Isob k'} {B : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B)
    (hW : IsWeakAutomorphicInduction h A' B) : ∀ᶠ v in cofinite, ∏ i, (fam h A' uA' i).eul v = ∏ j, (fam (le_refl k) B uB j).eul v := by
  filter_upwards [hW] with v hv
  rw [fam_eul gl, fam_eul_refl gl, hv]
  rw [← finprod_mem_coe_finset]; simp only [Finset.mem_coe, mem_placesOver₆]
theorem finprod_ne {c : AutomorphicTensorProduct.Pl k → ℂ} (h : ∀ v, c v ≠ 0) : ∏ᶠ v, c v ≠ 0 := by
  by_cases hs : (Function.mulSupport c).Finite
  · rw [finprod_eq_prod c hs]; exact Finset.prod_ne_zero_iff.2 fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hs]; exact one_ne_zero
theorem gam_ex (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) {K : Fld} [NumberField K] (a : CF K) (ua : a.f.Unitary) (χ : Hecke K) (uχ : χ.cusp.Unitary) :
    ∃ x y : ℂ → ℂ, RankinSelbergTheory.Gam a.f ((Hecke.one K).cusp.tw χ) x y := by
  rw [Hecke.one_cusp_twist]
  obtain ⟨x, y, h⟩ := FE K _ 1 a.f χ.cusp a.2 one_pos ua uχ
  exact ⟨x, y, h _ _ ua uχ (RankinSelbergTheory.WhittakerModels.same_self _) (RankinSelbergTheory.WhittakerModels.same_self _)⟩
theorem meromorphic_of_gammaFactor₂ {K : Fld} [NumberField K] {n m : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} {x y : ℂ → ℂ}
    (h : RankinSelbergTheory.Gam π π' x y) : IsMeromorphicNowhereLocallyZero y := by
  obtain ⟨z, hz⟩ := Function.ne_iff.1 h.2.2.2.1
  exact isMeromorphicNowhereLocallyZero_of_entire h.2.1 hz
theorem gamma_identity_of_isWeakInduction₂ (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) [IsTotallyComplex k] (h : k ≤ k')
    {A' : Isob k'} {B : Isob k} (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B) (hW : IsWeakAutomorphicInduction h A' B) (χ : Hecke k) (uχ : UH χ) :
    ∃ C : ℂ, C ≠ 0 ∧ MeromorphicEq (gR (A'.bind fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp))
      fun s => C * gR (B.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s := by
  let _ := (incl h).toAlgebra
  have : IsTotallyComplex k' := isTotallyComplex_of_algebra k k'
  have I := LocalHarmonicAnalysis.locAll.2.1
  have u1 : χ.cusp.Unitary := (Hecke.unitary_iff χ).2 uχ
  obtain ⟨c, hc0, -, -, hinf⟩ := LG k _ _ (fam h A' uA') (fam (le_refl k) B uB) (eulerFactor_eventually_eq_of_isWeakInduction gl h uA' uB hW)
  have ex1 := fun i : Fin A'.toList.length => gam_ex FE (A'.toList[i.1]) ((fam h A' uA' i).ua) _ (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u1)
  have ex2 := fun j : Fin B.toList.length => gam_ex FE (B.toList[j.1]) ((fam (le_refl k) B uB j).ua) _
    (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) u1)
  choose x y hxy using ex1
  choose x' y' hxy' using ex2
  have id := hinf χ x y x' y' uχ hxy hxy'
  have g1 := fun i => gammaFactor_eq_const_mul_gammaQuotient I G (k := k') (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp (A'.toList[i.1]).2 ((fam h A' uA' i).ua) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm h u1)
    (by have := hxy i; rwa [Hecke.one_cusp_twist] at this)
  have g2 := fun j => gammaFactor_eq_const_mul_gammaQuotient I G (k := k) (B.toList[j.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp (B.toList[j.1]).2 ((fam (le_refl k) B uB j).ua) (LocalCoefficients.BaseChangeRankOne.unitary_heckeCharCompNorm (le_refl k) u1)
    (by have := hxy' j; rwa [Hecke.one_cusp_twist] at this)
  choose C hC e1 using g1
  choose C' hC' e2 using g2
  have mY : IsMeromorphicNowhereLocallyZero fun s => ∏ i, y i s := IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_of_gammaFactor₂ (hxy i)
  have mY' : IsMeromorphicNowhereLocallyZero fun s => ∏ j, y' j s := IsMeromorphicNowhereLocallyZero.prod _ fun j _ => meromorphic_of_gammaFactor₂ (hxy' j)
  have cf0 := finprod_ne hc0
  have E1 := MeromorphicEq.prod Finset.univ fun i _ => e1 i
  have E2 := MeromorphicEq.prod Finset.univ fun j _ => e2 j
  have key : MeromorphicEq (fun s => ∏ i, x i s / y i s) fun s => (∏ᶠ v, c v)⁻¹ * ∏ j, x' j s / y' j s := by
    show ∀ᶠ s in codiscrete ℂ, _ = _
    filter_upwards [mY.ne, mY'.ne] with s h1 h2
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib, div_eq_iff h1]
    field_simp
    linear_combination id s
  refine ⟨(∏ i, C i)⁻¹ * ((∏ᶠ v, c v)⁻¹ * ∏ j, C' j), mul_ne_zero (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hC i))
    (mul_ne_zero (inv_ne_zero cf0) (Finset.prod_ne_zero_iff.2 fun j _ => hC' j)), ?_⟩
  have H := (E1.symm.trans key).trans (MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ᶠ v, c v)⁻¹)) E2)
  have P1 : ∀ s, (∏ i, C i * gR (Xpc (A'.toList[i.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp) s) =
      (∏ i, C i) * gR (A'.bind fun a => Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp) s := fun s => by
    rw [Finset.prod_mul_distrib, gammaQuotient_bind, prod_fam A' (fun a => gR (Xpc a.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h χ).cusp) s)]
  have P2 : ∀ s, (∏ j, C' j * gR (Xpc (B.toList[j.1]).f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s) =
      (∏ j, C' j) * gR (B.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s := fun s => by
    rw [Finset.prod_mul_distrib, gammaQuotient_bind, prod_fam B (fun b => gR (Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) χ).cusp) s)]
  simp only [P1, P2] at H
  have hC0 : (∏ i, C i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hC i
  refine (MeromorphicEq.of_eq fun s => ?_).trans ((MeromorphicEq.mul (MeromorphicEq.rfl (f := fun _ => (∏ i, C i)⁻¹)) H).trans (MeromorphicEq.of_eq fun s => ?_))
  · field_simp
  · ring
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem embeddingParam_embedding₂ {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (w : CP K) :
    π.parameterAtEmbedding w.1.embedding = π.parC w := by
  have e : InfinitePlace.mk w.1.embedding = w.1 := mk_embedding _
  unfold Cusp.parameterAtEmbedding
  split_ifs with h1 h2
  · exact absurd (e ▸ h1) (not_isReal_iff_isComplex.2 w.2)
  · congr 1; exact Subtype.ext e
  · exact absurd (by rw [e]) h2
def negateWeights₃ (X : Multiset (ℤ × ℂ)) : Multiset (ℤ × ℂ) := X.map fun x => (-x.1, x.2)
variable [IsTotallyComplex k] (h : k ≤ k')
def φb (w' : CP k') : k →+* ℂ := w'.1.embedding.comp (incl h)
def wb (w' : CP k') : CP k := ⟨InfinitePlace.mk (φb h w'), IsTotallyComplex.isComplex _⟩
def Pos (w' : CP k') : Prop := φb h w' = (InfinitePlace.mk (φb h w')).embedding
def compatibleEmbeddingParameter {n : ℕ} (π : Cusp k' (Fin n)) (w' : CP k') : Multiset (ℤ × ℂ) := if Pos h w' then π.parC w' else negateWeights₃ (π.parC w')
def oP (A' : Isob k') (w' : CP k') : Multiset (ℤ × ℂ) := A'.bind fun a => compatibleEmbeddingParameter h a.f w'
def ParameterSumOverPlace (A' : Isob k') (w : CP k) : Multiset (ℤ × ℂ) := ∑ w' ∈ Finset.univ.filter (fun w' => wb h w' = w), oP h A' w'
theorem complexParam_heckeCharCompNorm₂ (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    (w' : CP k') : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp.parC w' =
      {(if Pos h w' then 2 * a (wb h w') else -(2 * a (wb h w')), 0)} := by
  rw [← embeddingParam_embedding₂]
  let _ := (incl h).toAlgebra
  show (μ.nm k').cusp.parameterAtEmbedding _ = _
  rw [Hecke.hecke_norm_embeddingParam I]
  show μ.cusp.parameterAtEmbedding (φb h w') = _
  have hr : ¬ (InfinitePlace.mk (φb h w')).IsReal := not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex _)
  unfold Cusp.parameterAtEmbedding
  rw [dif_neg hr]
  have e := Hecke.complexParam_cusp_eq I μ (wb h w') (2 * a (wb h w')) 0 (hμ _)
  by_cases p : Pos h w'
  · rw [if_pos p, if_pos (show φb h w' = (InfinitePlace.mk (φb h w')).embedding from p)]; exact e
  · rw [if_neg p, if_neg (show ¬ φb h w' = (InfinitePlace.mk (φb h w')).embedding from p)]
    exact (congrArg (Multiset.map _) e).trans (by simp)
theorem pairParam_compNorm_map_gammaShift (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    {n : ℕ} (π : Cusp k' (Fin n)) : (Xpc π (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp).map yv =
      (∑ w', (compatibleEmbeddingParameter h π w').map fun x => (x.1 + 2 * a (wb h w'), x.2)).map yv := by
  unfold Xpc
  rw [← Multiset.coe_mapAddMonoidHom, map_sum, map_sum]
  refine Finset.sum_congr rfl fun w' _ => ?_
  simp only [Multiset.coe_mapAddMonoidHom, complexParam_heckeCharCompNorm₂ h I μ a hμ, Multiset.map_singleton, add_zero,
    Multiset.bind_singleton, Multiset.map_map, compatibleEmbeddingParameter]
  by_cases p : Pos h w'
  · simp only [if_pos p]
  · simp only [if_neg p, negateWeights₃, Multiset.map_map]
    refine Multiset.map_congr rfl fun x _ => ?_
    simp only [Function.comp, yv]
    congr 3
    rw [show -x.1 + 2 * a (wb h w') = -(x.1 + -(2 * a (wb h w'))) by ring, Int.natAbs_neg]
theorem bind_pairParam_compNorm_map_gammaShift (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    (A' : Isob k') : (A'.bind fun b => Xpc b.f (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm h μ).cusp).map yv = (sh a (ParameterSumOverPlace h A')).map yv := by
  rw [Multiset.map_bind]
  simp only [pairParam_compNorm_map_gammaShift h I μ a hμ]
  rw [← Multiset.map_bind, bind_sum]
  congr 1
  simp only [← Multiset.map_bind]
  rw [sh, ← Finset.sum_fiberwise Finset.univ (wb h)]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ParameterSumOverPlace, ← Multiset.coe_mapAddMonoidHom, map_sum]
  refine Finset.sum_congr rfl fun w' hw' => ?_
  rw [(Finset.mem_filter.1 hw').2]; rfl
omit [IsTotallyComplex k] in
theorem bind_Xpc' (A : Isob k) (χ : Cusp k (Fin 1)) (a : CP k → ℤ) (hχ : ∀ w, χ.parC w = {(2 * a w, 0)}) :
    A.bind (fun π => Xpc π.f χ) = sh a (complexPlaceParameters A) := by
  simp only [Xpc, hχ, Multiset.map_singleton, add_zero, Multiset.bind_singleton, bind_sum, sh, complexPlaceParameters, Multiset.map_bind]
theorem complexParam_heckeCharCompNorm_refl₂ (I : T.LocInf) (μ : Hecke k) (a : CP k → ℤ) (hμ : ∀ w (y : ℂˣ), (μ.co w y : ℂ) = chC (2 * a w) 0 y)
    (w : CP k) : (LocalCoefficients.BaseChangeRankOne.heckeCharCompNorm (le_refl k) μ).cusp.parC w = {(2 * a w, 0)} := by
  have e1 : φb (le_refl k) w = w.1.embedding := rfl
  have e2 : wb (le_refl k) w = w := Subtype.ext (show InfinitePlace.mk (φb (le_refl k) w) = w.1 by rw [e1, mk_embedding])
  have p : Pos (le_refl k) w := by rw [Pos, e1, mk_embedding]
  rw [complexParam_heckeCharCompNorm₂ (le_refl k) I μ a hμ w, if_pos p, e2]
end BaseChangeAndInduction.Ar
end
end
section
open NumberField Filter
open scoped Classical
noncomputable section
namespace BaseChangeAndInduction.Ar
open AutomorphicRepresentationsGL CharactersWithLocalConditions AutomorphicTensorProduct InfinitePlace
variable {k k' : Fld} [NumberField k] [NumberField k']
theorem abs_re_pairParam_lt_half₂ {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) (χ : Cusp K (Fin 1))
    (hχ : ∀ w, ∀ c ∈ χ.parC w, c.2 = 0) (hπ : ∀ w, ∀ y ∈ π.parC w, |y.2.re| < 1 / 2) :
    ∀ x ∈ Xpc π χ, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w, -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨y, hy, hx⟩ := Multiset.mem_bind.1 hw
  obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
  simpa [hχ w c hc] using hπ w y hy
theorem abs_re_complexParam_lt_half_of_unitary (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {K : Fld} [NumberField K] (π : CF K) (u : π.f.Unitary) (w : CP K) :
    ∀ y ∈ π.f.parC w, |y.2.re| < 1 / 2 :=
  (MS K _ π.f π.2 u).2 w _ ((((I K _ π.f).2 w).1 _).2 rfl)
theorem abs_re_lt_half_of_mem_bind {K : Fld} [NumberField K] {A : Isob K} {F : CF K → Multiset (ℤ × ℂ)}
    (h : ∀ π ∈ A, ∀ x ∈ F π, |x.2.re| < 1 / 2) : ∀ x ∈ A.bind F, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨π, hπ, hx⟩ := Multiset.mem_bind.1 hx
  exact h π hπ x hx
variable [IsTotallyComplex k] (h : k ≤ k')
theorem abs_re_parameterSumOverPlace_lt_half (I : T.LocInf) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) {A' : Isob k'} (uA' : AutomorphicTensorProduct.Unit A') (w : CP k) :
    ∀ x ∈ ParameterSumOverPlace h A' w, |x.2.re| < 1 / 2 := fun x hx => by
  obtain ⟨w', -, hw⟩ := Multiset.mem_sum.1 hx
  obtain ⟨a, ha, hx⟩ := Multiset.mem_bind.1 hw
  unfold compatibleEmbeddingParameter at hx
  split_ifs at hx
  · exact abs_re_complexParam_lt_half_of_unitary I MS a (uA' a ha) w' x hx
  · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
    exact abs_re_complexParam_lt_half_of_unitary I MS a (uA' a ha) w' y hy
theorem pPart_qPart_eq_of_isWeakInduction₂ (LG : GammaComparisonOverExtensions) (gl : Glob) (FE : RankinSelbergTheory.GlobalFunctionalEquation₂) (G : RankinSelbergTheory.GodementJacquetGammaFactor) (MS : RankinSelbergTheory.ArchimedeanComponentProperty) [IsCMField k] {A' : Isob k'} {B : Isob k}
    (uA' : AutomorphicTensorProduct.Unit A') (uB : AutomorphicTensorProduct.Unit B) (hW : IsWeakAutomorphicInduction h A' B) (w : CP k) :
    pz (ParameterSumOverPlace h A' w) = pz (complexPlaceParameters B w) ∧ antiholomorphicExponents (ParameterSumOverPlace h A' w) = antiholomorphicExponents (complexPlaceParameters B w) := by
  have I := LocalHarmonicAnalysis.locAll.2.1
  refine sep (ParameterSumOverPlace h A') (complexPlaceParameters B) (abs_re_parameterSumOverPlace_lt_half h I MS uA') (abs_re_isobaricComplexParam_lt_half I MS uB) (fun a => ?_) w
  obtain ⟨μ, -, hUH, hμ⟩ := ex_mu a
  obtain ⟨C, hC, e⟩ := gamma_identity_of_isWeakInduction₂ LG gl FE G h uA' uB hW μ hUH
  have cr := core (abs_re_lt_half_of_mem_bind fun b hb => abs_re_pairParam_lt_half₂ _ _ (fun w' c hc => by
      rw [complexParam_heckeCharCompNorm₂ h I μ a hμ, Multiset.mem_singleton] at hc; rw [hc]) (abs_re_complexParam_lt_half_of_unitary I MS b (uA' b hb)))
    (abs_re_lt_half_of_mem_bind fun b hb => abs_re_pairParam_lt_half₂ _ _ (fun w' c hc => by
      rw [complexParam_heckeCharCompNorm_refl₂ I μ a hμ, Multiset.mem_singleton] at hc; rw [hc]) (abs_re_complexParam_lt_half_of_unitary I MS b (uB b hb))) hC e
  rwa [bind_pairParam_compNorm_map_gammaShift h I μ a hμ A', bind_Xpc' B _ a (complexParam_heckeCharCompNorm_refl₂ I μ a hμ)] at cr
end BaseChangeAndInduction.Ar
end
end
