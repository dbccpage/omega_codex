import Gln.Functoriality.Icosahedral.InfinitePlaces.Defs
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IcosahedralArtin.ArtinArchimedeanExactness.PairParameters
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
variable {k K : Fld} [NumberField k] [NumberField K]
theorem chi_one (η : Hecke K) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (φ : K →+* ℂ) (z : ℂˣ) : η.χ (iE φ z) = 1 := by
  obtain ⟨t, ht⟩ : ∃ t : ℂˣ, t ^ r = z := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) r0
    have y0 : y ≠ 0 := fun e => z.ne_zero (by rw [← hy, e, zero_pow r0.ne'])
    exact ⟨Units.mk0 y y0, Units.ext (by simpa using hy)⟩
  rcases emb_tri φ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [iE, embeddingCases_real, ← re_eq, ← ht, map_pow, map_pow, re_eq, hr]
  · rw [iE, embeddingCases_complex, ← co_eq, ← ht, map_pow, co_eq, hr]
  · rw [iE, embeddingCases_conj, ← co_eq, ← ht, map_pow, map_pow, co_eq, hr]
theorem parE_eq_zero_of_finite_order (η : Hecke K) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (φ : K →+* ℂ) :
    η.cusp.parameterAtEmbedding φ = {(0, 0)} :=
  Hecke.embeddingParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 η φ 0 0 fun z => by rw [chi_one η r0 hr]; simp [chC]
theorem parC_eq_zero_of_finite_order (η : Hecke K) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (w : CP K) :
    η.cusp.parC w = {(0, 0)} := by
  rw [← GaloisRepresentationBasics.embeddingParam_complex]; exact parE_eq_zero_of_finite_order η r0 hr _
theorem hecke_one_pow_one (x) : (Hecke.one K).χ x ^ 1 = 1 := by simp [Hecke.one]
theorem parR_fin (η : Hecke K) (w : RP K) (hp : ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1) :
    ∃ e : Bool, η.cusp.parR w = {(.inl (e, 0), 0)} ∧ ((η.re w (-1) : ℂˣ) : ℂ) = (-1) ^ e.toNat := by
  have h2 : ((η.re w (-1) : ℂˣ) : ℂ) * (η.re w (-1) : ℂˣ) = 1 := by
    rw [← Units.val_mul, ← map_mul]; simp
  have key : ∃ e : Bool, ((η.re w (-1) : ℂˣ) : ℂ) = (-1) ^ e.toNat := by
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · exact ⟨false, by simpa using h⟩
    · exact ⟨true, by simpa using h⟩
  obtain ⟨e, he⟩ := key
  refine ⟨e, Hecke.parR_cusp LocalHarmonicAnalysis.locAll.2.1 η w e 0 0 fun y => ?_, he⟩
  rcases lt_or_gt_of_ne (Units.ne_zero y) with hy | hy
  · have hp' : 0 < ((-y : ℝˣ) : ℝ) := by simpa using hy
    have e1 : η.re w y = η.re w (-1) := by
      have e0 : y = (-1) * (-y) := by simp
      rw [e0, map_mul, hp _ hp', mul_one]
    rw [e1, he]
    cases e <;> simp [chR, sign_neg hy]
  · rw [hp y hy]
    simp [chR, sign_pos hy]
def prA (h : k ≤ K) (a : CF K) (ua : a.f.Unitary) : UnitaryCuspFormPair k where
  K := K
  le := h
  a := a
  b := cf (Hecke.one K).cusp one_pos
  ua := ua
  ub := BaseChangeAndInduction.Ar.one_unitary
theorem tensorRealParameter_one (h5 : W5) (φ : RealParameter₂) : tensorRealParameter φ {(.inl (false, 0), 0)} = φ := h5.1 φ
theorem tensorComplexParameter_one (φ : ComplexParameter₃) : tensorComplexParameter φ {(0, 0)} = φ := by
  simp only [tensorComplexParameter, Multiset.map_singleton, Multiset.bind_singleton]
  show Multiset.map (fun x => x + 0) φ = φ
  simp
theorem realParameterAt_prA_eq_sum (h5 : W5) (h : k ≤ K) (a : CF K) (ua) (v : RP k) : PhR (prA h a ua) v =
    ∑ w : RP K with w.1.comap (incl h) = v.1, a.f.parR w + ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (a.f.parC w) := by
  have e1 : ∀ w : RP K, tensorRealParameter (a.f.parR w) ((Hecke.one K).cusp.parR w) = a.f.parR w := fun w => by
    rw [parR_one LocalHarmonicAnalysis.locAll.2.1, tensorRealParameter_one h5]
  have e2 : ∀ w : CP K, tensorComplexParameter (a.f.parC w) ((Hecke.one K).cusp.parC w) = a.f.parC w := fun w => by
    rw [parC_eq_zero_of_finite_order _ one_pos hecke_one_pow_one, tensorComplexParameter_one]
  show (∑ w : RP K with w.1.comap (incl h) = v.1, tensorRealParameter (a.f.parR w) ((Hecke.one K).cusp.parR w)) +
    ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (tensorComplexParameter (a.f.parC w) ((Hecke.one K).cusp.parC w)) = _
  simp only [e1, e2]
theorem complexParameterAt_prA_eq_sum (h : k ≤ K) (a : CF K) (ua) (v : CP k) : ComplexParameterAt (prA h a ua) v =
    ∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, a.f.parameterAtEmbedding t := by
  have e1 : ∀ t : K →+* ℂ, tensorComplexParameter (a.f.parameterAtEmbedding t) ((Hecke.one K).cusp.parameterAtEmbedding t) = a.f.parameterAtEmbedding t := fun t => by
    rw [parE_eq_zero_of_finite_order _ one_pos hecke_one_pow_one, tensorComplexParameter_one]
  show (∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, tensorComplexParameter (a.f.parameterAtEmbedding t) ((Hecke.one K).cusp.parameterAtEmbedding t)) = _
  simp only [e1]
theorem comap_refl (w : InfinitePlace k) : w.comap (incl (le_refl k)) = w := by
  ext x; rfl
theorem sum_fam {M : Type} [AddCommMonoid M] (A : Isob k) (g : CF k → M) :
    ∑ i : Fin A.toList.length, g A.toList[i.1] = (A.map g).sum := by
  rw [Fin.sum_univ_fun_getElem]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.sum_coe]
theorem realParameterAt_prA_refl (h5 : W5) (a : CF k) (ua) (v : RP k) : PhR (prA (le_refl k) a ua) v = a.f.parR v := by
  rw [realParameterAt_prA_eq_sum h5]
  have f1 : (Finset.univ.filter fun w : RP k => w.1.comap (incl (le_refl k)) = v.1) = {v} := by
    ext w; simp [comap_refl, Subtype.ext_iff]
  have f2 : (Finset.univ.filter fun w : CP k => w.1.comap (incl (le_refl k)) = v.1) = ∅ := by
    ext w
    simp only [comap_refl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro e
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (e ▸ v.2)
  rw [f1, f2]; simp
theorem complexParameterAt_prA_refl (a : CF k) (ua) (v : CP k) : ComplexParameterAt (prA (le_refl k) a ua) v = a.f.parC v := by
  rw [complexParameterAt_prA_eq_sum]
  have f1 : (Finset.univ.filter fun t : k →+* ℂ => t.comp (incl (le_refl k)) = v.1.embedding) = {v.1.embedding} := by
    ext t
    have : t.comp (incl (le_refl k)) = t := by ext x; rfl
    simp [this]
  rw [f1, Finset.sum_singleton]
  exact GaloisRepresentationBasics.embeddingParam_complex a.f v
theorem sum_realParameterAt_family (h5 : W5) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (v : RP k) :
    ∑ i, PhR (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = realParameterOfSum A v := by
  have e : ∀ i, PhR (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = (A.toList[i.1]).f.parR v := fun i => realParameterAt_prA_refl h5 _ _ v
  simp only [e]
  rw [sum_fam A fun a => a.f.parR v]; rfl
theorem sum_complexParameterAt_family (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (v : CP k) :
    ∑ i, ComplexParameterAt (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = coI A v := by
  have e : ∀ i, ComplexParameterAt (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = (A.toList[i.1]).f.parC v := fun i => complexParameterAt_prA_refl _ _ v
  simp only [e]
  rw [sum_fam A fun a => a.f.parC v]; rfl
theorem artinRealParameter_add (a b c d : ℕ) : artinRealParameter a b + artinRealParameter c d = artinRealParameter (a + c) (b + d) := by
  simp only [artinRealParameter, Multiset.replicate_add]; abel
theorem artinRealParameter_sum {ι : Type} (s : Finset ι) (f g : ι → ℕ) : ∑ i ∈ s, artinRealParameter (f i) (g i) = artinRealParameter (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [artinRealParameter]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, artinRealParameter_add]
theorem artinRealParameter_smul (n a b : ℕ) : n • artinRealParameter a b = artinRealParameter (n * a) (n * b) := by
  induction n with
  | zero => simp [artinRealParameter]
  | succ n ih => rw [succ_nsmul, ih, artinRealParameter_add, add_mul, add_mul, one_mul, one_mul]
theorem ind_zero : weilInductionComplexReal {(0, 0)} = artinRealParameter 1 1 := by
  simp [weilInductionComplexReal, SymmetricPowerDeduction.RI.D, artinRealParameter]
def pr (h : k ≤ K) (η : Hecke K) (u : η.cusp.Unitary) : UnitaryCuspFormPair k := prA h (cf η.cusp one_pos) u
theorem eulerFactor_heckePair (h : k ≤ K) (η : Hecke K) (u) (v : AutomorphicTensorProduct.Pl k) : (pr h η u).eul v = CMBaseChange.inducedEulerFactor h (CMBaseChange.heckeCharIsobaric η) v := by
  show ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat (η.cusp.loc w)) (sat ((Hecke.one K).cusp.loc w)))) = _
  simp only [BaseChangeAndInduction.Ar.sat_one BaseChangeAndInduction.Main.glob, BaseChangeAndInduction.Ar.tens_one]
  rw [CMBaseChange.inducedEulerFactor]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [satI, CMBaseChange.heckeCharIsobaric]
theorem realParameterAt_heckePair (h5 : W5) (h : k ≤ K) (η : Hecke K) (u) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1)
    (hp : ∀ w, ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1) (v : RP k) : ∃ a b : ℕ, PhR (pr h η u) v = artinRealParameter a b ∧
      a + b = (Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1).card +
        2 * (Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1).card ∧
      (a : ℂ) - b = ∑ w : RP K with w.1.comap (incl h) = v.1, ((η.re w (-1) : ℂˣ) : ℂ) := by
  choose e he1 he2 using fun w => parR_fin η w (hp w)
  have e1 : ∀ w, η.cusp.parR w = artinRealParameter (1 - (e w).toNat) (e w).toNat := fun w => by
    rw [he1]; cases e w <;> simp [artinRealParameter]
  have e2 : ∀ w, weilInductionComplexReal (η.cusp.parC w) = artinRealParameter 1 1 := fun w => by rw [parC_eq_zero_of_finite_order η r0 hr, ind_zero]
  have e3 : ∀ w, ((1 - (e w).toNat : ℕ) : ℂ) - ((e w).toNat : ℂ) = ((η.re w (-1) : ℂˣ) : ℂ) := fun w => by
    rw [he2]; cases e w <;> simp
  set s := Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1 with hs
  set s' := Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1 with hs'
  refine ⟨∑ w ∈ s, (1 - (e w).toNat) + ∑ w ∈ s', 1, ∑ w ∈ s, (e w).toNat + ∑ w ∈ s', 1, ?_, ?_, ?_⟩
  · show PhR (prA h (cf η.cusp one_pos) u) v = _
    rw [realParameterAt_prA_eq_sum h5]
    show (∑ w ∈ s, η.cusp.parR w) + ∑ w ∈ s', weilInductionComplexReal (η.cusp.parC w) = _
    simp only [e1, e2]
    rw [artinRealParameter_sum, artinRealParameter_sum, artinRealParameter_add]
  · have c1 : ∑ w ∈ s, (1 - (e w).toNat) + ∑ w ∈ s, (e w).toNat = s.card := by
      rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases e w <;> rfl
    have c2 : ∑ w ∈ s', 1 = s'.card := by simp
    omega
  · rw [Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => e3 w
theorem complexParameterAt_heckePair (h : k ≤ K) (η : Hecke K) (u) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (v : CP k) :
    ComplexParameterAt (pr h η u) v = Multiset.replicate (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = v.1.embedding).card 0 := by
  show ComplexParameterAt (prA h (cf η.cusp one_pos) u) v = _
  rw [complexParameterAt_prA_eq_sum]
  show ∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, η.cusp.parameterAtEmbedding t = _
  simp only [parE_eq_zero_of_finite_order η r0 hr]
  rw [Finset.sum_const, Multiset.nsmul_singleton]
  rfl
end IcosahedralArtin.ArtinArchimedeanExactness.PairParameters
end
