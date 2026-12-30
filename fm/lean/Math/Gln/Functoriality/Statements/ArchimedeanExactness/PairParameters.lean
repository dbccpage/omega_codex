import Gln.Functoriality.Statements.ArchimedeanExactness.Statement
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.PairParameters₂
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
theorem embeddingParameter_of_finite_order (η : Hecke K) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (φ : K →+* ℂ) :
    η.cusp.parameterAtEmbedding φ = {(0, 0)} :=
  Hecke.embeddingParam_cusp_eq LocalHarmonicAnalysis.locAll.2.1 η φ 0 0 fun z => by rw [chi_one η r0 hr]; simp [chC]
theorem complexParameter_of_finite_order (η : Hecke K) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (w : CP K) :
    η.cusp.parC w = {(0, 0)} := by
  rw [← GaloisRepresentationBasics.embeddingParam_complex]; exact embeddingParameter_of_finite_order η r0 hr _
theorem hecke_one_pow_one₂ (x) : (Hecke.one K).χ x ^ 1 = 1 := by simp [Hecke.one]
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
theorem tensorRealParameter_trivial_right (h5 : W5) (φ : RealParameter₃) : tensorRealParameter₂ φ {(.inl (false, 0), 0)} = φ := by
  obtain ⟨t1, -, -, inj, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, art⟩ := h5
  have e : ({(.inl (false, 0), 0)} : RealParameter₃) = artinRealParameter₂ 1 0 := by simp [artinRealParameter₂]
  rw [e]
  refine inj _ _ fun x hx => ?_
  rw [t1 _ _ _ hx, art]
  split_ifs <;> simp
theorem tensorComplexParameter_trivial_right (φ : ComplexParameter₄) : tensorComplexParameter₂ φ {(0, 0)} = φ := by
  simp only [tensorComplexParameter₂, Multiset.map_singleton, Multiset.bind_singleton]
  show Multiset.map (fun x => x + 0) φ = φ
  simp
theorem pairRealParameter_pairWithOne (h5 : W5) (h : k ≤ K) (a : CF K) (ua) (v : RP k) : PhR (prA h a ua) v =
    ∑ w : RP K with w.1.comap (incl h) = v.1, a.f.parR w + ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (a.f.parC w) := by
  have e1 : ∀ w : RP K, tensorRealParameter₂ (a.f.parR w) ((Hecke.one K).cusp.parR w) = a.f.parR w := fun w => by
    rw [parR_one LocalHarmonicAnalysis.locAll.2.1, tensorRealParameter_trivial_right h5]
  have e2 : ∀ w : CP K, tensorComplexParameter₂ (a.f.parC w) ((Hecke.one K).cusp.parC w) = a.f.parC w := fun w => by
    rw [complexParameter_of_finite_order _ one_pos hecke_one_pow_one₂, tensorComplexParameter_trivial_right]
  show (∑ w : RP K with w.1.comap (incl h) = v.1, tensorRealParameter₂ (a.f.parR w) ((Hecke.one K).cusp.parR w)) +
    ∑ w : CP K with w.1.comap (incl h) = v.1, weilInductionComplexReal (tensorComplexParameter₂ (a.f.parC w) ((Hecke.one K).cusp.parC w)) = _
  simp only [e1, e2]
theorem pairComplexParameter_pairWithOne (h : k ≤ K) (a : CF K) (ua) (v : CP k) : PairComplexParameter (prA h a ua) v =
    ∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, a.f.parameterAtEmbedding t := by
  have e1 : ∀ t : K →+* ℂ, tensorComplexParameter₂ (a.f.parameterAtEmbedding t) ((Hecke.one K).cusp.parameterAtEmbedding t) = a.f.parameterAtEmbedding t := fun t => by
    rw [embeddingParameter_of_finite_order _ one_pos hecke_one_pow_one₂, tensorComplexParameter_trivial_right]
  show (∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, tensorComplexParameter₂ (a.f.parameterAtEmbedding t) ((Hecke.one K).cusp.parameterAtEmbedding t)) = _
  simp only [e1]
theorem comap_refl (w : InfinitePlace k) : w.comap (incl (le_refl k)) = w := by
  ext x; rfl
theorem sum_fam {M : Type} [AddCommMonoid M] (A : Isob k) (g : CF k → M) :
    ∑ i : Fin A.toList.length, g A.toList[i.1] = (A.map g).sum := by
  rw [Fin.sum_univ_fun_getElem]
  conv_rhs => rw [← Multiset.coe_toList A]
  rw [Multiset.map_coe, Multiset.sum_coe]
theorem pairRealParameter_pairWithOne_refl (h5 : W5) (a : CF k) (ua) (v : RP k) : PhR (prA (le_refl k) a ua) v = a.f.parR v := by
  rw [pairRealParameter_pairWithOne h5]
  have f1 : (Finset.univ.filter fun w : RP k => w.1.comap (incl (le_refl k)) = v.1) = {v} := by
    ext w; simp [comap_refl, Subtype.ext_iff]
  have f2 : (Finset.univ.filter fun w : CP k => w.1.comap (incl (le_refl k)) = v.1) = ∅ := by
    ext w
    simp only [comap_refl, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    intro e
    exact InfinitePlace.not_isReal_iff_isComplex.2 w.2 (e ▸ v.2)
  rw [f1, f2]; simp
theorem pairComplexParameter_pairWithOne_refl (a : CF k) (ua) (v : CP k) : PairComplexParameter (prA (le_refl k) a ua) v = a.f.parC v := by
  rw [pairComplexParameter_pairWithOne]
  have f1 : (Finset.univ.filter fun t : k →+* ℂ => t.comp (incl (le_refl k)) = v.1.embedding) = {v.1.embedding} := by
    ext t
    have : t.comp (incl (le_refl k)) = t := by ext x; rfl
    simp [this]
  rw [f1, Finset.sum_singleton]
  exact GaloisRepresentationBasics.embeddingParam_complex a.f v
theorem sum_pairRealParameter_eq_realParameterOfSum (h5 : W5) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (v : RP k) :
    ∑ i, PhR (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = realParameterOfSum A v := by
  have e : ∀ i, PhR (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = (A.toList[i.1]).f.parR v := fun i => pairRealParameter_pairWithOne_refl h5 _ _ v
  simp only [e]
  rw [sum_fam A fun a => a.f.parR v]; rfl
theorem sum_pairComplexParameter_eq_sumParameter (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) (v : CP k) :
    ∑ i, PairComplexParameter (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = coI A v := by
  have e : ∀ i, PairComplexParameter (BaseChangeAndInduction.Ar.fam (le_refl k) A uA i) v = (A.toList[i.1]).f.parC v := fun i => pairComplexParameter_pairWithOne_refl _ _ v
  simp only [e]
  rw [sum_fam A fun a => a.f.parC v]; rfl
theorem artinRealParameter_add₂ (a b c d : ℕ) : artinRealParameter₂ a b + artinRealParameter₂ c d = artinRealParameter₂ (a + c) (b + d) := by
  simp only [artinRealParameter₂, Multiset.replicate_add]; abel
theorem artinRealParameter_sum₂ {ι : Type} (s : Finset ι) (f g : ι → ℕ) : ∑ i ∈ s, artinRealParameter₂ (f i) (g i) = artinRealParameter₂ (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty => simp [artinRealParameter₂]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, ih, artinRealParameter_add₂]
theorem nsmul_artinRealParameter (n a b : ℕ) : n • artinRealParameter₂ a b = artinRealParameter₂ (n * a) (n * b) := by
  induction n with
  | zero => simp [artinRealParameter₂]
  | succ n ih => rw [succ_nsmul, ih, artinRealParameter_add₂, add_mul, add_mul, one_mul, one_mul]
theorem ind_zero : weilInductionComplexReal {(0, 0)} = artinRealParameter₂ 1 1 := by
  simp [weilInductionComplexReal, SymmetricPowerDeduction.RI.D, artinRealParameter₂]
def pr (h : k ≤ K) (η : Hecke K) (u : η.cusp.Unitary) : UnitaryCuspFormPair k := prA h (cf η.cusp one_pos) u
theorem heckePair_eulerFactor (h : k ≤ K) (η : Hecke K) (u) (v : AutomorphicTensorProduct.Pl k) : (pr h η u).eul v = CMBaseChange.inducedEulerFactor h (CMBaseChange.heckeCharIsobaric η) v := by
  show ∏ w ∈ ov h v, Polynomial.expand ℂ (fd h w) (eulerPolynomial₂ (tens (sat (η.cusp.loc w)) (sat ((Hecke.one K).cusp.loc w)))) = _
  simp only [BaseChangeAndInduction.Ar.sat_one BaseChangeAndInduction.Main.glob, BaseChangeAndInduction.Ar.tens_one]
  rw [CMBaseChange.inducedEulerFactor]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp [satI, CMBaseChange.heckeCharIsobaric]
theorem pairRealParameter_heckePair (h5 : W5) (h : k ≤ K) (η : Hecke K) (u) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1)
    (hp : ∀ w, ∀ y : ℝˣ, 0 < (y : ℝ) → η.re w y = 1) (v : RP k) : ∃ a b : ℕ, PhR (pr h η u) v = artinRealParameter₂ a b ∧
      a + b = (Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1).card +
        2 * (Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1).card ∧
      (a : ℂ) - b = ∑ w : RP K with w.1.comap (incl h) = v.1, ((η.re w (-1) : ℂˣ) : ℂ) := by
  choose e he1 he2 using fun w => parR_fin η w (hp w)
  have e1 : ∀ w, η.cusp.parR w = artinRealParameter₂ (1 - (e w).toNat) (e w).toNat := fun w => by
    rw [he1]; cases e w <;> simp [artinRealParameter₂]
  have e2 : ∀ w, weilInductionComplexReal (η.cusp.parC w) = artinRealParameter₂ 1 1 := fun w => by rw [complexParameter_of_finite_order η r0 hr, ind_zero]
  have e3 : ∀ w, ((1 - (e w).toNat : ℕ) : ℂ) - ((e w).toNat : ℂ) = ((η.re w (-1) : ℂˣ) : ℂ) := fun w => by
    rw [he2]; cases e w <;> simp
  set s := Finset.univ.filter fun w : RP K => w.1.comap (incl h) = v.1 with hs
  set s' := Finset.univ.filter fun w : CP K => w.1.comap (incl h) = v.1 with hs'
  refine ⟨∑ w ∈ s, (1 - (e w).toNat) + ∑ w ∈ s', 1, ∑ w ∈ s, (e w).toNat + ∑ w ∈ s', 1, ?_, ?_, ?_⟩
  · show PhR (prA h (cf η.cusp one_pos) u) v = _
    rw [pairRealParameter_pairWithOne h5]
    show (∑ w ∈ s, η.cusp.parR w) + ∑ w ∈ s', weilInductionComplexReal (η.cusp.parC w) = _
    simp only [e1, e2]
    rw [artinRealParameter_sum₂, artinRealParameter_sum₂, artinRealParameter_add₂]
  · have c1 : ∑ w ∈ s, (1 - (e w).toNat) + ∑ w ∈ s, (e w).toNat = s.card := by
      rw [← Finset.sum_add_distrib, Finset.card_eq_sum_ones]
      refine Finset.sum_congr rfl fun w _ => ?_
      cases e w <;> rfl
    have c2 : ∑ w ∈ s', 1 = s'.card := by simp
    omega
  · rw [Nat.cast_add, Nat.cast_add, add_sub_add_right_eq_sub, Nat.cast_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun w _ => e3 w
theorem pairComplexParameter_heckePair (h : k ≤ K) (η : Hecke K) (u) {r : ℕ} (r0 : 0 < r) (hr : ∀ x, η.χ x ^ r = 1) (v : CP k) :
    PairComplexParameter (pr h η u) v = Multiset.replicate (Finset.univ.filter fun t : K →+* ℂ => t.comp (incl h) = v.1.embedding).card 0 := by
  show PairComplexParameter (prA h (cf η.cusp one_pos) u) v = _
  rw [pairComplexParameter_pairWithOne]
  show ∑ t : K →+* ℂ with t.comp (incl h) = v.1.embedding, η.cusp.parameterAtEmbedding t = _
  simp only [embeddingParameter_of_finite_order η r0 hr]
  rw [Finset.sum_const, Multiset.nsmul_singleton]
  rfl
end ArchimedeanWeilGroup.PairParameters₂
end
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.ParameterMultiplicityCount
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open ArchimedeanWeilGroup.PairParameters₂
theorem exists_artinRealParameter_of_add_eq (X : RealParameter₃) (p q r s : ℕ) (e : X + artinRealParameter₂ p q = artinRealParameter₂ r s) :
    ∃ c d : ℕ, X = artinRealParameter₂ c d ∧ c + p = r ∧ d + q = s := by
  have hxy : ((.inl (false, 0), 0) : SymmetricPowerDeduction.RI × ℝ) ≠ (.inl (true, 0), 0) := by simp
  have hx := congrArg (Multiset.count ((.inl (false, 0), 0) : SymmetricPowerDeduction.RI × ℝ)) e
  have hy := congrArg (Multiset.count ((.inl (true, 0), 0) : SymmetricPowerDeduction.RI × ℝ)) e
  simp only [artinRealParameter₂, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_replicate, if_neg hxy, if_neg hxy.symm,
    add_zero, zero_add] at hx hy
  refine ⟨_, _, ?_, hx, hy⟩
  refine Multiset.ext.2 fun z => ?_
  by_cases z1 : z = (.inl (false, 0), 0)
  · subst z1; simp [artinRealParameter₂, Multiset.count_replicate, hxy.symm]
  by_cases z2 : z = (.inl (true, 0), 0)
  · subst z2; simp [artinRealParameter₂, Multiset.count_replicate, hxy]
  have hz := congrArg (Multiset.count z) e
  have n1 : ((.inl (false, 0), 0) : SymmetricPowerDeduction.RI × ℝ) ≠ z := fun h => z1 h.symm
  have n2 : ((.inl (true, 0), 0) : SymmetricPowerDeduction.RI × ℝ) ≠ z := fun h => z2 h.symm
  simp only [artinRealParameter₂, Multiset.count_add, Multiset.count_replicate, if_neg n1, if_neg n2] at hz ⊢
  omega
theorem cast_toNat (x : ℤ) : ((x.toNat : ℤ)) - (((-x).toNat : ℕ) : ℤ) = x := by omega
theorem cnt_sum {J : Type} [Fintype J] (m : J → ℤ) (a : J → ℕ) (c : ℕ)
    (e : c + ∑ i, (-m i).toNat * a i = ∑ i, (m i).toNat * a i) : (c : ℤ) = ∑ i, m i * a i := by
  have e' : (c : ℤ) + ∑ i, ((-m i).toNat : ℤ) * a i = ∑ i, ((m i).toNat : ℤ) * a i := by exact_mod_cast e
  rw [eq_sub_of_add_eq e', ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [← sub_mul, cast_toNat]
theorem cnt_re {J : Type} [Fintype J] (m : J → ℤ) (a b : J → ℕ) (X : RealParameter₃)
    (e : X + ∑ i, (-m i).toNat • artinRealParameter₂ (a i) (b i) = ∑ i, (m i).toNat • artinRealParameter₂ (a i) (b i)) :
    ∃ c d : ℕ, X = artinRealParameter₂ c d ∧ (c : ℤ) = ∑ i, m i * a i ∧ (d : ℤ) = ∑ i, m i * b i := by
  simp only [nsmul_artinRealParameter] at e
  rw [artinRealParameter_sum₂, artinRealParameter_sum₂] at e
  obtain ⟨c, d, h, h1, h2⟩ := exists_artinRealParameter_of_add_eq _ _ _ _ _ e
  exact ⟨c, d, h, cnt_sum m a c h1, cnt_sum m b d h2⟩
theorem rep_sum {ι : Type} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, Multiset.replicate (f i) (0 : ℤ × ℂ) = Multiset.replicate (∑ i ∈ s, f i) 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Multiset.replicate_add]
theorem cnt_co {J : Type} [Fintype J] (m : J → ℤ) (d : J → ℕ) (Y : ComplexParameter₄)
    (e : Y + ∑ i, (-m i).toNat • Multiset.replicate (d i) (0 : ℤ × ℂ) = ∑ i, (m i).toNat • Multiset.replicate (d i) 0) :
    ∃ c : ℕ, Y = Multiset.replicate c 0 ∧ (c : ℤ) = ∑ i, m i * d i := by
  simp only [Multiset.nsmul_replicate] at e
  rw [rep_sum, rep_sum] at e
  have hc := congrArg Multiset.card e
  simp only [Multiset.card_add, Multiset.card_replicate] at hc
  refine ⟨_, Multiset.eq_replicate.2 ⟨rfl, fun b hb => ?_⟩, cnt_sum m d _ hc⟩
  have : b ∈ Multiset.replicate (∑ i, (m i).toNat * d i) (0 : ℤ × ℂ) := e ▸ Multiset.mem_add.2 (.inl hb)
  exact Multiset.eq_of_mem_replicate this
theorem sum_sig {J M : Type} [Fintype J] [AddCommMonoid M] (n : J → ℕ) (g : J → M) :
    ∑ x : (Σ i, Fin (n i)), g x.1 = ∑ i, n i • g i := by
  rw [Fintype.sum_sigma]; simp
theorem prod_sig {J M : Type} [Fintype J] [CommMonoid M] (n : J → ℕ) (g : J → M) :
    ∏ x : (Σ i, Fin (n i)), g x.1 = ∏ i, g i ^ n i := by
  rw [Fintype.prod_sigma]; simp
theorem snd_eq_zero_of_mem_artinRealParameter₂ {a b : ℕ} {x : SymmetricPowerDeduction.RI × ℝ} (h : x ∈ artinRealParameter₂ a b) : x.2 = 0 := by
  rcases Multiset.mem_add.1 h with h | h <;> rw [Multiset.eq_of_mem_replicate h]
variable {k : Fld} [NumberField k]
theorem complexParameter_eq_replicate_zero_of_family (h : WeakLiftArchimedeanExactness) (h5 : W5) (A : Isob k) (uA : AutomorphicTensorProduct.Unit A) {J : Type} [Fintype J] (m : J → ℤ) (K : J → Fld)
    [∀ i, NumberField (K i)] (le : ∀ i, k ≤ K i) (η : ∀ i, Hecke (K i)) (u : ∀ i, (η i).cusp.Unitary)
    (he : ∀ᶠ v in cofinite, eulerPolynomial₂ (satI A v) * ∏ i, CMBaseChange.inducedEulerFactor (le i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (-m i).toNat =
      ∏ i, CMBaseChange.inducedEulerFactor (le i) (CMBaseChange.heckeCharIsobaric (η i)) v ^ (m i).toNat) :
    (∀ (v : RP k) (a b : J → ℕ), (∀ i, PhR (pr (le i) (η i) (u i)) v = artinRealParameter₂ (a i) (b i)) →
      ∃ c d : ℕ, realParameterOfSum A v = artinRealParameter₂ c d ∧ (c : ℤ) = ∑ i, m i * a i ∧ (d : ℤ) = ∑ i, m i * b i) ∧
    ∀ (v : CP k) (d : J → ℕ), (∀ i, PairComplexParameter (pr (le i) (η i) (u i)) v = Multiset.replicate (d i) 0) →
      ∃ c : ℕ, coI A v = Multiset.replicate c 0 ∧ (c : ℤ) = ∑ i, m i * d i := by
  let pp : J → UnitaryCuspFormPair k := fun i => pr (le i) (η i) (u i)
  let p : Fin A.toList.length ⊕ (Σ i, Fin (-m i).toNat) → UnitaryCuspFormPair k :=
    Sum.elim (BaseChangeAndInduction.Ar.fam (le_refl k) A uA) fun x => pp x.1
  let q : (Σ i, Fin (m i).toNat) → UnitaryCuspFormPair k := fun x => pp x.1
  have eul : ∀ᶠ v in cofinite, ∏ i, (p i).eul v = ∏ j, (q j).eul v := by
    filter_upwards [he] with v hv
    rw [Fintype.prod_sum_type]
    simp only [p, q, Sum.elim_inl, Sum.elim_inr]
    rw [BaseChangeAndInduction.Ar.fam_eul_refl BaseChangeAndInduction.Main.glob, prod_sig (fun i => (-m i).toNat) fun i => (pp i).eul v,
      prod_sig (fun i => (m i).toNat) fun i => (pp i).eul v]
    simpa only [pp, heckePair_eulerFactor] using hv
  obtain ⟨g1, g2⟩ := h k _ _ p q eul
  refine ⟨fun v a b hab => ?_, fun v d hd => ?_⟩
  · have s1 : ∑ i, PhR (p i) v = realParameterOfSum A v + ∑ i, (-m i).toNat • artinRealParameter₂ (a i) (b i) := by
      rw [Fintype.sum_sum_type]
      simp only [p, Sum.elim_inl, Sum.elim_inr]
      rw [sum_pairRealParameter_eq_realParameterOfSum h5, sum_sig (fun i => (-m i).toNat) fun i => PhR (pp i) v]
      simp only [pp, hab]
    have s2 : ∑ j, PhR (q j) v = ∑ i, (m i).toNat • artinRealParameter₂ (a i) (b i) := by
      simp only [q]
      rw [sum_sig (fun i => (m i).toNat) fun i => PhR (pp i) v]
      simp only [pp, hab]
    refine cnt_re m a b _ ?_
    rw [← s1, ← s2]
    refine g1 v fun x hx => ?_
    rw [s1, s2] at hx
    simp only [nsmul_artinRealParameter] at hx
    rw [artinRealParameter_sum₂, artinRealParameter_sum₂] at hx
    rcases Multiset.mem_add.1 hx with hx | hx
    · rcases Multiset.mem_add.1 hx with hx | hx
      · exact TotallyRealFunctoriality.RealPlaceInduction.small_re RankinSelbergTheory.Main.ms uA v x hx
      · rw [snd_eq_zero_of_mem_artinRealParameter₂ hx]; norm_num
    · rw [snd_eq_zero_of_mem_artinRealParameter₂ hx]; norm_num
  · have s1 : ∑ i, PairComplexParameter (p i) v = coI A v + ∑ i, (-m i).toNat • Multiset.replicate (d i) 0 := by
      rw [Fintype.sum_sum_type]
      simp only [p, Sum.elim_inl, Sum.elim_inr]
      rw [sum_pairComplexParameter_eq_sumParameter, sum_sig (fun i => (-m i).toNat) fun i => PairComplexParameter (pp i) v]
      simp only [pp, hd]
    have s2 : ∑ j, PairComplexParameter (q j) v = ∑ i, (m i).toNat • Multiset.replicate (d i) 0 := by
      simp only [q]
      rw [sum_sig (fun i => (m i).toNat) fun i => PairComplexParameter (pp i) v]
      simp only [pp, hd]
    refine cnt_co m d _ ?_
    rw [← s1, ← s2]
    refine g2 v fun x hx => ?_
    rw [s1, s2] at hx
    simp only [Multiset.nsmul_replicate] at hx
    rw [rep_sum, rep_sum] at hx
    rcases Multiset.mem_add.1 hx with hx | hx
    · rcases Multiset.mem_add.1 hx with hx | hx
      · exact TotallyRealFunctoriality.RealPlaceInduction.small_co RankinSelbergTheory.Main.ms uA v x hx
      · rw [Multiset.eq_of_mem_replicate hx]; norm_num
    · rw [Multiset.eq_of_mem_replicate hx]; norm_num
end ArchimedeanWeilGroup.ParameterMultiplicityCount
end
end
section
open NumberField Complex Filter
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWeilGroup.PairCharacters
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open ArchimedeanWeilGroup.PairParameters₂ ArchimedeanWeilGroup.ParameterMultiplicityCount
theorem galoisCharacter_one {k : Fld} {N : ℕ} (ρ : Gal k →* Mat N ℂ) : WeilDeligneTheory.ch ρ 1 = N := by
  have := subgroupExtendByZero_of_mem₂ (fun g : Gal k => (ρ g).trace) (one_mem (Gal k))
  rw [WeilDeligneTheory.ch, this]
  have e : (⟨1, one_mem _⟩ : Gal k) = 1 := rfl
  rw [e, map_one, Matrix.trace_one]; simp
theorem galoisCharacter_eq_trace {k : Fld} {N : ℕ} (ρ : Gal k →* Mat N ℂ) (c : Gal k) : WeilDeligneTheory.ch ρ c = (ρ c).trace :=
  subgroupExtendByZero_of_mem₂ (fun g : Gal k => (ρ g).trace) c.2
end ArchimedeanWeilGroup.PairCharacters
namespace ArchimedeanWeilGroup
open AutomorphicRepresentationsGL hiding WBC
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory AutomorphicTensorProduct BaseChangeAndInduction
open TotallyRealFunctoriality (realParameterOfSum coI)
open ArchimedeanWeilGroup.PairParameters₂ ArchimedeanWeilGroup.ParameterMultiplicityCount ArchimedeanWeilGroup.PairCharacters
theorem infArt (h : WeakLiftArchimedeanExactness) (h5 : W5) (hb : BrG) (hm : MackeyInducedCharacter₃) (he : ArtinEulerFactors₃) : AdmissibleField.In.ArtinExactAtInfinity := by
  intro k _ N ρ A hF hM
  obtain ⟨J, _, m, K, _, χ, hK, hch⟩ := hb k N ρ hF
  have le : ∀ i, k ≤ K i := fun i => (hK i).1
  have fl : ∀ i, SolubleTowers.HasFiniteLevel₅ (χ i) := fun i => (hK i).2
  have hc : ∀ i, Continuous (χ i) := fun i => by
    obtain ⟨L, hL, hl⟩ := fl i
    exact cont_fin hL hl
  choose η ha hfo using fun i => (SolubleTowers.art (K i)).1 (χ i) (fl i)
  have hr : ∀ i, ∃ r : ℕ, 0 < r ∧ ∀ x, (η i).χ x ^ r = 1 := fun i => by
    obtain ⟨r, r0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hfo i)
    exact ⟨r, r0, fun x => by simpa using DFunLike.congr_fun e x⟩
  choose r r0 hr using hr
  have u : ∀ i, (η i).cusp.Unitary := fun i => (Hecke.unitary_iff _).2 (SolubleTowers.InductionMatching.unitary_hecke_of_artin_reciprocity SolubleTowers.art (fl i) (ha i))
  have hp : ∀ i w, ∀ y : ℝˣ, 0 < (y : ℝ) → (η i).re w y = 1 := fun i w => ((ha i).re ClassFieldsTheory.classFieldTheory_of_reciprocity (hc i) w).2
  obtain ⟨G1, G2⟩ := complexParameter_eq_replicate_zero_of_family h h5 A hM.1 m K le η u
    (he k (WeilDeligneTheory.ch ρ) A hM J m K le χ η (fun i => ⟨fl i, ha i⟩) hch)
  have M := fun i => hm k (K i) (le i) (χ i)
  have hN : ∀ τ : k →+* ℂ, ∑ i, (m i : ℂ) * ((Finset.univ.filter fun t : K i →+* ℂ => t.comp (incl (le i)) = τ).card : ℂ) = N := fun τ => by
    rw [← galoisCharacter_one ρ, hch 1 (one_mem _)]
    exact Finset.sum_congr rfl fun i _ => by rw [(M i).1 τ]
  refine ⟨fun w c hcw => ?_, fun w => ?_⟩
  · choose a b hab hs hd using fun i => pairRealParameter_heckePair h5 (le i) (η i) (u i) (r0 i) (hr i) (hp i) w
    obtain ⟨x, y, e, hx, hy⟩ := G1 w a b hab
    have cx : (x : ℂ) = ∑ i, (m i : ℂ) * (a i : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) hx
      push_cast at this; exact this
    have cy : (y : ℂ) = ∑ i, (m i : ℂ) * (b i : ℂ) := by
      have := congrArg (Int.cast : ℤ → ℂ) hy
      push_cast at this; exact this
    refine ⟨x, y, ?_, ?_, e⟩
    · have : ((x + y : ℕ) : ℂ) = N := by
        rw [← hN w.1.embedding]
        push_cast
        rw [cx, cy, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(M i).2.1 w, ← hs i, ← mul_add]
        push_cast; rfl
      exact_mod_cast this
    · choose cw hcw' using fun i => (M i).2.2.1
      rw [← galoisCharacter_eq_trace ρ c, hch c c.2, cx, cy, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_sub, hd i, (M i).2.2.2 w c (cw i) hcw (hcw' i)]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [((ha i).re ClassFieldsTheory.classFieldTheory_of_reciprocity (hc i) v).1 (cw i v) (hcw' i v)]
  · have hd := fun i => pairComplexParameter_heckePair (le i) (η i) (u i) (r0 i) (hr i) w
    obtain ⟨x, e, hx⟩ := G2 w _ hd
    have cx : (x : ℂ) = N := by
      rw [← hN w.1.embedding]
      have := congrArg (Int.cast : ℤ → ℂ) hx
      push_cast at this; exact this
    have : x = N := by exact_mod_cast cx
    rw [← this]; exact e
end ArchimedeanWeilGroup
end
end
