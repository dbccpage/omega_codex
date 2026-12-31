import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergData.NonvanishingRightOfHalf
import Gln.Functoriality.SmallRank.Assembly.BaseChangeAndInduction.ConverseTheorem
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.Main
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
import Gln.Functoriality.SmallRank.Statements.CMFields.InductionDescent
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTransfer.TrivialCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealBaseChange.ArchimedeanSeparation
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.RankOne.AdicHeckeCharacters
import Gln.Functoriality.SmallRank.EllipticCurves.RealJInvariant.QuadraticCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.InertPlaces
import Gln.Functoriality.SmallRank.LocalFields.Completions.LocalDegreeAndNorms
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.BiquadraticEulerPolynomials
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.ArtinCharacters
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.Main
import Gln.Functoriality.SmallRank.Curves.DiagonalCurves.PlacesAndInertia
import Gln.Functoriality.SmallRank.EllipticCurves.GaloisImage.SplitPrimes
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.UnitaryHeckeCharacter
import Gln.Functoriality.SmallRank.EllipticCurves.ComplexMultiplication.FieldTransport
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
section
namespace BaseChangeAndInduction
theorem automorphicInduction_holds : AI2 := ai2 Main.converseTheorem_holds tate_thesis_unitary_hecke Main.gammaComparisonOverExtensions_holds Main.glob AutomorphicTensorProduct.places Main.wOps Main.uniW
  RankinSelbergTheory.Main.sha RankinSelbergTheory.Main.part RankinSelbergTheory.Main.ent RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds RankinSelbergTheory.Main.fe
end BaseChangeAndInduction
end
section
open NumberField Complex Finset
open SymmetricPowerDeduction (RI)
open scoped Classical Real
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.AlgebraicHeckeCharacterPurity
open AutomorphicRepresentationsGL BaseChangeAndInduction BaseChangeAndInduction.Ar LocalHarmonicAnalysis.Lr.G
def GammaComplexQuotient (l : ℤ) (V s : ℂ) : ℂ := RankinSelbergTheory.iC l (s + V) / RankinSelbergTheory.iC l (1 - s - V)
def RealGammaQuotient (e : ℕ) (V s : ℂ) : ℂ := RankinSelbergTheory.iR e (s + V) / RankinSelbergTheory.iR e (1 - s - V)
theorem iR_mul_iR_of_parity_ne {e e' : ℕ} (h : e % 2 ≠ e' % 2) (x : ℂ) : RankinSelbergTheory.iR e x * RankinSelbergTheory.iR e' x = RankinSelbergTheory.iC 0 x := by
  have : (e % 2 = 0 ∧ e' % 2 = 1) ∨ (e % 2 = 1 ∧ e' % 2 = 0) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩
  · simp [RankinSelbergTheory.iR, RankinSelbergTheory.iC, a, b, ← mul_inv, Gammaℝ_mul_Gammaℝ_add_one]
  · simp [RankinSelbergTheory.iR, RankinSelbergTheory.iC, a, b, ← mul_inv, mul_comm (Gammaℝ (x + 1)), Gammaℝ_mul_Gammaℝ_add_one]
theorem Rf_mul_Rf_of_parity_ne {e e' : ℕ} (h : e % 2 ≠ e' % 2) (V s : ℂ) : RealGammaQuotient e V s * RealGammaQuotient e' V s = GammaComplexQuotient 0 V s := by
  simp only [RealGammaQuotient, GammaComplexQuotient, div_mul_div_comm, iR_mul_iR_of_parity_ne h]
theorem GammaC_mul_GammaC_one_sub (x : ℂ) : Gammaℂ x * Gammaℂ (1 - x) = 2 / sin (π * x) := by
  have p : (2 * (π : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have h2 : (2 * (π : ℂ)) ^ (-x) * (2 * (π : ℂ)) ^ (-(1 - x)) = (2 * (π : ℂ))⁻¹ := by
    rw [← cpow_add _ _ p, show -x + -(1 - x) = -1 by ring, cpow_neg_one]
  have p' : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [Gammaℂ_def, Gammaℂ_def, show ∀ a b c d : ℂ, 2 * a * b * (2 * c * d) = 4 * (a * c) * (b * d) by intros; ring, h2,
    Gamma_mul_Gamma_one_sub]
  field_simp; ring
theorem GammaC_ratio_mul_shift (t : ℂ) (k : ℕ) (h : sin (π * t) ≠ 0) : Gammaℂ (1 - t) / Gammaℂ t * (Gammaℂ (1 - (t - k)) / Gammaℂ (t - k)) =
    (-1) ^ k * (Gammaℂ (1 - (t - k)) / Gammaℂ t * (Gammaℂ (1 - (t - k)) / Gammaℂ t)) := by
  have s2 : sin (π * (t - k)) = (-1) ^ k * sin (π * t) := by
    have := sin_antiperiodic.sub_nat_mul_eq (x := π * t) k
    rw [← this]; congr 1; ring
  have e1 := GammaC_mul_GammaC_one_sub t
  have e2 := GammaC_mul_GammaC_one_sub (t - k)
  rw [s2] at e2
  have q : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  have q0 : ((-1 : ℂ) ^ k) ≠ 0 := by simp
  have r1 : Gammaℂ t * Gammaℂ (1 - t) ≠ 0 := by rw [e1]; exact div_ne_zero two_ne_zero h
  have r2 : Gammaℂ (t - k) * Gammaℂ (1 - (t - k)) ≠ 0 := by rw [e2]; exact div_ne_zero two_ne_zero (mul_ne_zero q0 h)
  have a0 := left_ne_zero_of_mul r1
  have a1 := right_ne_zero_of_mul r1
  have b0 := left_ne_zero_of_mul r2
  have b1 := right_ne_zero_of_mul r2
  have key : Gammaℂ t * Gammaℂ (1 - t) = (-1) ^ k * (Gammaℂ (t - k) * Gammaℂ (1 - (t - k))) := by
    rw [e1, e2]; field_simp
  have hB : Gammaℂ (1 - t) = (-1) ^ k * (Gammaℂ (t - k) * Gammaℂ (1 - (t - k))) / Gammaℂ t := by
    rw [eq_div_iff a0]; linear_combination key
  rw [hB]; field_simp
theorem Gf_eq_GammaC_div (l : ℤ) (V s : ℂ) : GammaComplexQuotient l V s = Gammaℂ (1 - s - V + (l.natAbs : ℂ) / 2) / Gammaℂ (s + V + (l.natAbs : ℂ) / 2) := by
  simp only [GammaComplexQuotient, RankinSelbergTheory.iC, inv_div_inv]
theorem Gf_neg_left (l : ℤ) (V s : ℂ) : GammaComplexQuotient (-l) V s = GammaComplexQuotient l V s := by simp only [Gf_eq_GammaC_div, Int.natAbs_neg]
theorem Gf_discrete_series_block (k : ℕ) (V : ℂ) : MeromorphicEq (fun s => GammaComplexQuotient 0 (V + (k : ℂ) / 2) s * GammaComplexQuotient 0 (V - (k : ℂ) / 2) s)
    fun s => (-1) ^ k * (GammaComplexQuotient k V s * GammaComplexQuotient (-(k : ℤ)) V s) := by
  have M : IsMeromorphicNowhereLocallyZero fun s => sin (π * (s + V + (k : ℂ) / 2)) := by
    refine isMeromorphicNowhereLocallyZero_of_entire (z := 1 / 2 - V - (k : ℂ) / 2) (by fun_prop) ?_
    have p' : (π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    show sin (π * (1 / 2 - V - (k : ℂ) / 2 + V + (k : ℂ) / 2)) ≠ 0
    rw [show (π : ℂ) * (1 / 2 - V - (k : ℂ) / 2 + V + (k : ℂ) / 2) = π / 2 by ring, sin_pi_div_two]
    exact one_ne_zero
  filter_upwards [M.ne] with s hs
  have := GammaC_ratio_mul_shift _ k hs
  have n1 : (((k : ℤ).natAbs : ℕ) : ℂ) = k := by simp
  rw [Gf_neg_left, Gf_eq_GammaC_div 0, Gf_eq_GammaC_div 0, Gf_eq_GammaC_div k, n1]
  simp only [Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero]
  have E : ∀ x y : ℂ, x = y → Gammaℂ x = Gammaℂ y := fun _ _ h => by rw [h]
  rw [E (1 - s - (V + (k : ℂ) / 2)) (1 - (s + V + (k : ℂ) / 2)) (by ring), E (s + (V + (k : ℂ) / 2)) (s + V + (k : ℂ) / 2) (by ring),
    E (1 - s - (V - (k : ℂ) / 2)) (1 - (s + V + (k : ℂ) / 2 - k)) (by ring), E (s + (V - (k : ℂ) / 2)) (s + V + (k : ℂ) / 2 - k) (by ring),
    E (1 - s - V + (k : ℂ) / 2) (1 - (s + V + (k : ℂ) / 2 - k)) (by ring)]
  exact this
theorem meromorphic_iR_one_sub (e : ℕ) (U : ℂ) : IsMeromorphicNowhereLocallyZero fun s => RankinSelbergTheory.iR e (1 - s - U) := by
  refine isMeromorphicNowhereLocallyZero_of_entire (z := -1 - U) (differentiable_Gammaℝ_inv.comp (by fun_prop)) ?_
  show RankinSelbergTheory.iR e (1 - (-1 - U) - U) ≠ 0
  refine inv_ne_zero (Gammaℝ_ne_zero_of_re_pos ?_)
  have : (1 - (-1 - U) - U + ((e % 2 : ℕ) : ℂ)).re = 2 + ((e % 2 : ℕ) : ℝ) := by simp; ring
  rw [this]; positivity
theorem meromorphic_iC_one_sub (l : ℤ) (U : ℂ) : IsMeromorphicNowhereLocallyZero fun s => RankinSelbergTheory.iC l (1 - s - U) :=
  TotallyRealFunctoriality.InductionCentralCharacter.mer_iC_comp_of_differentiable l (fun s => 1 - s - U) ((l.natAbs : ℂ) / 2 - U) (by ring) (by fun_prop)
variable {M : Type} [CommMonoid M] {n : ℕ}
def BlockGammaFactor (F : ℕ × ℂ → M) : RI × ℝ → ℕ → M
  | (.inl c, x), _ => F (c.1.toNat, x + c.2 * I)
  | (.inr c, x), ε => F ((c.1 : ℕ) + 1 + ε, x + c.2 * I + ((c.1 : ℕ) : ℂ) / 2) * F (ε, x + c.2 * I - ((c.1 : ℕ) : ℂ) / 2)
theorem prod_eq_prod_blockGammaFactor {β : SymplecticTransfer.Blocks n} {a : Fin β.r → RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (F : ℕ × ℂ → M) :
    ∏ i, F (InducingCharacterData β a ε i) = ∏ b, BlockGammaFactor F (a b) (ε b) := by
  rw [← Fintype.prod_fiberwise β.blk]
  refine prod_congr rfl fun i _ => ?_
  have := a0 i
  rcases e : a i with ⟨c | c, y⟩ <;> rw [e] at this
  · rw [prod_congr rfl (g := fun _ => BlockGammaFactor F (.inl c, y) (ε i)) fun x _ => by simp only [InducingCharacterData, x.2, e, BlockGammaFactor],
      prod_const, card_univ, this]; simp [RI.dim]
  · obtain ⟨x, y, h1, h2⟩ := AutomorphicRepresentationsGL.Loc.two this
    rw [Fintype.prod_eq_mul x y (fun z => h1.ne (congrArg _ z)) fun z hz => absurd (h2 z) (not_or.2 hz)]
    have hx : ∃ b, x.1 < b ∧ β.blk b = i := ⟨y, h1, y.2⟩
    have hy : ¬ ∃ b, y.1 < b ∧ β.blk b = i := by
      rintro ⟨b, b1, b2⟩
      rcases h2 ⟨b, b2⟩ with rfl | rfl
      exacts [lt_asymm h1 b1, lt_irrefl _ b1]
    simp only [InducingCharacterData, x.2, y.2, e, hx, hy, if_true, if_false, BlockGammaFactor]
theorem resRC_prod {ι : Type} [Fintype ι] (a : ι → RI × ℝ) (f : ℤ × ℂ → ℂ) :
    ((restrictRealParameterToComplex (univ.val.map a)).map f).prod = ∏ b, ((restrictRealParameterToComplex {a b}).map f).prod := by
  simp only [restrictRealParameterToComplex, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map, Multiset.singleton_bind]
  rfl
theorem real_blk (v : ℂ) (a : RI × ℝ) (d : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (BlockGammaFactor (fun p => GammaComplexQuotient 0 (p.2 + v)) a d)
    fun s => c * ((restrictRealParameterToComplex {a}).map fun x => GammaComplexQuotient (x.1 + 0) (x.2 + v) s).prod := by
  rcases a with ⟨c | ⟨k, t⟩, x⟩
  · exact ⟨1, one_ne_zero, MeromorphicEq.of_eq fun s => by simp [BlockGammaFactor, restrictRealParameterToComplex]⟩
  · refine ⟨(-1) ^ (k : ℕ), by simp, (MeromorphicEq.of_eq fun s => ?_).trans (((Gf_discrete_series_block k (x + t * I + v))).trans (MeromorphicEq.of_eq fun s => ?_))⟩
    · simp only [BlockGammaFactor, Pi.mul_apply]
      congr 2 <;> ring
    · simp [restrictRealParameterToComplex]
theorem real_all {β : SymplecticTransfer.Blocks n} {a : Fin β.r → RI × ℝ} (ε) (a0 : ∀ i, Fintype.card (β.B i) = (a i).1.dim) (v : ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => ∏ i, GammaComplexQuotient 0 ((InducingCharacterData β a ε i).2 + v) s)
      fun s => c * ((restrictRealParameterToComplex (univ.val.map a)).map fun x => GammaComplexQuotient (x.1 + 0) (x.2 + v) s).prod := by
  choose c h0 h using fun b => real_blk v (a b) (ε b)
  refine ⟨∏ b, c b, prod_ne_zero_iff.2 fun b _ => h0 b, (MeromorphicEq.of_eq fun s => ?_).trans
    ((MeromorphicEq.prod univ fun b _ => h b).trans (MeromorphicEq.of_eq fun s => ?_))⟩
  · have := congrFun (prod_eq_prod_blockGammaFactor ε a0 (M := ℂ → ℂ) fun p => GammaComplexQuotient 0 (p.2 + v)) s
    simpa only [Finset.prod_apply] using this
  · rw [resRC_prod, Finset.prod_mul_distrib]
end EllipticTateModule.UnitaryHeckeCharacterCM.AlgebraicHeckeCharacterPurity
end
end
section
open NumberField Complex Finset InfinitePlace
open ComplexEmbedding (conjugate)
open SymmetricPowerDeduction (RI)
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.AlgebraicHeckeCharacterPurity
open AutomorphicRepresentationsGL BaseChangeAndInduction BaseChangeAndInduction.Ar
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem fib_mk (φ : K →+* ℂ) : univ.filter (fun ψ : K →+* ℂ => InfinitePlace.mk ψ = InfinitePlace.mk φ) = {φ, conjugate φ} := by
  ext ψ
  simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, InfinitePlace.mk_eq_iff]
  have cc : ∀ τ : K →+* ℂ, conjugate (conjugate τ) = τ := embeddingConj_embeddingConj
  constructor
  · rintro (h | h)
    · first | exact .inl h | exact .inr (by rw [← h, cc])
    · first | exact .inl h | exact .inr (by rw [← h, cc])
  · rintro (h | h)
    · first | exact .inr h | exact .inl h
    · first | exact .inr (by rw [h, cc]) | exact .inl (by rw [h, cc])
theorem prod_emb {M : Type} [CommMonoid M] (F : (K →+* ℂ) → M) :
    ∏ φ, F φ = (∏ w : RP K, F w.1.embedding) * ∏ w : CP K, (F w.1.embedding * F (conjugation₂ w.1.embedding)) := by
  rw [← prod_fiberwise univ (fun φ => InfinitePlace.mk φ) F,
    ← Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K => w.IsReal)]
  congr 1
  · refine prod_equiv (Equiv.refl _) (by simp) fun w _ => ?_
    have e := fib_mk w.1.embedding
    rw [mk_embedding] at e
    rw [e, show conjugate w.1.embedding = conjugation₂ w.1.embedding from rfl, embeddingConj_real w]
    simp
  · refine prod_equiv (Equiv.subtypeEquivRight fun w => not_isReal_iff_isComplex) (by simp) fun w _ => ?_
    have e := fib_mk w.1.embedding
    rw [mk_embedding] at e
    have hc : w.1.IsComplex := not_isReal_iff_isComplex.1 w.2
    rw [e]
    exact prod_pair (fun h => embeddingConj_complex_ne ⟨w.1, hc⟩ h.symm)
theorem gR_sum_eq_prod {ι : Type} (t : Finset ι) (f : ι → Multiset (ℤ × ℂ)) (s : ℂ) : BaseChangeAndInduction.Ar.gR (∑ i ∈ t, f i) s = ∏ i ∈ t, BaseChangeAndInduction.Ar.gR (f i) s := by
  induction t using Finset.induction_on with
  | empty => simp [BaseChangeAndInduction.Ar.gR]
  | insert _ _ h ih => rw [sum_insert h, prod_insert h, ← ih]; simp only [BaseChangeAndInduction.Ar.gR, Multiset.map_add, Multiset.prod_add]
theorem gR_twist_eq_prod_Gf (X : Multiset (ℤ × ℂ)) (p : ℤ × ℂ) (s : ℂ) : BaseChangeAndInduction.Ar.gR (X.bind fun x => ({p} : Multiset _).map fun y => (x.1 + y.1, x.2 + y.2)) s =
    (X.map fun x => GammaComplexQuotient (x.1 + p.1) (x.2 + p.2) s).prod := by
  simp [BaseChangeAndInduction.Ar.gR, Multiset.map_bind, Multiset.prod_bind, GammaComplexQuotient]
theorem hk {k : CharactersWithLocalConditions.Fld} [NumberField k] (μ : Hecke k) : ∃ (e : RP k → Bool) (u : RP k → ℂ) (l : CP k → ℤ) (z : CP k → ℂ),
    RankinSelbergTheory.Ind μ.cusp (fun w _ => (e w).toNat) (fun w _ => u w) (fun w _ => l w) (fun w _ => z w) ∧
    (∀ w, (μ.re w (-1) : ℂ) = (-1) ^ (e w).toNat) ∧ (∀ w : RP k, μ.cusp.parameterAtEmbedding w.1.embedding = {(0, u w)}) ∧
    (∀ w : CP k, μ.cusp.parameterAtEmbedding w.1.embedding = {(l w, z w)}) ∧ ∀ w : CP k, μ.cusp.parameterAtEmbedding (conjugation₂ w.1.embedding) = {(-l w, z w)} := by
  have B := LocalHarmonicAnalysis.locAll.2.1
  choose e t x h using fun w => char_real _ (μ.re_cont w)
  choose l z pc hc using fun w => μ.exists_complexParam_cusp B w
  refine ⟨e, fun w => x w + t w * I, l, z, TotallyRealFunctoriality.RealPlaceInduction.ind_of μ _ _ _ _ h hc, fun w => ?_, fun w => ?_, fun w => ?_, fun w => ?_⟩
  · rw [h w (-1)]; simp [chR]
  · rw [embeddingParam_eq_embeddingCases, embeddingCases_real, μ.parR_cusp B w _ _ _ (h w)]; simp [restrictRealParameterToComplex]
  · rw [embeddingParam_eq_embeddingCases, embeddingCases_complex, pc]
  · rw [embeddingParam_eq_embeddingCases, embeddingCases_conj, pc]; rfl
theorem ind_std (π : Cusp K (Fin n)) : ∃ e u l z, RankinSelbergTheory.Ind π e u l z ∧
    (∀ (w : RP K) (v : ℂ), ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => ∏ i, GammaComplexQuotient 0 (u w i + v) s)
      fun s => c * ((π.parameterAtEmbedding w.1.embedding).map fun x => GammaComplexQuotient (x.1 + 0) (x.2 + v) s).prod) ∧
    ∀ w : CP K, π.parC w = univ.val.map fun i => (l w i, z w i) := by
  have B := LocalHarmonicAnalysis.locAll.2.1 K n π
  choose β a ε a0 _ pa mp using fun w => ((B.1 w).1 _).2 rfl
  choose A _ hA hM using fun w => ((B.2 w).1 _).2 rfl
  refine ⟨fun w i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData (β w) (a w) (ε w) i).1, fun w i => (LocalHarmonicAnalysis.Lr.G.InducingCharacterData (β w) (a w) (ε w) i).2,
    fun w i => (A w i).1, fun w i => (A w i).2, ⟨fun w => ⟨realStandardModule (β w) (a w) (ε w), ?_, ?_, mp w⟩,
    fun w => ⟨_, le_rfl, Loc.isGK_span_prin, hM w⟩⟩, fun w v => ?_, hA⟩
  · exact Submodule.span_mono fun _ h => (funext (LocalHarmonicAnalysis.Lr.G.realInducingCharacter_eq_realCharacter (β w) (a w) (ε w)) :) ▸ h.1
  · exact Loc.realStandardModule_eq_span (β w) (a w) (ε w) ▸ Loc.isLieKModule_span_standard
  · obtain ⟨c, h0, h⟩ := real_all (ε w) (a0 w) v
    rw [embeddingParam_eq_embeddingCases, embeddingCases_real, pa w]
    exact ⟨c, h0, h⟩
theorem gam_q (G : RankinSelbergTheory.GodementJacquetGammaFactor) {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : Cusp k (Fin n)} {χ : Cusp k (Fin 1)} {e u l z e' u' l' z'} {a b : ℂ → ℂ}
    (h0 : 0 < n) (uπ : π.Unitary) (uχ : χ.Unitary) (i : RankinSelbergTheory.Ind π e u l z) (i' : RankinSelbergTheory.Ind χ e' u' l' z') (g : RankinSelbergTheory.Gam π χ a b) :
    ∃ c : ℂ, c ≠ 0 ∧ MeromorphicEq (fun s => a s / b s) fun s => c * ((∏ w, ∏ i, RealGammaQuotient (e w i + e' w 0) (u w i + u' w 0) s) *
      ∏ w, ∏ i, GammaComplexQuotient (l w i + l' w 0) (z w i + z' w 0) s) := by
  obtain ⟨c, c0, h⟩ := G k n π χ e u l z e' u' l' z' a b h0 uπ uχ i i' g
  have mb := BaseChangeAndInduction.Ar.meromorphic_of_gammaFactor₂ g
  have mA : IsMeromorphicNowhereLocallyZero fun s => (∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w 0) (1 - s - (u w i + u' w 0))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w 0) (1 - s - (z w i + z' w 0)) :=
    (IsMeromorphicNowhereLocallyZero.prod _ fun w _ => IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_iR_one_sub _ _).mul (IsMeromorphicNowhereLocallyZero.prod _ fun w _ => IsMeromorphicNowhereLocallyZero.prod _ fun i _ => meromorphic_iC_one_sub _ _)
  refine ⟨c, c0, ?_⟩
  filter_upwards [mb.ne, mA.ne] with s h1 h2
  have h3 := h s
  have p1 := left_ne_zero_of_mul h2
  have p2 := right_ne_zero_of_mul h2
  simp only [RealGammaQuotient, GammaComplexQuotient, prod_div_distrib]
  rw [div_eq_iff h1]
  field_simp
  linear_combination h3
theorem Yt_prod_Gf_places {k : Type} [Field k] [NumberField k] (π : Cusp k (Fin n)) (μ : Cusp k (Fin 1)) {U : RP k → ℂ} {L : CP k → ℤ} {Z : CP k → ℂ}
    {l : CP k → Fin n → ℤ} {z : CP k → Fin n → ℂ} (hr : ∀ w : RP k, μ.parameterAtEmbedding w.1.embedding = {(0, U w)})
    (hc : ∀ w : CP k, μ.parameterAtEmbedding w.1.embedding = {(L w, Z w)}) (hd : ∀ w : CP k, μ.parameterAtEmbedding (conjugation₂ w.1.embedding) = {(-L w, Z w)})
    (hC : ∀ w : CP k, π.parC w = univ.val.map fun i => (l w i, z w i)) (s : ℂ) :
    BaseChangeAndInduction.Ar.gR (ArchimedeanTwistCharacters π μ) s = (∏ w : RP k, ((π.parameterAtEmbedding w.1.embedding).map fun x => GammaComplexQuotient (x.1 + 0) (x.2 + U w) s).prod) *
      ∏ w : CP k, ∏ i, (GammaComplexQuotient (l w i + L w) (z w i + Z w) s * GammaComplexQuotient (l w i + L w) (z w i + Z w) s) := by
  rw [ArchimedeanTwistCharacters, gR_sum_eq_prod, prod_emb]
  congr 1
  · refine prod_congr rfl fun w _ => ?_
    rw [hr, gR_twist_eq_prod_Gf]
  · refine prod_congr rfl fun w _ => ?_
    rw [hc, hd, gR_twist_eq_prod_Gf, gR_twist_eq_prod_Gf, embeddingParam_eq_embeddingCases, embeddingCases_complex, embeddingCases_conj, hC, prod_mul_distrib]
    simp only [Multiset.map_map, Function.comp_def]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun i _ => ?_)
    rw [← neg_add, Gf_neg_left]
end EllipticTateModule.UnitaryHeckeCharacterCM.AlgebraicHeckeCharacterPurity
end
end
section
open NumberField IsDedekindDomain Finset
open NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.AlgebraicHeckeCharacterPurity
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K]
theorem lat_const (b : InfinitePlace K → ℝ)
    (h : ∀ u : (𝓞 K)ˣ, ∑ w, b w * ((w.mult : ℝ) * Real.log (w (u : K))) = 0) (w) : b w = b w₀ := by
  by_cases e : w = w₀
  · rw [e]
  let φ : logSpace K →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ fun w' : {w : InfinitePlace K // w ≠ w₀} => b w'.1 - b w₀
  have z : φ = 0 := by
    refine LinearMap.ext_on (unitLattice_span_eq_top K) ?_
    rintro _ ⟨x, -, rfl⟩
    have s := sum_mult_mul_log (Additive.toMul x)
    have hh := h (Additive.toMul x)
    have s2 : ∑ w : InfinitePlace K, (b w - b w₀) * ((w.mult : ℝ) * Real.log (w ((Additive.toMul x : (𝓞 K)ˣ) : K))) = 0 := by
      simp only [sub_mul, sum_sub_distrib, hh, ← mul_sum, s]; simp
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at s2
    simp only [sub_self, zero_mul, zero_add] at s2
    simp only [φ, Fintype.linearCombination_apply, LinearMap.zero_apply]
    refine Eq.trans (sum_congr rfl fun w' _ => ?_) s2
    erw [logEmbedding_component]
    rw [smul_eq_mul, mul_comm]; rfl
  have := LinearMap.congr_fun z (Pi.single ⟨w, e⟩ 1)
  simp only [φ, Fintype.linearCombination_apply_single, LinearMap.zero_apply, one_smul] at this
  linarith
def yU : (𝓞 K)ˣ →* (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (FiniteAdeleRing.unitEmbedding (𝓞 K) K).comp (Units.map (algebraMap (𝓞 K) K).toMonoidHom)
theorem valuation_yU_le_one (u : (𝓞 K)ˣ) (v) : Valued.v ((yU u).val v) ≤ 1 := by
  have e := HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (algebraMap (𝓞 K) K u)
  exact e.le.trans (v.valuation_le_one _)
theorem fin_norm (η : Hecke K) (u : (𝓞 K)ˣ) : ‖((η.χ.comp ((MonoidHom.inr _ _).comp yU)) u : ℂ)‖ = 1 := by
  let g : (𝓞 K)ˣ →* ℂˣ := η.χ.comp ((MonoidHom.inr _ _).comp yU)
  have cn : Continuous fun c : (FiniteAdeleRing (𝓞 K) K)ˣ => (η.χ (1, c) : ℂ) :=
    Units.continuous_val.comp (η.cont.comp (continuous_const.prodMk continuous_id))
  obtain ⟨C, hC⟩ := (LocalCoefficients.Gal.cptU (k := K)).exists_bound_of_continuousOn cn.continuousOn
  have B : ∀ u (n : ℕ), ‖(g u : ℂ)‖ ^ n ≤ C := fun u n => by
    have := hC (yU (u ^ n)) ⟨valuation_yU_le_one _, fun v => by rw [← map_inv]; exact valuation_yU_le_one _ v⟩
    have e : (η.χ (1, yU (u ^ n)) : ℂ) = (g u : ℂ) ^ n := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow]; rfl
    rwa [e, norm_pow] at this
  have L : ∀ u, ‖(g u : ℂ)‖ ≤ 1 := fun u => by_contra fun h => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    exact absurd (B u n) (not_le.2 hn)
  have m : ‖(g u : ℂ)‖ * ‖(g u⁻¹ : ℂ)‖ = 1 := by
    rw [← norm_mul, ← Units.val_mul, ← map_mul]; simp
  exact le_antisymm (L u) (by nlinarith [mul_le_mul_of_nonneg_left (L u⁻¹) (norm_nonneg (g u : ℂ))])
theorem norm_unit [IsTotallyComplex K] (η : Hecke K) (a : (K →+* ℂ) → ℤ) (h : LocalCoefficients.Alg η a) (u : (𝓞 K)ˣ) :
    ∏ τ : K →+* ℂ, ‖τ (u : K)‖ ^ a τ = 1 := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  let U : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
  have D : principalIdele₂ K U = ((principalIdele₂ K U).1, 1) * (1, yU u) := Prod.ext (by simp) (by simp; rfl)
  have A := h ((principalIdele₂ K U).1, 1) rfl (fun w => isEmptyElim w)
  have it : ∀ τ : K →+* ℂ, (WeilDeligneTheory.R.archimedeanComponentAt τ ((principalIdele₂ K U).1, 1) : ℂ) = τ (u : K) := fun τ => by
    have e : WeilDeligneTheory.R.archimedeanComponentAt τ (principalIdele₂ K U) = WeilDeligneTheory.R.archimedeanComponentAt τ ((principalIdele₂ K U).1, 1) := by
      conv_lhs => rw [D]
      rw [map_mul, WeilDeligneTheory.R.iAt_fin τ (x := (1, yU u)) rfl, mul_one]
    rw [← e]
    exact WeilDeligneTheory.R.archimedeanComponentAt_principal τ U
  have N : ‖(η.χ ((principalIdele₂ K U).1, 1) : ℂ)‖ = 1 := by
    have t := η.triv U
    rw [D, map_mul] at t
    have := congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) t
    simp only [Units.val_mul, norm_mul, Units.val_one, norm_one] at this
    have f := fin_norm η u
    have f' : ‖(η.χ (1, yU u) : ℂ)‖ = 1 := f
    rwa [f', mul_one] at this
  rw [A, Units.coe_prod, norm_prod] at N
  have tm : ∀ τ : K →+* ℂ, ‖((WeilDeligneTheory.R.archimedeanComponentAt τ ((principalIdele₂ K U).1, 1) ^ (-a τ) : ℂˣ) : ℂ)‖ = (‖τ (u : K)‖ ^ a τ)⁻¹ := fun τ => by
    rw [Units.val_zpow_eq_zpow_val, norm_zpow, it, zpow_neg]
  simp only [tm] at N
  rw [prod_inv_distrib] at N
  exact inv_eq_one.1 N
theorem exists_weight_add_conj_eq_const [IsTotallyComplex K] (η : Hecke K) (a : (K →+* ℂ) → ℤ) (h : LocalCoefficients.Alg η a) :
    ∃ c : ℤ, ∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = c := by
  have : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  let b : InfinitePlace K → ℤ := fun w => a w.embedding + a (conjugation₂ w.embedding)
  have hb : ∀ u : (𝓞 K)ˣ, ∑ w, (b w : ℝ) * ((w.mult : ℝ) * Real.log (w (u : K))) = 0 := fun u => by
    have N := norm_unit η a h u
    rw [prod_emb, Fintype.prod_empty, one_mul] at N
    have n0 : ∀ w : InfinitePlace K, w (u : K) ≠ 0 := fun w => by simp
    have t : ∀ w : CP K, ‖w.1.embedding (u : K)‖ ^ a w.1.embedding * ‖conjugation₂ w.1.embedding (u : K)‖ ^ a (conjugation₂ w.1.embedding) =
        w.1 (u : K) ^ b w.1 := fun w => by
      rw [show ‖conjugation₂ w.1.embedding (u : K)‖ = ‖w.1.embedding (u : K)‖ from Complex.norm_conj _,
        InfinitePlace.norm_embedding_eq, zpow_add₀ (n0 w.1)]
    simp only [t] at N
    have L := congrArg Real.log N
    rw [Real.log_prod (fun w _ => zpow_ne_zero _ (n0 w.1)), Real.log_one] at L
    simp only [Real.log_zpow] at L
    rw [← Fintype.sum_equiv (Equiv.subtypeUnivEquiv (fun w => IsTotallyComplex.isComplex w))
      (fun w : CP K => (b w.1 : ℝ) * ((w.1.mult : ℝ) * Real.log (w.1 (u : K)))) _ fun w => rfl]
    have m : ∀ w : CP K, (w.1.mult : ℝ) = 2 := fun w => by
      rw [InfinitePlace.mult_isComplex w]; norm_num
    simp only [m]
    rw [show ∑ w : CP K, (b w.1 : ℝ) * (2 * Real.log (w.1 (u : K))) = 2 * ∑ w : CP K, (b w.1 : ℝ) * Real.log (w.1 (u : K)) by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring, L, mul_zero]
  have key := fun w => lat_const (fun w => (b w : ℝ)) hb w
  refine ⟨b w₀, fun τ => ?_⟩
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · exact isEmptyElim w
  · exact_mod_cast key w.1
  · rw [embeddingConj_embeddingConj, add_comm]; exact_mod_cast key w.1
end EllipticTateModule.UnitaryHeckeCharacterCM.AlgebraicHeckeCharacterPurity
end
end
section
open NumberField Complex Finset
open scoped Classical
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
open AutomorphicRepresentationsGL BaseChangeAndInduction AlgebraicHeckeCharacterPurity
theorem signTwistGammaProduct_of_godementJacquet (G : RankinSelbergTheory.GodementJacquetGammaFactor) : T.SignTwistGammaProduct := fun _ k _ n π μ μ' a b a' b' h0 uπ uμ uμ' hp hs g g' => by
  obtain ⟨e, u, l, z, hI, hR, hC⟩ := ind_std π
  obtain ⟨E, U, L, Z, I1, s1, r1, c1, d1⟩ := hk μ
  obtain ⟨E', U', L', Z', I2, s2, r2, c2, d2⟩ := hk μ'
  obtain rfl : U = U' := funext fun w => by
    have := hp w.1.embedding
    rw [r1, r2] at this
    exact (Prod.ext_iff.1 (Multiset.singleton_inj.1 this)).2.symm
  obtain ⟨rfl, rfl⟩ : L = L' ∧ Z = Z' := by
    have h : ∀ w : CP k, L' w = L w ∧ Z' w = Z w := fun w => by
      have := hp w.1.embedding
      rw [c1, c2] at this
      exact Prod.ext_iff.1 (Multiset.singleton_inj.1 this)
    exact ⟨funext fun w => (h w).1.symm, funext fun w => (h w).2.symm⟩
  have par : ∀ w (x : ℕ), (x + (E w).toNat) % 2 ≠ (x + (E' w).toNat) % 2 := fun w x => by
    have h1 : ∀ p q : Bool, ((-1 : ℂ) ^ p.toNat = -(-1) ^ q.toNat) → (x + p.toNat) % 2 ≠ (x + q.toNat) % 2 := fun p q h => by
      cases p <;> cases q <;> first | (norm_num at h; done) | (simp only [Bool.toNat_false, Bool.toNat_true]; omega)
    have := hs w
    rw [s1, s2] at this
    exact h1 _ _ this
  obtain ⟨c, c0, q⟩ := gam_q G h0 uπ ((Hecke.unitary_iff μ).2 uμ) hI I1 g
  obtain ⟨c', c0', q'⟩ := gam_q G h0 uπ ((Hecke.unitary_iff μ').2 uμ') hI I2 g'
  choose C C0 hW using fun w => hR w (U w)
  refine ⟨c * c' * ∏ w, C w, mul_ne_zero (mul_ne_zero c0 c0') (prod_ne_zero_iff.2 fun w _ => C0 w), (q.mul q').trans ?_⟩
  have W := MeromorphicEq.prod univ fun w _ => hW w
  refine (MeromorphicEq.of_eq fun s => ?_).trans ((MeromorphicEq.mul (MeromorphicEq.rfl (f := fun s => c * c' * ∏ w : CP k, ∏ i,
    (GammaComplexQuotient (l w i + L w) (z w i + Z w) s * GammaComplexQuotient (l w i + L w) (z w i + Z w) s))) W).trans (MeromorphicEq.of_eq fun s => ?_))
  · have r : (∏ w, ∏ i, RealGammaQuotient (e w i + (E w).toNat) (u w i + U w) s) * ∏ w, ∏ i, RealGammaQuotient (e w i + (E' w).toNat) (u w i + U w) s =
        ∏ w, ∏ i, GammaComplexQuotient 0 (u w i + U w) s := by
      simp only [← prod_mul_distrib, Rf_mul_Rf_of_parity_ne (par _ _)]
    have t : (∏ w, ∏ i, GammaComplexQuotient (l w i + L w) (z w i + Z w) s) * ∏ w, ∏ i, GammaComplexQuotient (l w i + L w) (z w i + Z w) s =
        ∏ w, ∏ i, (GammaComplexQuotient (l w i + L w) (z w i + Z w) s * GammaComplexQuotient (l w i + L w) (z w i + Z w) s) := by
      simp only [← prod_mul_distrib]
    rw [← r, ← t]; ring
  · rw [Yt_prod_Gf_places π μ.cusp r1 c1 d1 hC s, prod_mul_distrib]; ring
theorem weightAux : T.HeckeWeightConjSumConstant := fun _ _ _ η a h => exists_weight_add_conj_eq_const η a h
end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
noncomputable section
namespace TotallyRealModularity
open AutomorphicRepresentationsGL hiding WBC

theorem qCh : QCh := QuadraticExtensionCharacter.quadraticCharacterStatement_holds

theorem exS (I : AutomorphicTensorProduct.In) (S : SupercuspidalCorrespondenceExists) (T : LocalLanglandsCorrespondence.ReciprocityTransport) (X : TotallyRealFunctoriality.X2) : ExS := QuadraticExtensionCharacter.exs I S T X
end TotallyRealModularity
end
end
section
open WeierstrassCurve CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain Filter
open scoped Classical Matrix Pointwise
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius
open AutomorphicRepresentationsGL (Hecke IsGaloisCharacterOfHecke CycExt)
open PolarisedDeformation (pt)
open AutomorphicTensorProduct (Isob)
variable {l : ℕ} [Fact l.Prime]

theorem ex_cyc {K L : Fld} [NumberField K] [NumberField L] (hQ : IsQuadraticExtensionFld K L) : ∃ s σ ξ, CycExt K L 2 s σ ξ := by
  obtain ⟨s, sK, sL⟩ := hQ.ne
  have n1 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  have n2 : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := by decide
  refine ⟨s, AutomorphicRepresentationsGL.cycOf ClassFieldsTheory.classFieldTheory_of_reciprocity K L 2 (fun g => if g ∈ Gal L then 1 else Multiplicative.ofAdd 1) s Nat.prime_two hQ.le
    (fun a ha b hb => ?_) (fun g _ => ?_) sK (by simp [sL])⟩
  · have le := gal_le hQ.le
    by_cases h1 : a ∈ Gal L <;> by_cases h2 : b ∈ Gal L
    · simp [h1, h2, mul_mem h1 h2]
    · have : a * b ∉ Gal L := fun c => h2 (by simpa using mul_mem (inv_mem h1) c)
      simp [h1, h2, this]
    · have : a * b ∉ Gal L := fun c => h1 (by simpa using mul_mem c (inv_mem h2))
      simp [h1, h2, this]
    · simp [h1, h2, hQ.two a ha b hb h1 h2, n2]
  · by_cases h : g ∈ Gal L <;> simp [h, n1]

theorem isTotallyComplex_of_add_conj_eq_one {L : Fld} [NumberField L] {a : (L →+* ℂ) → ℤ} (pr : ∀ τ, a τ + a (AutomorphicRepresentationsGL.conjugation₂ τ) = 1) : IsTotallyComplex L :=
  ⟨fun w => by
    by_contra c
    have r := InfinitePlace.not_isComplex_iff_isReal.1 c
    have e : AutomorphicRepresentationsGL.conjugation₂ w.embedding = w.embedding := InfinitePlace.isReal_iff.1 r
    have := pr w.embedding
    rw [e] at this
    omega⟩

theorem per_l (hH : T.CMHeckeCharacterWeights) (hI : T.InducedSumInfinitesimalChar) (hT : EllipticTateModule.T.TateModuleGoodReduction) (hB : EllipticTateModule.T.GoodReductionBasics) (hN : EllipticTateModule.T.AbelianInertiaImages) {K L : Fld} [NumberField K]
    {W : WeierstrassCurve Qb} {e} {ρ : Rep 2 ℤ_[l]} {θ θ' : G → ℤ_[l]ˣ} (ι : Ql l ≃+* ℂ) (hO : IsEllipticCurveOver K W)
    (hTa : Tate K W e ρ) (hρ : IsHom (Gal K) ρ) (S : Spl K L ρ θ θ') : ∃ A, Gd K W l A := by
  obtain ⟨hle, fd, hLK, splc, cθ, cθ', ⟨X, hX⟩, sw, ram⟩ := id S
  have : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fd }
  obtain ⟨η, η', a, al, al', bin, pr, sw', rc, rc'⟩ := hH l ι K L W e ρ θ θ' hO hTa S
  have pr' : ∀ τ, (1 - a τ) + (1 - a (AutomorphicRepresentationsGL.conjugation₂ τ)) = 1 := fun τ => by linarith [pr τ]
  have uχ : (hf η).cusp.Unitary := Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al pr)
  have uχ' : (hf η').cusp.Unitary := Hecke.unitary_of _ (TotallyRealModularity.Ch.hf_norm al' pr')
  rcases hLK with rfl | hQ
  · refine ⟨{AutomorphicTensorProduct.cf (hf η).cusp one_pos, AutomorphicTensorProduct.cf (hf η').cusp one_pos}, fun π m => ?_, by simp [AutomorphicTensorProduct.rank]; rfl,
      hI.2 L η η' a al al' bin pr, fun P hP a' hg hl => case_eq hT hO hTa cθ.1 cθ'.1 X hX rc rc' P hP a' hg hl⟩
    rcases Multiset.mem_cons.1 m with rfl | m
    · exact uχ
    · rw [Multiset.mem_singleton.1 m]; exact uχ'
  · obtain ⟨s, σ, ξ, C⟩ := ex_cyc hQ
    have tc := isTotallyComplex_of_add_conj_eq_one pr
    obtain ⟨A, uA, wai, ex⟩ := BaseChangeAndInduction.automorphicInduction_holds K L s σ ξ C tc (AutomorphicTensorProduct.cf (hf η).cusp one_pos) rfl uχ
    have rk := ((BaseChangeAndInduction.Main.wOps K L C.le A A {AutomorphicTensorProduct.cf (hf η).cusp one_pos} {AutomorphicTensorProduct.cf (hf η).cusp one_pos}).1 wai).2.1
    rw [AutomorphicTensorProduct.relfinrank_cyc C Nat.prime_two] at rk
    have ne := ex_ne hN splc ram
    have D : Dat K L W e ρ θ θ' ι η := ⟨hO, hTa, hQ, hρ, cθ.1, cθ'.1, ⟨X, hX⟩, sw, ne, rc⟩
    refine ⟨A, uA, rk.trans (by simp [AutomorphicTensorProduct.rank]), hI.1 K L s σ ξ C tc η a A al bin sw' uA wai, fun P hP a' hg hl => ?_⟩
    obtain ⟨un, -⟩ := hT l K W e ρ P a' hO hTa hP hg hl
    have ile := inertia_inf_gal_le_of_unram hQ hρ X hX sw ne un
    obtain ⟨χ, cc, ker, art⟩ := SimpleTraceFormula.LocalDegreesAndTwists.chi_ex C
    have hu : ξ.Unr (pt K P hP).v := TotallyRealModularity.QuadraticExtensionCharacter.unr cc art hP fun g hg => (ker g).2 (ile ⟨hg, g.2⟩)
    rcases _root_.TotallyRealFunctoriality.sgn C hu (TotallyRealModularity.EulerPolynomialCoefficients.placeBelow_placeOfPrime C.le P hP) with ⟨-, sp, -⟩ | ⟨f2, ho, vs⟩
    · exact case_split hT hB D C uχ uA ex P hP a' hg hl sp
    · exact case_inert hT D C uχ uA wai P hP a' hg hl hu f2 ho vs

end EllipticTateModule.UnitaryHeckeCharacterCM.CyclicExtensionFrobenius

namespace EllipticTateModule.UnitaryHeckeCharacterCM

theorem asm (hG : T.CMGaloisSplitting) (hH : T.CMHeckeCharacterWeights) (hI : T.InducedSumInfinitesimalChar) (hX : EllipticTateModule.T.TateModuleExistence) (hB : EllipticTateModule.T.GoodReductionBasics) (hT : EllipticTateModule.T.TateModuleGoodReduction) (_hD : EllipticTateModule.T.TateDeterminantCyclotomic)
    (hS : EllipticTateModule.T.SplitPrimesBoundedPPart) (hN : EllipticTateModule.T.AbelianInertiaImages) : T.CMAssemblyOverSubfield := fun K _ W f hO hf hn => by
  obtain ⟨C, N, fN, H⟩ := hG K W f hO hf hn
  refine CyclicExtensionFrobenius.red hB hS hO C N fN fun l _ b s => ?_
  obtain ⟨⟨e, ρ, hTa⟩, hρ⟩ := (hX K W hO).2.2.2.2 l
  obtain ⟨L, θ, θ', sp⟩ := H l e ρ b s hTa
  obtain ⟨ι⟩ := CellEstimates.HeckeCongruences.exists_iota l
  exact CyclicExtensionFrobenius.per_l hH hI hT hB hN ι hO hTa (hρ e ρ hTa).1 sp

end EllipticTateModule.UnitaryHeckeCharacterCM
end
end
section
namespace EllipticTateModule.UnitaryHeckeCharacterCM
theorem inducedSumInfinitesimalChar_holds : T.InducedSumInfinitesimalChar :=
  inducedSumInfinitesimalChar_of BaseChangeAndInduction.Main.gammaComparisonOverExtensions_holds BaseChangeAndInduction.Main.glob RankinSelbergTheory.Main.fe RankinSelbergTheory.Main.gj0 RankinSelbergTheory.Main.ms oppositeSignHeckeCharsExist₂ (signTwistGammaProduct_of_godementJacquet RankinSelbergTheory.Main.gj0) weightAux
theorem asm' : T.CMAssemblyOverSubfield :=
  asm (cmGaloisSplitting_of EllipticTateModule.L.pm EllipticTateModule.L.n3 EllipticTateModule.ta EllipticTateModule.L.existenceProperty EllipticTateModule.L.goodReductionBasics₂ EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.ordinaryUnramifiedQuotient_holds EllipticTateModule.L.fiveTorsionSplitOrdinary_holds EllipticTateModule.ine EllipticTateModule.L.cheb)
    (hcw EllipticTateModule.L.existenceProperty EllipticTateModule.L.goodReductionBasics₂ EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.tateDeterminantCyclotomic_holds EllipticTateModule.L.ordinaryUnramifiedQuotient_holds) inducedSumInfinitesimalChar_holds EllipticTateModule.L.existenceProperty EllipticTateModule.L.goodReductionBasics₂ EllipticTateModule.L.tateModuleGoodReduction₂ EllipticTateModule.L.tateDeterminantCyclotomic_holds (EllipticTateModule.sel EllipticTateModule.L.cheb) EllipticTateModule.ine
end EllipticTateModule.UnitaryHeckeCharacterCM
namespace EllipticTateModule
theorem mainCM : CMEllipticCurveModularHasseWeil :=
  mainCM_of UnitaryHeckeCharacterCM.asm' (UnitaryHeckeCharacterCM.cmTransportToSubfield_of_pointMap L.pm L.n1) (UnitaryHeckeCharacterCM.partialLFunction_entire RankinSelbergTheory.Main.part BaseChangeAndInduction.Main.glob) br L.goodReductionBasics₂
theorem ellipticElementFullDegree_main_holds : CMEllipticCurveModularity.Main := main_of_cm_modular_hasseWeil mainCM
end EllipticTateModule
end
