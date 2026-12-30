import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.SplitCentreIntegral
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.MirabolicUnfolding
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.FiniteFourierTransform
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.SchwartzBruhatPoisson
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.PureTensors
import Gln.Functoriality.SmallRank.TraceFormula.Globalisation.RationalPointsInSupport
import Gln.Functoriality.SmallRank.LFunctions.GodementJacquet.LocalKernels
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.StabilisersAndCosets
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SplitCentreIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ad adI iT nd lr)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK sA ColumnRadicalFundamentalDomain νV)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev UnipotentCoordinates₃ (K : Type) [Field K] [NumberField K] (n : ℕ) := LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K 1
def om (n₁ n₂ : UnipotentCoordinates₃ K n) : ℂ := conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1))
def gn (z y : G K n) (n₁ n₂ : UnipotentCoordinates₃ K n) (γ : GL (Fin n) K) : G K n := z⁻¹ * (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ γ * iT n₂.1.1) * iT y
def RationalTranslateSum₂ (U : G K n → ℂ) (z y : G K n) (n₁ n₂ : UnipotentCoordinates₃ K n) : ℂ := ∑' γ, U (gn z y n₁ n₂ γ)
def DoubleUnipotentIntegral (U : G K n → ℂ) (z y : G K n) : ℂ :=
  ∫ n₁ in ColumnRadicalFundamentalDomain n K 1, ∫ n₂ in ColumnRadicalFundamentalDomain n K 1, RationalTranslateSum₂ U z y n₁ n₂ * om n₁ n₂ ∂νV n K 1 ∂νV n K 1
abbrev mE (K : Type) [Field K] [NumberField K] (n : ℕ) : Measure (UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n) :=
  ((νV n K 1).restrict (ColumnRadicalFundamentalDomain n K 1)).prod ((νV n K 1).restrict (ColumnRadicalFundamentalDomain n K 1))
theorem continuous_unipotentCoordinates_val : Continuous fun u : UnipotentCoordinates₃ K n => (u.1.1 : G K n) := continuous_subtype_val.comp continuous_subtype_val
theorem continuous_unipotentPairFunction : Continuous fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => om p.1 p.2 := by
  have c : Continuous fun u : UnipotentCoordinates₃ K n => conj (χK K (sA u.1)) :=
    Complex.continuous_conj.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))
  exact (c.comp continuous_fst).mul (c.comp continuous_snd)
theorem continuous_gn (z y : G K n) (γ) : Continuous fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => gn z y p.1 p.2 γ := by
  have := (SimpleTraceFormula.soft K n).lgA
  have c1 : Continuous fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => (p.1.1.1 : G K n) := continuous_unipotentCoordinates_val.comp continuous_fst
  have c2 : Continuous fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => iT (p.2.1.1 : G K n) := RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_unipotentCoordinates_val.comp continuous_snd)
  exact (continuous_const.mul ((c1.inv.mul continuous_const).mul c2)).mul continuous_const
theorem int_of {U : G K n → ℂ} (z y : G K n) (hU : Continuous U)
    (hf : ∀ Q : Set (UnipotentCoordinates₃ K n), IsCompact Q → ∃ F : Finset (GL (Fin n) K), ∀ n₁ ∈ Q, ∀ n₂ ∈ Q, ∀ γ ∉ F, U (gn z y n₁ n₂ γ) = 0) :
    Integrable (fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => RationalTranslateSum₂ U z y p.1 p.2 * om p.1 p.2) (mE K n) := by
  obtain ⟨h0, -, -, Q, hQ, hE⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) 1
  obtain ⟨F, hF⟩ := hf Q hQ
  have c0 : Continuous fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => (∑ γ ∈ F, U (gn z y p.1 p.2 γ)) * om p.1 p.2 :=
    (continuous_finset_sum _ fun γ _ => hU.comp (continuous_gn z y γ)).mul continuous_unipotentPairFunction
  have i0 := c0.continuousOn.integrableOn_compact (μ := (νV n K 1).prod (νV n K 1)) (hQ.prod hQ)
  have i1 : IntegrableOn (fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => RationalTranslateSum₂ U z y p.1 p.2 * om p.1 p.2) (Q ×ˢ Q) ((νV n K 1).prod (νV n K 1)) :=
    i0.congr_fun (fun p hp => by
      show _ * _ = _ * _
      rw [RationalTranslateSum₂, tsum_eq_sum (s := F) fun γ hγ => hF _ hp.1 _ hp.2 γ hγ]) (hQ.prod hQ).isClosed.measurableSet
  rw [mE, Measure.prod_restrict]
  exact i1.mono_set (prod_mono hE hE)
instance (priority := high) fE : IsFiniteMeasure ((νV n K 1).restrict (ColumnRadicalFundamentalDomain n K 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) 1).2.2.1]; simp⟩
theorem sf0 {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] : SFinite μ := inferInstance
instance (priority := high) sE : SFinite ((νV n K 1).restrict (ColumnRadicalFundamentalDomain n K 1)) := sf0 _
section core
variable {I : Type} [Fintype I]
theorem core (z y : G K n) (c : I → ℂ) (U V : I → G K n → ℂ) (F₀ : G K n → G K n → ℂ)
    (hF : ∀ n₁ n₂ γ b, F₀ (gn z y n₁ n₂ γ) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) =
      ∑ a, c a * U a (gn z y n₁ n₂ γ) * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y))
    (hs : ∀ a n₁ n₂, (Function.support fun γ => U a (gn z y n₁ n₂ γ)).Finite)
    (hi : ∀ a, Integrable (fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => RationalTranslateSum₂ (U a) z y p.1 p.2 * om p.1 p.2) (mE K n))
    (hv : ∀ a, (Function.support fun b => V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)).Finite) :
    ∑' b : GL (Fin n) K, NN (fun _ g => F₀ (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) =
      ∑ a, c a * DoubleUnipotentIntegral (U a) z y * ∑' b, V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) := by
  have h1 : ∀ b : GL (Fin n) K, NN (fun _ g => F₀ (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) =
      ∑ a, (c a * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) * DoubleUnipotentIntegral (U a) z y := by
    intro b
    have e : ∀ n₁ n₂ : UnipotentCoordinates₃ K n, (∑' γ : GL (Fin n) K, F₀ (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG (LocalHarmonicAnalysis.FlathNumberField.jG (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ γ * iT n₂.1.1)) * iT y)
        (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) * (conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1))) =
        ∑ a, (c a * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) * (RationalTranslateSum₂ (U a) z y n₁ n₂ * om n₁ n₂) := by
      intro n₁ n₂
      simp only [LocalHarmonicAnalysis.FlathNumberField.tG_jG_eq_self]
      have e1 : ∀ γ, F₀ (z⁻¹ * (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ γ * iT n₂.1.1) * iT y) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) = ∑ a, c a * U a (gn z y n₁ n₂ γ) * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) :=
        fun γ => hF n₁ n₂ γ b
      rw [tsum_congr e1, Summable.tsum_finsetSum, Finset.sum_mul]
      · refine Finset.sum_congr rfl fun a _ => ?_
        have e2 : ∀ γ, c a * U a (gn z y n₁ n₂ γ) * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) =
            (c a * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) * U a (gn z y n₁ n₂ γ) := fun γ => by ring
        rw [tsum_congr e2, tsum_mul_left, RationalTranslateSum₂, om]
        ring
      · intro a _
        refine summable_of_finite_support ((hs a n₁ n₂).subset fun γ h => ?_)
        exact left_ne_zero_of_mul h |> right_ne_zero_of_mul
    unfold NN
    simp only [e]
    rw [← integral_prod (fun p : UnipotentCoordinates₃ K n × UnipotentCoordinates₃ K n => ∑ a, (c a * V a (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) * (RationalTranslateSum₂ (U a) z y p.1 p.2 * om p.1 p.2))
      (integrable_finset_sum _ fun a _ => (hi a).const_mul _), integral_finset_sum _ fun a _ => (hi a).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, integral_prod _ (hi a)]
    rfl
  rw [tsum_congr h1, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [tsum_mul_right, tsum_mul_left]
    ring
  · intro a _
    refine summable_of_finite_support ((hv a).subset fun b h => ?_)
    exact left_ne_zero_of_mul h |> right_ne_zero_of_mul
end core
theorem doubleWhittakerCoefficient_eq_doubleUnipotentIntegral {k : G K n → G K n → ℂ} {U : G K n → ℂ} (hk : ∀ x y', k x y' = ∑' γ : GL (Fin n) K, U (x⁻¹ * rationalToAdelicGL₄ K _ γ * y'))
    (z y : G K n) : WW true k z y = DoubleUnipotentIntegral U z y := by
  simp only [WW, RankinSelbergTheory.PartialWhittakerCoefficient, RankinSelbergTheory.χb, if_true, DoubleUnipotentIntegral]
  refine integral_congr_ae (ae_of_all _ fun n₁ => ?_)
  simp only
  rw [← integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun n₂ => ?_)
  simp only [hk, RationalTranslateSum₂, om, gn, RankinSelbergTheory.adelicInvTranspose_mul, _root_.mul_inv_rev]
  rw [mul_comm (conj _) (conj _), ← mul_assoc]
  congr 2
  refine tsum_congr fun γ => ?_
  simp only [mul_assoc]
end CyclicBaseChange.E.S.SplitCentreIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff Pointwise
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SplitCentreIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ad adI iT nd lr)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK sA ColumnRadicalFundamentalDomain νV)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem ad1 : ad (1 : G K n) = 1 := by simpa using RankinSelbergTheory.ad_rat (K := K) (ι := Fin n) 1
theorem ad_inv (g : G K n) : ad g⁻¹ = (ad g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← RankinSelbergTheory.ad_mul, inv_mul_cancel, ad1])
theorem absDet_unipotent_eq_one (u : UnipotentCoordinates₃ K n) : ad (u.1.1 : G K n) = 1 := by
  have := RankinSelbergTheory.C2.ad_N u.1.1 (LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 u.2)) 1
  simpa [ad1] using this
theorem absDet_unipotentTranslate (z y : G K n) (n₁ n₂ : UnipotentCoordinates₃ K n) (γ) : ad (gn z y n₁ n₂ γ) = (ad z * ad y)⁻¹ := by
  simp only [gn, RankinSelbergTheory.ad_mul, ad_inv, RankinSelbergTheory.absDet_adelicInvTranspose, RankinSelbergTheory.ad_rat, absDet_unipotent_eq_one]
  simp [mul_comm]
theorem ad_g2 (z y : G K n) (b) : ad (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) = (ad z * ad y)⁻¹ := by
  simp only [RankinSelbergTheory.ad_mul, ad_inv, RankinSelbergTheory.absDet_adelicInvTranspose, RankinSelbergTheory.ad_rat]
  simp [mul_comm]
def HasFinitelyManyRationalPoints (U : G K n → ℂ) : Prop := Continuous U ∧ ∀ Q₁ Q₂ : Set (G K n), IsCompact Q₁ → IsCompact Q₂ → ∀ t : ℝ, 0 < t →
  {γ : GL (Fin n) K | ∃ p ∈ Q₁, ∃ q ∈ Q₂, ad (p * rationalToAdelicGL₄ K _ γ * q) = t ∧ U (p * rationalToAdelicGL₄ K _ γ * q) ≠ 0}.Finite
theorem hasFinitelyManyRationalPoints_splitCentreTensor (hn : 0 < n) {H : ArchimedeanGL₃ K n → ℂ} {A : GF K n → ℂ} (hH : Continuous H) (hs : HasCompactSupport H)
    (hA : Continuous A) (hc : HasCompactSupport A) : HasFinitelyManyRationalPoints (SplitCentreTensor H A) :=
  ⟨continuous_Bh hn hH hs hA, fun _ _ h₁ h₂ t ht => fin_sup hn hs hc h₁ h₂ t ht⟩
theorem FS_inv {U : G K n → ℂ} (h : HasFinitelyManyRationalPoints U) : HasFinitelyManyRationalPoints fun g => U g⁻¹ := by
  have := (SimpleTraceFormula.soft K n).lgA
  refine ⟨h.1.comp continuous_inv, fun Q₁ Q₂ h₁ h₂ t ht => ?_⟩
  refine ((h.2 Q₂⁻¹ Q₁⁻¹ h₂.inv h₁.inv t⁻¹ (inv_pos.2 ht)).preimage (f := fun γ => γ⁻¹) inv_injective.injOn).subset ?_
  rintro γ ⟨p, hp, q, hq, ha, hU⟩
  have e : q⁻¹ * rationalToAdelicGL₄ K _ γ⁻¹ * p⁻¹ = (p * rationalToAdelicGL₄ K _ γ * q)⁻¹ := by
    simp only [map_inv, _root_.mul_inv_rev, mul_assoc]
  refine ⟨q⁻¹, Set.inv_mem_inv.2 hq, p⁻¹, Set.inv_mem_inv.2 hp, ?_, ?_⟩
  · rw [e, ad_inv, ha]
  · rw [e]; exact hU
theorem HasFinitelyManyRationalPoints.gn {U : G K n → ℂ} (h : HasFinitelyManyRationalPoints U) (z y : G K n) (Q : Set (UnipotentCoordinates₃ K n)) (hQ : IsCompact Q) :
    ∃ F : Finset (GL (Fin n) K), ∀ n₁ ∈ Q, ∀ n₂ ∈ Q, ∀ γ ∉ F, U (SplitCentreIntegral.gn z y n₁ n₂ γ) = 0 := by
  have := (SimpleTraceFormula.soft K n).lgA
  have c1 : Continuous fun u : UnipotentCoordinates₃ K n => z⁻¹ * (u.1.1 : G K n)⁻¹ := continuous_const.mul continuous_unipotentCoordinates_val.inv
  have c2 : Continuous fun u : UnipotentCoordinates₃ K n => iT (u.1.1 : G K n) * iT y := (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_unipotentCoordinates_val).mul continuous_const
  have S := h.2 _ _ (hQ.image c1) (hQ.image c2) (ad z * ad y)⁻¹ (inv_pos.2 (mul_pos (RankinSelbergTheory.ad_pos _) (RankinSelbergTheory.ad_pos _)))
  refine ⟨S.toFinset, fun n₁ h₁ n₂ h₂ γ hγ => by_contra fun c => hγ ?_⟩
  have e : SplitCentreIntegral.gn z y n₁ n₂ γ = (z⁻¹ * (n₁.1.1 : G K n)⁻¹) * rationalToAdelicGL₄ K _ γ * (iT (n₂.1.1 : G K n) * iT y) := by
    simp only [SplitCentreIntegral.gn, mul_assoc]
  rw [Set.Finite.mem_toFinset]
  exact ⟨_, ⟨n₁, h₁, rfl⟩, _, ⟨n₂, h₂, rfl⟩, by rw [← e]; exact absDet_unipotentTranslate z y n₁ n₂ γ, by rw [← e]; exact c⟩
theorem HasFinitelyManyRationalPoints.finite_support_rational_unipotent_translate {U : G K n → ℂ} (h : HasFinitelyManyRationalPoints U) (z y : G K n) (n₁ n₂ : UnipotentCoordinates₃ K n) :
    (Function.support fun γ => U (SplitCentreIntegral.gn z y n₁ n₂ γ)).Finite := by
  obtain ⟨F, hF⟩ := h.gn z y {n₁, n₂} (Set.toFinite _).isCompact
  exact F.finite_toSet.subset fun γ hγ => by_contra fun c => hγ (hF n₁ (by simp) n₂ (by simp) γ c)
theorem HasFinitelyManyRationalPoints.finite_support_rational_translate {U : G K n → ℂ} (h : HasFinitelyManyRationalPoints U) (z y : G K n) :
    (Function.support fun b => U (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)).Finite := by
  refine (h.2 {z⁻¹} {iT y} isCompact_singleton isCompact_singleton (ad z * ad y)⁻¹
    (inv_pos.2 (mul_pos (RankinSelbergTheory.ad_pos _) (RankinSelbergTheory.ad_pos _)))).subset fun b hb => ?_
  exact ⟨_, rfl, _, rfl, ad_g2 z y b, hb⟩
theorem toi_eq {I : Type} [Fintype I] (C : UnitaryIdeleCharacterPair K) (F : Y (G K n) (AdelicRowVector K (Fin n)) → ℂ) (κ : ℝ → ℂ) (z y : G K n)
    (U V : I → G K n → ℂ) (k₁ k₂ : I → G K n → G K n → ℂ) (Φ₁ Φ₂ : I → AdelicRowVector K (Fin n) → ℂ)
    (hU : ∀ a, HasFinitelyManyRationalPoints (U a)) (hV : ∀ a, HasFinitelyManyRationalPoints (V a))
    (h₁ : ∀ a x y', k₁ a x y' = ∑' γ : GL (Fin n) K, U a (x⁻¹ * rationalToAdelicGL₄ K _ γ * y'))
    (h₂ : ∀ a x y', k₂ a x y' = ∑' γ : GL (Fin n) K, V a (x⁻¹ * rationalToAdelicGL₄ K _ γ * y'))
    (hF : ∀ g₁ g₂, ad g₁ = (ad z * ad y)⁻¹ → ad g₂ = (ad z * ad y)⁻¹ → F (g₁, g₂, lr z, lr y) =
      κ (-Real.log (ad z * ad y)) * ∑ a, U a g₁ * V a g₂ * Φ₁ a (lr z) * Φ₂ a (lr y)) :
    TOi C F z y = ∑ a, TwoKernelTerm C κ (k₁ a) (k₂ a) (Φ₁ a) (Φ₂ a) z y := by
  have c := core z y (fun a => κ (-Real.log (ad z * ad y)) * Φ₁ a (lr z) * Φ₂ a (lr y)) U V
    (fun g₁ g₂ => F (g₁, g₂, lr z, lr y))
    (fun n₁ n₂ γ b => by
      rw [hF _ _ (absDet_unipotentTranslate z y n₁ n₂ γ) (ad_g2 z y b), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring)
    (fun a n₁ n₂ => (hU a).finite_support_rational_unipotent_translate z y n₁ n₂)
    (fun a => int_of z y (hU a).1 fun Q hQ => (hU a).gn z y Q hQ)
    (fun a => (hV a).finite_support_rational_translate z y)
  unfold TOi
  erw [c]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [TwoKernelTerm, wt, doubleWhittakerCoefficient_eq_doubleUnipotentIntegral (h₁ a), h₂ a z (iT y)]
  ring
end CyclicBaseChange.E.S.SplitCentreIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.HomogeneousDataLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
instance vFC' : FirstCountableTopology (AdelicColumnRadical j K 1) :=
  haveI : FirstCountableTopology (G K j) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
  (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal : Topology.IsInducing fun n : AdelicColumnRadical j K 1 => n.1.1).firstCountableTopology
structure IsContinuousCompactSupportPair (f : G K j → G K j → ℂ) : Prop where
  cont : ∀ g₂, Continuous fun g₁ => f g₁ g₂
  sup : ∃ C₁ C₂ : Set (G K j), IsCompact C₁ ∧ IsCompact C₂ ∧ ∀ g₁ g₂, f g₁ g₂ ≠ 0 → g₁ ∈ C₁ ∧ g₂ ∈ C₂
def wg (n₁ n₂ : AdelicColumnRadical j K 1) : ℂ := conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1))
theorem continuous_conj_unipotent_character : Continuous fun n : AdelicColumnRadical j K 1 => conj (χK K (sA n.1)) :=
  Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))
theorem continuous_unipotent_val : Continuous fun n : AdelicColumnRadical j K 1 => n.1.1 := continuous_subtype_val.comp continuous_subtype_val
def pt (a : GL (Fin j) K) (n₁ n₂ : AdelicColumnRadical j K 1) : G K j := n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂.1.1
def TT (A : Finset (GL (Fin j) K)) (Ψ : G K j → ℂ) (n₁ n₂ : AdelicColumnRadical j K 1) : ℂ := (∑ a ∈ A, Ψ (pt a n₁ n₂)) * wg n₁ n₂
theorem continuous_finiteRationalSum (A : Finset (GL (Fin j) K)) {Ψ : G K j → ℂ} (h : Continuous Ψ) :
    Continuous fun p : AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => TT A Ψ p.1 p.2 := by
  refine (continuous_finset_sum _ fun a _ => h.comp ?_).mul ((continuous_conj_unipotent_character.comp continuous_fst).mul (continuous_conj_unipotent_character.comp continuous_snd))
  exact ((continuous_unipotent_val.comp continuous_fst).inv.mul continuous_const).mul (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_unipotent_val.comp continuous_snd))
theorem exK : ∃ Q : Set (AdelicColumnRadical j K 1), IsCompact Q ∧ ∀ᵐ u ∂((νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)), u ∈ Q := by
  obtain ⟨Q, hQ, h⟩ := (qV (n := j) (F := K) 1).2.2.2
  exact ⟨Q, hQ, (ae_restrict_mem₀ (qV (n := j) (F := K) 1).2.1.nullMeasurableSet).mono fun u hu => h hu⟩
theorem exA (Q : Set (AdelicColumnRadical j K 1)) (hQ : IsCompact Q) {C : Set (G K j)} (hC : IsCompact C) :
    ∃ A : Finset (GL (Fin j) K), ∀ a ∉ A, ∀ n₁ ∈ Q, ∀ n₂ ∈ Q, pt a n₁ n₂ ∉ C := by
  have c1 : IsCompact ((fun n : AdelicColumnRadical j K 1 => n.1.1) '' Q) := hQ.image continuous_unipotent_val
  have c2 : IsCompact ((fun n : AdelicColumnRadical j K 1 => (iT n.1.1)⁻¹) '' Q) := hQ.image (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_unipotent_val).inv
  have hf := AutomorphicRepresentationsGL.rat_finite ((c1.mul hC).mul c2)
  refine ⟨hf.toFinset, fun a ha n₁ h₁ n₂ h₂ hm => ha (hf.mem_toFinset.2 ?_)⟩
  refine Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨_, ⟨_, h₁, rfl⟩, _, hm, rfl⟩, _, ⟨_, h₂, rfl⟩, ?_⟩
  simp only [pt]
  group
theorem NN_eq {Ψ : G K j → ℂ} {A : Finset (GL (Fin j) K)} {Q : Set (AdelicColumnRadical j K 1)}
    (hQ : ∀ᵐ u ∂((νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)), u ∈ Q)
    (hA : ∀ a ∉ A, ∀ n₁ ∈ Q, ∀ n₂ ∈ Q, Ψ (pt a n₁ n₂) = 0) :
    (NN fun _ g => Ψ (LocalHarmonicAnalysis.FlathNumberField.tG g)) = ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, TT A Ψ n₁ n₂ ∂νV j K 1 ∂νV j K 1 := by
  refine integral_congr_ae (hQ.mono fun n₁ h₁ => ?_)
  refine integral_congr_ae (hQ.mono fun n₂ h₂ => ?_)
  show (∑' a : GL (Fin j) K, Ψ (pt a n₁ n₂)) * _ = (∑ a ∈ A, Ψ (pt a n₁ n₂)) * _
  rw [tsum_eq_sum fun a ha => hA a ha n₁ h₁ n₂ h₂]
  rfl
theorem int_sum {ι : Type} (s : Finset ι) (T : ι → AdelicColumnRadical j K 1 → AdelicColumnRadical j K 1 → ℂ)
    (hT : ∀ i ∈ s, Continuous fun p : AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => T i p.1 p.2) :
    ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, ∑ i ∈ s, T i n₁ n₂ ∂νV j K 1 ∂νV j K 1 =
      ∑ i ∈ s, ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, T i n₁ n₂ ∂νV j K 1 ∂νV j K 1 := by
  have q := qV (n := j) (F := K) 1
  have e : ∀ n₁, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, ∑ i ∈ s, T i n₁ n₂ ∂νV j K 1 = ∑ i ∈ s, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, T i n₁ n₂ ∂νV j K 1 := fun n₁ =>
    integral_finset_sum s fun i hi => q.integrableOn ((hT i hi).comp (continuous_const.prodMk continuous_id))
  simp only [e]
  refine integral_finset_sum s fun i hi => ?_
  exact q.integrableOn (ConstantTermBlocks.SymplecticTransfer.IsQ.cont q (f := T i) (hT i hi))
theorem NN_sum {ι : Type} (s : Finset ι) (Ψ : ι → G K j → ℂ) (hc : ∀ i ∈ s, Continuous (Ψ i))
    (C : Set (G K j)) (hC : IsCompact C) (hs : ∀ i ∈ s, ∀ g, Ψ i g ≠ 0 → g ∈ C) :
    (NN fun _ g => ∑ i ∈ s, Ψ i (LocalHarmonicAnalysis.FlathNumberField.tG g)) = ∑ i ∈ s, NN fun _ g => Ψ i (LocalHarmonicAnalysis.FlathNumberField.tG g) := by
  classical
  obtain ⟨Q, hQ, hae⟩ := exK (j := j) (K := K)
  obtain ⟨A, hA⟩ := exA Q hQ hC
  have z : ∀ i ∈ s, ∀ a ∉ A, ∀ n₁ ∈ Q, ∀ n₂ ∈ Q, Ψ i (pt a n₁ n₂) = 0 := fun i hi a ha n₁ h₁ n₂ h₂ => by
    by_contra h
    exact hA a ha n₁ h₁ n₂ h₂ (hs i hi _ h)
  rw [NN_eq (Ψ := fun g => ∑ i ∈ s, Ψ i g) hae (fun a ha n₁ h₁ n₂ h₂ => Finset.sum_eq_zero fun i hi => z i hi a ha n₁ h₁ n₂ h₂)]
  rw [Finset.sum_congr rfl fun i hi => NN_eq hae (z i hi)]
  rw [← int_sum s (fun i => TT A (Ψ i)) fun i hi => continuous_finiteRationalSum A (hc i hi)]
  refine integral_congr_ae (.of_forall fun n₁ => integral_congr_ae (.of_forall fun n₂ => ?_))
  simp only [TT]
  rw [Finset.sum_comm, Finset.sum_mul]
theorem NN_zero : (NN fun (_ : GL (Fin j) K) (_ : GL (Fin j) (AdeleRingProduct K)) => (0 : ℂ)) = 0 := by
  simp [NN]
theorem TOi_sum {ι : Type} (s : Finset ι) (Fs : ι → Y (G K j) (AdelicRowVector K (Fin j)) → ℂ)
    (hs : ∀ i ∈ s, ∀ l l', IsContinuousCompactSupportPair fun g₁ g₂ => Fs i (g₁, g₂, l, l')) (C : UnitaryIdeleCharacterPair K) (z y : G K j) :
    TOi C (fun x => ∑ i ∈ s, Fs i x) z y = ∑ i ∈ s, TOi C (Fs i) z y := by
  classical
  simp only [TOi]
  rw [← Finset.mul_sum]
  congr 1
  have hsup : ∀ i ∈ s, ∃ C₁ C₂ : Set (G K j), IsCompact C₁ ∧ IsCompact C₂ ∧ ∀ g₁ g₂,
      Fs i (g₁, g₂, lr z, lr y) ≠ 0 → g₁ ∈ C₁ ∧ g₂ ∈ C₂ := fun i hi => (hs i hi _ _).sup
  choose! C₁ C₂ k₁ k₂ hC using hsup
  let D := fun i => (fun g => z * g * (iT y)⁻¹) '' C₁ i
  have kD : IsCompact (⋃ i ∈ s, D i) := s.isCompact_biUnion fun i hi =>
    (k₁ i hi).image ((continuous_const.mul continuous_id).mul continuous_const)
  let Ψ : GL (Fin j) K → ι → G K j → ℂ := fun b i g => Fs i (z⁻¹ * g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y)
  have cΨ : ∀ b, ∀ i ∈ s, Continuous (Ψ b i) := fun b i hi =>
    ((hs i hi _ _).cont _).comp ((continuous_const.mul continuous_id).mul continuous_const)
  have sΨ : ∀ b, ∀ i ∈ s, ∀ g, Ψ b i g ≠ 0 → g ∈ ⋃ i ∈ s, D i := fun b i hi g h => by
    refine Set.mem_biUnion hi ⟨_, (hC i hi _ _ h).1, ?_⟩
    group
  have e1 : ∀ b : GL (Fin j) K, (NN fun _ g => ∑ i ∈ s, Fs i (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y)) =
      ∑ i ∈ s, NN fun _ g => Fs i (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y) := fun b =>
    NN_sum s (Ψ b) (cΨ b) _ kD (sΨ b)
  simp only [e1]
  refine Summable.tsum_finsetSum fun i hi => ?_
  have hf := AutomorphicRepresentationsGL.rat_finite (((isCompact_singleton (x := z)).mul (k₂ i hi)).mul (isCompact_singleton (x := (iT y)⁻¹)))
  refine summable_of_finite_support (hf.subset fun b hb => ?_)
  by_contra hn
  refine hb ?_
  have : ∀ g, Fs i (g, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y) = 0 := fun g => by
    by_contra h
    refine hn (Set.mem_mul.2 ⟨_, Set.mem_mul.2 ⟨z, rfl, _, (hC i hi _ _ h).2, rfl⟩, (iT y)⁻¹, rfl, ?_⟩)
    group
  simp only [this]
  exact NN_zero
end CyclicBaseChange.E.S.HomogeneousDataLemmas
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SplitCentreIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ad adI iT nd lr Rap FT μV AdmΦ)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {T : Top K n}
def Hh (T : Top K n) (i : Fin 2) : ArchimedeanGL₃ K n → ℂ :=
  if i = 0 then hI T.ν (T.h 4) (T.h 0) (T.h 1) else hI T.ν (T.h 5) (T.h 2) (T.h 3)
def HomogeneousTestFunction (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) (g : G K n) : ℂ :=
  SplitCentreAverage (Hh T i) g.1 * T.κ i (Real.log (adI g.1)) * d.A a i g.2
theorem Pv_of_mem₂ (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) {v} (h : v ∈ T.S') : d.LocalVectorFunction a i v = d.q v (a ⟨v, h⟩) i := dif_pos h
theorem Pv_of_notMem (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) {v} (h : v ∉ T.S') : d.LocalVectorFunction a i v = SymplecticTransfer.integralVectorIndicator n v := dif_neg h
theorem admPhi_Pv (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) : AdmΦ (d.LocalVectorFunction a i) := by
  refine ⟨fun v => ?_, (T.S'.finite_toSet.eventually_cofinite_notMem).mono fun v hv => Pv_of_notMem d a i hv⟩
  by_cases h : v ∈ T.S'
  · rw [Pv_of_mem₂ d a i h]; exact (d.lc v _ i).2
  · rw [Pv_of_notMem d a i h]; exact SymplecticTransfer.integralIndicator_mem_schwartzBruhat
theorem homogeneousDecomposition_schwartz_eq_prod (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) (x : AdelicRowVector K (Fin n)) : d.HomogeneousVectorTensor a i x = T.P i (RankinSelbergTheory.inf x) *
    ((∏ v : T.S', d.q v.1 (a v) i (cv v.1 x)) * if ∀ v ∉ T.S', ‖cv v x‖ ≤ 1 then 1 else 0) := by
  have fs := (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible (admPhi_Pv d a i)).fin (RankinSelbergTheory.fin x)
  simp only [HomogeneousDecomposition.HomogeneousVectorTensor, RankinSelbergTheory.pureTensor₃, RankinSelbergTheory.EqualRankIntegral.PhF]
  congr 1
  by_cases h : ∀ v ∉ T.S', ‖cv v x‖ ≤ 1
  · rw [if_pos h, mul_one, finprod_eq_prod_of_mulSupport_subset (s := T.S') _ fun v hv => by_contra fun c => hv ?_,
      ← Finset.prod_coe_sort]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [Pv_of_mem₂ d a i v.2]; rfl
    · have c' : v ∉ T.S' := c
      rw [Pv_of_notMem d a i c']
      exact if_pos (h v c')
  · rw [if_neg h, mul_zero]
    push Not at h
    obtain ⟨v, hv, h'⟩ := h
    refine finprod_eq_zero _ v ?_ fs
    rw [Pv_of_notMem d a i hv]
    exact if_neg (not_le.2 h')
theorem ite_forall_and_eq_mul_four {ι : Type} (S : Finset ι) (A B C D : ι → Prop) :
    (if ∀ v ∉ S, A v ∧ B v ∧ C v ∧ D v then (1 : ℂ) else 0) = (if ∀ v ∉ S, A v then 1 else 0) * (if ∀ v ∉ S, B v then 1 else 0) *
      (if ∀ v ∉ S, C v then 1 else 0) * (if ∀ v ∉ S, D v then 1 else 0) := by
  have : (∀ v ∉ S, A v ∧ B v ∧ C v ∧ D v) ↔ (∀ v ∉ S, A v) ∧ (∀ v ∉ S, B v) ∧ (∀ v ∉ S, C v) ∧ (∀ v ∉ S, D v) :=
    ⟨fun h => ⟨fun v hv => (h v hv).1, fun v hv => (h v hv).2.1, fun v hv => (h v hv).2.2.1, fun v hv => (h v hv).2.2.2⟩,
      fun ⟨a, b, c, e⟩ v hv => ⟨a v hv, b v hv, c v hv, e v hv⟩⟩
  simp only [this]
  split_ifs <;> simp_all
theorem prod_F (d : HomogeneousDecomposition T) (g₁ g₂ : GF K n) (u w : AdelicRowVector K (Fin n)) :
    ∏ v ∈ T.S', T.F v (cp v g₁, cp v g₂, cv v u, cv v w) = ∑ a : d.I, (∏ v : T.S', d.p v.1 (a v) 0 (cp v.1 g₁)) *
      (∏ v : T.S', d.p v.1 (a v) 1 (cp v.1 g₂)) * (∏ v : T.S', d.q v.1 (a v) 0 (cv v.1 u)) * ∏ v : T.S', d.q v.1 (a v) 1 (cv v.1 w) := by
  rw [← Finset.prod_coe_sort]
  have e : ∀ v : T.S', T.F v.1 (cp v.1 g₁, cp v.1 g₂, cv v.1 u, cv v.1 w) = ∑ c ∈ (Finset.univ : Finset (Fin (d.m v.1))),
      d.p v.1 c 0 (cp v.1 g₁) * d.p v.1 c 1 (cp v.1 g₂) * d.q v.1 c 0 (cv v.1 u) * d.q v.1 c 1 (cv v.1 w) :=
    fun v => d.eq v.1 v.2 _
  simp only [e]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]
theorem f_eq (d : HomogeneousDecomposition T) (x : Y (G K n) (AdelicRowVector K (Fin n))) :
    T.f x = ∑ a, HomogeneousTestFunction d a 0 x.1 * HomogeneousTestFunction d a 1 x.2.1 * d.HomogeneousVectorTensor a 0 x.2.2.1 * d.HomogeneousVectorTensor a 1 x.2.2.2 := by
  have e0 : ∀ g, splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0) g =
      SplitCentreAverage (Hh T 0) g * T.κ 0 (Real.log (adI g)) := fun g => by simp [splitCentreAverage₂, SplitCentreAverage, Hh, hI]
  have e1 : ∀ g, splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1) g =
      SplitCentreAverage (Hh T 1) g * T.κ 1 (Real.log (adI g)) := fun g => by simp [splitCentreAverage₂, SplitCentreAverage, Hh, hI]
  rw [Top.f, e0, e1, prod_F d, ite_forall_and_eq_mul_four, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [HomogeneousTestFunction, HomogeneousDecomposition.A, homogeneousDecomposition_schwartz_eq_prod]
  ring
theorem ad_A (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) (g : G K n) (h : d.A a i g.2 ≠ 0) :
    ad g = adI g.1 * ∏ v ∈ T.S', d.r v i := by
  have ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have hK : ∀ v ∉ T.S', cp v g.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
    by_contra c
    exact h2 (if_neg c)
  have e : RankinSelbergTheory.E5.adI g.1 = adI g.1 := by simp [RankinSelbergTheory.E5.adI, RankinSelbergTheory.adI, ad, abI, adelicDet]
  rw [RankinSelbergTheory.E5.ad_eq, RankinSelbergTheory.E5.abF_detA_eq_prod_norm_det T.S' (g := g) hK, e]
  congr 1
  rw [← Finset.prod_coe_sort, ← Finset.prod_coe_sort T.S' fun v => d.r v i]
  refine Finset.prod_congr rfl fun v _ => ?_
  exact (d.hom v.1 (a v) i _).2 (Finset.prod_ne_zero_iff.1 h1 v (Finset.mem_univ _))
theorem Bk_eq_Bh_mul (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) (g : G K n) : HomogeneousTestFunction d a i g =
    SplitCentreTensor (Hh T i) (d.A a i) g * T.κ i (Real.log (ad g) - Real.log (∏ v ∈ T.S', d.r v i)) := by
  by_cases h : d.A a i g.2 = 0
  · simp [HomogeneousTestFunction, SplitCentreTensor, h]
  · have hp : (∏ v ∈ T.S', d.r v i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun v hv => (d.hom v (a ⟨v, hv⟩) i 1).1.ne'
    rw [ad_A d a i g h, Real.log_mul (archAbsDet_pos _).ne' hp, add_sub_cancel_right, HomogeneousTestFunction, SplitCentreTensor]
    ring
theorem dbl {I : Type} [Fintype I] (c : I → ℂ) (P Q : I → AdelicRowVector K (Fin n) → ℂ) (hP : ∀ a, Rap (P a)) (hQ : ∀ a, Rap (Q a))
    (w v : AdelicRowVector K (Fin n)) : ∫ u, ∫ u', ∑ a, (c a * (P a u * χK K (u ⬝ᵥ w))) * (Q a u' * χK K (u' ⬝ᵥ v)) ∂μV K _ ∂μV K _ =
      ∑ a, c a * FT (P a) w * FT (Q a) v := by
  have k : ∀ (f : AdelicRowVector K (Fin n) → ℂ) y, Integrable f (RankinSelbergTheory.μV K (Fin n)) → Integrable (fun x => f x * χK K (x ⬝ᵥ y)) (RankinSelbergTheory.μV K (Fin n)) :=
    fun f y hf => hf.mul_bdd (c := 1) (RankinSelbergTheory.χ_cont continuous_id continuous_const).aestronglyMeasurable
      (.of_forall fun x => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psK.nrm _).le)
  have e : ∀ u, ∫ u', ∑ a, (c a * (P a u * χK K (u ⬝ᵥ w))) * (Q a u' * χK K (u' ⬝ᵥ v)) ∂μV K _ =
      ∑ a, (c a * FT (Q a) v) * (P a u * χK K (u ⬝ᵥ w)) := fun u => by
    rw [integral_finset_sum _ fun a _ => (k _ v (hQ a).int).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_const_mul, FT]
    ring
  simp only [e]
  rw [integral_finset_sum _ fun a _ => (k _ w (hP a).int).const_mul _]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [integral_const_mul, FT]
  ring
theorem fd_eq (d : HomogeneousDecomposition T) (hP : ∀ a i, Rap (d.HomogeneousVectorTensor a i)) (x : Y (G K n) (AdelicRowVector K (Fin n))) :
    DualTestFunction T.f x = ∑ a, HomogeneousTestFunction d a 0 x.1⁻¹ * HomogeneousTestFunction d a 1 x.2.1⁻¹ * FT (d.HomogeneousVectorTensor a 0) x.2.2.2 * FT (d.HomogeneousVectorTensor a 1) x.2.2.1 := by
  have e : ∀ u u', T.f (x.1⁻¹, x.2.1⁻¹, u, u') * χK K (u ⬝ᵥ x.2.2.2 + u' ⬝ᵥ x.2.2.1) =
      ∑ a, ((HomogeneousTestFunction d a 0 x.1⁻¹ * HomogeneousTestFunction d a 1 x.2.1⁻¹) * (d.HomogeneousVectorTensor a 0 u * χK K (u ⬝ᵥ x.2.2.2))) * (d.HomogeneousVectorTensor a 1 u' * χK K (u' ⬝ᵥ x.2.2.1)) := fun u u' => by
    rw [f_eq d, Finset.sum_mul, AddChar.map_add_eq_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only
    ring
  simp only [DualTestFunction, e]
  exact dbl _ _ _ (fun a => hP a 0) (fun a => hP a 1) _ _
end CyclicBaseChange.E.S.SplitCentreIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S.SplitCentreIntegral
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ad adI iT nd lr Rap FT μV AdmΦ)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {T : Top K n}
theorem hI_cc {ν : Measure (ArchimedeanGL₃ K n)} (hν : ν.IsHaarMeasure) {υ α β : ArchimedeanGL₃ K n → ℂ} (h₀ : SimpleTraceFormula.SmI υ) (h₁ : SimpleTraceFormula.SmI α) (h₂ : SimpleTraceFormula.SmI β) :
    SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ (hI ν υ α β) := by
  have := (SimpleTraceFormula.soft K n).lgI
  have := (SimpleTraceFormula.soft K n).uhI ν hν
  have c1 := SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv (m := ν) (SimpleTraceFormula.SpectralComparison.cc_of_smI h₀) (SimpleTraceFormula.SpectralComparison.cc_of_smI h₁)
  have c2 := SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv (m := ν) (SimpleTraceFormula.SpectralComparison.cc_of_smI h₀) (SimpleTraceFormula.SpectralComparison.cc_of_smI h₂)
  have c3 : SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ (SimpleTraceFormula.adj (SimpleTraceFormula.cv ν υ β)) :=
    ⟨Complex.continuous_conj.comp (c2.1.comp continuous_inv),
      (c2.2.comp_homeomorph (Homeomorph.inv (ArchimedeanGL₃ K n))).comp_left (map_zero (starRingEnd ℂ))⟩
  exact SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉.cv (m := ν) c1 c3
theorem cc_Hh (T : Top K n) (i : Fin 2) : SimpleTraceFormula.SpectralComparison.IsContinuousCompactSupport₉ (Hh T i) := by
  unfold Hh
  split_ifs
  · exact hI_cc T.haar (T.sm _) (T.sm _) (T.sm _)
  · exact hI_cc T.haar (T.sm _) (T.sm _) (T.sm _)
theorem A_locConstCompact (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) : SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (d.A a i) := by
  let f : ∀ v : AdelicSymplecticBasics.Pl K, GLv (Fin n) v → ℂ := fun v => if h : v ∈ T.S' then d.p v (a ⟨v, h⟩) i else 0
  have e : d.A a i = SimpleTraceFormula.Glob.FiniteTestFunction T.S' f := funext fun g => by
    have ec : ∀ (w : AdelicSymplecticBasics.Pl K) (x : GF K n), SimpleTraceFormula.cp w x = cp w x := fun _ _ => rfl
    simp only [HomogeneousDecomposition.A, SimpleTraceFormula.Glob.FiniteTestFunction, SimpleTraceFormula.Glob.In, ec]
    rw [mul_comm, ← Finset.prod_coe_sort T.S' fun w => f w (cp w g)]
    congr 1
    refine Finset.prod_congr rfl fun v _ => ?_
    simp only [f, v.2, dif_pos]
  rw [e]
  refine SimpleTraceFormula.Glob.finiteTestFunction_isLocallyConstantCompactSupport (SimpleTraceFormula.soft K n) fun w hw => ?_
  simp only [f, hw, dif_pos]
  exact (d.lc w _ i).1
theorem kap (d : HomogeneousDecomposition T) : Kap d.κ := by
  have c : ∀ (i : Fin 2) (b : ℝ), ContDiff ℝ ∞ fun x => T.κ i (x - b) := fun i b =>
    (T.κs i).1.comp (contDiff_id.sub contDiff_const)
  refine ⟨(c 0 _).mul (c 1 _), ?_⟩
  exact HasCompactSupport.mul_right (f := fun x => T.κ 0 (x - Real.log (∏ v ∈ T.S', d.r v 0)))
    ((T.κs 0).2.comp_homeomorph (Homeomorph.subRight _))
theorem FSa (hn : 0 < n) (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) : HasFinitelyManyRationalPoints (SplitCentreTensor (Hh T i) (d.A a i)) :=
  hasFinitelyManyRationalPoints_splitCentreTensor hn (cc_Hh T i).1 (cc_Hh T i).2 (A_locConstCompact d a i).1.continuous (A_locConstCompact d a i).2
theorem sb (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) : RankinSelbergTheory.RapidDecayWithFourier (d.HomogeneousVectorTensor a i) :=
  RankinSelbergTheory.D.sb_of_schwartzBruhat_tensor (T.P i) (RankinSelbergTheory.D.isLocalBruhatFamily_of_admissible (admPhi_Pv d a i)).finiteSchwartzBruhat_prod₂
theorem swap_kernel_eq_tsum_splitCentreTensor (H : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ) (x y' : G K n) :
    swapKernel₂ (Kf (DedekindConjecture.tf H A)) x y' = ∑' γ : GL (Fin n) K, SplitCentreTensor H A (x⁻¹ * rationalToAdelicGL₄ K _ γ * y')⁻¹ := by
  rw [swapKernel₂, kf_eq, ← (Equiv.inv (GL (Fin n) K)).tsum_eq]
  refine tsum_congr fun γ => ?_
  simp only [Equiv.inv_apply, map_inv, _root_.mul_inv_rev, inv_inv, mul_assoc]
end CyclicBaseChange.E.S.SplitCentreIntegral
namespace CyclicBaseChange.E.S
open SplitCentreIntegral
theorem tok : SumThroughKernels := by
  intro K _ _ n hn T d
  refine ⟨kap d, fun a i => ⟨admPhi_Pv d a i, A_locConstCompact d a i, sb d a i⟩, fun C z y => ⟨?_, ?_⟩⟩
  · refine toi_eq C T.f d.κ z y (fun a => SplitCentreTensor (Hh T 0) (d.A a 0)) (fun a => SplitCentreTensor (Hh T 1) (d.A a 1))
      (fun a => Kf (d.h a 0)) (fun a => Kf (d.h a 1)) (fun a => d.HomogeneousVectorTensor a 0) (fun a => d.HomogeneousVectorTensor a 1)
      (fun a => FSa hn d a 0) (fun a => FSa hn d a 1) (fun a x y' => kf_eq _ _ x y') (fun a x y' => kf_eq _ _ x y') ?_
    intro g₁ g₂ h₁ h₂
    rw [f_eq d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Bk_eq_Bh_mul, Bk_eq_Bh_mul, h₁, h₂, Real.log_inv, HomogeneousDecomposition.κ]
    ring
  · have hP : ∀ a i, RankinSelbergTheory.Rap (d.HomogeneousVectorTensor a i) := fun a i => (sb d a i).1
    refine toi_eq C (DualTestFunction T.f) (fun x => d.κ (-x)) z y (fun a g => SplitCentreTensor (Hh T 0) (d.A a 0) g⁻¹) (fun a g => SplitCentreTensor (Hh T 1) (d.A a 1) g⁻¹)
      (fun a => swapKernel₂ (Kf (d.h a 0))) (fun a => swapKernel₂ (Kf (d.h a 1))) (fun a => RankinSelbergTheory.FT (d.HomogeneousVectorTensor a 1)) (fun a => RankinSelbergTheory.FT (d.HomogeneousVectorTensor a 0))
      (fun a => FS_inv (FSa hn d a 0)) (fun a => FS_inv (FSa hn d a 1)) (fun a x y' => swap_kernel_eq_tsum_splitCentreTensor _ _ x y') (fun a x y' => swap_kernel_eq_tsum_splitCentreTensor _ _ x y') ?_
    intro g₁ g₂ h₁ h₂
    rw [fd_eq d hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Bk_eq_Bh_mul, Bk_eq_Bh_mul, ad_inv, ad_inv, h₁, h₂, inv_inv, neg_neg, HomogeneousDecomposition.κ]
    ring
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.HomogeneousDataLemmas
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector μV inf adI nd)
open SplitCentreIntegral (SplitCentreAverage Hh archAbsDet_splitCentre_mul continuous_archAbsDet archAbsDet_pos exists_abs_log_archAbsDet_le a1_cont Ih_cont cc_Hh)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ArchimedeanTestFactor (T : Top K n) (i : Fin 2) (g : ArchimedeanGL₃ K n) : ℂ := SplitCentreAverage (Hh T i) g * T.κ i (Real.log (adI g))
theorem continuous_and_hasCompactSupport_Al (hn : 0 < n) (T : Top K n) (i : Fin 2) : Continuous (ArchimedeanTestFactor T i) ∧ HasCompactSupport (ArchimedeanTestFactor T i) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hD : 0 < nd K (Fin n) := RankinSelbergTheory.archimedeanDimension_pos
  have := (SimpleTraceFormula.soft K n).lgI
  have cc := cc_Hh T i
  have cl : Continuous fun x : ArchimedeanGL₃ K n => Real.log (adI x) := continuous_archAbsDet.log fun x => (archAbsDet_pos x).ne'
  refine ⟨(Ih_cont hn cc.1 cc.2).mul ((T.κs i).1.continuous.comp cl), ?_⟩
  obtain ⟨M, hM⟩ := exists_abs_log_archAbsDet_le (K := K) (n := n) cc.2
  obtain ⟨M₂, hM₂⟩ := (T.κs i).2.isCompact.exists_bound_of_continuousOn (f := fun x : ℝ => x) continuous_id.continuousOn
  set L := (M + M₂) / nd K (Fin n) with hL
  have cpt : IsCompact ((fun p : ℝ × ArchimedeanGL₃ K n => ((scA (aI p.1) : G K n).1)⁻¹ * p.2) '' (Set.Icc (-L) L ×ˢ tsupport (Hh T i))) :=
    (isCompact_Icc.prod cc.2).image (((a1_cont.comp continuous_fst).inv).mul continuous_snd)
  refine HasCompactSupport.intro cpt fun g hg => ?_
  by_contra h
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 h
  obtain ⟨r, hr⟩ : ∃ r : ℝ, Hh T i ((scA (aI r) : G K n).1 * g) ≠ 0 := by
    by_contra c
    push Not at c
    exact a (by simp [SplitCentreAverage, c])
  have m := hM _ (subset_tsupport _ hr)
  rw [archAbsDet_splitCentre_mul, Real.log_mul (Real.exp_pos _).ne' (archAbsDet_pos g).ne', Real.log_exp] at m
  have m2 : |Real.log (adI g)| ≤ M₂ := by simpa using hM₂ _ (subset_tsupport _ b)
  have m3 : |nd K (Fin n) * r| ≤ M + M₂ := by
    have := abs_sub_abs_le_abs_sub (nd K (Fin n) * r) (-Real.log (adI g))
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have m4 : r ∈ Set.Icc (-L) L := by
    rw [abs_mul, abs_of_pos hD] at m3
    have : |r| ≤ L := by rw [hL, le_div_iff₀ hD]; linarith
    exact abs_le.1 this
  exact hg ⟨(r, (scA (aI r) : G K n).1 * g), ⟨m4, subset_tsupport _ hr⟩, by simp⟩
open Classical in
def FiniteVectorTestPart (T : Top K n) (a₁ a₂ : GF K n) (y y' : AdelicRowVector K (Fin n)) : ℂ :=
  T.P 0 (inf y) * T.P 1 (inf y') * (∏ v ∈ T.S', T.F v (cp v a₁, cp v a₂, cv v y, cv v y')) *
    if ∀ v ∉ T.S', cp v a₁ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v a₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v y‖ ≤ 1 ∧ ‖cv v y'‖ ≤ 1 then 1 else 0
theorem f_eq (T : Top K n) (x : Y (G K n) (AdelicRowVector K (Fin n))) :
    T.f x = ArchimedeanTestFactor T 0 x.1.1 * ArchimedeanTestFactor T 1 x.2.1.1 * FiniteVectorTestPart T x.1.2 x.2.1.2 x.2.2.1 x.2.2.2 := by
  have e0 : ∀ g, splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0) g = ArchimedeanTestFactor T 0 g := fun g => by
    simp [splitCentreAverage₂, ArchimedeanTestFactor, SplitCentreAverage, Hh, hI]
  have e1 : ∀ g, splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1) g = ArchimedeanTestFactor T 1 g := fun g => by
    simp [splitCentreAverage₂, ArchimedeanTestFactor, SplitCentreAverage, Hh, hI]
  simp only [Top.f, e0, e1, FiniteVectorTestPart]
  ring
def Bd (T : Top K n) (a₁ a₂ : GF K n) (l l' : AdelicRowVector K (Fin n)) : ℂ :=
  ∫ y, ∫ y', FiniteVectorTestPart T a₁ a₂ y y' * χK K (y ⬝ᵥ l' + y' ⬝ᵥ l) ∂μV K _ ∂μV K _
theorem Fd_eq (T : Top K n) (g₁ g₂ : G K n) (l l' : AdelicRowVector K (Fin n)) : DualTestFunction T.f (g₁, g₂, l, l') =
    ArchimedeanTestFactor T 0 (g₁⁻¹).1 * ArchimedeanTestFactor T 1 (g₂⁻¹).1 * Bd T (g₁⁻¹).2 (g₂⁻¹).2 l l' := by
  simp only [DualTestFunction, Bd]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show ∫ y', _ ∂_ = _ * ∫ y', _ ∂_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y' => ?_)
  show T.f (g₁⁻¹, g₂⁻¹, y, y') * _ = _
  rw [f_eq]
  ring
theorem exW (T : Top K n) : ∃ W ∈ 𝓝 (1 : GF K n), ∀ w ∈ W, ∀ a₁ a₂ y y', FiniteVectorTestPart T (w * a₁) a₂ y y' = FiniteVectorTestPart T a₁ a₂ y y' := by
  classical
  have sf := SimpleTraceFormula.soft K n
  have hv : ∀ v ∈ T.S', ∃ U : Subgroup (GLv (Fin n) v), IsOpen (U : Set (GLv (Fin n) v)) ∧
      ∀ u ∈ U, ∀ p : YL v n, T.F v (u * p.1, p.2) = T.F v p := fun v hv =>
    stabOpen (H := GLv (Fin n) v) (X := YL v n) (fun u p => (u * p.1, p.2))
      ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk (continuous_snd.comp continuous_snd))
      (fun p => by simp) (fun u w p => by simp [mul_assoc]) (T.lcc v hv).1 (T.lcc v hv).2
  choose! U oU hU using hv
  obtain ⟨e, he⟩ := sf.spl T.S'
  have hIn : IsLocallyConstant (SimpleTraceFormula.Glob.In (n := n) T.S') := by
    have : SimpleTraceFormula.Glob.In (n := n) T.S' = fun g => SimpleTraceFormula.one T.S' (e g).1 := funext fun g => (SimpleTraceFormula.Glob.one_e he g).symm
    rw [this]
    exact (sf.one_locConstCompact T.S').1.comp_continuous (continuous_fst.comp e.continuous)
  have h1 : ∀ᶠ w in 𝓝 (1 : GF K n), SimpleTraceFormula.Glob.In T.S' w = SimpleTraceFormula.Glob.In T.S' (1 : GF K n) :=
    (IsLocallyConstant.iff_eventually_eq _).1 hIn 1
  have h2 : ∀ᶠ w in 𝓝 (1 : GF K n), ∀ v ∈ T.S', SimpleTraceFormula.cp v w ∈ U v :=
    (Filter.eventually_all_finset T.S').2 fun v hv => (sf.continuousLocalComponent v).continuousAt.eventually
      ((oU v hv).mem_nhds (by rw [map_one]; exact one_mem _))
  refine ⟨_, h1.and h2, fun w hw a₁ a₂ y y' => ?_⟩
  have hK : ∀ v ∉ T.S', cp v w ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
    have e1 : SimpleTraceFormula.Glob.In (n := n) T.S' 1 = 1 := if_pos fun v _ => by rw [map_one]; exact one_mem _
    have e2 := hw.1
    rw [e1] at e2
    by_contra c
    have : SimpleTraceFormula.Glob.In (n := n) T.S' w = 0 := if_neg c
    rw [this] at e2
    exact zero_ne_one e2
  have e3 : ∏ v ∈ T.S', T.F v (cp v (w * a₁), cp v a₂, cv v y, cv v y') = ∏ v ∈ T.S', T.F v (cp v a₁, cp v a₂, cv v y, cv v y') :=
    Finset.prod_congr rfl fun v hv => by
      rw [map_mul]
      exact hU v hv _ (hw.2 v hv) (cp v a₁, cp v a₂, cv v y, cv v y')
  have e4 : ∀ v ∉ T.S', (cp v (w * a₁) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ↔ cp v a₁ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) := fun v hv => by
    rw [map_mul]; exact Subgroup.mul_mem_cancel_left _ (hK v hv)
  have e5 : (∀ v ∉ T.S', cp v (w * a₁) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v a₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v y‖ ≤ 1 ∧ ‖cv v y'‖ ≤ 1) ↔
      ∀ v ∉ T.S', cp v a₁ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v a₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v y‖ ≤ 1 ∧ ‖cv v y'‖ ≤ 1 :=
    forall₂_congr fun v hv => by rw [e4 v hv]
  simp only [FiniteVectorTestPart, e3, e5]
theorem exC (T : Top K n) : ∃ C : Set (GF K n), IsCompact C ∧ ∀ a₁ a₂ y y', FiniteVectorTestPart T a₁ a₂ y y' ≠ 0 → a₁ ∈ C ∧ a₂ ∈ C := by
  classical
  have sf := SimpleTraceFormula.soft K n
  let Q : ∀ v : Pl K, Set (GLv (Fin n) v) := fun v => if v ∈ T.S' then
    (Prod.fst '' tsupport (T.F v)) ∪ ((fun p : YL v n => p.2.1) '' tsupport (T.F v)) else SymplecticTransfer.IntegralGLSubgroup v (Fin n)
  have hQ : ∀ v, IsCompact (Q v) := fun v => by
    by_cases hv : v ∈ T.S'
    · simp only [Q, if_pos hv]
      have c := (T.lcc v hv).2
      exact (IsCompact.image c continuous_fst).union (IsCompact.image c (continuous_fst.comp continuous_snd))
    · simp only [Q, if_neg hv]; exact SymplecticTransfer.integralGLSubgroup_compact
  refine ⟨{g | ∀ v, SimpleTraceFormula.cp v g ∈ Q v}, sf.cptS T.S' Q hQ fun v hv => by simp only [Q, if_neg hv]; exact subset_rfl, fun a₁ a₂ y y' h => ?_⟩
  unfold FiniteVectorTestPart at h
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  have h3 := (mul_ne_zero_iff.1 h1).2
  have h4 : ∀ v ∉ T.S', cp v a₁ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ cp v a₂ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) ∧ ‖cv v y‖ ≤ 1 ∧ ‖cv v y'‖ ≤ 1 := by
    by_contra c
    exact h2 (if_neg c)
  refine ⟨fun v => ?_, fun v => ?_⟩
  · by_cases hv : v ∈ T.S'
    · simp only [Q, if_pos hv]
      exact Or.inl ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 h3 v hv), rfl⟩
    · simp only [Q, if_neg hv]; exact (h4 v hv).1
  · by_cases hv : v ∈ T.S'
    · simp only [Q, if_pos hv]
      exact Or.inr ⟨_, subset_tsupport _ (Finset.prod_ne_zero_iff.1 h3 v hv), rfl⟩
    · simp only [Q, if_neg hv]; exact (h4 v hv).2.1
theorem isContinuousCompactSupportPair_tensor {A₀ A₁ : ArchimedeanGL₃ K n → ℂ} (c₀ : Continuous A₀) (s₀ : HasCompactSupport A₀) (c₁ : Continuous A₁)
    (s₁ : HasCompactSupport A₁) {Θ : GF K n → GF K n → ℂ} {W : Set (GF K n)} (hW : W ∈ 𝓝 1)
    (hi : ∀ w ∈ W, ∀ a₁ a₂, Θ (w * a₁) a₂ = Θ a₁ a₂) {C : Set (GF K n)} (hC : IsCompact C)
    (hs : ∀ a₁ a₂, Θ a₁ a₂ ≠ 0 → a₁ ∈ C ∧ a₂ ∈ C) :
    IsContinuousCompactSupportPair fun g₁ g₂ : G K n => A₀ g₁.1 * A₁ g₂.1 * Θ g₁.2 g₂.2 := by
  have lc : ∀ a₂, IsLocallyConstant fun a => Θ a a₂ := fun a₂ =>
    (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
      have c : Continuous fun y : GF K n => y * x⁻¹ := continuous_id.mul continuous_const
      have t := c.tendsto x
      have e : x * x⁻¹ = 1 := mul_inv_cancel x
      simp only [e] at t
      filter_upwards [t hW] with y hy
      have := hi _ hy x a₂
      rwa [inv_mul_cancel_right] at this
  refine ⟨fun g₂ => ((c₀.comp continuous_fst).mul continuous_const).mul ((lc g₂.2).continuous.comp continuous_snd),
    tsupport A₀ ×ˢ C, tsupport A₁ ×ˢ C, s₀.isCompact.prod hC, s₁.isCompact.prod hC, fun g₁ g₂ h => ?_⟩
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 h
  obtain ⟨h3, h4⟩ := mul_ne_zero_iff.1 h1
  exact ⟨⟨subset_tsupport _ h3, (hs _ _ h2).1⟩, ⟨subset_tsupport _ h4, (hs _ _ h2).2⟩⟩
theorem isContinuousCompactSupportPair_inv {f : G K n → G K n → ℂ} (h : IsContinuousCompactSupportPair f) : IsContinuousCompactSupportPair fun g₁ g₂ => f g₁⁻¹ g₂⁻¹ := by
  obtain ⟨C₁, C₂, k₁, k₂, hs⟩ := h.sup
  exact ⟨fun g₂ => (h.cont g₂⁻¹).comp continuous_inv, C₁⁻¹, C₂⁻¹, k₁.inv, k₂.inv, fun g₁ g₂ h' =>
    ⟨Set.mem_inv.2 (hs _ _ h').1, Set.mem_inv.2 (hs _ _ h').2⟩⟩
theorem T_cs (hn : 0 < n) (T : Top K n) (l l' : AdelicRowVector K (Fin n)) : IsContinuousCompactSupportPair fun g₁ g₂ => T.f (g₁, g₂, l, l') := by
  obtain ⟨W, hW, hi⟩ := exW T
  obtain ⟨C, hC, hs⟩ := exC T
  have := isContinuousCompactSupportPair_tensor (continuous_and_hasCompactSupport_Al hn T 0).1 (continuous_and_hasCompactSupport_Al hn T 0).2 (continuous_and_hasCompactSupport_Al hn T 1).1 (continuous_and_hasCompactSupport_Al hn T 1).2 (Θ := fun a₁ a₂ => FiniteVectorTestPart T a₁ a₂ l l') hW
    (fun w hw a₁ a₂ => hi w hw a₁ a₂ l l') hC (fun a₁ a₂ h => hs a₁ a₂ l l' h)
  simpa only [f_eq] using this
theorem Fd_cs (hn : 0 < n) (T : Top K n) (l l' : AdelicRowVector K (Fin n)) : IsContinuousCompactSupportPair fun g₁ g₂ => DualTestFunction T.f (g₁, g₂, l, l') := by
  obtain ⟨W, hW, hi⟩ := exW T
  obtain ⟨C, hC, hs⟩ := exC T
  have := isContinuousCompactSupportPair_inv (isContinuousCompactSupportPair_tensor (continuous_and_hasCompactSupport_Al hn T 0).1 (continuous_and_hasCompactSupport_Al hn T 0).2 (continuous_and_hasCompactSupport_Al hn T 1).1 (continuous_and_hasCompactSupport_Al hn T 1).2 (Θ := fun a₁ a₂ => Bd T a₁ a₂ l l') hW
    (fun w hw a₁ a₂ => by simp only [Bd, hi w hw]) hC (fun a₁ a₂ h => by
      by_contra c
      refine h ?_
      have z : ∀ y y', FiniteVectorTestPart T a₁ a₂ y y' = 0 := fun y y' => by
        by_contra h'
        exact c (hs _ _ _ _ h')
      simp [Bd, z]))
  simpa only [Fd_eq] using this
end CyclicBaseChange.E.S.HomogeneousDataLemmas
end
end
