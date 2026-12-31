import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafConnection.DirectImage.ClassSeparation
import Mathlib.RingTheory.MvPowerSeries.Rename

namespace AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
open AbsoluteGrothendieck.LeafAlmostInvariantDescent AbsoluteGrothendieck.T0 AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm AbsoluteGrothendieck.LeafAlmostInvariantDescent.LevelZeroModule MvPowerSeries Filter
noncomputable section

variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] {m h : ℕ}

def firstVariableEmbedding (m : ℕ) : Fin (0 + 1) ↪ Fin (m + 1) := ⟨fun _ => 0, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩

def firstVariableInclusion₂ (m : ℕ) : PS 0 CC →+* PS m CC := (rename (R := CC) (firstVariableEmbedding m)).toRingHom

theorem embedding_compat (x : Fin (0 + 1) →₀ ℕ) : Finsupp.embDomain (firstVariableEmbedding m) x = Finsupp.single 0 (x 0) := by
  conv_lhs => rw [Finsupp.unique_single (α := Fin 1) x]
  exact Finsupp.embDomain_single _ _ _

theorem coeff_seriesEmbedding (f : PS 0 CC) (x : Fin (0 + 1) →₀ ℕ) :
    coeff (Finsupp.single 0 (x 0)) (firstVariableInclusion₂ m f) = coeff x f := by
  rw [← embedding_compat]; exact coeff_embDomain_rename (firstVariableEmbedding m) f x

theorem coeff_firstVariableInclusion_eq_zero (f : PS 0 CC) (I : Fin (m + 1) →₀ ℕ) (i : Fin m) (hi : I i.succ ≠ 0) :
    coeff I (firstVariableInclusion₂ m f) = 0 := by
  refine coeff_rename_eq_zero _ f ?_
  rintro ⟨x, rfl⟩
  rw [← Finsupp.embDomain_eq_mapDomain, embedding_compat, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)] at hi
  exact hi rfl

theorem eq_single_zero_or_succ_ne_zero (I : Fin (m + 1) →₀ ℕ) :
    (∃ x : Fin (0 + 1) →₀ ℕ, I = Finsupp.single 0 (x 0)) ∨ ∃ i : Fin m, I i.succ ≠ 0 := by
  by_cases hI : ∃ i : Fin m, I i.succ ≠ 0
  · exact Or.inr hI
  · refine Or.inl ⟨Finsupp.single 0 (I 0), ?_⟩
    push Not at hI
    ext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · rw [hI, Finsupp.single_eq_of_ne (Fin.succ_ne_zero i)]

theorem firstVariableInclusion_injective : Function.Injective (firstVariableInclusion₂ m : PS 0 CC → PS m CC) := rename_injective (firstVariableEmbedding m)

theorem firstVariableInclusion_X : firstVariableInclusion₂ m (X 0 : PS 0 CC) = X 0 := rename_X _ _

theorem firstVariableInclusion_exp₂ (y : Fin (0 + 1) → CC) (y' : Fin (m + 1) → CC) (h0 : y' 0 = y 0) (hs : ∀ i : Fin m, y' i.succ = 0) :
    firstVariableInclusion₂ m (ex y) = ex y' := by
  ext I
  rcases eq_single_zero_or_succ_ne_zero I with ⟨x, rfl⟩ | ⟨i, hi⟩
  · rw [coeff_seriesEmbedding, coeff_expSeries, coeff_expSeries, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [h0, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)]
  · rw [coeff_firstVariableInclusion_eq_zero _ _ i hi, coeff_expSeries]
    exact (Finset.prod_eq_zero (Finset.mem_univ i.succ) (by rw [hs, zero_pow hi, zero_div])).symm

theorem seriesEuler_seriesEmbedding (w1 : Fin (0 + 1) → ℤ) (w : Fin (m + 1) → ℤ) (h0 : w 0 = w1 0) (f : PS 0 CC) :
    WeightedEulerOperator w (firstVariableInclusion₂ m f) = firstVariableInclusion₂ m (WeightedEulerOperator w1 f) := by
  ext I
  rcases eq_single_zero_or_succ_ne_zero I with ⟨x, rfl⟩ | ⟨i, hi⟩
  · rw [coeff_seriesEmbedding, coeff_seriesEuler, coeff_seriesEuler, coeff_seriesEmbedding, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [h0, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)]
  · rw [coeff_seriesEuler, coeff_firstVariableInclusion_eq_zero _ _ i hi, coeff_firstVariableInclusion_eq_zero _ _ i hi, mul_zero]

theorem specialize_top_firstVariableInclusion (f : PS 0 CC) : sp ⊤ (firstVariableInclusion₂ m f) = firstVariableInclusion₂ m f := by
  funext I
  unfold sp
  split_ifs with hI
  · rfl
  · push Not at hI
    obtain ⟨i, -, hi⟩ := hI
    exact (coeff_firstVariableInclusion_eq_zero f I i hi).symm

theorem prod_pow_single_zero (r1 : Fin (0 + 1) → ℝ) (r : Fin (m + 1) → ℝ) (h0 : r 0 = r1 0) (x : Fin (0 + 1) →₀ ℕ) :
    ∏ i, r i ^ (Finsupp.single (0 : Fin (m + 1)) (x 0)) i = ∏ i, r1 i ^ x i := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
  simp [h0, Finsupp.single_eq_of_ne (Fin.succ_ne_zero _)]

theorem polydiscBound_firstVariableInclusion {r1 : Fin (0 + 1) → ℝ} {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r1 i) (h0 : r 0 = r1 0) {g : PS 0 CC}
    {K : ℝ} (hg : HasGaussNormLe r1 g K) : HasGaussNormLe r (firstVariableInclusion₂ m g) K := by
  refine ⟨fun s hs => ?_, fun I => ?_⟩
  · have h1 := hg.1 hs
    rw [mem_map, mem_cofinite] at h1 ⊢
    refine (h1.image fun x => Finsupp.single (0 : Fin (m + 1)) (x 0)).subset fun I hI => ?_
    rcases eq_single_zero_or_succ_ne_zero I with ⟨x, rfl⟩ | ⟨i, hi⟩
    · refine ⟨x, fun hx => hI ?_, rfl⟩
      rw [Set.mem_preimage, finsupp_prod_pow_eq_prod] at hx ⊢
      rwa [coeff_seriesEmbedding, prod_pow_single_zero r1 r h0]
    · refine (hI ?_).elim
      rw [Set.mem_preimage, coeff_firstVariableInclusion_eq_zero _ _ i hi, norm_zero, zero_mul]
      exact mem_of_mem_nhds hs
  · rcases eq_single_zero_or_succ_ne_zero I with ⟨x, rfl⟩ | ⟨i, hi⟩
    · rw [coeff_seriesEmbedding, prod_pow_single_zero r1 r h0]; exact hg.2 x
    · rw [coeff_firstVariableInclusion_eq_zero _ _ i hi, norm_zero, zero_mul]; exact Le_nonneg hr hg

theorem seriesEmbedding_mem_Hl [IsUltrametricDist CC] [CharZero CC] {β1 : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC}
    {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hβ : ∀ i a b, β i (a + b) = β i a + β i b) (hb : β 0 = β1 0)
    {r1 : Fin (0 + 1) → ℝ} {r : Fin (m + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) (h0 : r 0 = r1 0) {f : PS 0 CC}
    (hf : f ∈ HolomorphicFunctions β1 r1) : firstVariableInclusion₂ m f ∈ HolomorphicFunctions β r := by
  obtain ⟨K, T, g, rfl, hg⟩ := hf
  have hr1 : ∀ i, 0 ≤ r1 i := fun i => by rw [Subsingleton.elim (α := Fin 1) i 0, ← h0]; exact hr 0
  rw [map_sum]
  refine (holomorphicSubringOfExpAdd β r hr expSeries_mul_expSeries hβ).sum_mem fun a ha => ?_
  rw [map_mul, firstVariableInclusion_exp₂ _ (fun i => β i ((Fin.cons (a 0) 0 : Fin (m + 1) → Fin h → ℤ_[p]) i)) (by simp [hb])
    fun i => by simp [additiveForm_apply_zero hβ]]
  exact ⟨K, HLe_ex _ (polydiscBound_firstVariableInclusion hr1 h0 (hg a ha))⟩

theorem firstVariableInclusion_leafRestriction (io : ℂ_[p] →+* CC) {β1 : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC}
    {β : Fin (m + 1) → (Fin h → ℤ_[p]) → CC} (hb : β 0 = β1 0) (hs : ∀ i : Fin m, β i.succ = 0)
    (f : padicComplexPowerSeries p h) : firstVariableInclusion₂ m (onL io β1 f) = onL io β f := by
  have e : ∀ g : PS 0 CC, firstVariableInclusion₂ m g = subst (X ∘ firstVariableEmbedding m : Fin (0 + 1) → PS m CC) g := fun g => rename_eq_subst _ g
  rw [e, onL, onL, subst_comp_subst_apply (onL_hs β1) (HasSubst.X_comp _)]
  refine congrArg (fun Y => subst Y _) (funext fun l => ?_)
  rw [← e, map_sub, map_one, firstVariableInclusion_exp₂ _ (fun i => β i (Pi.single l 1)) (by rw [hb]) fun i => by simp [hs]]

def firstVariableFractionInclusion (m : ℕ) : LeafSeriesFractionField 0 CC →+* LeafSeriesFractionField m CC :=
  IsFractionRing.lift (g := (ik : PS m CC →+* LeafSeriesFractionField m CC).comp (firstVariableInclusion₂ m)) (toFraction_injective₂.comp firstVariableInclusion_injective)

theorem fractionEmbedding_toFraction (f : PS 0 CC) : firstVariableFractionInclusion m (ik f) = ik (firstVariableInclusion₂ m f) := IsFractionRing.lift_algebraMap _ f

theorem emK_s : firstVariableFractionInclusion m (sK 0 CC) = sK m CC := by rw [fractionCoord_eq_X_zero, fractionEmbedding_toFraction, firstVariableInclusion_X, fractionCoord_eq_X_zero]

theorem fractionEuler_fractionEmbedding (w1 : Fin (0 + 1) → ℤ) (w : Fin (m + 1) → ℤ) (h0 : w 0 = w1 0) (x : LeafSeriesFractionField 0 CC) :
    EulerDerivationFractionField w (firstVariableFractionInclusion m x) = firstVariableFractionInclusion m (EulerDerivationFractionField w1 x) := by
  obtain ⟨a, s, hs, hx⟩ := exists_ne_zero_mul_eq_of_fractionField x
  rw [fractionEuler_eq_quotient_rule w1 x a s hs hx, fractionEuler_eq_quotient_rule w _ (firstVariableInclusion₂ m a) (firstVariableInclusion₂ m s) ((map_ne_zero_iff _ firstVariableInclusion_injective).2 hs)
    (by rw [← fractionEmbedding_toFraction, ← fractionEmbedding_toFraction, ← map_mul, hx]), seriesEuler_seriesEmbedding w1 w h0, seriesEuler_seriesEmbedding w1 w h0]
  simp only [map_div₀, map_sub, map_mul, map_pow, fractionEmbedding_toFraction]

end
end AbsoluteGrothendieck.LeafAlmostInvariantDescent.DiscBasis
