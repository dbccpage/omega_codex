import Gln.ArtinConjecture.GaloisFields.Adeles.IntegrandMajorant.SupportCovering
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory IsDedekindDomain
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ProductMajorantIntegrable
open DworkFamily.St ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds

variable {k : Fld} [NumberField k] [IsCMField k]

theorem ad_borel : BorelSpace (RamanujanSelberg.Ad k) := ⟨rfl⟩

def dg (k : Fld) [NumberField k] : ℕ := Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 k))

def fD (D : ℕ) (x : RamanujanSelberg.Ad k) : ℝ := InfiniteComponentWeight x.1 * (if HasBoundedDenominator D x then 1 else 0)

theorem adelicMajorant_nonneg (D : ℕ) (x : RamanujanSelberg.Ad k) : 0 ≤ fD D x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => Real.rpow_nonneg (by positivity) _) (by split_ifs <;> norm_num)

theorem measurable_adelicMajorant (D : ℕ) : Measurable (fD (k := k) D) := by
  have := ad_borel (k := k)
  refine (Continuous.measurable ?_).mul (Measurable.ite (isClosed_setOf_Bx D).measurableSet measurable_const measurable_const)
  refine Continuous.comp (g := InfiniteComponentWeight (k := k)) ?_ continuous_fst
  refine continuous_finsetProd _ fun w _ => ?_
  have hc : Continuous fun y : InfiniteAdeleRing k => 1 + ‖y w‖ :=
    continuous_const.add (continuous_norm.comp (continuous_apply w))
  exact hc.rpow_const fun y => Or.inl (by positivity)

def AdelicCompactBox (k : Fld) [NumberField k] (R : ℝ) : Set (RamanujanSelberg.Ad k) := box k R ×ˢ O1 k

theorem isCompact_adelicCompactBox (R : ℝ) : IsCompact (AdelicCompactBox k R) := (box_compact R).prod O1_compact

theorem sub_mem_adelicCompactBox {x y : RamanujanSelberg.Ad k} (hx : x ∈ AdelicCompactBox k 2) (hy : y ∈ AdelicCompactBox k 2) : x - y ∈ AdelicCompactBox k 4 :=
  ⟨fun w => (norm_sub_le (x.1 w) (y.1 w)).trans (by linarith [hx.1 w, hy.1 w]),
    fun w => (Valuation.map_sub _ (x.2 w) (y.2 w)).trans (max_le (hx.2 w) (hy.2 w))⟩

def pt (n : ArchimedeanLatticeIndex k) (s : FiniteAdeleRing (𝓞 k) k) : RamanujanSelberg.Ad k := (ctr n, s)

theorem cover {D : ℕ} (hD : 0 < D) {x : RamanujanSelberg.Ad k} (hx : HasBoundedDenominator D x) :
    ∃ n : ArchimedeanLatticeIndex k, ∃ s ∈ reps k D, x - pt n s ∈ AdelicCompactBox k 2 ∧ InfiniteComponentWeight x.1 ≤ latticeMajorantWeight n := by
  obtain ⟨n, h1, h2⟩ := Wt_cover x.1
  obtain ⟨s, hs, h3⟩ := reps_cover hD hx
  exact ⟨n, s, hs, ⟨h1, h3⟩, h2⟩

section grp
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [ContinuousAdd G]
  (μ : Measure G) [μ.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μ] (ι : G →+ RamanujanSelberg.Ad k)

omit [BorelSpace G] [ContinuousAdd G] [μ.IsAddLeftInvariant] in
theorem measure_preimage_adelicCompactBox_lt_top (hι : Topology.IsClosedEmbedding ι) : μ (ι ⁻¹' AdelicCompactBox k 4) < ∞ :=
  (hι.isCompact_preimage (isCompact_adelicCompactBox 4)).measure_lt_top

theorem cell_le (p : RamanujanSelberg.Ad k) : μ {x | ι x - p ∈ AdelicCompactBox k 2} ≤ μ (ι ⁻¹' AdelicCompactBox k 4) := by
  rcases Set.eq_empty_or_nonempty {x | ι x - p ∈ AdelicCompactBox k 2} with h | ⟨x₀, h₀⟩
  · simp [h]
  · rw [← measure_preimage_add μ (-x₀) (ι ⁻¹' AdelicCompactBox k 4)]
    refine measure_mono fun x hx => ?_
    have := sub_mem_adelicCompactBox hx h₀
    simp only [Set.mem_preimage, map_add, map_neg]
    rwa [show -ι x₀ + ι x = (ι x - p) - (ι x₀ - p) by abel]

theorem sigma_fin (hι : Topology.IsClosedEmbedding ι) : SigmaFinite μ := by
  let S : Set (Set G) := ⋃ D : ℕ, ⋃ n : ArchimedeanLatticeIndex k, ⋃ s ∈ (reps k D : Set _), {{x | ι x - pt n s ∈ AdelicCompactBox k 2}}
  refine Measure.sigmaFinite_of_countable (μ := μ) (S := S) ?_ ?_ ?_
  · exact Set.countable_iUnion fun D => Set.countable_iUnion fun n =>
      (reps k D).countable_toSet.biUnion fun s _ => Set.countable_singleton _
  · intro A hA
    simp only [S, Set.mem_iUnion, Set.mem_singleton_iff] at hA
    obtain ⟨D, n, s, _, rfl⟩ := hA
    exact (cell_le μ ι _).trans_lt (measure_preimage_adelicCompactBox_lt_top μ ι hι)
  · refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨D, hD, hx⟩ := exists_adelicDenominatorBound (ι x)
    obtain ⟨n, s, hs, h1, _⟩ := cover hD hx
    refine Set.mem_sUnion.2 ⟨{x | ι x - pt n s ∈ AdelicCompactBox k 2}, ?_, h1⟩
    simp only [S, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨D, n, s, hs, rfl⟩

theorem bound (hι : Topology.IsClosedEmbedding ι) {D : ℕ} (hD : 0 < D) :
    Integrable (fun x => fD D (ι x)) μ ∧
      ∫ x, fD D (ι x) ∂μ ≤ (μ (ι ⁻¹' AdelicCompactBox k 4)).toReal * (∑' n : ArchimedeanLatticeIndex k, latticeMajorantWeight n) * (D : ℝ) ^ dg k := by
  have := ad_borel (k := k)
  set m := μ (ι ⁻¹' AdelicCompactBox k 4) with hmdef
  have hm : m ≠ ∞ := (measure_preimage_adelicCompactBox_lt_top μ ι hι).ne
  have hmeas : Measurable fun x => fD D (ι x) := (measurable_adelicMajorant D).comp hι.continuous.measurable
  have hA : ∀ p : RamanujanSelberg.Ad k, MeasurableSet {x | ι x - p ∈ AdelicCompactBox k 2} := fun p =>
    ((isCompact_adelicCompactBox 2).isClosed.preimage (hι.continuous.sub continuous_const)).measurableSet
  have hpt : ∀ x, ENNReal.ofReal (fD D (ι x)) ≤
      ∑ s ∈ reps k D, ∑' n : ArchimedeanLatticeIndex k, {x | ι x - pt n s ∈ AdelicCompactBox k 2}.indicator (fun _ => ENNReal.ofReal (latticeMajorantWeight n)) x := by
    intro x
    by_cases hx : HasBoundedDenominator D (ι x)
    · obtain ⟨n, s, hs, h1, h2⟩ := cover hD hx
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) hs)
      refine le_trans ?_ (ENNReal.le_tsum n)
      rw [Set.indicator_of_mem (show x ∈ {x | ι x - pt n s ∈ AdelicCompactBox k 2} from h1)]
      exact ENNReal.ofReal_le_ofReal (by simpa [fD, hx] using h2)
    · simp [fD, hx]
  have hl : ∫⁻ x, ENNReal.ofReal (fD D (ι x)) ∂μ ≤ (reps k D).card * (ENNReal.ofReal (∑' n : ArchimedeanLatticeIndex k, latticeMajorantWeight n) * m) := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_finsetSum _ fun s _ => Measurable.ennreal_tsum fun n => measurable_const.indicator (hA _)]
    refine (Finset.sum_le_card_nsmul _ _ _ fun s hs => ?_).trans (le_of_eq (nsmul_eq_mul _ _))
    rw [lintegral_tsum fun n => (measurable_const.indicator (hA _)).aemeasurable,
      ENNReal.ofReal_tsum_of_nonneg latticeWeight_nonneg summable_latticeWeight, ← ENNReal.tsum_mul_right]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [lintegral_indicator_const (hA _)]
    exact mul_le_mul_right (cell_le μ ι _) _
  have hfin : ((reps k D).card : ℝ≥0∞) * (ENNReal.ofReal (∑' n : ArchimedeanLatticeIndex k, latticeMajorantWeight n) * m) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => adelicMajorant_nonneg D _)).1 (ne_top_of_le_ne_top hfin hl), ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => adelicMajorant_nonneg D _) hmeas.aestronglyMeasurable]
  refine (ENNReal.toReal_mono hfin hl).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tsum_nonneg latticeWeight_nonneg),
    mul_comm m.toReal, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (tsum_nonneg latticeWeight_nonneg) ENNReal.toReal_nonneg)
  exact_mod_cast reps_card D

end grp

theorem Am_closed (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) : IsClosed (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c : Set (RamanujanSelberg.Ad k)) := by
  let A : AddSubgroup (RamanujanSelberg.Ad k) := (g.c.toAddMonoidHom + AddMonoidHom.id (RamanujanSelberg.Ad k)).ker
  have e : ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c = A := by
    have h : ({x | g.c x = -x} : Set (RamanujanSelberg.Ad k)) = (A : Set (RamanujanSelberg.Ad k)) := by
      ext x; simp [A, AddMonoidHom.mem_ker, eq_neg_iff_add_eq_zero]
    unfold ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles
    rw [h, AddSubgroup.closure_eq]
  rw [e]
  exact isClosed_eq (g.hc.1.add continuous_id) continuous_const

theorem main (hC : ArtinGalois.BaseChangeLemmaOfInputs.ConjStd) (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (N r : ℕ) :
    ∃ (C : ℝ) (e : ℕ), ∀ D : ℕ, 0 < D → Integrable (ProductMajorant g N r D) (ArtinGalois.AutomorphicHeckeAnalysis.SD.meas g N r) ∧
      ∫ b, ProductMajorant g N r D b ∂(ArtinGalois.AutomorphicHeckeAnalysis.SD.meas g N r) ≤ C * (D : ℝ) ^ e := by
  have := ad_borel (k := k)
  have := g.hμ.1
  have := g.hμm.1
  have h1 : Topology.IsClosedEmbedding (AddMonoidHom.id (RamanujanSelberg.Ad k)) := Topology.IsClosedEmbedding.id
  have h2 : Topology.IsClosedEmbedding (ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c).subtype := (Am_closed hC g).isClosedEmbedding_subtypeVal
  have := sigma_fin g.μ _ h1
  have := sigma_fin g.μm _ h2
  set Cm := (g.μm ((ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c).subtype ⁻¹' AdelicCompactBox k 4)).toReal * (∑' n : ArchimedeanLatticeIndex k, latticeMajorantWeight n)
  set Ca := (g.μ (AddMonoidHom.id (RamanujanSelberg.Ad k) ⁻¹' AdelicCompactBox k 4)).toReal * (∑' n : ArchimedeanLatticeIndex k, latticeMajorantWeight n)
  refine ⟨Cm ^ Fintype.card (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r) * Ca ^ Fintype.card (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r),
    dg k * Fintype.card (ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r) + dg k * Fintype.card (ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r), fun D hD => ?_⟩
  obtain ⟨im, bm⟩ := bound g.μm _ h2 hD
  obtain ⟨ia, ba⟩ := bound g.μ _ h1 hD
  refine ⟨(Integrable.fintype_prod fun _ => im).mul_prod (Integrable.fintype_prod fun _ => ia), ?_⟩
  refine (integral_prod_mul (fun x : ArtinGalois.EllipticWhittakerLocal.QL.InertMiddleCoordinates N r → ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c => ∏ i, fD D (x i).1)
    (fun y : ArtinGalois.EllipticWhittakerLocal.QL.OffBlockIndex N r → RamanujanSelberg.Ad k => ∏ i, fD D (y i))).trans_le ?_
  rw [integral_fintype_prod_eq_pow (fun x : ArtinGalois.SliceCentralCharacter.AntiInvariantAdeles g.c => fD D x.1),
    integral_fintype_prod_eq_pow (fun x : RamanujanSelberg.Ad k => fD D x)]
  refine (mul_le_mul (pow_le_pow_left₀ (integral_nonneg fun x => adelicMajorant_nonneg D _) bm _)
    (pow_le_pow_left₀ (integral_nonneg fun x => adelicMajorant_nonneg D _) ba _)
    (pow_nonneg (integral_nonneg fun x => adelicMajorant_nonneg D _) _)
    (pow_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (tsum_nonneg latticeWeight_nonneg)) (by positivity)) _)).trans (le_of_eq ?_)
  rw [mul_pow, mul_pow, pow_add, pow_mul, pow_mul]
  ring

theorem kVol : ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.ProductMajorantIntegrable₂ := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.ProductMajorantIntegrable₂
  intro _ hC k _ _ g n
  choose C e h using fun r => main hC g (2 * n + 1) r
  refine ⟨∑ r ∈ Finset.Icc 1 n, |C r|, ((∑ r ∈ Finset.Icc 1 n, e r : ℕ) : ℝ), fun r hr D hD => ⟨(h r D hD).1, ?_⟩⟩
  rw [Real.rpow_natCast]
  refine (h r D hD).2.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans ?_)
  have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  exact mul_le_mul (Finset.single_le_sum (fun i _ => abs_nonneg (C i)) hr)
    (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun i _ => Nat.zero_le (e i)) hr)) (by positivity)
    (Finset.sum_nonneg fun i _ => abs_nonneg _)

end ArtinGaloisProofs.ProductMajorantIntegrable

theorem ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.kVol_holds : ArtinGalois.AutomorphicHeckeAnalysis.KernelIntegralBounds.ProductMajorantIntegrable₂ := ArtinGaloisProofs.ProductMajorantIntegrable.kVol
