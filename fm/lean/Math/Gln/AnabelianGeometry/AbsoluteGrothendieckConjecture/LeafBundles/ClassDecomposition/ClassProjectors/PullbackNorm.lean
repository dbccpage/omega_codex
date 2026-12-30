import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Split MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem gauss_int_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : MvPowerSeries (Fin S.g) Cp}
    (hf : f ∈ S.integralPowerSeries) : polyradiusGaussNorm (fun _ : Fin S.g => r) f ≤ 1 := by
  have hf' : ∀ I, ‖coeff I f‖ ≤ 1 := hf
  refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_
  have ht : t.prod (fun (_ : Fin S.g) (n : ℕ) => r ^ n) ≤ 1 := by
    unfold Finsupp.prod
    exact Finset.prod_le_one₀ (fun _ _ => pow_nonneg hr0.le _) fun _ _ => pow_le_one₀ hr0.le hr1.le
  exact mul_le_one₀ (hf' t) (Finset.prod_nonneg fun _ _ => pow_nonneg hr0.le _) ht

theorem powerSeriesFamilyIterate_mem_integral (m : ℕ) (i : Fin S.g) : S.powerSeriesFamilyIterate L.pp m i ∈ S.integralPowerSeries := by
  induction m generalizing i with
  | zero =>
    intro I
    show ‖coeff I (X i : MvPowerSeries (Fin S.g) Cp)‖ ≤ 1
    rw [coeff_X]
    split_ifs <;> simp
  | succ m ih =>
    intro I
    show ‖coeff I (subst (S.powerSeriesFamilyIterate L.pp m) (L.pp i))‖ ≤ 1
    exact coeff_subst_le S ih (fun k => constantCoeff_powerSeriesFamilyIterate₂ m k) (L.pp i) 1 (L.leafSeriesIntegral i) I

theorem polyradiusGaussNorm_sum_le₂ {r : ℝ} (hr0 : 0 < r) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin S.g) Cp) (hf : ∀ i ∈ s, f i ∈ tateAlgebraEqualRadius Cp S.g r) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i ∈ s, polyradiusGaussNorm (fun _ : Fin S.g => r) (f i) ≤ M) :
    (∑ i ∈ s, f i) ∈ tateAlgebraEqualRadius Cp S.g r ∧ polyradiusGaussNorm (fun _ : Fin S.g => r) (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    rw [Finset.sum_empty, polyradiusGaussNorm, MvPowerSeries.gaussNorm_zero _ _ norm_zero]
    exact hM0
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hM i (Finset.mem_insert_of_mem hi))
    have hfa := hf a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha]
    exact ⟨(tateAlgebraEqualRadius Cp S.g r).add_mem hfa h1, (polyradiusGaussNorm_add_le_max (fun _ => hr0) hfa h1).trans
      (max_le (hM a (Finset.mem_insert_self a s)) h2)⟩

theorem dec_norm (j : ℕ) {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (h : (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) (hh : ∀ κ, h κ ∈ tateAlgebraEqualRadius Cp S.g r)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ κ, polyradiusGaussNorm (fun _ : Fin S.g => r) (h κ) ≤ M) :
    isogenyRecombine Y j h ∈ tateAlgebraEqualRadius Cp S.g r ∧ polyradiusGaussNorm (fun _ : Fin S.g => r) (isogenyRecombine Y j h) ≤ M := by
  obtain ⟨hr0, hr1⟩ := radii_pos' hr
  have hterm : ∀ κ, Y.ua (latticeModPowRep S.h j κ) * subst (S.powerSeriesFamilyIterate L.pp j) (h κ) ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ua (latticeModPowRep S.h j κ) * subst (S.powerSeriesFamilyIterate L.pp j) (h κ)) ≤ M := by
    intro κ
    have hrep : latticeModPowRep S.h j κ ∈ S.lat 0 := natCast_vector_mem_lat_zero (S := S) _
    have hu := ua_mem_tateAlgebraEqualRadius (Y := Y) hr hrep
    obtain ⟨hs1, hs2⟩ := subst_mem_tate_and_gaussNorm_le S (fun i => powerSeriesFamilyIterate_mem_integral (L := L) j i)
      (fun i => constantCoeff_powerSeriesFamilyIterate₂ j i) hr0 hr1 (hh κ)
    refine ⟨(tateAlgebraEqualRadius Cp S.g r).mul_mem hu hs1, ?_⟩
    rw [polyradiusGaussNorm_mul (fun _ => hr0) hu hs1]
    have hu1 := gauss_int_le_one hr0 hr1 (Y.unit_integral _ hrep)
    calc polyradiusGaussNorm (fun _ : Fin S.g => r) (Y.ua (latticeModPowRep S.h j κ)) *
          polyradiusGaussNorm (fun _ : Fin S.g => r) (subst (S.powerSeriesFamilyIterate L.pp j) (h κ))
        ≤ 1 * M := mul_le_mul hu1 (hs2.trans (hM κ)) (polyradiusGaussNorm_nonneg _ _) zero_le_one
      _ = M := one_mul M
  exact polyradiusGaussNorm_sum_le₂ hr0 Finset.univ _ (fun κ _ => (hterm κ).1) hM0 (fun κ _ => (hterm κ).2)

theorem vectorGaussNorm_directImageSection_le (j : ℕ) {n : ℕ} {r : ℝ} (hr : r ∈ admissibleNormRadii Cp p)
    (w : Fin n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp)
    (hw : ∀ q, w q ∈ tateAlgebraEqualRadius Cp S.g r) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ q, polyradiusGaussNorm (fun _ : Fin S.g => r) (w q) ≤ M) :
    (∀ i, sectionFromDirectImage Y j w i ∈ tateAlgebraEqualRadius Cp S.g r) ∧ vectorGaussNorm r (sectionFromDirectImage Y j w) ≤ M := by
  have h := fun i => dec_norm (Y := Y) j hr (fun κ => w (i, κ)) (fun κ => hw (i, κ)) hM0
    (fun κ => hM (i, κ))
  exact ⟨fun i => (h i).1, vectorGaussNorm_le_of_forall_le₄ hM0 fun i => (h i).2⟩

theorem directImageSection_sub (j : ℕ) {n : ℕ} (w w' : Fin n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j (w - w') = sectionFromDirectImage Y j w - sectionFromDirectImage Y j w' := by
  funext i
  exact (isogenyRecombine_sub (Y := Y) j (fun κ => w (i, κ)) (fun κ => w' (i, κ))).symm

theorem directImageSection_add (j : ℕ) {n : ℕ} (w w' : Fin n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j (w + w') = sectionFromDirectImage Y j w + sectionFromDirectImage Y j w' := by
  funext i
  exact (isogenyRecombine_add (Y := Y) j (fun κ => w (i, κ)) (fun κ => w' (i, κ))).symm

theorem phi_Csmul (j : ℕ) {n : ℕ} (c : Cp)
    (w : Fin n × (Fin S.h → Fin (p ^ j)) → MvPowerSeries (Fin S.g) Cp) :
    sectionFromDirectImage Y j ((C c : MvPowerSeries (Fin S.g) Cp) • w) =
      (C c : MvPowerSeries (Fin S.g) Cp) • sectionFromDirectImage Y j w := by
  funext i
  simp only [sectionFromDirectImage, Pi.smul_apply, smul_eq_mul, subst_isogenyIterate_C_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun κ _ => by ring

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
