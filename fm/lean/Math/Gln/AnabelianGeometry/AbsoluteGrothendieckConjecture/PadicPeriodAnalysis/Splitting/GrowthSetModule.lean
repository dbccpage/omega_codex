import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SectionSpace

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries Finset

noncomputable section

theorem leibniz_iter {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (T : M →+ M) (D : R → R) (S : Set R) (W : Set M)
    (hDS : ∀ f ∈ S, D f ∈ S) (hTW : ∀ w ∈ W, T w ∈ W)
    (hL : ∀ f ∈ S, ∀ w ∈ W, T (f • w) = D f • w + f • T w) :
    ∀ (n : ℕ), ∀ f ∈ S, ∀ w ∈ W,
      (⇑T)^[n] (f • w) =
        ∑ ij ∈ antidiagonal n, n.choose ij.1 • (D^[ij.1] f • (⇑T)^[ij.2] w) := by
  intro n
  induction n with
  | zero => intro f hf w hw; simp
  | succ n ih =>
    intro f hf w hw
    have hDi : ∀ i, D^[i] f ∈ S := by
      intro i
      induction i with
      | zero => simpa using hf
      | succ i hi => rw [Function.iterate_succ_apply']; exact hDS _ hi
    have hTj : ∀ j, (⇑T)^[j] w ∈ W := by
      intro j
      induction j with
      | zero => simpa using hw
      | succ j hj => rw [Function.iterate_succ_apply']; exact hTW _ hj
    rw [sum_antidiagonal_choose_succ_nsmul (M := M) (fun i j => D^[i] f • (⇑T)^[j] w) n,
      Function.iterate_succ_apply', ih f hf w hw, map_sum]
    simp only [map_nsmul]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    have hc : n.choose i = n.choose j := Nat.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm
    simp only
    rw [hL _ (hDi i) _ (hTj j), smul_add, add_comm, Function.iterate_succ_apply' D,
      Function.iterate_succ_apply' (⇑T), hc]


section Bundle

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

def shiftedConnectionHom (B : polydiscConnectionBundle p C' g act d) (x : C') :
    (Fin B.n → MvPowerSeries (Fin g) C') →+ (Fin B.n → MvPowerSeries (Fin g) C') :=
  B.na - DistribSMul.toAddMonoidHom _ (MvPowerSeries.C x : MvPowerSeries (Fin g) C')

theorem shiftedConnectionHom_coe (B : polydiscConnectionBundle p C' g act d) (x : C') :
    ⇑(shiftedConnectionHom B x) = shiftedConnection B x := rfl

theorem C_mem_tate1 (r : ℝ) (a : C') :
    (MvPowerSeries.C a : MvPowerSeries (Fin g) C') ∈ tateAlgebraEqualRadius C' g r :=
  MvPowerSeries.isRestricted_C _ a

theorem idempotentBundleSections_smul_mem' {n : ℕ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) : f • w ∈ idempotentBundleSections e r := by
  refine ⟨fun i => ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul] using (tateAlgebraEqualRadius C' g r).mul_mem hf (hw.1 i)
  · rw [Matrix.mulVec_smul, hw.2]

theorem idempotentBundleSections_sub_mem' {n : ℕ} {e : Matrix (Fin n) (Fin n) (MvPowerSeries (Fin g) C')} {r : ℝ}
    {w w' : Fin n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections e r) (hw' : w' ∈ idempotentBundleSections e r) :
    w - w' ∈ idempotentBundleSections e r := by
  refine ⟨fun i => ?_, ?_⟩
  · simpa using (tateAlgebraEqualRadius C' g r).sub_mem (hw.1 i) (hw'.1 i)
  · rw [Matrix.mulVec_sub, hw.2, hw'.2]

theorem shiftedConnection_mem (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) (x : C')
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    shiftedConnection B x w ∈ idempotentBundleSections (B.e r) r :=
  idempotentBundleSections_sub_mem' (B.connectionMem r hr w hw) (idempotentBundleSections_smul_mem' (C_mem_tate1 r x) hw)

theorem shiftedConnection_leib (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) (x : C')
    {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    shiftedConnection B x (f • w) = d f • w + f • shiftedConnection B x w := by
  unfold shiftedConnection
  rw [B.nabla_leibniz r hr f hf w hw, smul_sub, smul_comm (MvPowerSeries.C x : MvPowerSeries (Fin g) C') f w,
    add_sub_assoc]

theorem shiftedConnection_iter_smul (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p)
    (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r) (x : C') (n : ℕ)
    {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    (shiftedConnection B x)^[n] (f • w) =
      ∑ ij ∈ antidiagonal n, n.choose ij.1 • ((⇑d)^[ij.1] f • (shiftedConnection B x)^[ij.2] w) := by
  rw [← shiftedConnectionHom_coe]
  exact leibniz_iter (shiftedConnectionHom B x) (⇑d) (tateAlgebraEqualRadius C' g r : Set _) (idempotentBundleSections (B.e r) r)
    hd (fun w hw => shiftedConnection_mem B hr x hw) (fun f hf w hw => shiftedConnection_leib B hr x hf hw) n f hf w hw

end Bundle


section Growth

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem powerSeriesPartialDeriv_iter_bound {r : ℝ} (hr0 : 0 < r)
    (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)
    {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r) (i : ℕ) :
    (⇑d)^[i] f ∈ tateAlgebraEqualRadius C' g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) ((⇑d)^[i] f) ≤
        polyradiusGaussNorm (fun _ : Fin g => r) f * (1 / r) ^ i := by
  induction i with
  | zero => simpa using hf
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨(hd _ ih.1).1, (hd _ ih.1).2.trans ?_⟩
    rw [pow_succ, div_eq_mul_one_div _ r, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ih.2 (by positivity)

theorem shiftedConnection_iter_mem (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p)
    (x : C') {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) (k : ℕ) :
    (shiftedConnection B x)^[k] w ∈ idempotentBundleSections (B.e r) r := by
  induction k with
  | zero => simpa using hw
  | succ k ih => rw [Function.iterate_succ_apply']; exact shiftedConnection_mem B hr x ih

theorem growth_fsmul (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr0 : 0 < r)
    (hr : r ∈ admissibleNormRadii C' p)
    (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
      polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)
    (x : C') {mu : ℝ} (hmu : 1 / r ≤ mu) {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x mu r) :
    f • w ∈ sectionsOfGrowthLe B x mu r := by
  refine ⟨idempotentBundleSections_smul_mem' hf hw.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  have hs0 : 0 < s := lt_of_lt_of_le (by positivity) (hmu.trans hs.le)
  have hrs : 1 / r ≤ s := hmu.trans hs.le
  refine ⟨polyradiusGaussNorm (fun _ : Fin g => r) f * max K 0, fun n => ?_⟩
  rw [shiftedConnection_iter_smul B hr (fun f hf => (hd f hf).1) x n hf hw.1]
  have hfg := polyradiusGaussNorm_nonneg (fun _ : Fin g => r) f
  refine vnorm_sum_le hr0 _ _ (fun ij _ i => ?_) (by positivity) (fun ij hij => ?_)
  · exact (sec_nsmul_mem _ (idempotentBundleSections_smul_mem' (powerSeriesPartialDeriv_iter_bound hr0 hd hf ij.1).1
      (shiftedConnection_iter_mem B hr x hw.1 ij.2))).1 i
  · obtain ⟨i, j⟩ := ij
    have hij' : i + j = n := mem_antidiagonal.1 hij
    refine (vnorm_nsmul_le r _ _).trans ?_
    refine (vnorm_fsmul_le hr0 (powerSeriesPartialDeriv_iter_bound hr0 hd hf i).1
      (shiftedConnection_iter_mem B hr x hw.1 j).1).trans ?_
    have h1 := (powerSeriesPartialDeriv_iter_bound hr0 hd hf i).2
    have h2 : vectorGaussNorm r ((shiftedConnection B x)^[j] w) ≤ max K 0 * s ^ j :=
      (hK j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    have h3 : (1 / r) ^ i ≤ s ^ i := pow_le_pow_left₀ (by positivity) hrs i
    calc polyradiusGaussNorm (fun _ : Fin g => r) ((⇑d)^[i] f) * vectorGaussNorm r ((shiftedConnection B x)^[j] w)
        ≤ (polyradiusGaussNorm (fun _ : Fin g => r) f * (1 / r) ^ i) * (max K 0 * s ^ j) :=
          mul_le_mul h1 h2 (vectorGaussNorm_nonneg₄ _ _) (by positivity)
      _ ≤ (polyradiusGaussNorm (fun _ : Fin g => r) f * s ^ i) * (max K 0 * s ^ j) := by gcongr
      _ = polyradiusGaussNorm (fun _ : Fin g => r) f * max K 0 * s ^ n := by rw [← hij', pow_add]; ring

end Growth


section Growth2

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {p : ℕ}
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}

theorem addMonoidHom_iterate_add {M : Type*} [AddCommGroup M] (T : M →+ M) (k : ℕ) (a b : M) :
    (⇑T)^[k] (a + b) = (⇑T)^[k] a + (⇑T)^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

theorem powerSeriesPartialDeriv_C (a : C') : d (MvPowerSeries.C a : MvPowerSeries (Fin g) C') = 0 := by
  have h : (MvPowerSeries.C a : MvPowerSeries (Fin g) C') = algebraMap C' _ a := by
    rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h, Derivation.map_algebraMap]

theorem iterate_shiftedConnection_C_smul (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p) (x a : C')
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) (k : ℕ) :
    (shiftedConnection B x)^[k] ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w) =
      (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • (shiftedConnection B x)^[k] w := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      shiftedConnection_leib B hr x (C_mem_tate1 r a) (shiftedConnection_iter_mem B hr x hw k), powerSeriesPartialDeriv_C,
      zero_smul, zero_add]

theorem add_mem_sectionsOfGrowthLe (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr0 : 0 < r)
    (hr : r ∈ admissibleNormRadii C' p) (x : C') {t : ℝ} (ht : 0 ≤ t)
    {w w' : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r)
    (hw' : w' ∈ sectionsOfGrowthLe B x t r) : w + w' ∈ sectionsOfGrowthLe B x t r := by
  refine ⟨sec_add_mem hw.1 hw'.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  obtain ⟨K', hK'⟩ := hw'.2 s hs
  refine ⟨max K K', fun k => ?_⟩
  rw [← shiftedConnectionHom_coe, addMonoidHom_iterate_add, shiftedConnectionHom_coe]
  refine (vnorm_add_le hr0 (shiftedConnection_iter_mem B hr x hw.1 k).1
    (shiftedConnection_iter_mem B hr x hw'.1 k).1).trans (max_le ?_ ?_)
  · exact (hK k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (ht.trans hs.le) k))
  · exact (hK' k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (ht.trans hs.le) k))

theorem growth_Csmul (B : polydiscConnectionBundle p C' g act d) {r : ℝ}
    (hr : r ∈ admissibleNormRadii C' p) (x a : C') {t : ℝ}
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    (MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w ∈ sectionsOfGrowthLe B x t r := by
  refine ⟨sec_Csmul_mem a hw.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  refine ⟨‖a‖ * K, fun k => ?_⟩
  rw [iterate_shiftedConnection_C_smul B hr x a hw.1 k, vectorGaussNorm_C_smul_eq_norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hK k) (norm_nonneg a)

theorem shiftedConnection_mem_sectionsOfGrowthLe (B : polydiscConnectionBundle p C' g act d) {r : ℝ}
    (hr : r ∈ admissibleNormRadii C' p) (x : C') {t : ℝ}
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    shiftedConnection B x w ∈ sectionsOfGrowthLe B x t r := by
  refine ⟨shiftedConnection_mem B hr x hw.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  refine ⟨K * s, fun k => ?_⟩
  rw [← Function.iterate_succ_apply (shiftedConnection B x) k w, mul_assoc, ← pow_succ']
  exact hK (k + 1)

theorem connection_mem_sectionsOfGrowthLe (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr0 : 0 < r)
    (hr : r ∈ admissibleNormRadii C' p) (x : C') {t : ℝ} (ht : 0 ≤ t)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    B.na w ∈ sectionsOfGrowthLe B x t r := by
  have h : B.na w = shiftedConnection B x w + (MvPowerSeries.C x : MvPowerSeries (Fin g) C') • w := by
    unfold shiftedConnection; abel
  rw [h]
  exact add_mem_sectionsOfGrowthLe B hr0 hr x ht (shiftedConnection_mem_sectionsOfGrowthLe B hr x hw) (growth_Csmul B hr x x hw)

theorem growth_restr (B : polydiscConnectionBundle p C' g act d) {r r' : ℝ} (hr : r ∈ admissibleNormRadii C' p)
    (hr' : r' ∈ admissibleNormRadii C' p) (hr'0 : 0 < r') (hle : r' ≤ r) (x : C') {t : ℝ}
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ sectionsOfGrowthLe B x t r) :
    w ∈ sectionsOfGrowthLe B x t r' := by
  have hsec : ∀ {v : Fin B.n → MvPowerSeries (Fin g) C'}, v ∈ idempotentBundleSections (B.e r) r →
      v ∈ idempotentBundleSections (B.e r') r' := by
    intro v hv
    refine ⟨(vnorm_restr hr'0 hle hv.1).1, ?_⟩
    rw [← hv.2, Matrix.mulVec_mulVec, (B.idempotent_compat r hr r' hr' hle).2]
  refine ⟨hsec hw.1, fun s hs => ?_⟩
  obtain ⟨K, hK⟩ := hw.2 s hs
  exact ⟨K, fun k => (vnorm_restr hr'0 hle (shiftedConnection_iter_mem B hr x hw.1 k).1).2.trans (hK k)⟩

end Growth2

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
