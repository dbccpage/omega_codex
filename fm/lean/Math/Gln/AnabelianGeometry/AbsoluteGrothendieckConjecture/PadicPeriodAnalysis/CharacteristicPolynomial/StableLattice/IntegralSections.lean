import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.FromBundle

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

variable {p : ℕ} {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G]
  {act : G → MvPowerSeries (Fin g) C' → MvPowerSeries (Fin g) C'}
  {d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')}
  (B : polydiscConnectionBundle p C' g act d) {r : ℝ} (hr : r ∈ admissibleNormRadii C' p)

def sectionToTateVector {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r) := fun i => ⟨w i, hw i⟩

theorem tateVectorToSeries_toR {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    tateVectorToSeries (sectionToTateVector B hw) = w := rfl

include hr in
theorem sectionToTateVector_fix {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    (bundleIdempotentTate B hr).mulVec (sectionToTateVector B hw.1) = sectionToTateVector B hw.1 := by
  apply tateVectorToSeries_injective B
  rw [tateVectorToSeries_mulVec B hr, tateVectorToSeries_toR]
  exact hw.2

theorem polynomialOperatorApply_mem_sections (P : Polynomial C')
    {T : (Fin B.n → MvPowerSeries (Fin g) C') → (Fin B.n → MvPowerSeries (Fin g) C')}
    (hT : ∀ w ∈ idempotentBundleSections (B.e r) r, T w ∈ idempotentBundleSections (B.e r) r)
    {w} (hw : w ∈ idempotentBundleSections (B.e r) r) : polynomialOperatorApplyVector P T w ∈ idempotentBundleSections (B.e r) r := by
  have hTk : ∀ k, T^[k] w ∈ idempotentBundleSections (B.e r) r := by
    intro k
    induction k with
    | zero => exact hw
    | succ k ih => rw [Function.iterate_succ_apply']; exact hT _ ih
  unfold polynomialOperatorApplyVector Polynomial.sum
  induction P.support using Finset.induction_on with
  | empty => exact ⟨fun i => by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact idempotentBundleSections_add_mem (idempotentBundleSections_C_smul_mem _ (hTk a)) ih

variable [CharZero C'] {B}
  (hd : ∀ f ∈ tateAlgebraEqualRadius C' g r, d f ∈ tateAlgebraEqualRadius C' g r ∧
    polyradiusGaussNorm (fun _ : Fin g => r) (d f) ≤ polyradiusGaussNorm (fun _ : Fin g => r) f / r)
  (hp : 0 < p) (x la' : C') (hla : (p : ℝ) < ‖la'‖) (n0 : ℕ)
  (hdec : ∀ j i, polyradiusGaussNorm (fun _ : Fin g => r)
      ((normalizedShiftedConnection B x la')^[n0 + 1] (fun l => B.e r l j) i) ≤ 1)

theorem bundleOperatorData_e [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] :
    (bundleOperatorData B hr hd hp x la' hla n0 hdec).e = bundleIdempotentTate B hr := rfl

theorem bundleOperatorData_U [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] :
    (bundleOperatorData B hr hd hp x la' hla n0 hdec).U = scaledConnectionTate B hr x la' := rfl


theorem iota_sectionToTate_add [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (X : gaussPointOperatorData (C' := C') (uniformPolyradius g r) B.n B.m)
    {v w : Fin B.n → MvPowerSeries (Fin g) C'} (hv : ∀ i, v i ∈ tateAlgebraEqualRadius C' g r) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    X.ι (sectionToTateVector B (fun i => Subring.add_mem _ (hv i) (hw i)) : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) =
      X.ι (sectionToTateVector B hv) + X.ι (sectionToTateVector B hw) := by
  funext i
  simp only [gaussPointOperatorData.ι, sectionToTateVector, Pi.add_apply]
  rw [← map_add]; rfl

theorem iota_sectionToTate_smul [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (X : gaussPointOperatorData (C' := C') (uniformPolyradius g r) B.n B.m)
    {f : MvPowerSeries (Fin g) C'} (hf : f ∈ tateAlgebraEqualRadius C' g r)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    X.ι (sectionToTateVector B (fun i => Subring.mul_mem _ hf (hw i)) : Fin B.n → polyradiusTateAlgebra C' g (uniformPolyradius g r)) =
      algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨f, hf⟩ • X.ι (sectionToTateVector B hw) := by
  funext i
  simp only [gaussPointOperatorData.ι, sectionToTateVector, Pi.smul_apply, smul_eq_mul]
  rw [← map_mul]; rfl

theorem iota_sectionToTate_congr [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (X : gaussPointOperatorData (C' := C') (uniformPolyradius g r) B.n B.m)
    {v w : Fin B.n → MvPowerSeries (Fin g) C'} (h : v = w) (hv : ∀ i, v i ∈ tateAlgebraEqualRadius C' g r)
    (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) : X.ι (sectionToTateVector B hv) = X.ι (sectionToTateVector B hw) := by
  subst h; rfl


open Classical in
def seriesVectorToGaussField (r : ℝ) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] {n : ℕ} (w : Fin n → MvPowerSeries (Fin g) C') :
    Fin n → tateGaussField C' g (uniformPolyradius g r) :=
  fun i => if h : w i ∈ tateAlgebraEqualRadius C' g r then algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) _ ⟨w i, h⟩ else 0

theorem seriesVectorToGaussField_eq [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (X : gaussPointOperatorData (C' := C') (uniformPolyradius g r) B.n B.m)
    {w : Fin B.n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    X.ι (sectionToTateVector B hw) = seriesVectorToGaussField r w := by
  funext i; simp [gaussPointOperatorData.ι, sectionToTateVector, seriesVectorToGaussField, hw i]

theorem seriesVectorToGaussField_add [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] {n : ℕ} {v w : Fin n → MvPowerSeries (Fin g) C'}
    (hv : ∀ i, v i ∈ tateAlgebraEqualRadius C' g r) (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    seriesVectorToGaussField r (v + w) = seriesVectorToGaussField r v + seriesVectorToGaussField r w := by
  funext i
  simp only [seriesVectorToGaussField, Pi.add_apply, dif_pos (hv i), dif_pos (hw i), dif_pos (Subring.add_mem _ (hv i) (hw i))]
  rw [← map_add]; rfl

theorem seriesVectorToGaussField_smul [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] {n : ℕ} {f : MvPowerSeries (Fin g) C'}
    (hf : f ∈ tateAlgebraEqualRadius C' g r) {w : Fin n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    seriesVectorToGaussField r (f • w) = algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨f, hf⟩ • seriesVectorToGaussField r w := by
  funext i
  simp only [seriesVectorToGaussField, Pi.smul_apply, smul_eq_mul, dif_pos (hw i), dif_pos (Subring.mul_mem _ hf (hw i))]
  rw [← map_mul]; rfl

theorem seriesVectorToGaussField_zero [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] {n : ℕ} :
    seriesVectorToGaussField (C' := C') r (0 : Fin n → MvPowerSeries (Fin g) C') = 0 := by
  funext i
  simp only [seriesVectorToGaussField, Pi.zero_apply, dif_pos (Subring.zero_mem (tateAlgebraEqualRadius C' g r))]
  rw [← map_zero (algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)))]; rfl

def constToGaussFieldHom (r : ℝ) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] : C' →+* tateGaussField C' g (uniformPolyradius g r) :=
  (algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r))).comp
    { toFun := fun a => tateConst (uniformPolyradius g r) a
      map_one' := by apply Subtype.ext; simp [tateConst]
      map_mul' := fun a b => by apply Subtype.ext; simp [tateConst]
      map_zero' := by apply Subtype.ext; simp [tateConst]
      map_add' := fun a b => by apply Subtype.ext; simp [tateConst] }

theorem constToGaussFieldHom_apply (r : ℝ) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (a : C') :
    constToGaussFieldHom (C' := C') (g := g) r a = algebraMap _ _ (tateConst (uniformPolyradius g r) a) := rfl

theorem norm_phi_uniformPolyradius (r : ℝ) [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] (a : C') :
    ‖constToGaussFieldHom (C' := C') (g := g) r a‖ = ‖a‖ := norm_algebraMap_tateConst _ a

theorem sectionToGaussField_C_smul [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] {n : ℕ} (a : C')
    {w : Fin n → MvPowerSeries (Fin g) C'} (hw : ∀ i, w i ∈ tateAlgebraEqualRadius C' g r) :
    seriesVectorToGaussField r ((MvPowerSeries.C a : MvPowerSeries (Fin g) C') • w) = constToGaussFieldHom (C' := C') (g := g) r a • seriesVectorToGaussField r w :=
  seriesVectorToGaussField_smul (MvPowerSeries.isRestricted_C _ a) hw

theorem Ut_iota_sectionToTateVector [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)] {w} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    (bundleOperatorData B hr hd hp x la' hla n0 hdec).GaussFieldExtendedOperator ((bundleOperatorData B hr hd hp x la' hla n0 hdec).ι (sectionToTateVector B hw.1)) =
      (bundleOperatorData B hr hd hp x la' hla n0 hdec).ι (sectionToTateVector B (normalizedShiftedConnection_mem_sections (x := x) (la' := la') hr hw).1) := by
  have hfix : (bundleOperatorData B hr hd hp x la' hla n0 hdec).e.mulVec (sectionToTateVector B hw.1) = sectionToTateVector B hw.1 := by
    rw [bundleOperatorData_e]; exact sectionToTateVector_fix B hr hw
  rw [gaussPointOperatorData.Ut_iota_eq_iota_U _ hfix, bundleOperatorData_U]
  congr 1
  apply tateVectorToSeries_injective B
  rw [scaledConnectionTate_fix B hr x la' (sectionToTateVector_fix B hr hw), tateVectorToSeries_toR, tateVectorToSeries_toR]

section final

variable [Fact (∀ i : Fin g, 0 < uniformPolyradius g r i)]

theorem iota_normalizedShiftedConnection_eq_Ut {w} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    seriesVectorToGaussField r (normalizedShiftedConnection B x la' w) = (bundleOperatorData B hr hd hp x la' hla n0 hdec).GaussFieldExtendedOperator (seriesVectorToGaussField r w) := by
  rw [← seriesVectorToGaussField_eq (bundleOperatorData B hr hd hp x la' hla n0 hdec) hw.1,
    ← seriesVectorToGaussField_eq (bundleOperatorData B hr hd hp x la' hla n0 hdec) (normalizedShiftedConnection_mem_sections (x := x) (la' := la') hr hw).1,
    Ut_iota_sectionToTateVector hr hd hp x la' hla n0 hdec hw]

include hr in
theorem iterate_normalizedShiftedConnection_mem_sections {w} (hw : w ∈ idempotentBundleSections (B.e r) r) (k : ℕ) :
    (normalizedShiftedConnection B x la')^[k] w ∈ idempotentBundleSections (B.e r) r := by
  induction k with
  | zero => exact hw
  | succ k ih => rw [Function.iterate_succ_apply']; exact normalizedShiftedConnection_mem_sections hr ih

theorem sectionToGaussField_shiftedConnection_iterate {w} (hw : w ∈ idempotentBundleSections (B.e r) r) (k : ℕ) :
    seriesVectorToGaussField r ((normalizedShiftedConnection B x la')^[k] w) = ((bundleOperatorData B hr hd hp x la' hla n0 hdec).GaussFieldExtendedOperator)^[k] (seriesVectorToGaussField r w) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    exact iota_normalizedShiftedConnection_eq_Ut hr hd hp x la' hla n0 hdec (iterate_normalizedShiftedConnection_mem_sections hr x la' hw k)

include hr in
theorem sum_coeff_smul_iterate_mem_sections (P : Polynomial C') {w} (hw : w ∈ idempotentBundleSections (B.e r) r) (s : Finset ℕ) :
    (∑ k ∈ s, (MvPowerSeries.C (P.coeff k) : MvPowerSeries (Fin g) C') • (normalizedShiftedConnection B x la')^[k] w) ∈
      idempotentBundleSections (B.e r) r := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact idempotentBundleSections_add_mem (idempotentBundleSections_C_smul_mem _ (iterate_normalizedShiftedConnection_mem_sections hr x la' hw a)) ih

theorem seriesVectorToGaussField_polyOp (P : Polynomial C') {w} (hw : w ∈ idempotentBundleSections (B.e r) r) :
    seriesVectorToGaussField r (polynomialOperatorApplyVector P (normalizedShiftedConnection B x la') w) =
      (bundleOperatorData B hr hd hp x la' hla n0 hdec).PolyEvalExtendedOperator (P.map (constToGaussFieldHom r)) (seriesVectorToGaussField r w) := by
  have hinj : Function.Injective (constToGaussFieldHom (C' := C') (g := g) r) := RingHom.injective (constToGaussFieldHom (C' := C') (g := g) r)
  rw [gaussPointOperatorData.QU_eq_sum_coeff_smul_iterate_Ut, Polynomial.support_map_of_injective _ hinj]
  unfold polynomialOperatorApplyVector Polynomial.sum
  classical
  induction P.support using Finset.induction_on with
  | empty => simp [seriesVectorToGaussField_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      seriesVectorToGaussField_add (idempotentBundleSections_C_smul_mem _ (iterate_normalizedShiftedConnection_mem_sections hr x la' hw a)).1 (sum_coeff_smul_iterate_mem_sections hr x la' P hw s).1,
      ih, sectionToGaussField_C_smul _ (iterate_normalizedShiftedConnection_mem_sections hr x la' hw a).1,
      sectionToGaussField_shiftedConnection_iterate hr hd hp x la' hla n0 hdec hw, Polynomial.coeff_map]

theorem integralSections_eq_sections_inter_lattice (P₀ : Polynomial C') (hP1 : ∀ i, ‖P₀.coeff i‖ ≤ 1) (ε' : C') (hε'0 : ε' ≠ 0)
    (hε'1 : ‖ε'‖ ≤ 1) (hε0 : (bundleOperatorData B hr hd hp x la' hla n0 hdec).ε0 ≤ ‖ε'‖)
    {b : Fin B.m → (Fin B.n → tateGaussField C' g (uniformPolyradius g r))}
    {A : Matrix (Fin B.m) (Fin B.m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g (uniformPolyradius g r)))}
    (hst : (bundleOperatorData B hr hd hp x la' hla n0 hdec).IsStable b A)
    (hLL : Submodule.span (gaussValuationSubring (C' := C') (uniformPolyradius g r)) (Set.range b) =
      (bundleOperatorData B hr hd hp x la' hla n0 hdec).LL)
    (hclose : ∀ k, ‖constToGaussFieldHom (C' := C') (g := g) r (P₀.coeff k) -
      (A.charpoly.coeff k : tateGaussField C' g (uniformPolyradius g r))‖ ≤ ‖ε'‖) :
    ∃ No : Set (Fin B.n → MvPowerSeries (Fin g) C'),
      No ⊆ idempotentBundleSections (B.e r) r ∧
      (0 : Fin B.n → MvPowerSeries (Fin g) C') ∈ No ∧
      (∀ w ∈ No, ∀ w' ∈ No, w + w' ∈ No) ∧
      (∀ f ∈ tateAlgebraEqualRadius C' g r, polyradiusGaussNorm (fun _ : Fin g => r) f ≤ 1 → ∀ w ∈ No, f • w ∈ No) ∧
      (∃ K : ℝ, ∀ w ∈ No, vectorGaussNorm r w ≤ K) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ idempotentBundleSections (B.e r) r, vectorGaussNorm r w ≤ δ → w ∈ No) ∧
      (∀ w ∈ No, normalizedShiftedConnection B x la' w ∈ No) ∧
      (∀ w ∈ No, ∃ w' ∈ No, polynomialOperatorApplyVector P₀ (normalizedShiftedConnection B x la') w =
        (MvPowerSeries.C ε' : MvPowerSeries (Fin g) C') • w') := by
  set X := bundleOperatorData B hr hd hp x la' hla n0 hdec with hX
  refine ⟨{w | w ∈ idempotentBundleSections (B.e r) r ∧ seriesVectorToGaussField r w ∈ X.LL}, fun w hw => hw.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨fun i => by simp, by simp⟩, by rw [seriesVectorToGaussField_zero]; exact X.LL.zero_mem⟩
  · rintro w ⟨hw, hwL⟩ w' ⟨hw', hwL'⟩
    exact ⟨idempotentBundleSections_add_mem hw hw', by rw [seriesVectorToGaussField_add hw.1 hw'.1]; exact X.LL.add_mem hwL hwL'⟩
  · rintro f hf hf1 w ⟨hw, hwL⟩
    refine ⟨idempotentBundleSections_smul_mem hf hw, ?_⟩
    rw [seriesVectorToGaussField_smul hf hw.1]
    have hn : ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨f, hf⟩‖ ≤ 1 := by
      rw [norm_algebraMap_tateGaussField_eq_gaussNorm]; exact hf1
    exact X.LL.smul_mem (⟨_, hn⟩ : gaussValuationSubring (C' := C') (uniformPolyradius g r)) hwL
  · obtain ⟨Cb, hCb0, hCb⟩ := X.lattice_coord_norm_bounded
    refine ⟨Cb, fun w hw' => ?_⟩
    obtain ⟨hw, hwL⟩ := hw'
    unfold vectorGaussNorm
    refine Real.iSup_le (fun i => ?_) hCb0
    have := hCb _ hwL i
    rw [← seriesVectorToGaussField_eq X hw.1] at this
    simpa [gaussPointOperatorData.ι, sectionToTateVector, norm_algebraMap_tateGaussField_eq_gaussNorm] using this
  · refine ⟨1, one_pos, fun w hw hw1 => ⟨hw, ?_⟩⟩
    rw [← seriesVectorToGaussField_eq X hw.1]
    refine X.ball_le (X.ι_mem (sectionToTateVector_fix B hr hw)) fun i => ?_
    change ‖algebraMap (polyradiusTateAlgebra C' g (uniformPolyradius g r)) (tateGaussField C' g (uniformPolyradius g r)) ⟨w i, hw.1 i⟩‖ ≤ 1
    rw [norm_algebraMap_tateGaussField_eq_gaussNorm]
    refine le_trans ?_ hw1
    exact le_ciSup (f := fun j => polyradiusGaussNorm (fun _ : Fin g => r) (w j)) (Set.finite_range _).bddAbove i
  · rintro w ⟨hw, hwL⟩
    exact ⟨normalizedShiftedConnection_mem_sections hr hw, by rw [iota_normalizedShiftedConnection_eq_Ut hr hd hp x la' hla n0 hdec hw]; exact X.Ut_mem_lattice hwL⟩
  · rintro w ⟨hw, hwL⟩
    have hPs := polynomialOperatorApply_mem_sections B P₀ (fun v hv => normalizedShiftedConnection_mem_sections (x := x) (la' := la') hr hv) hw
    refine ⟨(MvPowerSeries.C ε'⁻¹ : MvPowerSeries (Fin g) C') • polynomialOperatorApplyVector P₀ (normalizedShiftedConnection B x la') w,
      ⟨idempotentBundleSections_C_smul_mem _ hPs, ?_⟩, ?_⟩
    · rw [sectionToGaussField_C_smul _ hPs.1, seriesVectorToGaussField_polyOp hr hd hp x la' hla n0 hdec P₀ hw, map_inv₀]
      have hc0 : constToGaussFieldHom (C' := C') (g := g) r ε' ≠ 0 := by
        intro h; apply hε'0; rw [← norm_eq_zero, ← norm_phi_uniformPolyradius (C' := C') (g := g) r, h, norm_zero]
      exact gaussPointOperatorData.cayleyHamilton_mem_scaledLattice hc0 (by rw [norm_phi_uniformPolyradius (C' := C') (g := g) r]; exact hε0) (by rw [norm_phi_uniformPolyradius (C' := C') (g := g) r]; exact hε'1)
        hst hLL _ (fun k => by rw [Polynomial.coeff_map, norm_phi_uniformPolyradius (C' := C') (g := g) r]; exact hP1 k)
        (fun k => by rw [Polynomial.coeff_map, norm_phi_uniformPolyradius (C' := C') (g := g) r]; exact hclose k) hwL
    · rw [smul_smul, ← map_mul, mul_inv_cancel₀ hε'0, map_one, one_smul]

end final

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
