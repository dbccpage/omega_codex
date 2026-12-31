import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.Statement
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.FundamentalDomains
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
def vc (A : Matrix ι ι (AdeleRingProduct K)) : AdelicRowVector K (ι × ι) := fun p => A p.1 p.2
theorem nrm_row (A : Matrix ι ι (AdeleRingProduct K)) (i : ι) : ‖inf (A i)‖ ≤ ‖inf (vc A)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => norm_le_pi_norm (inf (vc A)) (i, k)
theorem mat_bd {S : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧ ∀ g ∈ S,
    ∀ A : Matrix ι ι (AdeleRingProduct K), ‖inf (vc (A * adelicMatrixHom₂ g))‖ ≤ c * ‖inf (vc A)‖ ∧
      ∀ N, Lev N (vc A) → Lev (N * M) (vc (A * adelicMatrixHom₂ g)) := by
  obtain ⟨c, M, c1, M0, h⟩ := RankinSelbergTheory.act_bd hS
  refine ⟨c, M, c1, M0, fun g hg A => ⟨?_, fun N hN p => ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun p => ?_
    have a1 : ‖inf (vc (A * adelicMatrixHom₂ g)) p‖ ≤ ‖inf (RankinSelbergTheory.act (A p.1) g)‖ := norm_le_pi_norm (inf (RankinSelbergTheory.act (A p.1) g)) p.2
    have a2 := (h g hg (A p.1)).1
    have a3 := mul_le_mul_of_nonneg_left (nrm_row A p.1) (by positivity : 0 ≤ c)
    linarith
  · exact (h g hg (A p.1)).2 N (fun k => hN (p.1, k)) p.2
theorem nrm_tr (A : Matrix ι ι (AdeleRingProduct K)) : ‖inf (vc Aᵀ)‖ ≤ ‖inf (vc A)‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (inf (vc A)) (p.2, p.1)
theorem lev_tr {N : ℕ} {A : Matrix ι ι (AdeleRingProduct K)} (h : Lev N (vc A)) : Lev N (vc Aᵀ) := fun p => h (p.2, p.1)
theorem transpose_adelicMatrix (g : AutomorphicRepresentationsGL.GA K ι) : (adelicMatrixHom₂ g)ᵀ = adelicMatrixHom₂ (iT g⁻¹) := by rw [RankinSelbergTheory.vG_iT_eq_transpose, inv_inv]
theorem mat_bd2 {S T : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S) (hT : IsCompact T) : ∃ (c : ℝ) (M : ℕ), 1 ≤ c ∧ 0 < M ∧
    ∀ g ∈ S, ∀ h ∈ T, ∀ A : Matrix ι ι (AdeleRingProduct K), ‖inf (vc (adelicMatrixHom₂ g * A * adelicMatrixHom₂ h))‖ ≤ c * ‖inf (vc A)‖ ∧
      ∀ N, Lev N (vc A) → Lev (N * M) (vc (adelicMatrixHom₂ g * A * adelicMatrixHom₂ h)) := by
  obtain ⟨c₁, M₁, a1, b1, h1⟩ := mat_bd hT
  have cs : IsCompact ((fun g : AutomorphicRepresentationsGL.GA K ι => iT g⁻¹) '' S) := hS.image (RankinSelbergTheory.continuous_adelicInvTranspose.comp continuous_inv)
  obtain ⟨c₂, M₂, a2, b2, h2⟩ := mat_bd cs
  refine ⟨c₁ * c₂, M₂ * M₁, by nlinarith, by positivity, fun g hg h hh A => ?_⟩
  have e : adelicMatrixHom₂ g * A = (Aᵀ * adelicMatrixHom₂ (iT g⁻¹))ᵀ := by rw [← transpose_adelicMatrix, ← transpose_mul, transpose_transpose]
  obtain ⟨p1, p2⟩ := h2 _ ⟨g, hg, rfl⟩ Aᵀ
  refine ⟨?_, fun N hN => ?_⟩
  · have q1 := (h1 h hh (adelicMatrixHom₂ g * A)).1
    have q2 : ‖inf (vc (adelicMatrixHom₂ g * A))‖ ≤ c₂ * ‖inf (vc A)‖ := by
      rw [e]
      refine (nrm_tr _).trans (p1.trans ?_)
      have := nrm_tr A
      gcongr
    have := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ c₁)
    linarith
  · have q := p2 N (lev_tr hN)
    have q' : Lev (N * M₂) (vc (adelicMatrixHom₂ g * A)) := by rw [e]; exact lev_tr q
    rw [← mul_assoc]
    exact (h1 h hh _).2 _ q'
theorem exists_summable_majorant_matrix {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : RankinSelbergTheory.nd K (ι × ι) < k) {S T : Set (AutomorphicRepresentationsGL.GA K ι)} (hS : IsCompact S)
    (hT : IsCompact T) : ∃ u : Matrix ι ι K → ℝ, Summable u ∧ ∀ g ∈ S, ∀ h ∈ T, ∀ a : Matrix ι ι K,
      wt L k (vc (adelicMatrixHom₂ g * a.map (φK K) * adelicMatrixHom₂ h)) ≤ u a := by
  obtain ⟨c, M, c1, M0, hb⟩ := mat_bd2 hS.inv hT.inv
  have k0 : 0 ≤ k := RankinSelbergTheory.zero_le_nd.trans hk.le
  refine ⟨fun a => c ^ k * wt (L * M) k (vc (a.map (φK K))), ?_, fun g hg h hh a => ?_⟩
  · have s := (RankinSelbergTheory.wt_sum (K := K) (ι := ι × ι) (Nat.mul_pos hL M0) hk).mul_left (c ^ k)
    exact s.comp_injective (i := fun (a : Matrix ι ι K) (p : ι × ι) => a p.1 p.2) fun a b e =>
      Matrix.ext fun x y => congrFun e (x, y)
  set A := a.map (φK K) with hA
  set B := adelicMatrixHom₂ g * A * adelicMatrixHom₂ h with hB
  have i1 : adelicMatrixHom₂ g⁻¹ * adelicMatrixHom₂ g = 1 := by rw [← _root_.map_mul, inv_mul_cancel, _root_.map_one]
  have i2 : adelicMatrixHom₂ h * adelicMatrixHom₂ h⁻¹ = 1 := by rw [← _root_.map_mul, mul_inv_cancel, _root_.map_one]
  have eA : adelicMatrixHom₂ g⁻¹ * B * adelicMatrixHom₂ h⁻¹ = A := by
    have : adelicMatrixHom₂ g⁻¹ * B * adelicMatrixHom₂ h⁻¹ = (adelicMatrixHom₂ g⁻¹ * adelicMatrixHom₂ g) * A * (adelicMatrixHom₂ h * adelicMatrixHom₂ h⁻¹) := by
      rw [hB]; simp only [Matrix.mul_assoc]
    rw [this, i1, i2, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨p1, p2⟩ := hb g⁻¹ (Set.inv_mem_inv.2 hg) h⁻¹ (Set.inv_mem_inv.2 hh) B
  rw [eA] at p1 p2
  by_cases hl : Lev L (vc B)
  · have e1 : wt L k (vc B) = (1 + ‖inf (vc B)‖) ^ (-k) := by rw [RankinSelbergTheory.wt, if_pos hl]
    have e2 : wt (L * M) k (vc A) = (1 + ‖inf (vc A)‖) ^ (-k) := by rw [RankinSelbergTheory.wt, if_pos (p2 L hl)]
    show _ ≤ c ^ k * wt (L * M) k (vc A)
    rw [e1, e2]
    have c0 : 0 < c := by linarith
    have nb := norm_nonneg (inf (vc B))
    have na := norm_nonneg (inf (vc A))
    have t : 1 + ‖inf (vc A)‖ ≤ c * (1 + ‖inf (vc B)‖) := by nlinarith
    have h' := Real.rpow_le_rpow_of_nonpos (by positivity) t (neg_nonpos.2 k0)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg c0.le k, inv_mul_le_iff₀ (by positivity)] at h'
    exact h'
  · have e1 : wt L k (vc B) = 0 := by rw [RankinSelbergTheory.wt, if_neg hl]
    show _ ≤ c ^ k * wt (L * M) k (vc A)
    rw [e1]
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (RankinSelbergTheory.wt_nonneg _ _ _)
theorem wt_mk_le {L : ℕ} {k : ℝ} (hk : 0 ≤ k) (A : Matrix (Fin j) (Fin j) (AdeleRingProduct K)) (r w : Fin j → AdeleRingProduct K) :
    wt L k (mk A r w : X (AdeleRingProduct K) j) ≤ wt L k (vc A) := by
  unfold RankinSelbergTheory.wt
  by_cases h : Lev L (mk A r w : X (AdeleRingProduct K) j)
  · have h' : Lev L (vc A) := fun p => h (.inl p)
    rw [if_pos h, if_pos h']
    have : ‖inf (vc A)‖ ≤ ‖inf (mk A r w : X (AdeleRingProduct K) j)‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => norm_le_pi_norm (inf (mk A r w : X (AdeleRingProduct K) j)) (.inl p)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hk)
  · rw [if_neg h]; exact RankinSelbergTheory.wt_nonneg _ _ _
theorem jGi (z : G K j) : ((jG z)⁻¹).val = adelicMatrixHom₂ z⁻¹ := by rw [← _root_.map_inv]; rfl
theorem continuous_mk_comp {Y : Type*} [TopologicalSpace Y] {g : Y → Matrix (Fin j) (Fin j) (AdeleRingProduct K)} {v w : Y → Fin j → AdeleRingProduct K}
    (hg : Continuous g) (hv : Continuous v) (hw : Continuous w) : Continuous fun y => (mk (g y) (v y) (w y) : X (AdeleRingProduct K) j) := by
  refine continuous_pi fun i => ?_
  rcases i with ⟨a, b⟩ | a | a
  · exact hg.matrix_elem a b
  · exact (continuous_apply a).comp hv
  · exact (continuous_apply a).comp hw
theorem continuous_act_comp {Y : Type*} [TopologicalSpace Y] {g : Y → G K j} {p : Y → X (AdeleRingProduct K) j} (hg : Continuous g) (hp : Continuous p) :
    Continuous fun y => act (jG (g y)) (p y) := by
  have h1 : Continuous fun y => adelicMatrixHom₂ (g y) := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg
  have h2 : Continuous fun y => adelicMatrixHom₂ (g y)⁻¹ := LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp hg.inv
  have h3 : Continuous fun y => mt (p y) := continuous_matrix fun a b => (continuous_apply (Sum.inl (a, b) : MatrixRowColumnIndex j)).comp hp
  have h4 : Continuous fun y => rw (p y) := continuous_pi fun a => (continuous_apply (Sum.inr (Sum.inl a) : MatrixRowColumnIndex j)).comp hp
  have h5 : Continuous fun y => cl (p y) := continuous_pi fun a => (continuous_apply (Sum.inr (Sum.inr a) : MatrixRowColumnIndex j)).comp hp
  have e : ∀ y, act (jG (g y)) (p y) = mk (adelicMatrixHom₂ (g y)⁻¹ * mt (p y) * adelicMatrixHom₂ (g y)) (rw (p y) ᵥ* adelicMatrixHom₂ (g y)) (adelicMatrixHom₂ (g y)⁻¹ *ᵥ cl (p y)) := fun y => by
    simp only [act, jGi]; rfl
  simp only [e]
  exact continuous_mk_comp ((h2.matrix_mul h3).matrix_mul h1) (h4.matrix_vecMul h1) (h2.matrix_mulVec h5)
def ModelEvaluationPoint (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) : X (AdeleRingProduct K) j :=
  act (jG z) (mk (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val)))
theorem Pt_eq (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) : ∃ r w, ModelEvaluationPoint z c a n₁ n₂ =
    mk (adelicMatrixHom₂ (z⁻¹ * n₁⁻¹) * a.val.map (φK K) * adelicMatrixHom₂ (iT n₂ * iT (rationalToAdelicGL₄ K _ c) * z)) r w := by
  let q : X (AdeleRingProduct K) j := mk (jG (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * jG (iT (rationalToAdelicGL₄ K _ c))).val (eL _ j) (RankinSelbergTheory.rv (eL K j ᵥ* c.val))
  refine ⟨rw q ᵥ* (jG z).val, ((jG z)⁻¹).val *ᵥ cl q, ?_⟩
  show mk (((jG z)⁻¹).val * mt q * (jG z).val) _ _ = _
  congr 1
  have : ((jG z)⁻¹).val * mt q * (jG z).val =
      adelicMatrixHom₂ z⁻¹ * (adelicMatrixHom₂ (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * adelicMatrixHom₂ (iT (rationalToAdelicGL₄ K _ c))) * adelicMatrixHom₂ z := by
    rw [jGi]; rfl
  rw [this]
  simp only [_root_.map_mul, RankinSelbergTheory.adelicMatrix_rationalGL, Matrix.mul_assoc]
theorem continuous_summandPoint (c a : GL (Fin j) K) : Continuous fun y : G K j × G K j × G K j => ModelEvaluationPoint y.1 c a y.2.1 y.2.2 := by
  refine continuous_act_comp continuous_fst (continuous_mk_comp ?_ continuous_const continuous_const)
  have : Continuous fun y : G K j × G K j × G K j => adelicMatrixHom₂ (y.2.1⁻¹ * rationalToAdelicGL₄ K _ a * iT y.2.2 * iT (rationalToAdelicGL₄ K _ c)) :=
    LocalHarmonicAnalysis.FlathNumberField.continuous_vG.comp (((continuous_fst.comp continuous_snd).inv.mul continuous_const).mul
      (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_snd.comp continuous_snd)) |>.mul continuous_const)
  refine this.congr fun y => ?_
  rw [_root_.map_mul]; rfl
theorem exists_summable_majorant_weight {L : ℕ} (hL : 0 < L) {k : ℝ} (hk : RankinSelbergTheory.nd K (Fin j × Fin j) < k) (c : GL (Fin j) K)
    {S : Set (G K j × G K j × G K j)} (hS : IsCompact S) : ∃ u : GL (Fin j) K → ℝ, Summable u ∧ (∀ a, 0 ≤ u a) ∧
      ∀ y ∈ S, ∀ a, wt L k (ModelEvaluationPoint y.1 c a y.2.1 y.2.2) ≤ u a := by
  have c1 : Continuous fun y : G K j × G K j × G K j => y.1⁻¹ * y.2.1⁻¹ :=
    continuous_fst.inv.mul (continuous_fst.comp continuous_snd).inv
  have c2 : Continuous fun y : G K j × G K j × G K j => iT y.2.2 * iT (rationalToAdelicGL₄ K _ c) * y.1 :=
    ((RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_snd.comp continuous_snd)).mul continuous_const).mul continuous_fst
  obtain ⟨u, hu, h⟩ := exists_summable_majorant_matrix hL hk (hS.image c1) (hS.image c2)
  have k0 : 0 ≤ k := RankinSelbergTheory.zero_le_nd.trans hk.le
  have key : ∀ y ∈ S, ∀ a, wt L k (ModelEvaluationPoint y.1 c a y.2.1 y.2.2) ≤ u a.val := fun y hy a => by
    obtain ⟨r, w, e⟩ := Pt_eq y.1 c a y.2.1 y.2.2
    rw [e]
    exact (wt_mk_le k0 _ _ _).trans (h _ ⟨y, hy, rfl⟩ _ ⟨y, hy, rfl⟩ _)
  by_cases hne : S.Nonempty
  · obtain ⟨y, hy⟩ := hne
    exact ⟨fun a => u a.val, hu.comp_injective Units.val_injective,
      fun a => (RankinSelbergTheory.wt_nonneg _ _ _).trans (key y hy a), key⟩
  · exact ⟨fun _ => 0, summable_zero, fun _ => le_rfl, fun y hy => (hne ⟨y, hy⟩).elim⟩
variable {Φ : X (AdeleRingProduct K) j → ℂ} {M : ℝ} {L : ℕ} {k : ℝ}
theorem exists_summable_majorant_norm (hb : ∀ p, ‖Φ p‖ ≤ M * wt L k p) (hL : 0 < L) (hk : RankinSelbergTheory.nd K (Fin j × Fin j) < k) (c : GL (Fin j) K)
    {S : Set (G K j × G K j × G K j)} (hS : IsCompact S) : ∃ u : GL (Fin j) K → ℝ, Summable u ∧
      ∀ y ∈ S, ∀ a, ‖Φ (ModelEvaluationPoint y.1 c a y.2.1 y.2.2)‖ ≤ u a := by
  obtain ⟨u, hu, u0, h⟩ := exists_summable_majorant_weight hL hk c hS
  refine ⟨fun a => |M| * u a, hu.mul_left _, fun y hy a => (hb _).trans ?_⟩
  exact (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _)).trans
    (mul_le_mul_of_nonneg_left (h y hy a) (abs_nonneg _))
instance gFC : FirstCountableTopology (G K j) := @TopologicalSpace.SecondCountableTopology.to_firstCountableTopology _ _ AutomorphicRepresentationsGL.secondCountable_adelic_group
instance vFC : FirstCountableTopology (AdelicColumnRadical j K 1) :=
  (Topology.IsInducing.subtypeVal.comp Topology.IsInducing.subtypeVal : Topology.IsInducing fun n : AdelicColumnRadical j K 1 => n.1.1).firstCountableTopology
def unipotentCharacterWeight (n₁ n₂ : AdelicColumnRadical j K 1) : ℂ := conj (χK K (sA n₁.1)) * conj (χK K (sA n₂.1))
theorem continuous_conj_unipotentCharacter : Continuous fun n : AdelicColumnRadical j K 1 => conj (χK K (sA n.1)) :=
  Complex.continuous_conj.comp (psK.cont.comp (LocalHarmonicAnalysis.StrongMultiplicityOne₂.sA_cont.comp continuous_subtype_val))
theorem norm_unipotentPairWeight (n₁ n₂ : AdelicColumnRadical j K 1) : ‖unipotentCharacterWeight n₁ n₂‖ = 1 := by
  simp [unipotentCharacterWeight, psK.nrm]
def WeightedLatticeSum (Φ : X (AdeleRingProduct K) j → ℂ) (b : GL (Fin j) K → ℂ) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : AdelicColumnRadical j K 1) : ℂ :=
  (∑' a, b a * Φ (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1)) * unipotentCharacterWeight n₁ n₂
def UnipotentSumIntegral (Φ : X (AdeleRingProduct K) j → ℂ) (b : GL (Fin j) K → ℂ) (z : G K j) (c : GL (Fin j) K) : ℂ :=
  ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum Φ b z c n₁ n₂ ∂νV j K 1 ∂νV j K 1
def UnipotentTermIntegral (Φ : X (AdeleRingProduct K) j → ℂ) (z : G K j) (c a : GL (Fin j) K) : ℂ :=
  ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, Φ (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * unipotentCharacterWeight n₁ n₂ ∂νV j K 1 ∂νV j K 1
def bt (θ : K → ℂ) (c a : GL (Fin j) K) : ℂ := θ (a.val.det / c.val.det)
def bd (θ : K → ℂ) (d : K) (c a : GL (Fin j) K) : ℂ := if eL K j ⬝ᵥ a.val *ᵥ eL K j = d then θ (a.val.det / c.val.det) else 0
theorem sumTIntegrandAt_eq_unipotentSumIntegral (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (d : K) (z : G K j) (c : GL (Fin j) K) :
    TId C θ Φ d z c = C.mu z * rv1 C.χ₂ c.val.det * UnipotentSumIntegral Φ (bd θ d c) z c := rfl
theorem sumTIntegrand_eq_unipotentSumIntegral (C : UnitaryIdeleCharacterPair K) (θ : K → ℂ) (Φ : X (AdeleRingProduct K) j → ℂ) (z : G K j) (c : GL (Fin j) K) :
    SumTIntegrand C θ Φ z c = C.mu z * rv1 C.χ₂ c.val.det * UnipotentSumIntegral Φ (bt θ c) z c := rfl
theorem norm_sumCoeff_le_one {θ : K → ℂ} (h : ∀ t, ‖θ t‖ ≤ 1) (c a : GL (Fin j) K) : ‖bt θ c a‖ ≤ 1 := h _
theorem bd_le {θ : K → ℂ} (h : ∀ t, ‖θ t‖ ≤ 1) (d : K) (c a : GL (Fin j) K) : ‖bd θ d c a‖ ≤ 1 := by
  unfold bd; split_ifs
  · exact h _
  · simp
theorem continuous_unipotent_val₂ : Continuous fun n : AdelicColumnRadical j K 1 => n.1.1 := continuous_subtype_val.comp continuous_subtype_val
instance mCt : Countable (Matrix (Fin j) (Fin j) K) := inferInstanceAs (Countable (Fin j → Fin j → K))
instance countable_generalLinearGroup₂ : Countable (GL (Fin j) K) := Units.val_injective.countable
theorem K0_ex : ∃ K0 : Set (AdelicColumnRadical j K 1), IsCompact K0 ∧ ∀ᵐ x ∂(νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1), x ∈ K0 := by
  obtain ⟨K0, hK, hE⟩ := (qV (F := K) (n := j) 1).2.2.2
  exact ⟨K0, hK, (ae_restrict_mem₀ (qV 1).2.1.nullMeasurableSet).mono fun x hx => hE hx⟩
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi AdelicColumnRadical ColumnRadicalFundamentalDomain νV qV sA psK)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
variable {Ψ : G K j → X (AdeleRingProduct K) j → ℂ} {b : GL (Fin j) K → ℂ}
def GdF (Ψ : G K j → X (AdeleRingProduct K) j → ℂ) : Prop := Continuous (Function.uncurry Ψ) ∧ ∃ (M : ℝ) (L : ℕ) (k : ℝ), 0 < L ∧
  RankinSelbergTheory.nd K (Fin j × Fin j) < k ∧ ∀ B p, ‖Ψ B p‖ ≤ M * wt L k p
theorem continuous_tsum_family (h : GdF Ψ) (c : GL (Fin j) K) (b1 : ∀ a, ‖b a‖ ≤ 1) :
    Continuous fun y : G K j × G K j × G K j × G K j => ∑' a, b a * Ψ y.1 (ModelEvaluationPoint y.2.1 c a y.2.2.1 y.2.2.2) :=
  continuous_iff_continuousAt.2 fun y => by
    obtain ⟨hc, M, L, k, hL, hk, hb⟩ := h
    obtain ⟨S, hS, e⟩ := exists_compact_mem_nhds y
    obtain ⟨u, hu, u0, hm⟩ := exists_summable_majorant_weight hL hk c (hS.image continuous_snd)
    have t : ∀ a, Continuous fun y : G K j × G K j × G K j × G K j => b a * Ψ y.1 (ModelEvaluationPoint y.2.1 c a y.2.2.1 y.2.2.2) := fun a =>
      continuous_const.mul (hc.comp (f := fun y : G K j × G K j × G K j × G K j => (y.1, ModelEvaluationPoint y.2.1 c a y.2.2.1 y.2.2.2))
        (continuous_fst.prodMk ((continuous_summandPoint c a).comp continuous_snd)))
    refine (continuousOn_tsum (u := fun a => |M| * u a) (fun a => (t a).continuousOn) (hu.mul_left _) fun a y hy => ?_).continuousAt e
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (b1 a)).trans ((hb _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _)).trans
      (mul_le_mul_of_nonneg_left (hm _ ⟨y, hy, rfl⟩ a) (abs_nonneg _))
theorem continuous_Fb_family (h : GdF Ψ) (c : GL (Fin j) K) (b1 : ∀ a, ‖b a‖ ≤ 1) :
    Continuous fun y : G K j × G K j × AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => WeightedLatticeSum (Ψ y.1) b y.2.1 c y.2.2.1 y.2.2.2 := by
  have e := (continuous_tsum_family (b := b) h c b1).comp (f := fun y : G K j × G K j × AdelicColumnRadical j K 1 × AdelicColumnRadical j K 1 => (y.1, y.2.1, y.2.2.1.1.1, y.2.2.2.1.1))
    (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_unipotent_val₂.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
        (continuous_unipotent_val₂.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
  exact e.mul ((continuous_conj_unipotentCharacter.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).mul
    (continuous_conj_unipotentCharacter.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
theorem continuous_innerIntegral_family (h : GdF Ψ) (c : GL (Fin j) K) (b1 : ∀ a, ‖b a‖ ≤ 1) :
    Continuous fun p : (G K j × G K j) × AdelicColumnRadical j K 1 => ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum (Ψ p.1.1) b p.1.2 c p.2 n₂ ∂νV j K 1 :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) (f := fun (p : (G K j × G K j) × AdelicColumnRadical j K 1) n₂ => WeightedLatticeSum (Ψ p.1.1) b p.1.2 c p.2 n₂)
    ((continuous_Fb_family h c b1).comp (f := fun y : ((G K j × G K j) × AdelicColumnRadical j K 1) × AdelicColumnRadical j K 1 => (y.1.1.1, y.1.1.2, y.1.2, y.2))
      ((continuous_fst.comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
theorem continuous_Ib_family (h : GdF Ψ) (c : GL (Fin j) K) (b1 : ∀ a, ‖b a‖ ≤ 1) :
    Continuous fun p : G K j × G K j => UnipotentSumIntegral (Ψ p.1) b p.2 c :=
  ConstantTermBlocks.SymplecticTransfer.IsQ.cont (qV 1) (f := fun (p : G K j × G K j) n₁ => ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum (Ψ p.1) b p.2 c n₁ n₂ ∂νV j K 1) (continuous_innerIntegral_family h c b1)
theorem swapΩ {μ : Measure (G K j)} [μ.IsHaarMeasure] {Ω : Set (G K j)} (hΩ : IsCompact Ω) {f : G K j → AdelicColumnRadical j K 1 → ℂ}
    (hf : Continuous (Function.uncurry f)) (h0 : ∀ B ∉ Ω, ∀ n, f B n = 0) :
    ∫ B, ∫ n in ColumnRadicalFundamentalDomain j K 1, f B n ∂νV j K 1 ∂μ = ∫ n in ColumnRadicalFundamentalDomain j K 1, ∫ B, f B n ∂μ ∂νV j K 1 := by
  obtain ⟨K0, hK, ae0⟩ := K0_ex (K := K) (j := j)
  have : IsFiniteMeasure ((νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)) := ConstantTermBlocks.SymplecticTransfer.IsQ.fin (qV 1)
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  obtain ⟨C, hC⟩ := (hΩ.prod hK).exists_bound_of_continuousOn hf.continuousOn
  have ei : ∫ B, ∫ n in ColumnRadicalFundamentalDomain j K 1, f B n ∂νV j K 1 ∂μ = ∫ B in Ω, ∫ n in ColumnRadicalFundamentalDomain j K 1, f B n ∂νV j K 1 ∂μ :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun B hB => by simp [h0 B hB]).symm
  have ei2 : ∀ n, ∫ B, f B n ∂μ = ∫ B in Ω, f B n ∂μ := fun n =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun B hB => h0 B hB n).symm
  simp only [ei, ei2]
  refine integral_integral_swap (Integrable.of_bound hf.aestronglyMeasurable C ?_)
  have a1 : ∀ᵐ p ∂(μ.restrict Ω).prod ((νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)), p.1 ∈ Ω :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem hΩ.measurableSet)
  have a2 : ∀ᵐ p ∂(μ.restrict Ω).prod ((νV j K 1).restrict (ColumnRadicalFundamentalDomain j K 1)), p.2 ∈ K0 :=
    Measure.quasiMeasurePreserving_snd.ae ae0
  filter_upwards [a1, a2] with p h1 h2 using hC p ⟨h1, h2⟩
theorem integral_family_weightedSum (h : GdF Ψ) {μ : Measure (G K j)} [μ.IsHaarMeasure] {Ω : Set (G K j)} (hΩ : IsCompact Ω) (h0 : ∀ B ∉ Ω, Ψ B = 0)
    {w : G K j → ℂ} (hw : Continuous w) (b1 : ∀ a, ‖b a‖ ≤ 1) (z : G K j) (c : GL (Fin j) K) {R : X (AdeleRingProduct K) j → ℂ} (n₁ n₂ : AdelicColumnRadical j K 1)
    (hR : ∀ a, b a * ∫ B, Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ = b a * R (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1)) :
    ∫ B, WeightedLatticeSum (Ψ B) b z c n₁ n₂ * w B ∂μ = WeightedLatticeSum R b z c n₁ n₂ := by
  obtain ⟨hc, M, L, k, hL, hk, hb⟩ := id h
  have : IsFiniteMeasure (μ.restrict Ω) := ⟨by simpa using hΩ.measure_lt_top⟩
  obtain ⟨W, hW⟩ := hΩ.exists_bound_of_continuousOn hw.continuousOn
  obtain ⟨u, hu, u0, hm⟩ := exists_summable_majorant_weight hL hk c (isCompact_singleton (x := (z, n₁.1.1, n₂.1.1)))
  have ct : ∀ a, Continuous fun B => b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B := fun a =>
    (continuous_const.mul (hc.comp (f := fun B => (B, ModelEvaluationPoint z c a n₁.1.1 n₂.1.1)) (continuous_id.prodMk continuous_const))).mul hw
  have nb : ∀ a B, ‖b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B‖ ≤ |M| * u a * ‖w B‖ := fun a B => by
    rw [norm_mul, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (mul_le_of_le_one_left (norm_nonneg _) (b1 a)).trans ((hb _ _).trans ?_)
    exact (mul_le_mul_of_nonneg_right (le_abs_self M) (RankinSelbergTheory.wt_nonneg _ _ _)).trans
      (mul_le_mul_of_nonneg_left (hm _ rfl a) (abs_nonneg _))
  have hs := hasSum_integral_of_dominated_convergence (μ := μ.restrict Ω)
    (F := fun a B => b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B)
    (f := fun B => ∑' a, b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B) (fun a _ => |M| * u a * |W|)
    (fun a => (ct a).aestronglyMeasurable) (fun a => ?_) (ae_of_all _ fun _ => (hu.mul_left _).mul_right _) (integrable_const _) ?_
  · have e1 : ∀ B, WeightedLatticeSum (Ψ B) b z c n₁ n₂ * w B = unipotentCharacterWeight n₁ n₂ * ∑' a, b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B := fun B => by
      rw [WeightedLatticeSum, ← tsum_mul_right]; simp only [tsum_mul_right]; ring
    have e2 : ∀ a, ∫ B in Ω, b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ = b a * R (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) := fun a =>
      calc _ = ∫ B, b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ :=
            setIntegral_eq_integral_of_forall_compl_eq_zero fun B hB => by rw [h0 B hB]; simp
        _ = b a * ∫ B, Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ := by simp only [mul_assoc]; rw [integral_const_mul]
        _ = _ := hR a
    have e3 : ∫ B, ∑' a, b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ = ∫ B in Ω, ∑' a, b a * Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun B hB => by simp [h0 B hB]).symm
    simp only [e1, integral_const_mul]
    rw [e3, ← hs.tsum_eq]
    simp only [e2, WeightedLatticeSum]
    ring
  · filter_upwards [ae_restrict_mem hΩ.measurableSet] with B hB
    exact (nb a B).trans (mul_le_mul_of_nonneg_left ((hW B hB).trans (le_abs_self W)) (mul_nonneg (abs_nonneg _) (u0 a)))
  · exact ae_of_all _ fun B => (Summable.of_norm_bounded ((hu.mul_left |M|).mul_right ‖w B‖) fun a => nb a B).hasSum
theorem weightedSum_zero (b : GL (Fin j) K → ℂ) (z : G K j) (c : GL (Fin j) K) (n₁ n₂ : AdelicColumnRadical j K 1) : WeightedLatticeSum 0 b z c n₁ n₂ = 0 := by simp [WeightedLatticeSum]
theorem integral_unipotentSumIntegral_family (h : GdF Ψ) {μ : Measure (G K j)} [μ.IsHaarMeasure] {Ω : Set (G K j)} (hΩ : IsCompact Ω) (h0 : ∀ B ∉ Ω, Ψ B = 0)
    {w : G K j → ℂ} (hw : Continuous w) (b1 : ∀ a, ‖b a‖ ≤ 1) (z : G K j) (c : GL (Fin j) K) {R : X (AdeleRingProduct K) j → ℂ}
    (hR : ∀ (n₁ n₂ : AdelicColumnRadical j K 1) a, b a * ∫ B, Ψ B (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1) * w B ∂μ = b a * R (ModelEvaluationPoint z c a n₁.1.1 n₂.1.1)) :
    ∫ B, UnipotentSumIntegral (Ψ B) b z c * w B ∂μ = UnipotentSumIntegral R b z c := by
  have c1 : Continuous (Function.uncurry fun (B : G K j) (n₁ : AdelicColumnRadical j K 1) => (∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum (Ψ B) b z c n₁ n₂ ∂νV j K 1) * w B) :=
    ((continuous_innerIntegral_family h c b1).comp (f := fun p : G K j × AdelicColumnRadical j K 1 => ((p.1, z), p.2))
      ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)).mul (hw.comp continuous_fst)
  have e1 : ∀ B, UnipotentSumIntegral (Ψ B) b z c * w B = ∫ n₁ in ColumnRadicalFundamentalDomain j K 1, (∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum (Ψ B) b z c n₁ n₂ ∂νV j K 1) * w B ∂νV j K 1 := fun B => by
    rw [integral_mul_const]; rfl
  simp only [e1]
  rw [swapΩ hΩ c1 fun B hB n => by simp [h0 B hB, weightedSum_zero]]
  refine integral_congr_ae (ae_of_all _ fun n₁ => ?_)
  have c2 : Continuous (Function.uncurry fun (B : G K j) (n₂ : AdelicColumnRadical j K 1) => WeightedLatticeSum (Ψ B) b z c n₁ n₂ * w B) :=
    ((continuous_Fb_family h c b1).comp (f := fun p : G K j × AdelicColumnRadical j K 1 => (p.1, z, n₁, p.2))
      (continuous_fst.prodMk (continuous_const.prodMk (continuous_const.prodMk continuous_snd)))).mul (hw.comp continuous_fst)
  have e2 : ∀ B, (∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum (Ψ B) b z c n₁ n₂ ∂νV j K 1) * w B = ∫ n₂ in ColumnRadicalFundamentalDomain j K 1, WeightedLatticeSum (Ψ B) b z c n₁ n₂ * w B ∂νV j K 1 :=
    fun B => (integral_mul_const _ _).symm
  simp only [e2]
  rw [swapΩ hΩ c2 fun B hB n => by simp [h0 B hB, weightedSum_zero]]
  exact integral_congr_ae (ae_of_all _ fun n₂ => integral_family_weightedSum h hΩ h0 hw b1 z c n₁ n₂ (hR n₁ n₂))
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory (G IsRationalFundamentalDomain iT rationalInverseTranspose ΓR)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def nT (n : GL (Fin j) K) : GL (Fin j) K := ⟨n.valᵀ, (n⁻¹).valᵀ, by rw [← transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, transpose_one], by rw [← transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, transpose_one]⟩
theorem nT_involutive (n : GL (Fin j) K) : nT (nT n) = n := Units.ext (transpose_transpose _)
theorem rationalTranspose_mul (a b : GL (Fin j) K) : nT (a * b) = nT b * nT a := Units.ext (by simp [nT, transpose_mul])
def nTEquiv : GL (Fin j) K ≃ GL (Fin j) K := ⟨nT, nT, nT_involutive, nT_involutive⟩
theorem rationalInverseTranspose_eq_transpose_inv (n : GL (Fin j) K) : rationalInverseTranspose n = nT n⁻¹ := Units.ext rfl
theorem uni_row {n : GL (Fin j) K} (h : n ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K) : SymplecticTransfer.UniT n := fun a b e => by
  have := h a b (Nat.zero_le _) e
  rw [this, Matrix.one_apply]; simp only [eq_comm]
theorem rationalEmbedding_injective : Function.Injective (rationalToAdelicGL₄ K (Fin j)) := fun a b e => by
  have := congrArg jG e
  rw [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map] at this
  have h2 := Units.ext_iff.1 this
  exact Units.ext (Matrix.ext fun x y => (φK K).injective (congrFun (congrFun h2 x) y))
def eQ : (AuxiliarySpace₂ K j × CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K) ≃ GL (Fin j) K where
  toFun p := p.2.1⁻¹ * p.1.out
  invFun c := (Quotient.mk _ c, ⟨(c * (Quotient.out (Quotient.mk (QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K)) c))⁻¹)⁻¹,
    inv_mem (QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K)) c))⟩)
  left_inv := by
    rintro ⟨q, n⟩
    have e : Quotient.mk (QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K)) (n.1⁻¹ * q.out) = q := by
      conv_rhs => rw [← Quotient.out_eq q]
      refine Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)
      simp
    refine Prod.ext e (Subtype.ext ?_)
    simp only [e]
    simp
  right_inv c := by simp
def rE : CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K ≃ ΓR K j 0 := Equiv.ofBijective (fun n => ⟨rationalToAdelicGL₄ K _ n.1, ⟨n.1, n.2, rfl⟩⟩)
  ⟨fun a b e => Subtype.ext (rationalEmbedding_injective (congrArg Subtype.val e)), fun ⟨_, n, hn, e⟩ => ⟨⟨n, hn⟩, Subtype.ext e⟩⟩
theorem fold {μ : Measure (G K j)} [μ.IsHaarMeasure] {D : Set (G K j)} (hD : IsRationalFundamentalDomain 0 μ D) (z : G K j) {Q : GL (Fin j) K → G K j → ℂ}
    (hm : ∀ c, Measurable (Q c)) (hi : ∀ n c B, SymplecticTransfer.UniT n → Q (n * c) B = Q c B)
    (hf : ∑' q : AuxiliarySpace₂ K j, ∫⁻ B, ‖Q q.out B‖ₑ ∂μ ≠ ⊤) :
    ∫ y in D, ∑' b : GL (Fin j) K, Q (nT b) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) ∂μ = ∑' q : AuxiliarySpace₂ K j, ∫ B, Q q.out B ∂μ := by
  have sm : SMulInvariantMeasure (ΓR K j 0) (G K j) μ := ⟨fun γ s hs => measure_preimage_mul μ (γ : G K j) s⟩
  let R : AuxiliarySpace₂ K j → G K j → ℂ := fun q y => Q q.out (z⁻¹ * rationalToAdelicGL₄ K _ (nT q.out) * iT y)
  have mf : ∀ q : AuxiliarySpace₂ K j, Measurable fun y : G K j => z⁻¹ * rationalToAdelicGL₄ K _ (nT q.out) * iT y := fun q =>
    (continuous_const.mul RankinSelbergTheory.continuous_adelicInvTranspose).measurable
  have mp : ∀ q : AuxiliarySpace₂ K j, Measure.map (fun y : G K j => z⁻¹ * rationalToAdelicGL₄ K _ (nT q.out) * iT y) μ = μ := fun q => by
    have e := (measurePreserving_mul_left μ (z⁻¹ * rationalToAdelicGL₄ K _ (nT q.out))).map_eq
    conv_rhs => rw [← e, ← RankinSelbergTheory.L2.map_haar_inverseTranspose μ]
    rw [Measure.map_map (measurable_const_mul _) RankinSelbergTheory.continuous_adelicInvTranspose.measurable]
    rfl
  have Rm : ∀ q : AuxiliarySpace₂ K j, Measurable (R q) := fun q => (hm _).comp (mf q)
  have Rl : ∀ q : AuxiliarySpace₂ K j, ∫⁻ y, ‖R q y‖ₑ ∂μ = ∫⁻ B, ‖Q q.out B‖ₑ ∂μ := fun q => by
    conv_rhs => rw [← mp q, lintegral_map (hm _).enorm (mf q)]
  have Ri : ∀ q : AuxiliarySpace₂ K j, ∫ y, R q y ∂μ = ∫ B, Q q.out B ∂μ := fun q => by
    conv_rhs => rw [← mp q, integral_map (mf q).aemeasurable (hm _).aestronglyMeasurable]
  have Rf : ∀ q : AuxiliarySpace₂ K j, ∫⁻ y, ‖R q y‖ₑ ∂μ ≠ ⊤ := fun q => by rw [Rl]; exact ENNReal.ne_top_of_tsum_ne_top hf q
  have Rint : ∀ q : AuxiliarySpace₂ K j, Integrable (R q) μ := fun q => ⟨(Rm q).aestronglyMeasurable, lt_top_iff_ne_top.2 (Rf q)⟩
  have pt : ∀ y, ∑' b, Q (nT b) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) =
      ∑' p : AuxiliarySpace₂ K j × CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K, R p.1 (rationalToAdelicGL₄ K _ p.2.1 * y) := fun y => by
    rw [← nTEquiv.tsum_eq fun b => Q (nT b) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y),
      ← eQ.tsum_eq fun c => Q (nT (nTEquiv c)) (z⁻¹ * rationalToAdelicGL₄ K _ (nTEquiv c) * iT y)]
    refine tsum_congr fun p => ?_
    show Q (nT (nT (p.2.1⁻¹ * p.1.out))) (z⁻¹ * rationalToAdelicGL₄ K _ (nT (p.2.1⁻¹ * p.1.out)) * iT y) =
      Q p.1.out (z⁻¹ * rationalToAdelicGL₄ K _ (nT p.1.out) * iT (rationalToAdelicGL₄ K _ p.2.1 * y))
    rw [nT_involutive, hi _ _ _ (uni_row (inv_mem p.2.2)), rationalTranspose_mul, RankinSelbergTheory.adelicInvTranspose_mul, RankinSelbergTheory.iT_ratG, rationalInverseTranspose_eq_transpose_inv, _root_.map_mul]
    simp only [mul_assoc]
  simp only [pt]
  have rm : ∀ p : AuxiliarySpace₂ K j × CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K, AEStronglyMeasurable (fun y => R p.1 (rationalToAdelicGL₄ K _ p.2.1 * y)) (μ.restrict D) := fun p =>
    ((Rm p.1).comp (measurable_const_mul _)).aestronglyMeasurable
  have l1 : ∀ q : AuxiliarySpace₂ K j, ∑' n : CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K, ∫⁻ y in D, ‖R q (rationalToAdelicGL₄ K _ n.1 * y)‖ₑ ∂μ = ∫⁻ y, ‖R q y‖ₑ ∂μ := fun q => by
    rw [hD.lintegral_eq_tsum'' fun y => ‖R q y‖ₑ, ← rE.tsum_eq]
    rfl
  have hl : ∑' p : AuxiliarySpace₂ K j × CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K, ∫⁻ y in D, ‖R p.1 (rationalToAdelicGL₄ K _ p.2.1 * y)‖ₑ ∂μ ≠ ⊤ := by
    rw [ENNReal.tsum_prod (f := fun q (n : CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K) => ∫⁻ y in D, ‖R q (rationalToAdelicGL₄ K _ n.1 * y)‖ₑ ∂μ)]
    simp only [l1, Rl]
    exact hf
  have su : Summable fun p : AuxiliarySpace₂ K j × CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp j 0 K => ∫ y in D, R p.1 (rationalToAdelicGL₄ K _ p.2.1 * y) ∂μ :=
    Summable.of_norm_bounded (ENNReal.summable_toReal hl) fun p => by
      have h1 := enorm_integral_le_lintegral_enorm (μ := μ.restrict D) fun y => R p.1 (rationalToAdelicGL₄ K _ p.2.1 * y)
      have h2 := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hl p) h1
      simpa using h2
  rw [integral_tsum rm hl, su.tsum_prod]
  refine tsum_congr fun q => ?_
  rw [← Ri, hD.integral_eq_tsum'' (R q) (Rint q), ← rE.tsum_eq]
  rfl
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (AdelicColumnRadical)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain ad lr iT rationalInverseTranspose)
variable {K : Type} [Field K] [NumberField K] {j : ℕ}
def dv (g : G K j) : AdeleRingProduct K := (adelicMatrixHom₂ g).det
theorem adelicDetValue_mul (g h : G K j) : dv (g * h) = dv g * dv h := by simp only [dv, _root_.map_mul, det_mul]
theorem adelicDetValue_one : dv (1 : G K j) = 1 := by simp only [dv, _root_.map_one, det_one]
theorem adelicDetValue_inv_mul (g : G K j) : dv g⁻¹ * dv g = 1 := by rw [← adelicDetValue_mul, inv_mul_cancel, adelicDetValue_one]
theorem dv_ratG_eq_det (a : GL (Fin j) K) : dv (rationalToAdelicGL₄ K _ a) = φK K a.val.det := by
  rw [dv, RankinSelbergTheory.adelicMatrix_rationalGL, RingHom.map_det]; rfl
theorem dv_iT_eq_dv_inv (g : G K j) : dv (iT g) = dv g⁻¹ := by rw [dv, RankinSelbergTheory.vG_iT_eq_transpose, det_transpose]; rfl
theorem dv_eq_one_of_VV (n : AdelicColumnRadical j K 1) : dv n.1.1 = 1 := SymplecticTransfer.UniT.det (LocalHarmonicAnalysis.Four.unitriangular_of_columnUnipotent (LocalHarmonicAnalysis.StrongMultiplicityOne₂.mem_adelicColumnRadical.1 n.2))
theorem ite_unitCondition_eq_indicator_mul {S' : Finset (Pl K)} {γ : G K j} {t : K} (h : dv γ = φK K t) (ht : t ≠ 0) (x : ℂ) :
    (if UnS S' γ then x else 0) = thS S' t * x := by
  have e : ∀ v, ‖(cp v γ.2).val.det‖ = ‖algebraMap K (Fv K v) t‖ := fun v => by
    have : (cp v γ.2).val.det = LocalHarmonicAnalysis.FlathNumberField.eV v (dv γ) := by rw [dv, RingHom.map_det]; rfl
    rw [this, h]; rfl
  by_cases u : UnS S' γ
  · have : t ≠ 0 ∧ ∀ v ∉ S', ‖algebraMap K (Fv K v) t‖ = 1 := ⟨ht, fun v hv => (e v).symm.trans (u v hv)⟩
    rw [if_pos u, thS, if_pos this, one_mul]
  · have : ¬ (t ≠ 0 ∧ ∀ v ∉ S', ‖algebraMap K (Fv K v) t‖ = 1) := fun w => u fun v hv => (e v).trans (w.2 v hv)
    rw [if_neg u, thS, if_neg this, zero_mul]
theorem adelicVector_lastBasis : RankinSelbergTheory.rv (eL K j) = eL (AdeleRingProduct K) j := funext fun i => by
  simp only [RankinSelbergTheory.rv, eL]; split_ifs <;> simp
theorem lr_eq (g : G K j) : lr g = eL (AdeleRingProduct K) j ᵥ* adelicMatrixHom₂ g := by rw [lr, RankinSelbergTheory.act]; congr 1; exact adelicVector_lastBasis
def gam (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) : G K j := z⁻¹ * (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * iT (rationalToAdelicGL₄ K _ c) * z
theorem Pt_mk (z : G K j) (c a : GL (Fin j) K) (n₁ n₂ : G K j) :
    ModelEvaluationPoint z c a n₁ n₂ = mk (adelicMatrixHom₂ (gam z c a n₁ n₂)) (lr z) (adelicMatrixHom₂ z⁻¹ *ᵥ RankinSelbergTheory.rv (eL K j ᵥ* c.val)) := by
  have e : adelicMatrixHom₂ (gam z c a n₁ n₂) = adelicMatrixHom₂ z⁻¹ * (adelicMatrixHom₂ (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * adelicMatrixHom₂ (iT (rationalToAdelicGL₄ K _ c))) * adelicMatrixHom₂ z := by
    simp only [gam, _root_.map_mul, Matrix.mul_assoc]
  rw [e, lr_eq]
  show mk (((jG z)⁻¹).val * (adelicMatrixHom₂ (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * adelicMatrixHom₂ (iT (rationalToAdelicGL₄ K _ c))) * adelicMatrixHom₂ z) (eL _ j ᵥ* adelicMatrixHom₂ z) (((jG z)⁻¹).val *ᵥ RankinSelbergTheory.rv (eL K j ᵥ* c.val)) = _
  rw [jGi]
theorem inverseTranspose_rationalTranspose (b : GL (Fin j) K) : iT (rationalToAdelicGL₄ K _ (nT b)) = (rationalToAdelicGL₄ K _ b)⁻¹ := by
  rw [RankinSelbergTheory.iT_ratG, rationalInverseTranspose_eq_transpose_inv, show (nT b)⁻¹ = nT b⁻¹ from Units.ext rfl, nT_involutive, _root_.map_inv]
theorem det_rationalTranspose (b : GL (Fin j) K) : (nT b).val.det = b.val.det := det_transpose _
theorem det_ne (b : GL (Fin j) K) : b.val.det ≠ 0 := (GeneralLinearGroup.det b).ne_zero
theorem det_inv' (b : GL (Fin j) K) : (b⁻¹).val.det = (b.val.det)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one])
theorem dv_gam_eq_det_div (z : G K j) (b a : GL (Fin j) K) {n₁ n₂ : G K j} (h₁ : dv n₁ = 1) (h₂ : dv n₂ = 1) :
    dv (gam z (nT b) a n₁ n₂) = φK K (a.val.det / (nT b).val.det) := by
  have i1 : dv n₁⁻¹ = 1 := by simpa [h₁] using adelicDetValue_inv_mul n₁
  have i2 : dv n₂⁻¹ = 1 := by simpa [h₂] using adelicDetValue_inv_mul n₂
  have e := adelicDetValue_inv_mul z
  have e3 : dv (rationalToAdelicGL₄ K _ b)⁻¹ = φK K (b.val.det)⁻¹ := by rw [← _root_.map_inv, dv_ratG_eq_det, det_inv']
  simp only [gam, adelicDetValue_mul, dv_iT_eq_dv_inv, inverseTranspose_rationalTranspose, inv_inv, i1, i2, dv_ratG_eq_det, e3, one_mul, mul_one]
  rw [det_rationalTranspose, div_eq_mul_inv, _root_.map_mul]
  calc _ = (dv z⁻¹ * dv z) * (φK K a.val.det * φK K (b.val.det)⁻¹) := by
        ring
    _ = _ := by rw [e, one_mul]
theorem F_pt {S' : Finset (Pl K)} {F : Y (G K j) (AdelicRowVector K (Fin j)) → ℂ} {Ψ : G K j → X (AdeleRingProduct K) j → ℂ}
    (hF : ∀ B g x y, F (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = if UnS S' g then Ψ B (mk (adelicMatrixHom₂ g) x y) else 0)
    (z y : G K j) (b a : GL (Fin j) K) {n₁ n₂ : G K j} (h₁ : dv n₁ = 1) (h₂ : dv n₂ = 1) :
    F (z⁻¹ * (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y) =
      thS S' (a.val.det / (nT b).val.det) * Ψ (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) (ModelEvaluationPoint z (nT b) a n₁ n₂) := by
  set B := z⁻¹ * rationalToAdelicGL₄ K _ b * iT y with hB
  have e1 : gam z (nT b) a n₁ n₂ * B = z⁻¹ * (n₁⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂) * iT y := by
    rw [hB, gam, inverseTranspose_rationalTranspose]; group
  have e2 : adelicMatrixHom₂ B⁻¹ *ᵥ (adelicMatrixHom₂ z⁻¹ *ᵥ RankinSelbergTheory.rv (eL K j ᵥ* (nT b).val)) = lr y := by
    have u : RankinSelbergTheory.rv (eL K j ᵥ* (nT b).val) = adelicMatrixHom₂ (rationalToAdelicGL₄ K _ b) *ᵥ eL (AdeleRingProduct K) j := by
      show RankinSelbergTheory.rv (eL K j ᵥ* b.valᵀ) = _
      rw [vecMul_transpose, RankinSelbergTheory.adelicMatrix_rationalGL, ← adelicVector_lastBasis]
      funext i
      exact RingHom.map_mulVec (φK K) b.val (eL K j) i
    have v : B⁻¹ * z⁻¹ * rationalToAdelicGL₄ K _ b = (iT y)⁻¹ := by rw [hB]; group
    rw [u, mulVec_mulVec, mulVec_mulVec, ← _root_.map_mul, ← _root_.map_mul, v, ← RankinSelbergTheory.adelicInvTranspose_inv, RankinSelbergTheory.vG_iT_eq_transpose, inv_inv, mulVec_transpose, lr_eq]
  have t0 : a.val.det / (nT b).val.det ≠ 0 := div_ne_zero (det_ne a) (det_ne (nT b))
  rw [← e1, ← e2, hF, Pt_mk, ite_unitCondition_eq_indicator_mul (dv_gam_eq_det_div z b a h₁ h₂) t0]
theorem adelicDet_inverseTranspose (g : G K j) : adelicDet (iT g) = (adelicDet g)⁻¹ := by
  rw [RankinSelbergTheory.L2.inverseTranspose_eq_components, ← adelicDet_inv]
  have d : ∀ {R : Type} [CommRing R] (x : GL (Fin j) R), GeneralLinearGroup.det (SymplecticTransfer.invTranspose x) = GeneralLinearGroup.det x⁻¹ :=
    fun x => Units.ext (det_transpose _)
  exact Prod.ext (Prod.ext (funext fun w => d _) (funext fun w => d _)) (d _)
theorem coef (C : UnitaryIdeleCharacterPair K) (z y : G K j) (b : GL (Fin j) K) :
    (C.χ₁ (adelicDet z) * √(ad z) * (C.χ₂ (adelicDet y) * √(ad y)) : ℂ) =
      C.mu z * rv1 C.χ₂ (nT b).val.det * (C.χ₂ (adelicDet (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) * √(ad (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)) : ℂ)⁻¹ := by
  set B := z⁻¹ * rationalToAdelicGL₄ K _ b * iT y with hB
  have d : adelicDet B = (adelicDet z)⁻¹ * principalIdele₂ K (GeneralLinearGroup.det b) * (adelicDet y)⁻¹ := by
    rw [hB, adelicDet_mul, adelicDet_mul, adelicDet_inv, adelicDet_rational, adelicDet_inverseTranspose]
  have a : ad B = (ad z)⁻¹ * (ad y)⁻¹ := by
    simp only [RankinSelbergTheory.ad]; rw [d, ideleNorm_mul₃, ideleNorm_mul₃, ideleNorm_inv, ideleNorm_inv, ideleNorm_principal_eq_one, mul_one]
  have r : rv1 C.χ₂ (nT b).val.det = C.χ₂ (principalIdele₂ K (GeneralLinearGroup.det b)) := by
    rw [rv1, dif_neg (det_ne _)]
    congr 3
    exact Units.ext (det_rationalTranspose b)
  have p0 : (√(ad z) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (RankinSelbergTheory.ad_pos z)).ne'
  have q0 : (√(ad y) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (RankinSelbergTheory.ad_pos y)).ne'
  have u1 := (C.χ₂ (adelicDet z)).ne_zero
  have u2 := (C.χ₂ (adelicDet y)).ne_zero
  have u3 := (C.χ₂ (principalIdele₂ K (GeneralLinearGroup.det b))).ne_zero
  rw [r, d, a, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv, Real.sqrt_mul (inv_nonneg.2 (RankinSelbergTheory.ad_pos z).le),
    Real.sqrt_inv, Real.sqrt_inv, UnitaryIdeleCharacterPair.mu]
  push_cast
  field_simp
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain ad lr iT rationalInverseTranspose wt)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
instance gSC : SecondCountableTopology (G K k) := AutomorphicRepresentationsGL.secondCountable_adelic_group
theorem norm_unitIndicator_le_one (S' : Finset (Pl K)) (t : K) : ‖thS S' t‖ ≤ 1 := by
  unfold thS; split_ifs <;> simp
theorem enorm_le_of_hasSum {ι : Type} {f : ι → ℂ} {s : ℂ} (h : HasSum f s) : ‖s‖ₑ ≤ ∑' i, ‖f i‖ₑ :=
  le_of_tendsto ((continuous_enorm.tendsto s).comp h) (Eventually.of_forall fun F =>
    (enorm_sum_le _ _).trans (ENNReal.sum_le_tsum F))
def reductionWeight (C : UnitaryIdeleCharacterPair K) (B : G K k) : ℂ := (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹
theorem continuous_wR (C : UnitaryIdeleCharacterPair K) : Continuous (reductionWeight C : G K k → ℂ) := by
  refine Continuous.inv₀ ((Units.continuous_val.comp (C.c₂.comp AutomorphicRepresentationsGL.continuous_adelicDet)).mul
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp RankinSelbergTheory.ad_cont))) fun B => ?_
  exact mul_ne_zero (Units.ne_zero _) (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (RankinSelbergTheory.ad_pos B)).ne')
theorem unipotentDoublePeriod_congr {φ φ' : GL (Fin k) K → GL (Fin k) (AdeleRingProduct K) → ℂ}
    (h : ∀ a (n₁ n₂ : AdelicColumnRadical k K 1), φ a (jG (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂.1.1)) = φ' a (jG (n₁.1.1⁻¹ * rationalToAdelicGL₄ K _ a * iT n₂.1.1))) :
    NN φ = NN φ' := by
  unfold NN
  simp only [h]
variable {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K k)} {S' : Finset (Pl K)} {F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ} {Φ : X (AdeleRingProduct K) k → ℂ}
theorem orbitSum_reduction_eq (hR : IsRed C μ S' F Φ) : SR C μ (Red C μ F) = OrbitDeterminantSum C μ (thS S') Φ := by
  refine tsum_congr fun o => ?_
  by_cases h : (mt o.out.1).det ≠ 0
  · rw [dif_pos h]
    have pt : ∀ x : G K k, Red C μ F (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x)
        (adelicMatrixHom₂ x⁻¹ *ᵥ RankinSelbergTheory.rv (cl o.out.1)) * C.mu x = thS S' (mt o.out.1).det * (Φ (act (jG x) (toA o.out.1)) * C.mu x) := fun x => by
      have d : dv (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) = φK K (mt o.out.1).det := by
        have := adelicDetValue_inv_mul x
        rw [adelicDetValue_mul, adelicDetValue_mul, dv_ratG_eq_det]
        calc _ = (dv x⁻¹ * dv x) * φK K (mt o.out.1).det := by
              show dv x⁻¹ * φK K (mt o.out.1).det * dv x = _
              ring
          _ = _ := by rw [this, one_mul]
      have e : (mk (adelicMatrixHom₂ (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x)) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x)
          (adelicMatrixHom₂ x⁻¹ *ᵥ RankinSelbergTheory.rv (cl o.out.1)) : X (AdeleRingProduct K) k) = act (jG x) (toA o.out.1) := by
        have e1 : adelicMatrixHom₂ (x⁻¹ * rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero _ h) * x) = adelicMatrixHom₂ x⁻¹ * (mt o.out.1).map (φK K) * adelicMatrixHom₂ x := by
          rw [_root_.map_mul, _root_.map_mul, RankinSelbergTheory.adelicMatrix_rationalGL]; rfl
        rw [e1]
        show _ = mk (((jG x)⁻¹).val * (mt o.out.1).map (φK K) * adelicMatrixHom₂ x) (RankinSelbergTheory.rv (rw o.out.1) ᵥ* adelicMatrixHom₂ x) (((jG x)⁻¹).val *ᵥ RankinSelbergTheory.rv (cl o.out.1))
        rw [jGi]
      rw [hR, ite_unitCondition_eq_indicator_mul d h, e, mul_assoc]
    simp only [pt, Psi]
    rw [integral_const_mul]
    ring
  · rw [dif_neg h]
    have : (mt o.out.1).det = 0 := not_not.1 h
    simp [this, thS]
end CyclicBaseChange.E.MatrixLatticeSumBound
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2000
noncomputable section
namespace CyclicBaseChange.E.MatrixLatticeSumBound
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK AdelicColumnRadical ColumnRadicalFundamentalDomain νV sA)
open RankinSelbergTheory (G AdelicRowVector IsRationalFundamentalDomain ad lr iT rationalInverseTranspose wt)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
variable {C : UnitaryIdeleCharacterPair K} {μ : Measure (G K k)} {S' : Finset (Pl K)} {F : Y (G K k) (AdelicRowVector K (Fin k)) → ℂ} {Φ : X (AdeleRingProduct K) k → ℂ}
  {Ψ : G K k → X (AdeleRingProduct K) k → ℂ}
theorem continuous_characterPair_mu (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K k → ℂ) :=
  (Units.continuous_val.comp (C.c₁.comp AutomorphicRepresentationsGL.continuous_adelicDet)).div (Units.continuous_val.comp (C.c₂.comp AutomorphicRepresentationsGL.continuous_adelicDet))
    fun x => Units.ne_zero _
def ChangedVariableIntegrand (C : UnitaryIdeleCharacterPair K) (S' : Finset (Pl K)) (Ψ : G K k → X (AdeleRingProduct K) k → ℂ) (z : G K k) (c : GL (Fin k) K) (B : G K k) : ℂ :=
  SumTIntegrand C (thS S') (Ψ B) z c * reductionWeight C B
theorem eq_tsum_changedVariableIntegrand (hF : ∀ B g x y, F (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = if UnS S' g then Ψ B (mk (adelicMatrixHom₂ g) x y) else 0) (z y : G K k) :
    (C.χ₁ (adelicDet z) * √(ad z) * (C.χ₂ (adelicDet y) * √(ad y)) : ℂ) * ∑' b : GL (Fin k) K,
      NN (fun a g => F (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y)) =
    ∑' b : GL (Fin k) K, ChangedVariableIntegrand C S' Ψ z (nT b) (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y) := by
  rw [← tsum_mul_left]
  refine tsum_congr fun b => ?_
  have e : NN (fun a g => F (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y)) =
      NN fun a g => thS S' (a.val.det / (nT b).val.det) * Ψ (z⁻¹ * rationalToAdelicGL₄ K _ b * iT y)
        (act (jG z) (mk (g * jG (iT (rationalToAdelicGL₄ K _ (nT b)))).val (eL _ k) (RankinSelbergTheory.rv (eL K k ᵥ* (nT b).val)))) :=
    unipotentDoublePeriod_congr fun a n₁ n₂ => F_pt hF z y b a (dv_eq_one_of_VV n₁) (dv_eq_one_of_VV n₂)
  rw [e, coef C z y b, ChangedVariableIntegrand, reductionWeight, SumTIntegrand]
  ring
theorem Q_int (hR : IsRed C μ S' F Φ) (hF : ∀ B g x y, F (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = if UnS S' g then Ψ B (mk (adelicMatrixHom₂ g) x y) else 0)
    [μ.IsHaarMeasure] (h : GdF Ψ) {Ω : Set (G K k)} (hΩ : IsCompact Ω) (h0 : ∀ B ∉ Ω, Ψ B = 0) (z : G K k) (c : GL (Fin k) K) :
    ∫ B, ChangedVariableIntegrand C S' Ψ z c B ∂μ = SumTIntegrand C (thS S') Φ z c := by
  have e : ∀ B, ChangedVariableIntegrand C S' Ψ z c B = C.mu z * rv1 C.χ₂ c.val.det * (UnipotentSumIntegral (Ψ B) (bt (thS S') c) z c * reductionWeight C B) := fun B => by
    rw [ChangedVariableIntegrand, sumTIntegrand_eq_unipotentSumIntegral]; ring
  simp only [e]
  rw [integral_const_mul, integral_unipotentSumIntegral_family h hΩ h0 (continuous_wR C) (norm_sumCoeff_le_one (norm_unitIndicator_le_one S') c) z c fun n₁ n₂ a => ?_, sumTIntegrand_eq_unipotentSumIntegral]
  set P := ModelEvaluationPoint z c a n₁.1.1 n₂.1.1 with hP
  have d : dv (gam z c a n₁.1.1 n₂.1.1) = φK K (a.val.det / c.val.det) := by
    have := dv_gam_eq_det_div z (nT c) a (dv_eq_one_of_VV n₁) (dv_eq_one_of_VV n₂)
    rwa [nT_involutive] at this
  have t0 : a.val.det / c.val.det ≠ 0 := div_ne_zero (det_ne a) (det_ne c)
  obtain ⟨r, w, ep⟩ : ∃ r w, P = mk (adelicMatrixHom₂ (gam z c a n₁.1.1 n₂.1.1)) r w := ⟨_, _, Pt_mk _ _ _ _ _⟩
  have e1 := hR (gam z c a n₁.1.1 n₂.1.1) r w
  have e2 : ∀ B, F (gam z c a n₁.1.1 n₂.1.1 * B, B, r, adelicMatrixHom₂ B⁻¹ *ᵥ w) * (C.χ₂ (adelicDet B) * √(ad B) : ℂ)⁻¹ =
      thS S' (a.val.det / c.val.det) * (Ψ B P * reductionWeight C B) := fun B => by
    rw [hF, ite_unitCondition_eq_indicator_mul d t0, ← ep, reductionWeight, mul_assoc]
  rw [Red] at e1
  simp only [e2] at e1
  rw [integral_const_mul, ite_unitCondition_eq_indicator_mul d t0, ← ep] at e1
  exact e1
theorem continuous_sumTIntegrandAt_family (h : GdF Ψ) (d : K) (c : GL (Fin k) K) :
    Continuous fun p : G K k × G K k => TId C (thS S') (Ψ p.2) d p.1 c := by
  have := (continuous_Ib_family (b := bd (thS S') d c) h c (bd_le (norm_unitIndicator_le_one S') d c)).comp (f := fun p : G K k × G K k => (p.2, p.1)) continuous_swap
  exact ((continuous_characterPair_mu C).comp continuous_fst |>.mul continuous_const).mul this
theorem continuous_TI_family (h : GdF Ψ) (c : GL (Fin k) K) : Continuous fun p : G K k × G K k => SumTIntegrand C (thS S') (Ψ p.2) p.1 c := by
  have := (continuous_Ib_family (b := bt (thS S') c) h c (norm_sumCoeff_le_one (norm_unitIndicator_le_one S') c)).comp (f := fun p : G K k × G K k => (p.2, p.1)) continuous_swap
  exact ((continuous_characterPair_mu C).comp continuous_fst |>.mul continuous_const).mul this
theorem continuous_Qz (h : GdF Ψ) (z : G K k) (c : GL (Fin k) K) : Continuous (ChangedVariableIntegrand C S' Ψ z c) :=
  ((continuous_TI_family h c).comp (f := fun B : G K k => (z, B)) (continuous_const.prodMk continuous_id)).mul (continuous_wR C)
theorem changedVariableIntegrand_eq_zero {z : G K k} {c : GL (Fin k) K} {B : G K k} (h : Ψ B = 0) : ChangedVariableIntegrand C S' Ψ z c B = 0 := by
  rw [ChangedVariableIntegrand, sumTIntegrand_eq_unipotentSumIntegral, h]
  simp [UnipotentSumIntegral, weightedSum_zero]
theorem ae_fin [μ.IsHaarMeasure] {D : Set (G K k)} (h : GdF Ψ) {Ω : Set (G K k)} (hΩ : IsCompact Ω) (h0 : ∀ B ∉ Ω, Ψ B = 0) {A : ℝ≥0∞} (hA : A ≠ ⊤)
    (hI : ∀ B, ∫⁻ z in D, ∑' q : AuxiliarySpace₂ K k, ∑' d : K, ‖TId C (thS S') (Ψ B) d z q.out‖ₑ ∂μ ≤ A)
    (hs : ∀ B z c, HasSum (fun d => TId C (thS S') (Ψ B) d z c) (SumTIntegrand C (thS S') (Ψ B) z c)) :
    ∀ᵐ z ∂μ.restrict D, ∑' q : AuxiliarySpace₂ K k, ∫⁻ B, ‖ChangedVariableIntegrand C S' Ψ z q.out B‖ₑ ∂μ ≠ ⊤ := by
  let E : G K k → G K k → ℝ≥0∞ := fun z B => ∑' q : AuxiliarySpace₂ K k, ∑' d : K, ‖TId C (thS S') (Ψ B) d z q.out‖ₑ
  have Em : Measurable (Function.uncurry E) := Measurable.ennreal_tsum fun q => Measurable.ennreal_tsum fun d =>
    (continuous_sumTIntegrandAt_family h d q.out).measurable.enorm
  have fin : ∫⁻ B in Ω, ∫⁻ z in D, E z B ∂μ ∂μ ≠ ⊤ := by
    have a1 : ∫⁻ B in Ω, ∫⁻ z in D, E z B ∂μ ∂μ ≤ ∫⁻ B in Ω, A ∂μ := lintegral_mono fun B => hI B
    have a2 : ∫⁻ B in Ω, A ∂μ ≠ ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_ne_top hA (hΩ.measure_lt_top (μ := μ)).ne
    exact ne_top_of_le_ne_top a2 a1
  rw [lintegral_lintegral_swap (μ := μ.restrict Ω) (ν := μ.restrict D) (f := fun B z => E z B)
    (Em.comp measurable_swap).aemeasurable] at fin
  have ms : Measurable fun z => ∫⁻ B in Ω, E z B ∂μ := Em.lintegral_prod_right'
  obtain ⟨W, hW⟩ := hΩ.exists_bound_of_continuousOn (continuous_wR C).continuousOn
  filter_upwards [ae_lt_top ms fin] with z hz
  have pt : ∀ B, ∑' q : AuxiliarySpace₂ K k, ‖ChangedVariableIntegrand C S' Ψ z q.out B‖ₑ ≤ Ω.indicator (fun B => E z B * ENNReal.ofReal W) B := fun B => by
    by_cases hB : B ∈ Ω
    · rw [Set.indicator_of_mem hB, ← ENNReal.tsum_mul_right]
      refine ENNReal.tsum_le_tsum fun q => ?_
      rw [ChangedVariableIntegrand, enorm_mul]
      refine mul_le_mul' (enorm_le_of_hasSum (hs B z q.out)) ?_
      rw [← ofReal_norm_eq_enorm]
      exact ENNReal.ofReal_le_ofReal (hW B hB)
    · simp [changedVariableIntegrand_eq_zero (h0 B hB)]
  have mq : ∀ q : AuxiliarySpace₂ K k, Measurable fun B => ‖ChangedVariableIntegrand C S' Ψ z q.out B‖ₑ := fun q => (continuous_Qz h z q.out).measurable.enorm
  rw [← lintegral_tsum fun q => (mq q).aemeasurable]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono pt)
  rw [lintegral_indicator hΩ.measurableSet, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top hz.ne ENNReal.ofReal_ne_top
theorem sumTOriginalVariables_eq (h1 : SchwartzBruhatCalculus) (h2 : SumTAbsolutelyConvergent) (h3 : TIb) [hμ : μ.IsHaarMeasure] {D : Set (G K k)} (hD : IsRationalFundamentalDomain 0 μ D) (hFam : Fam S' F) (hΦ : IsAdelicSchwartzBruhat Φ)
    (hR : IsRed C μ S' F Φ) : SumTOriginalVariables C μ D F = TT C μ D (thS S') Φ := by
  obtain ⟨-, Ψ, Ω, L, hΩ, hL0, hΨc, h0, hSch, hF⟩ := hFam
  have hSl := (h1.1 K (MatrixRowColumnIndex k))
  have sch : ∀ B, IsAdelicSchwartzBruhat (Ψ B) := fun B => (hSl.1 (Ψ B)).2 ⟨L, hL0, fun m N => (hSch m N).imp fun M h => h B⟩
  have gd : GdF Ψ := by
    obtain ⟨M, hM⟩ := hSch 0 (⌈RankinSelbergTheory.nd K (Fin k × Fin k)⌉₊ + 1)
    refine ⟨hΨc, M, L, _, hL0, ?_, fun B p => (hSl.2.1 L 0 _ M (Ψ B) hL0 (hM B)).2 p⟩
    push_cast
    exact (Nat.le_ceil _).trans_lt (by linarith)
  obtain ⟨m, N, B0, hI⟩ := h2 K k μ D L hμ hD hL0
  obtain ⟨M, hM⟩ := hSch m N
  have tb := fun B => h3 K k C (thS S') (Ψ B) (norm_unitIndicator_le_one S') (sch B)
  have ae := ae_fin (C := C) (S' := S') (μ := μ) (D := D) gd hΩ h0 (A := ENNReal.ofReal (B0 * M)) ENNReal.ofReal_ne_top
    (fun B => hI C (thS S') M (Ψ B) (norm_unitIndicator_le_one S') (hM B)) fun B z c => (tb B).2.2.1 z c
  refine integral_congr_ae ?_
  filter_upwards [ae] with z hz
  have pt := eq_tsum_changedVariableIntegrand (C := C) hF z
  simp only [pt]
  rw [fold hD z (fun c => (continuous_Qz gd z c).measurable) (fun n c B hn => ?_) hz]
  · exact tsum_congr fun q => Q_int hR hF gd hΩ h0 z q.out
  · have e : SumTIntegrand C (thS S') (Ψ B) z (n * c) = SumTIntegrand C (thS S') (Ψ B) z c := by
      rw [← ((tb B).2.2.1 z (n * c)).tsum_eq, ← ((tb B).2.2.1 z c).tsum_eq]
      exact tsum_congr fun d => ((tb B).2.2.2.1 d z c n hn).1
    rw [ChangedVariableIntegrand, ChangedVariableIntegrand, e]
end CyclicBaseChange.E.MatrixLatticeSumBound
namespace CyclicBaseChange.E
theorem sumT_reduction (h1 : SchwartzBruhatCalculus) (h2 : SumTAbsolutelyConvergent) (h3 : TIb) : SumTReduction := by
  intro K _ _ k C μ D S' F Φ hμ hD hFam hΦ hR
  exact ⟨MatrixLatticeSumBound.sumTOriginalVariables_eq h1 h2 h3 hD hFam hΦ hR, MatrixLatticeSumBound.orbitSum_reduction_eq hR⟩
end CyclicBaseChange.E
end
end
