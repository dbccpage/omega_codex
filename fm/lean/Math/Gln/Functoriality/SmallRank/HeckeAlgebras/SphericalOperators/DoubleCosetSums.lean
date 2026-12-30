import Gln.Functoriality.SmallRank.TraceFormula.ParabolicDescent.Resultant
import Gln.Functoriality.SmallRank.HeckeAlgebras.SphericalRepresentations.ShintaniFormula
import Gln.Functoriality.SmallRank.TraceFormula.UnitaryComparison.Statement
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
section gen
variable {G : Type} [Group G] {U : Subgroup G}
theorem out_mk (x : G) : ∃ k ∈ U, ((x : G ⧸ U).out : G) = x * k := by
  obtain ⟨v, e⟩ := QuotientGroup.mk_out_eq_mul U x
  exact ⟨v, v.2, e⟩
theorem mk_mem_doubleCoset {x g a b : G} (ha : a ∈ U) (hb : b ∈ U) (e : x = a * g * b) : ((x : G) : G ⧸ U) ∈ UnitaryTraceComparison.dc U g := by
  refine ⟨a, ha, ?_⟩
  have : (a * g * b)⁻¹ * (a * g) = b⁻¹ := by group
  rw [QuotientGroup.eq, e, this]
  exact inv_mem hb
theorem sum_map (e e' : G → G) (h1 : ∀ x, ∀ k ∈ U, ∃ k' ∈ U, e (x * k) = e x * k')
    (h2 : ∀ x, ∀ k ∈ U, ∃ k' ∈ U, e' (x * k) = e' x * k') (h3 : ∀ x, ∃ k ∈ U, e' (e x) = x * k)
    (h4 : ∀ x, ∃ k ∈ U, e (e' x) = x * k) {S T : Set (G ⧸ U)} (hS : ∀ c ∈ S, ((e c.out : G) : G ⧸ U) ∈ T)
    (hT : ∀ c ∈ T, ((e' c.out : G) : G ⧸ U) ∈ S) (ψ : G → ℂ) (hψ : ∀ x, ∀ k ∈ U, ψ (x * k) = ψ x) :
    ∑ᶠ c ∈ S, ψ (e c.out) = ∑ᶠ c ∈ T, ψ c.out := by
  refine finsum_mem_eq_of_bijOn (fun c => ((e c.out : G) : G ⧸ U)) ⟨hS, ?_, ?_⟩ ?_
  · intro c₁ _ c₂ _ h
    obtain ⟨κ, hκ, e0⟩ : ∃ κ ∈ U, e c₂.out = e c₁.out * κ := by
      have := QuotientGroup.eq.1 h
      exact ⟨_, this, by group⟩
    obtain ⟨k₁, a₁, b₁⟩ := h3 c₁.out
    obtain ⟨k₂, a₂, b₂⟩ := h3 c₂.out
    obtain ⟨k₃, a₃, b₃⟩ := h2 (e c₁.out) κ hκ
    have : c₂.out = c₁.out * (k₁ * k₃ * k₂⁻¹) := by
      have e1 : c₂.out * k₂ = c₁.out * k₁ * k₃ := by rw [← b₂, e0, b₃, b₁]
      rw [← mul_assoc, ← mul_assoc, ← e1]; group
    rw [← Quotient.out_eq' c₁, ← Quotient.out_eq' c₂]
    show ((c₁.out : G) : G ⧸ U) = ((c₂.out : G) : G ⧸ U)
    rw [QuotientGroup.eq, this]
    simpa using mul_mem (mul_mem a₁ a₃) (inv_mem a₂)
  · intro c hc
    refine ⟨_, hT c hc, ?_⟩
    obtain ⟨k, a, b⟩ := out_mk (U := U) (e' c.out)
    obtain ⟨k', a', b'⟩ := h1 (e' c.out) k a
    obtain ⟨k₂, a₂, b₂⟩ := h4 c.out
    show ((e (((e' c.out : G) : G ⧸ U)).out : G) : G ⧸ U) = c
    have e9 : ((c.out * k₂ * k' : G) : G ⧸ U) = ((c.out : G) : G ⧸ U) := by
      rw [eq_comm, QuotientGroup.eq]
      simpa [mul_assoc] using mul_mem a₂ a'
    rw [b, b', b₂, e9]
    exact Quotient.out_eq' c
  · intro c _
    obtain ⟨k, a, b⟩ := out_mk (U := U) (e c.out)
    show ψ (e c.out) = ψ (((e c.out : G) : G ⧸ U)).out
    rw [b, hψ _ _ a]
theorem sum_left (g t : G) (ht : t ∈ U) (ψ : G → ℂ) (hψ : ∀ x, ∀ k ∈ U, ψ (x * k) = ψ x) :
    ∑ᶠ c ∈ UnitaryTraceComparison.dc U g, ψ (t * c.out) = ∑ᶠ c ∈ UnitaryTraceComparison.dc U g, ψ c.out := by
  refine sum_map (t * ·) (t⁻¹ * ·) (fun x k hk => ⟨k, hk, by simp [mul_assoc]⟩) (fun x k hk => ⟨k, hk, by simp [mul_assoc]⟩)
    (fun x => ⟨1, one_mem _, by simp⟩) (fun x => ⟨1, one_mem _, by simp⟩) ?_ ?_ ψ hψ
  · intro c hc
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset hc
    exact ⟨t * u, mul_mem ht hu, by rw [QuotientGroup.eq, e]; simpa [mul_assoc] using hv⟩
  · intro c hc
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset hc
    exact ⟨t⁻¹ * u, mul_mem (inv_mem ht) hu, by rw [QuotientGroup.eq, e]; simpa [mul_assoc] using hv⟩
theorem sum_central (g z : G) (hz : ∀ x, z * x = x * z) (ψ : G → ℂ) (hψ : ∀ x, ∀ k ∈ U, ψ (x * k) = ψ x) :
    ∑ᶠ c ∈ UnitaryTraceComparison.dc U g, ψ (z * c.out) = ∑ᶠ c ∈ UnitaryTraceComparison.dc U (z * g), ψ c.out := by
  have hz' : ∀ x, z⁻¹ * x = x * z⁻¹ := fun x => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hz, mul_assoc]; simp
  refine sum_map (z * ·) (z⁻¹ * ·) (fun x k hk => ⟨k, hk, by simp [mul_assoc]⟩) (fun x k hk => ⟨k, hk, by simp [mul_assoc]⟩)
    (fun x => ⟨1, one_mem _, by simp⟩) (fun x => ⟨1, one_mem _, by simp⟩) ?_ ?_ ψ hψ
  · intro c hc
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset hc
    refine ⟨u, hu, ?_⟩
    have e2 : u * (z * g) = z * (u * g) := by rw [← mul_assoc, ← hz u, mul_assoc]
    have e3 : (z * (u * g * v))⁻¹ * (z * (u * g)) = v⁻¹ := by group
    rw [QuotientGroup.eq, e, e2, e3]
    exact inv_mem hv
  · intro c hc
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset hc
    refine ⟨u, hu, ?_⟩
    have e2 : u * (z * g) = z * (u * g) := by rw [← mul_assoc, ← hz u, mul_assoc]
    have e3 : (z⁻¹ * (z * (u * g) * v))⁻¹ * (u * g) = v⁻¹ := by group
    rw [QuotientGroup.eq, e, e2, e3]
    exact inv_mem hv
end gen
section top
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {ι : Type}
theorem locallyConstantCompact_sum_translate {f : G → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (s : Finset ι) (g : ι → G) : IsLocallyConstantCompactSupport₂ fun x => ∑ c ∈ s, f (x * g c) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨IsLocallyConstant.const 0, HasCompactSupport.zero⟩
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact ⟨(hf.1.comp_continuous (continuous_mul_const _)).add ih.1,
      (hf.2.comp_homeomorph (Homeomorph.mulRight (g a))).add ih.2⟩
end top
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {N : ℕ} {t : GLv (Fin N) w}
theorem dc_finite_of_isOpen_of_isCompact (ho : IsOpen (Kw w N : Set (GLv (Fin N) w))) (hc : IsCompact (Kw w N : Set (GLv (Fin N) w)))
    (t : GLv (Fin N) w) : (UnitaryTraceComparison.dc (Kw w N) t).Finite := UnitaryTraceComparison.Gl.finite_doubleCoset_of_compact_open ho hc t
theorem tr_inv (f : GLv (Fin N) w → ℂ) (hf : BiInv (Kw w N) f) (g : GLv (Fin N) w) : f (LocalHarmonicAnalysis.GelfandKazhdan.trG g) = f g := by
  obtain ⟨k, hk, k', hk', e⟩ := LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset g
  rw [e, (hf k' hk' _).2, (hf k hk _).1]
theorem heckeOperator_eq_sum (hf : (UnitaryTraceComparison.dc (Kw w N) t⁻¹).Finite) (f : GLv (Fin N) w → ℂ) :
    hL t f = fun x => ∑ c ∈ hf.toFinset, f (x * c.out) := by
  funext x
  exact finsum_mem_eq_finite_toFinset_sum _ hf
theorem lcc_hL (ho : IsOpen (Kw w N : Set (GLv (Fin N) w))) (hc : IsCompact (Kw w N : Set (GLv (Fin N) w)))
    (t : GLv (Fin N) w) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ (hL t f) := by
  rw [heckeOperator_eq_sum (dc_finite_of_isOpen_of_isCompact ho hc t⁻¹)]
  exact locallyConstantCompact_sum_translate hf _ _
theorem biInv_hL (t : GLv (Fin N) w) {f : GLv (Fin N) w → ℂ} (hf : BiInv (Kw w N) f) : BiInv (Kw w N) (hL t f) := by
  intro k hk x
  constructor
  · exact finsum_mem_congr rfl fun c _ => by rw [mul_assoc, (hf k hk _).1]
  · simp only [hL]
    simp only [mul_assoc]
    exact sum_left _ k hk (fun y => f (x * y)) fun y κ hκ => by rw [← mul_assoc, (hf κ hκ _).2]
theorem tr_mul (a b : GLv (Fin N) w) : LocalHarmonicAnalysis.GelfandKazhdan.trG (a * b) = LocalHarmonicAnalysis.GelfandKazhdan.trG b * LocalHarmonicAnalysis.GelfandKazhdan.trG a :=
  Units.ext (Matrix.transpose_mul a.val b.val)
theorem tr_tr (a : GLv (Fin N) w) : LocalHarmonicAnalysis.GelfandKazhdan.trG (LocalHarmonicAnalysis.GelfandKazhdan.trG a) = a := rfl
theorem tr_one : LocalHarmonicAnalysis.GelfandKazhdan.trG (1 : GLv (Fin N) w) = 1 := Units.ext (Matrix.transpose_one)
theorem hL_eq_finsum_left (t : GLv (Fin N) w) {f : GLv (Fin N) w → ℂ} (hf : BiInv (Kw w N) f) (x : GLv (Fin N) w) :
    hL t f x = ∑ᶠ c ∈ UnitaryTraceComparison.dc (Kw w N) t, f (c.out⁻¹ * x) := by
  have o1 : LocalHarmonicAnalysis.GelfandKazhdan.trG (1 : GLv (Fin N) w) = 1 := tr_one
  have hi : ∀ g : GLv (Fin N) w, LocalHarmonicAnalysis.GelfandKazhdan.trG g⁻¹ = (LocalHarmonicAnalysis.GelfandKazhdan.trG g)⁻¹ := fun g => by
    rw [eq_inv_iff_mul_eq_one, ← tr_mul]; simp [o1]
  have hK : ∀ k ∈ Kw w N, LocalHarmonicAnalysis.GelfandKazhdan.trG k ∈ Kw w N := LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_integralGL
  have h0 := tr_inv _ (biInv_hL t hf) x
  rw [← h0]
  have e1 : hL t f (LocalHarmonicAnalysis.GelfandKazhdan.trG x) = ∑ᶠ c ∈ UnitaryTraceComparison.dc (Kw w N) t⁻¹, f ((LocalHarmonicAnalysis.GelfandKazhdan.trG c.out) * x) :=
    finsum_mem_congr rfl fun c _ => by
      rw [← tr_inv f hf, tr_mul, tr_tr]
  rw [e1]
  have key := sum_map (U := Kw w N) (S := UnitaryTraceComparison.dc (Kw w N) t⁻¹) (T := UnitaryTraceComparison.dc (Kw w N) t) (fun g => (LocalHarmonicAnalysis.GelfandKazhdan.trG g)⁻¹) (fun g => (LocalHarmonicAnalysis.GelfandKazhdan.trG g)⁻¹)
    (fun g k hk => ⟨(LocalHarmonicAnalysis.GelfandKazhdan.trG k)⁻¹, inv_mem (hK k hk), by rw [tr_mul, mul_inv_rev]⟩)
    (fun g k hk => ⟨(LocalHarmonicAnalysis.GelfandKazhdan.trG k)⁻¹, inv_mem (hK k hk), by rw [tr_mul, mul_inv_rev]⟩)
    (fun g => ⟨1, one_mem _, by rw [hi, inv_inv, tr_tr, mul_one]⟩) (fun g => ⟨1, one_mem _, by rw [hi, inv_inv, tr_tr, mul_one]⟩)
    ?_ ?_ (fun g => f (g⁻¹ * x)) (fun g k hk => by rw [mul_inv_rev, mul_assoc, (hf _ (inv_mem hk) _).1])
  · simpa using key
  · intro c hc
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset hc
    obtain ⟨k, hk, k', hk', e'⟩ := LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset t
    refine mk_mem_doubleCoset (mul_mem (inv_mem (hK u hu)) hk) (mul_mem hk' (inv_mem (hK v hv))) ?_
    rw [e, tr_mul, tr_mul, hi, e']; group
  · intro c hc
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset hc
    obtain ⟨k, hk, k', hk', e'⟩ := LocalHarmonicAnalysis.GelfandKazhdan.transpose_mem_doubleCoset t
    refine mk_mem_doubleCoset (mul_mem (inv_mem (hK u hu)) (inv_mem hk')) (mul_mem (inv_mem hk) (inv_mem (hK v hv))) ?_
    rw [e, tr_mul, tr_mul, e']; group
theorem heckeOperator_spherical (ho : IsOpen (Kw w N : Set (GLv (Fin N) w))) (hc : IsCompact (Kw w N : Set (GLv (Fin N) w)))
    (t : GLv (Fin N) w) {f : GLv (Fin N) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (Kw w N) f) :
    IsCompactConjugationInvariant f ∧ IsLocallyConstantCompactSupport₂ (hL t f) ∧ BiInv (Kw w N) (hL t f) ∧ ∀ x, hL t f x = ∑ᶠ c ∈ UnitaryTraceComparison.dc (Kw w N) t, f (c.out⁻¹ * x) :=
  ⟨⟨hf, fun k hk x => by rw [(hb _ (inv_mem hk) _).2, (hb k hk _).1]⟩, lcc_hL ho hc t hf, biInv_hL t hb, hL_eq_finsum_left t hb⟩
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
open UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
def cu (w : Pl E) (a b : ℕ) : (Fin a × Fin b → Fv E w) ≃+ LocalMatrixSpace₂ w a b where
  toFun x r s := x (r, s)
  invFun n p := n p.1 p.2
  left_inv x := rfl
  right_inv n := rfl
  map_add' _ _ := rfl
theorem continuous_cu : Continuous (cu w a b) := continuous_pi fun r => continuous_pi fun s => continuous_apply _
theorem continuous_cu_symm : Continuous (cu w a b).symm := continuous_pi fun p => (continuous_apply p.2).comp (continuous_apply p.1)
def ExponentBox₃ (w : Pl E) (k : Fin a → Fin b → ℤ) : Set (LocalMatrixSpace₂ w a b) := {n | ∀ r s, ‖n r s‖ ≤ qv w ^ k r s}
theorem exponentBox_zero : ExponentBox₃ w (0 : Fin a → Fin b → ℤ) = {n | ‖n‖ ≤ 1} := by
  ext n
  simp only [ExponentBox₃, Set.mem_setOf_eq, Pi.zero_apply, zpow_zero]
  exact ⟨fun h => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun r => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s => h r s,
    fun h r s => (norm_le_pi_norm _ s).trans ((norm_le_pi_norm n r).trans h)⟩
theorem nu_box (k : Fin a → Fin b → ℤ) : nu w a b (ExponentBox₃ w k) = ENNReal.ofReal (qv w ^ ∑ r, ∑ s, k r s) := by
  have hH := (cu w a b).isAddHaarMeasure_map (Measure.pi fun _ : Fin a × Fin b => SymplecticTransfer.localFieldHaar w) continuous_cu continuous_cu_symm
  have hm : Measurable (cu w a b) := continuous_cu.measurable
  have hb : ∀ k : Fin a → Fin b → ℤ, ((Measure.pi fun _ : Fin a × Fin b => SymplecticTransfer.localFieldHaar w).map (cu w a b)) (ExponentBox₃ w k) =
      ENNReal.ofReal (qv w ^ ∑ r, ∑ s, k r s) := fun k => by
    have ms : MeasurableSet (ExponentBox₃ w k) := by
      refine IsClosed.measurableSet ?_
      simp only [ExponentBox₃, Set.setOf_forall]
      exact isClosed_iInter fun r => isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
    rw [Measure.map_apply hm ms]
    have := SymplecticTransfer.pi_box (v := w) (fun p : Fin a × Fin b => k p.1 p.2)
    rw [Fintype.sum_prod_type] at this
    have e2 : (cu w a b) ⁻¹' ExponentBox₃ w k = {x | ∀ i, ‖x i‖ ≤ qv w ^ k i.1 i.2} := by
      ext x; simp [ExponentBox₃, cu, Prod.forall]
    rw [e2]
    exact this
  have e : nu w a b = (Measure.pi fun _ : Fin a × Fin b => SymplecticTransfer.localFieldHaar w).map (cu w a b) := by
    refine SymplecticTransfer.addHaar_unique _ _ (B := {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1}) ?_ ?_ ?_
    all_goals rw [← exponentBox_zero, hb]
    · rw [exponentBox_zero, nu_spec.2]; simp
    · simp
    · simp
  rw [e, hb]
theorem TT_pre (μ : Fin a → ℤ) (ν : Fin b → ℤ) (k : Fin a → Fin b → ℤ) :
    (TT (tμ a w μ) (tμ b w ν)) ⁻¹' ExponentBox₃ w k = ExponentBox₃ w fun r s => k r s + μ r + ν s := by
  have q0 := SymplecticTransfer.residueCard_pos₃ w
  ext n
  have e : ∀ r s, ‖TT (tμ a w μ) (tμ b w ν) n r s‖ = qv w ^ (-(μ r + ν s)) * ‖n r s‖ := fun r s => by
    rw [TT_apply]
    have : (((tμ a w μ).val * Matrix.of n * (tμ b w ν).val) r s) = (unif w ^ μ r).val * n r s * (unif w ^ ν s).val := by
      simp [tμ, SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [this, norm_mul, norm_mul, SymplecticTransfer.norm_unif_zpow, SymplecticTransfer.norm_unif_zpow, neg_add, zpow_add₀ q0.ne']; ring
  simp only [Set.mem_preimage, ExponentBox₃, Set.mem_setOf_eq]
  refine forall_congr' fun r => forall_congr' fun s => ?_
  rw [e, zpow_neg, inv_mul_le_iff₀ (zpow_pos q0 _), ← zpow_add₀ q0.ne']
  rw [show μ r + ν s + k r s = k r s + μ r + ν s by ring]
theorem int_T (μ : Fin a → ℤ) (ν : Fin b → ℤ) (φ : LocalMatrixSpace₂ w a b → ℂ) :
    ∫ n, φ (TT (tμ a w μ) (tμ b w ν) n) ∂nu w a b = (qv w ^ ∑ r, ∑ s, (μ r + ν s) : ℝ) • ∫ n, φ n ∂nu w a b := by
  set T := TT (tμ a w μ) (tμ b w ν)
  set c : ℝ := qv w ^ ∑ r, ∑ s, (μ r + ν s) with hc
  have c0 : 0 < c := zpow_pos (SymplecticTransfer.residueCard_pos₃ w) _
  have hm : Measurable T := T.continuous.measurable
  have hH : ((nu w a b).map T).IsAddHaarMeasure := T.isAddHaarMeasure_map _
  have hB : MeasurableSet {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1} := (isClosed_le continuous_norm continuous_const).measurableSet
  have e : (nu w a b).map T = (Real.toNNReal c) • nu w a b := by
    obtain ⟨c', -, e⟩ := SymplecticTransfer.addHaar_eq_smul ((nu w a b).map T) (nu w a b)
    have h2 := congrArg (fun m : Measure (LocalMatrixSpace₂ w a b) => m {n : LocalMatrixSpace₂ w a b | ‖n‖ ≤ 1}) e
    simp only [Measure.smul_apply, nu_spec.2] at h2
    rw [Measure.map_apply hm hB, ← exponentBox_zero, TT_pre, nu_box] at h2
    have h3 : ENNReal.ofReal c = (c' : ENNReal) := by
      simpa [hc, ENNReal.smul_def] using h2
    have h4 : Real.toNNReal c = c' := by
      rw [ENNReal.ofReal] at h3; exact_mod_cast h3
    rw [h4]; exact e
  have h1 : ∫ n, φ (T n) ∂nu w a b = ∫ n, φ n ∂(nu w a b).map T :=
    (T.toHomeomorph.measurableEmbedding.integral_map φ).symm
  rw [h1, e, integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ c0.le]
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
open UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
def mk' (N k : ℕ) : Fin N → ℤ := fun i => if (i : ℕ) < k then 1 else 0
theorem heckeElement_eq_cocharacter (w : Pl E) (N k : ℕ) : tk w N k = tμ N w (mk' N k) := rfl
def scalarUniformizerMatrix (w : Pl E) (N : ℕ) : GLv (Fin N) w := tμ N w fun _ => 1
theorem scalarUniformizer_comm (x : GLv (Fin N) w) : scalarUniformizerMatrix w N * x = x * scalarUniformizerMatrix w N := (SymplecticTransfer.tμ_const_comm 1 x).symm
def InverseDoubleCosetSet (w : Pl E) (N k : ℕ) : Set (GLv (Fin N) w) :=
  {c | IsIntegralMatrix₃ w (c⁻¹).val ∧ IsIntegralMatrix₃ w (scalarUniformizerMatrix w N * c).val ∧ ‖c.val.det‖ = qv w ^ k}
theorem card_lt {k : ℕ} (hk : k ≤ N) : (Finset.univ.filter fun i : Fin N => (i : ℕ) < k).card = k := by
  have : (Finset.univ.filter fun i : Fin N => (i : ℕ) < k).map Fin.valEmbedding = Finset.range k := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_range]
    exact ⟨fun ⟨i, h, e⟩ => e ▸ h, fun h => ⟨⟨x, by omega⟩, h, rfl⟩⟩
  rw [← Finset.card_map Fin.valEmbedding, this, Finset.card_range]
theorem sum_mk {k : ℕ} (hk : k ≤ N) : ∑ i, mk' N k i = k := by
  simp only [mk']
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_lt hk]; simp
theorem nK {k : GLv (Fin N) w} (h : k ∈ Kw w N) : ‖k.val.det‖ = 1 := (SymplecticTransfer.mem_integralGL_iff_norm_det.1 h).2
theorem Cc_K {c u v : GLv (Fin N) w} {k : ℕ} (h : c ∈ InverseDoubleCosetSet w N k) (hu : u ∈ Kw w N) (hv : v ∈ Kw w N) : u * c * v ∈ InverseDoubleCosetSet w N k := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [show (u * c * v)⁻¹ = v⁻¹ * c⁻¹ * u⁻¹ by group]
    exact integralMatrix_mul₆ (integralMatrix_mul₆ (SymplecticTransfer.mem_integralGLSubgroup.1 hv).2 h1) (SymplecticTransfer.mem_integralGLSubgroup.1 hu).2
  · rw [show scalarUniformizerMatrix w N * (u * c * v) = u * (scalarUniformizerMatrix w N * c) * v by rw [← mul_assoc, ← mul_assoc, scalarUniformizer_comm u]; group]
    exact integralMatrix_mul₆ (integralMatrix_mul₆ (SymplecticTransfer.mem_integralGLSubgroup.1 hu).1 h2) (SymplecticTransfer.mem_integralGLSubgroup.1 hv).1
  · simp only [Units.val_mul, Matrix.det_mul, norm_mul, nK hu, nK hv, one_mul, mul_one, h3]
theorem tμ_ent (μ : Fin N → ℤ) (i : Fin N) : ‖(tμ N w μ).val i i‖ = qv w ^ (-μ i) := by
  simp only [tμ, SymplecticTransfer.diagonalGL_val, Matrix.diagonal_apply_eq]; rw [SymplecticTransfer.norm_unif_zpow]
theorem tμ_C {μ : Fin N → ℤ} {k : ℕ} (h1 : ∀ i, μ i ≤ 0) (h2 : ∀ i, -1 ≤ μ i) (h3 : -∑ i, μ i = k) : tμ N w μ ∈ InverseDoubleCosetSet w N k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← SymplecticTransfer.tμ_neg]
    exact LocalHarmonicAnalysis.Sph.t_int fun i => by simpa using h1 i
  · rw [scalarUniformizerMatrix, ← SymplecticTransfer.tμ_add]
    exact LocalHarmonicAnalysis.Sph.t_int fun i => by have := h2 i; simp; omega
  · rw [SymplecticTransfer.tμ_det, SymplecticTransfer.norm_unif_zpow, h3]; simp
theorem inv_tk_mem_Cc {k : ℕ} (hk : k ≤ N) : (tk w N k)⁻¹ ∈ InverseDoubleCosetSet w N k := by
  rw [heckeElement_eq_cocharacter, ← SymplecticTransfer.tμ_neg]
  refine tμ_C (fun i => ?_) (fun i => ?_) ?_
  · simp only [Pi.neg_apply, mk']; split_ifs <;> simp
  · simp only [Pi.neg_apply, mk']; split_ifs <;> simp
  · simp [sum_mk hk]
theorem inv_zz_mul_tk_mem_Cc {k : ℕ} (hk : k ≤ N) : (scalarUniformizerMatrix w N)⁻¹ * tk w N k ∈ InverseDoubleCosetSet w N (N - k) := by
  rw [heckeElement_eq_cocharacter, scalarUniformizerMatrix, ← SymplecticTransfer.tμ_neg, ← SymplecticTransfer.tμ_add]
  refine tμ_C (fun i => ?_) (fun i => ?_) ?_
  · simp only [Pi.add_apply, Pi.neg_apply, mk']; split_ifs <;> simp
  · simp only [Pi.add_apply, Pi.neg_apply, mk']; split_ifs <;> simp
  · simp only [Pi.add_apply, Pi.neg_apply, Finset.sum_add_distrib, sum_mk hk]
    simp; omega
theorem Cc_out {c : GLv (Fin N) w} {k : ℕ} (h : c ∈ InverseDoubleCosetSet w N k) :
    k ≤ N ∧ ∃ u ∈ Kw w N, ∃ v ∈ Kw w N, c = u * (tk w N k)⁻¹ * v := by
  obtain ⟨u, hu, μ, v, hv, rfl⟩ := LocalHarmonicAnalysis.Sph.cartan_dom c
  have hC : tμ N w μ ∈ InverseDoubleCosetSet w N k := by
    have := Cc_K h (inv_mem hu) (inv_mem hv)
    rwa [show u⁻¹ * (u * tμ N w μ * v) * v⁻¹ = tμ N w μ by group] at this
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  obtain ⟨h1, h2, h3⟩ := hC
  have a1 : ∀ i, μ i ≤ 0 := fun i => by
    have := h1 i i
    rw [← SymplecticTransfer.tμ_neg, tμ_ent] at this
    simp only [Pi.neg_apply, neg_neg] at this
    exact (zpow_le_one_iff_right₀ q1).1 this
  have a2 : ∀ i, -1 ≤ μ i := fun i => by
    have := h2 i i
    rw [scalarUniformizerMatrix, ← SymplecticTransfer.tμ_add, tμ_ent] at this
    have := (zpow_le_one_iff_right₀ q1).1 this
    simp at this; omega
  have a3 : -∑ i, μ i = k := by
    rw [SymplecticTransfer.tμ_det, SymplecticTransfer.norm_unif_zpow] at h3
    have : qv w ^ (-∑ i, μ i) = qv w ^ (k : ℤ) := by simpa using h3
    exact zpow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) q1.ne' this
  set T := Finset.univ.filter fun i => μ i = -1 with hT
  have a4 : ∀ i, μ i = -(if i ∈ T then 1 else 0) := fun i => by
    have := a1 i; have := a2 i
    by_cases e : μ i = -1
    · simp [hT, e]
    · have : μ i = 0 := by omega
      simp [hT, this]
  have a5 : T.card = k := by
    have : ∑ i, μ i = -(T.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun i _ => a4 i), Finset.sum_neg_distrib]
      simp
    omega
  have hk : k ≤ N := by
    rw [← a5]; simpa using Finset.card_le_univ T
  refine ⟨hk, ?_⟩
  set S := Finset.univ.filter fun i : Fin N => (i : ℕ) < k with hS
  have ce : Fintype.card {x // x ∈ S} = Fintype.card {x // x ∈ T} := by
    rw [Fintype.card_coe, Fintype.card_coe, a5, hS, card_lt hk]
  set σ := (Fintype.equivOfCardEq ce).extendSubtype with hσ
  have a6 : μ ∘ σ = -mk' N k := by
    funext i
    by_cases hi : i ∈ S
    · have h7 : σ i ∈ T := Equiv.extendSubtype_mem _ _ hi
      have h8 : (i : ℕ) < k := by simpa [hS] using hi
      simp only [Function.comp, Pi.neg_apply, mk', h8, if_true]
      rw [a4, if_pos h7]
    · have h7 : σ i ∉ T := Equiv.extendSubtype_not_mem _ _ hi
      have h8 : ¬ (i : ℕ) < k := by simpa [hS] using hi
      simp only [Function.comp, Pi.neg_apply, mk', h8, if_false]
      rw [a4, if_neg h7]
  have hp := SymplecticTransfer.permGL_mem (F := E) (v := w) σ
  have e := SymplecticTransfer.tμ_perm (v := w) σ μ
  rw [a6, SymplecticTransfer.tμ_neg, ← heckeElement_eq_cocharacter] at e
  refine ⟨u * SymplecticTransfer.permGL _ σ, mul_mem hu hp, (SymplecticTransfer.permGL _ σ)⁻¹ * v, mul_mem (inv_mem hp) hv, ?_⟩
  rw [← e]; group
theorem mem_doubleCoset_inv_iff {k : ℕ} (hk : k ≤ N) (c : GLv (Fin N) w ⧸ Kw w N) : c ∈ UnitaryTraceComparison.dc (Kw w N) (tk w N k)⁻¹ ↔ c.out ∈ InverseDoubleCosetSet w N k := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, e⟩ := UnitaryTraceComparison.Gl.exists_out_eq_of_mem_doubleCoset h
    rw [e]; exact Cc_K (inv_tk_mem_Cc hk) hu hv
  · intro h
    obtain ⟨-, u, hu, v, hv, e⟩ := Cc_out h
    have := mk_mem_doubleCoset hu hv e
    rwa [show ((c.out : GLv (Fin N) w) : GLv (Fin N) w ⧸ Kw w N) = c from Quotient.out_eq' c] at this
theorem mk_C {k : ℕ} (hk : k ≤ N) {x : GLv (Fin N) w} : ((x : GLv (Fin N) w) : GLv (Fin N) w ⧸ Kw w N) ∈ UnitaryTraceComparison.dc (Kw w N) (tk w N k)⁻¹ ↔ x ∈ InverseDoubleCosetSet w N k := by
  rw [mem_doubleCoset_inv_iff hk]
  obtain ⟨κ, hκ, e⟩ := out_mk (U := Kw w N) x
  rw [e]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa using Cc_K h (one_mem _) (inv_mem hκ)
  · simpa using Cc_K h (one_mem _) hκ
theorem dc_tk_eq_dc_zz_mul_inv_tk {k : ℕ} (hk : k ≤ N) : UnitaryTraceComparison.dc (Kw w N) (tk w N k) = UnitaryTraceComparison.dc (Kw w N) (scalarUniformizerMatrix w N * (tk w N (N - k))⁻¹) := by
  obtain ⟨-, u, hu, v, hv, e⟩ := Cc_out (inv_zz_mul_tk_mem_Cc (w := w) hk)
  have : tk w N k = u * (scalarUniformizerMatrix w N * (tk w N (N - k))⁻¹) * v := by
    rw [eq_comm, ← mul_assoc u, ← scalarUniformizer_comm u, mul_assoc (scalarUniformizerMatrix w N), mul_assoc (scalarUniformizerMatrix w N), ← e]; group
  rw [this, UnitaryTraceComparison.Gl.doubleCoset_mul_mul hu hv]
theorem zz_add_eq_gB : scalarUniformizerMatrix w (a + b) = gB (scalarUniformizerMatrix w a) (scalarUniformizerMatrix w b) 0 := by
  refine Units.ext ?_
  rw [val_blockTriangularGL₂]
  have h : ∀ n : ℕ, (scalarUniformizerMatrix w n).val = Matrix.diagonal fun _ => (unif w).val := fun n => by
    simp [scalarUniformizerMatrix, tμ, SymplecticTransfer.diagonalGL_val]
  rw [h, h, h, bm, Matrix.reindex_apply, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  simp only [Function.comp]
  rcases finSumFinEquiv.symm i with x | x <;> rfl
theorem scalarUniformizer_mul_block (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n) : scalarUniformizerMatrix w (a + b) * gB x y n = gB (scalarUniformizerMatrix w a * x) (scalarUniformizerMatrix w b * y) ((scalarUniformizerMatrix w a).val * n) := by
  rw [zz_add_eq_gB, blockTriangularGL_mul₂]; simp
theorem nq (x : GLv (Fin N) w) (h : IsIntegralMatrix₃ w (x⁻¹).val) : ∃ i : ℕ, ‖x.val.det‖ = qv w ^ i := by
  obtain ⟨m, u, hu, e⟩ := SymplecticTransfer.exists_unif_zpow (Matrix.GeneralLinearGroup.det x)
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  have e1 : ‖x.val.det‖ = qv w ^ (-m) := by
    have := congrArg (fun z : (Fv E w)ˣ => ‖z.val‖) e
    simp only [Units.val_mul, norm_mul, hu, mul_one, SymplecticTransfer.norm_unif_zpow, Matrix.GeneralLinearGroup.val_det_apply] at this
    exact this
  have h1 := SymplecticTransfer.IsIntegralMatrix₃.det h
  have e2 : ‖(x⁻¹).val.det‖ = ‖x.val.det‖⁻¹ := by
    rw [← norm_inv, ← Matrix.GeneralLinearGroup.val_det_apply, ← Matrix.GeneralLinearGroup.val_det_apply, map_inv, Units.val_inv_eq_inv_val]
  rw [e2, e1, ← zpow_neg, neg_neg] at h1
  have h2 : m ≤ 0 := (zpow_le_one_iff_right₀ q1).1 h1
  refine ⟨(-m).toNat, ?_⟩
  rw [e1, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
theorem exists_of_block_mem_inverseDoubleCosetSet {A : GLv (Fin a) w} {B : GLv (Fin b) w} {u : Matrix (Fin a) (Fin b) (Fv E w)} {k : ℕ}
    (h : gB A B u ∈ InverseDoubleCosetSet w (a + b) k) : ∃ i j, i + j = k ∧ A ∈ InverseDoubleCosetSet w a i ∧ B ∈ InverseDoubleCosetSet w b j ∧
      IsIntegralMatrix₃ w ((A⁻¹).val * u * (B⁻¹).val) ∧ IsIntegralMatrix₃ w ((scalarUniformizerMatrix w a).val * u) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [blockTriangularGL_inv₂, val_blockTriangularGL₂, integralMatrix_blockTriangular_iff] at h1
  rw [scalarUniformizer_mul_block, val_blockTriangularGL₂, integralMatrix_blockTriangular_iff] at h2
  rw [val_blockTriangularGL₂, det_blockTriangular_eq_mul₃, norm_mul] at h3
  obtain ⟨p1, p2, p3⟩ := h1
  obtain ⟨r1, r2, r3⟩ := h2
  obtain ⟨i, hi⟩ := nq A p1
  obtain ⟨j, hj⟩ := nq B p2
  refine ⟨i, j, ?_, ⟨p1, r1, hi⟩, ⟨p2, r2, hj⟩, fun r s => by simpa using p3 r s, r3⟩
  rw [hi, hj, ← pow_add] at h3
  exact pow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' h3
theorem block_mem_inverseDoubleCosetSet {A : GLv (Fin a) w} {B : GLv (Fin b) w} {u : Matrix (Fin a) (Fin b) (Fv E w)} {i j : ℕ}
    (hA : A ∈ InverseDoubleCosetSet w a i) (hB : B ∈ InverseDoubleCosetSet w b j) (h1 : IsIntegralMatrix₃ w ((A⁻¹).val * u * (B⁻¹).val)) (h2 : IsIntegralMatrix₃ w ((scalarUniformizerMatrix w a).val * u)) :
    gB A B u ∈ InverseDoubleCosetSet w (a + b) (i + j) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [blockTriangularGL_inv₂, val_blockTriangularGL₂, integralMatrix_blockTriangular_iff]
    exact ⟨hA.1, hB.1, fun r s => by simpa using h1 r s⟩
  · rw [scalarUniformizer_mul_block, val_blockTriangularGL₂, integralMatrix_blockTriangular_iff]
    exact ⟨hA.2.1, hB.2.1, h2⟩
  · rw [val_blockTriangularGL₂, det_blockTriangular_eq_mul₃, norm_mul, hA.2.2, hB.2.2, pow_add]
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
open UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem blk_of (m : GLv (Fin (a + b)) w) (h : ∀ i j, m.val (Fin.natAdd a i) (Fin.castAdd b j) = 0) :
    ∃ A B u, m = gB A B u := by
  set X : Matrix (Fin a) (Fin a) (Fv E w) := fun i j => m.val (Fin.castAdd b i) (Fin.castAdd b j)
  set Y : Matrix (Fin b) (Fin b) (Fv E w) := fun i j => m.val (Fin.natAdd a i) (Fin.natAdd a j)
  set n : Matrix (Fin a) (Fin b) (Fv E w) := fun i j => m.val (Fin.castAdd b i) (Fin.natAdd a j)
  have e : m.val = bm X Y n := by
    refine Matrix.ext fun i j => ?_
    induction i using Fin.addCases with
    | left i => induction j using Fin.addCases with
      | left j => rw [blockTriangular_castAdd_castAdd₄]
      | right j => rw [blockTriangular_castAdd_natAdd₂]
    | right i => induction j using Fin.addCases with
      | left j => rw [blockTriangular_natAdd_castAdd₃]; exact h i j
      | right j => rw [blockTriangular_natAdd_natAdd₄]
  have d : X.det * Y.det ≠ 0 := by
    rw [← det_blockTriangular_eq_mul₃ X Y n, ← e]; exact m.det_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero X (left_ne_zero_of_mul d),
    Matrix.GeneralLinearGroup.mkOfDetNeZero Y (right_ne_zero_of_mul d), n, Units.ext ?_⟩
  rw [val_blockTriangularGL₂]; exact e
theorem iwasawa_block_decomposition (c : GLv (Fin (a + b)) w) : ∃ A B u, ∃ κ ∈ Kw w (a + b), c = gB A B u * κ := by
  obtain ⟨u₀, μ, κ, hκ, hu, e⟩ := SymplecticTransfer.iwasawa_GL c
  obtain ⟨A, B, u, h⟩ := blk_of (u₀ * tμ (a + b) w μ) fun i j => by
    have h2 := (SymplecticTransfer.upperUni_iff.2 hu).2 (Fin.natAdd a i) (Fin.castAdd b j) (by
      simp [Fin.lt_def]; omega)
    simp [tμ, SymplecticTransfer.diagonalGL_val, Matrix.mul_diagonal, h2]
  exact ⟨A, B, u, κ, hκ, by rw [e, h]⟩
theorem measurableSet_Bx (k : Fin a → Fin b → ℤ) : MeasurableSet (ExponentBox₃ w k) := by
  refine IsClosed.measurableSet ?_
  simp only [ExponentBox₃, Set.setOf_forall]
  exact isClosed_iInter fun r => isClosed_iInter fun s => isClosed_le (by fun_prop) continuous_const
theorem mem_zero_box_iff_integral (n : LocalMatrixSpace₂ w a b) : n ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) ↔ IsIntegralMatrix₃ w (Matrix.of n : Matrix (Fin a) (Fin b) (Fv E w)) := by
  simp [ExponentBox₃, IsIntegralMatrix₃]
theorem integralMatrix_mul_mul_iff {p q : ℕ} {k : GLv (Fin p) w} {k' : GLv (Fin q) w} (hk : k ∈ Kw w p) (hk' : k' ∈ Kw w q)
    {n : Matrix (Fin p) (Fin q) (Fv E w)} : IsIntegralMatrix₃ w (k.val * n * k'.val) ↔ IsIntegralMatrix₃ w n := by
  refine ⟨fun h => ?_, fun h => integralMatrix_mul₆ (integralMatrix_mul₆ (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 h) (SymplecticTransfer.mem_integralGLSubgroup.1 hk').1⟩
  have := integralMatrix_mul₆ (integralMatrix_mul₆ (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2 h) (SymplecticTransfer.mem_integralGLSubgroup.1 hk').2
  rwa [Matrix.mul_assoc, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
theorem count {X M : Type} [AddCommGroup M] [MeasurableSpace M] [MeasurableAdd M] (μ : Measure M) [μ.IsAddLeftInvariant]
    (U V : Set M) (hV : MeasurableSet V) (S : Finset X) (g : M → X) (h1 : ∀ x ∈ S, ∃ u ∈ U, g u = x) (h2 : ∀ u ∈ U, g u ∈ S)
    (h3 : ∀ u ∈ U, ∀ u', (u' ∈ U ∧ g u' = g u) ↔ u' - u ∈ V) : μ U = S.card * μ V := by
  choose! r r1 r2 using h1
  have e : U = ⋃ x ∈ S, ((-r x + ·) ⁻¹' V) := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
    constructor
    · intro ht
      refine ⟨g t, h2 t ht, ?_⟩
      have := (h3 _ (r1 _ (h2 t ht)) t).1 ⟨ht, (r2 _ (h2 t ht)).symm⟩
      rwa [neg_add_eq_sub]
    · rintro ⟨x, hx, h⟩
      rw [neg_add_eq_sub] at h
      exact ((h3 _ (r1 x hx) t).2 h).1
  rw [e, measure_biUnion_finset]
  · simp [measure_preimage_add]
  · intro x hx y hy hxy
    refine Set.disjoint_left.2 fun t h h' => hxy ?_
    simp only [Set.mem_preimage, neg_add_eq_sub] at h h'
    have e1 := ((h3 _ (r1 x hx) t).2 h).2
    have e2 := ((h3 _ (r1 y hy) t).2 h').2
    rw [← r2 x hx, ← r2 y hy, ← e1, ← e2]
  · intro x _
    exact (measurable_const_add _) hV
theorem TT_comp (x x' : GLv (Fin a) w) (y y' : GLv (Fin b) w) (n : LocalMatrixSpace₂ w a b) :
    TT x y (TT x' y' n) = TT (x * x') (y' * y) n := by
  show x.val * (x'.val * Matrix.of n * y'.val) * y.val = (x * x').val * Matrix.of n * (y' * y).val
  simp only [Units.val_mul, Matrix.mul_assoc]
theorem mem_exponentBox_zero_iff_integral (x : GLv (Fin a) w) (y : GLv (Fin b) w) (n : LocalMatrixSpace₂ w a b) :
    TT x y n ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) ↔ IsIntegralMatrix₃ w (x.val * Matrix.of n * y.val) := mem_zero_box_iff_integral _
theorem compact_action_mem_zero_box_iff {x : GLv (Fin a) w} {y : GLv (Fin b) w} (hx : x ∈ Kw w a) (hy : y ∈ Kw w b) (n : LocalMatrixSpace₂ w a b) :
    TT x y n ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) ↔ n ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) := by
  rw [mem_exponentBox_zero_iff_integral, mem_zero_box_iff_integral, integralMatrix_mul_mul_iff hx hy]
theorem diagonal_action_mem_zero_box_iff (μ : Fin a → ℤ) (ν : Fin b → ℤ) (n : LocalMatrixSpace₂ w a b) :
    TT (tμ a w μ) (tμ b w ν) n ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) ↔ n ∈ ExponentBox₃ w fun r s => μ r + ν s := by
  have := Set.ext_iff.1 (TT_pre (w := w) μ ν fun _ _ => 0) n
  simp only [Set.mem_preimage, zero_add] at this
  simpa [add_assoc] using this
theorem mem_Bx_and_iff_mem_Bx_min (k k' : Fin a → Fin b → ℤ) (n : LocalMatrixSpace₂ w a b) : n ∈ ExponentBox₃ w k ∧ n ∈ ExponentBox₃ w k' ↔ n ∈ ExponentBox₃ w fun r s => min (k r s) (k' r s) := by
  have q1 := SymplecticTransfer.one_lt_residueCard₇ w
  simp only [ExponentBox₃, Set.mem_setOf_eq]
  refine ⟨fun h r s => ?_, fun h => ⟨fun r s => (h r s).trans (zpow_le_zpow_right₀ q1.le (min_le_left _ _)),
    fun r s => (h r s).trans (zpow_le_zpow_right₀ q1.le (min_le_right _ _))⟩⟩
  rcases min_choice (k r s) (k' r s) with e | e <;> rw [e]
  · exact h.1 r s
  · exact h.2 r s
theorem sum_min_cocharacter_add_one {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    ∑ r, ∑ s, min (mk' a i r + mk' b j s) 1 = (i : ℤ) * b + ((a : ℤ) - i) * j := by
  have e : ∀ r s, min (mk' a i r + mk' b j s) 1 = mk' a i r + (1 - mk' a i r) * mk' b j s := fun r s => by
    simp only [mk']; split_ifs <;> simp
  simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, sum_mk hj, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_mul, Finset.sum_sub_distrib, sum_mk hi, nsmul_eq_mul]
  simp; ring
theorem sum_eV {i : ℕ} (hi : i ≤ a) : ∑ r : Fin a, ∑ s : Fin b, mk' a i r = (i : ℤ) * b := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Finset.sum_nsmul, nsmul_eq_mul, ← Finset.mul_sum, sum_mk hi]
  ring
theorem fib_card {A : GLv (Fin a) w} {B : GLv (Fin b) w} {i j : ℕ} (hA : A ∈ InverseDoubleCosetSet w a i) (hB : B ∈ InverseDoubleCosetSet w b j)
    (S : Finset (GLv (Fin (a + b)) w ⧸ Kw w (a + b)))
    (hS : ∀ c, c ∈ S ↔ ∃ u, gB A B u ∈ InverseDoubleCosetSet w (a + b) (i + j) ∧ c = ((gB A B u : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b))) :
    (S.card : ℝ) = qv w ^ (((a : ℤ) - i) * j) := by
  obtain ⟨hi, k₁, h₁, k₂, h₂, eA⟩ := Cc_out hA
  obtain ⟨hj, k₃, h₃, k₄, h₄, eB⟩ := Cc_out hB
  set ψ := TT k₁⁻¹ k₄⁻¹ with hψ
  set eU : Fin a → Fin b → ℤ := fun r s => min (mk' a i r + mk' b j s) 1 with heU
  set eV : Fin a → Fin b → ℤ := fun r s => mk' a i r with heV
  have c1 : ∀ u : LocalMatrixSpace₂ w a b, TT A⁻¹ B⁻¹ u = TT k₂⁻¹ k₃⁻¹ (TT (tk w a i) (tk w b j) (ψ u)) := fun u => by
    rw [hψ, TT_comp, TT_comp, eA, eB]; congr 2 <;> group
  have c2 : ∀ u : LocalMatrixSpace₂ w a b, TT (scalarUniformizerMatrix w a) 1 u = TT k₁ k₄ (TT (scalarUniformizerMatrix w a) 1 (ψ u)) := fun u => by
    rw [hψ, TT_comp, TT_comp]
    congr 2
    · rw [← scalarUniformizer_comm k₁]; group
    · group
  have c3 : ∀ u : LocalMatrixSpace₂ w a b, TT A⁻¹ 1 u = TT k₂⁻¹ k₄ (TT (tk w a i) 1 (ψ u)) := fun u => by
    rw [hψ, TT_comp, TT_comp, eA]; congr 2 <;> group
  have memV : ∀ v : LocalMatrixSpace₂ w a b, IsIntegralMatrix₃ w ((A⁻¹).val * Matrix.of v) ↔ ψ v ∈ ExponentBox₃ w eV := fun v => by
    have e0 : IsIntegralMatrix₃ w ((A⁻¹).val * Matrix.of v) ↔ TT A⁻¹ 1 v ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) := by
      rw [mem_exponentBox_zero_iff_integral]; simp
    have := diagonal_action_mem_zero_box_iff (w := w) (mk' a i) 0 (ψ v)
    rw [SymplecticTransfer.tμ_zero] at this
    rw [e0, c3, compact_action_mem_zero_box_iff (inv_mem h₂) h₄, heckeElement_eq_cocharacter, this]
    simp [heV]
  have memU : ∀ u : LocalMatrixSpace₂ w a b, gB A B (Matrix.of u) ∈ InverseDoubleCosetSet w (a + b) (i + j) ↔ ψ u ∈ ExponentBox₃ w eU := fun u => by
    have d1 : IsIntegralMatrix₃ w ((A⁻¹).val * Matrix.of u * (B⁻¹).val) ↔ ψ u ∈ ExponentBox₃ w fun r s => mk' a i r + mk' b j s := by
      rw [← mem_exponentBox_zero_iff_integral, c1, compact_action_mem_zero_box_iff (inv_mem h₂) (inv_mem h₃), heckeElement_eq_cocharacter, heckeElement_eq_cocharacter, diagonal_action_mem_zero_box_iff]
    have d2 : IsIntegralMatrix₃ w ((scalarUniformizerMatrix w a).val * Matrix.of u) ↔ ψ u ∈ ExponentBox₃ w fun r s => 1 := by
      have e0 : IsIntegralMatrix₃ w ((scalarUniformizerMatrix w a).val * Matrix.of u) ↔ TT (scalarUniformizerMatrix w a) 1 u ∈ ExponentBox₃ w (fun _ _ => (0 : ℤ)) := by
        rw [mem_exponentBox_zero_iff_integral]; simp
      have := diagonal_action_mem_zero_box_iff (w := w) (fun _ : Fin a => 1) (0 : Fin b → ℤ) (ψ u)
      rw [SymplecticTransfer.tμ_zero] at this
      rw [e0, c2, compact_action_mem_zero_box_iff h₁ h₄, scalarUniformizerMatrix, this]
      simp
    rw [heU, ← mem_Bx_and_iff_mem_Bx_min, ← d1, ← d2]
    exact ⟨fun h => by obtain ⟨i', j', -, -, -, p, q⟩ := exists_of_block_mem_inverseDoubleCosetSet h; exact ⟨p, q⟩, fun h => block_mem_inverseDoubleCosetSet hA hB h.1 h.2⟩
  have hmp := TT_mp (inv_mem h₁) (inv_mem h₄)
  have mes : ∀ e : Fin a → Fin b → ℤ, nu w a b (ψ ⁻¹' ExponentBox₃ w e) = ENNReal.ofReal (qv w ^ ∑ r, ∑ s, e r s) := fun e => by
    rw [hmp.measure_preimage (measurableSet_Bx e).nullMeasurableSet, nu_box]
  have key : ∀ u u' : LocalMatrixSpace₂ w a b, gB A B (Matrix.of u') = gB A B (Matrix.of u) * gB 1 1 ((A⁻¹).val * Matrix.of (u' - u)) := fun u u' => by
    rw [blockTriangularGL_mul₂, mul_one, mul_one, Units.val_one, Matrix.mul_one, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    congr 1
    ext r s
    simp
  have hc := count (nu w a b) (ψ ⁻¹' ExponentBox₃ w eU) (ψ ⁻¹' ExponentBox₃ w eV) (ψ.continuous.measurable (measurableSet_Bx eV)) S
    (fun u => ((gB A B (Matrix.of u) : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)))
    (fun x hx => by
      obtain ⟨u, h1, h2⟩ := (hS x).1 hx
      exact ⟨u, (memU u).1 h1, h2.symm⟩)
    (fun u hu => (hS _).2 ⟨_, (memU u).2 hu, rfl⟩)
    (fun u hu u' => by
      have hK : (ψ (u' - u) ∈ ExponentBox₃ w eV) ↔ gB (1 : GLv (Fin a) w) (1 : GLv (Fin b) w) ((A⁻¹).val * Matrix.of (u' - u)) ∈ Kw w (a + b) := by
        rw [← memV, blockTriangularGL_mem_maximalCompact_iff₂]
        simp [one_mem]
      show _ ↔ ψ (u' - u) ∈ ExponentBox₃ w eV
      rw [hK]
      constructor
      · rintro ⟨-, h⟩
        have h2 := QuotientGroup.eq.1 h.symm
        rwa [key u u', inv_mul_cancel_left] at h2
      · intro h
        refine ⟨(memU u').1 ?_, ?_⟩
        · rw [key u u']
          simpa using Cc_K ((memU u).2 hu) (one_mem _) h
        · rw [eq_comm, QuotientGroup.eq, key u u', inv_mul_cancel_left]
          exact h)
  rw [mes, mes, sum_min_cocharacter_add_one hi hj, heV, sum_eV hi] at hc
  have q0 := SymplecticTransfer.residueCard_pos₃ w
  have h2 := congrArg ENNReal.toReal hc
  rw [ENNReal.toReal_ofReal (zpow_pos q0 _).le, ENNReal.toReal_mul, ENNReal.toReal_ofReal (zpow_pos q0 _).le,
    ENNReal.toReal_natCast, zpow_add₀ q0.ne', mul_comm] at h2
  exact (mul_right_cancel₀ (zpow_pos q0 _).ne' h2).symm
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
open UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
def BlockUnipotentIntegral (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) (g : GLv (Fin (a + b)) w) : ℂ :=
  ∫ n, f (gB x y (Matrix.of n) * g) ∂nu w a b
theorem unipotentIntegral_mul_maximalCompact {f : GLv (Fin (a + b)) w → ℂ} (hb : BiInv (Kw w (a + b)) f) (x : GLv (Fin a) w) (y : GLv (Fin b) w)
    (g : GLv (Fin (a + b)) w) {κ} (hκ : κ ∈ Kw w (a + b)) : BlockUnipotentIntegral f x y (g * κ) = BlockUnipotentIntegral f x y g := by
  simp only [BlockUnipotentIntegral, ← mul_assoc, (hb κ hκ _).2]
theorem int_B {B : GLv (Fin b) w} {j : ℕ} (hB : B ∈ InverseDoubleCosetSet w b j) (ρ : LocalMatrixSpace₂ w a b → ℂ) :
    ∫ n, ρ (TT 1 B n) ∂nu w a b = (qv w ^ (-((a : ℤ) * j)) : ℝ) • ∫ n, ρ n ∂nu w a b := by
  obtain ⟨hj, k₃, h₃, k₄, h₄, rfl⟩ := Cc_out hB
  have e : ∀ n : LocalMatrixSpace₂ w a b, TT 1 (k₃ * (tk w b j)⁻¹ * k₄) n = TT 1 k₄ (TT 1 (tk w b j)⁻¹ (TT 1 k₃ n)) := fun n => by
    rw [TT_comp, TT_comp]; simp [mul_assoc]
  simp only [e]
  rw [int_TT (one_mem _) h₃ fun n => ρ (TT 1 k₄ (TT 1 (tk w b j)⁻¹ n))]
  have h0 := int_T (w := w) (0 : Fin a → ℤ) (-mk' b j) fun n => ρ (TT 1 k₄ n)
  rw [SymplecticTransfer.tμ_zero, SymplecticTransfer.tμ_neg, ← heckeElement_eq_cocharacter] at h0
  rw [h0, int_TT (one_mem _) h₄ ρ]
  congr 2
  simp [sum_mk hj, Finset.sum_neg_distrib]
theorem Ph_gB_eq_mul_flat (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) {A : GLv (Fin a) w} {B : GLv (Fin b) w}
    (u : Matrix (Fin a) (Fin b) (Fv E w)) {j : ℕ} (hB : B ∈ InverseDoubleCosetSet w b j) :
    BlockUnipotentIntegral f x y (gB A B u) = ((qv w ^ (-((a : ℤ) * j)) : ℝ) : ℂ) * flat f (x * A) (y * B) := by
  set cv : LocalMatrixSpace₂ w a b := x.val * u with hcv
  have h := int_B (a := a) hB fun m => f (gB (x * A) (y * B) (Matrix.of (cv + m)))
  have e : ∀ n : LocalMatrixSpace₂ w a b, gB x y (Matrix.of n) * gB A B u =
      gB (x * A) (y * B) (Matrix.of (cv + TT 1 B n)) := fun n => by
    have t : TT 1 B n = Matrix.of n * B.val := by rw [TT_apply]; simp; rfl
    rw [blockTriangularGL_mul₂, t]
    rfl
  simp only [BlockUnipotentIntegral, e]
  rw [h, flat_eq, Complex.real_smul]
  congr 1
  exact integral_add_left_eq_self (fun m : LocalMatrixSpace₂ w a b => f (gB (x * A) (y * B) (Matrix.of m))) cv
theorem mem_inverseDoubleCoset_zero {k : GLv (Fin b) w} (h : k ∈ Kw w b) : k ∈ InverseDoubleCosetSet w b 0 := by
  have := Cc_K (inv_tk_mem_Cc (w := w) (N := b) (Nat.zero_le _)) h (one_mem _)
  have e : tk w b 0 = 1 := by
    rw [heckeElement_eq_cocharacter, show mk' b 0 = 0 by funext i; simp [mk'], SymplecticTransfer.tμ_zero]
  simpa [e] using this
theorem flat_K {f : GLv (Fin (a + b)) w → ℂ} (hb : BiInv (Kw w (a + b)) f) (x : GLv (Fin a) w) (y : GLv (Fin b) w)
    {k : GLv (Fin a) w} {k' : GLv (Fin b) w} (hk : k ∈ Kw w a) (hk' : k' ∈ Kw w b) : flat f (x * k) (y * k') = flat f x y := by
  have h := Ph_gB_eq_mul_flat f x y (A := k) 0 (mem_inverseDoubleCoset_zero hk')
  have h1 : gB k k' 0 ∈ Kw w (a + b) := blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨hk, hk', fun r s => by simp⟩
  have h2 := unipotentIntegral_mul_maximalCompact hb x y 1 h1
  rw [one_mul] at h2
  rw [h2] at h
  have h3 : BlockUnipotentIntegral f x y 1 = flat f x y := by simp [BlockUnipotentIntegral, flat_eq]
  rw [h3] at h
  simpa using h.symm
theorem blk_eqv {A A' : GLv (Fin a) w} {B B' : GLv (Fin b) w} {u u'} {m : GLv (Fin (a + b)) w} (hm : m ∈ Kw w (a + b))
    (e : gB A' B' u' = gB A B u * m) : ∃ κ₁ ∈ Kw w a, ∃ κ₂ ∈ Kw w b, A' = A * κ₁ ∧ B' = B * κ₂ := by
  have h : m = (gB A B u)⁻¹ * gB A' B' u' := by rw [e]; group
  rw [blockTriangularGL_inv₂, blockTriangularGL_mul₂] at h
  rw [h] at hm
  obtain ⟨h1, h2, -⟩ := blockTriangularGL_mem_maximalCompact_iff₂.1 hm
  exact ⟨_, h1, _, h2, by group, by group⟩
def pj (A : GLv (Fin a) w) (B : GLv (Fin b) w) : (GLv (Fin a) w ⧸ Kw w a) × (GLv (Fin b) w ⧸ Kw w b) := (A, B)
section fib
variable {f : GLv (Fin (a + b)) w → ℂ} (x : GLv (Fin a) w) (y : GLv (Fin b) w)
  (Ac : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin a) w) (Bc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin b) w)
  (uc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → Matrix (Fin a) (Fin b) (Fv E w))
  (κc : GLv (Fin (a + b)) w ⧸ Kw w (a + b) → GLv (Fin (a + b)) w)
theorem fib_sum (hb : BiInv (Kw w (a + b)) f) (hκ : ∀ c, κc c ∈ Kw w (a + b)) (hcc : ∀ c, c.out = gB (Ac c) (Bc c) (uc c) * κc c)
    {i j : ℕ} {α : GLv (Fin a) w ⧸ Kw w a} {β : GLv (Fin b) w ⧸ Kw w b} (hα : α.out ∈ InverseDoubleCosetSet w a i) (hβ : β.out ∈ InverseDoubleCosetSet w b j)
    (S : Finset (GLv (Fin (a + b)) w ⧸ Kw w (a + b))) (hS : ∀ c, c ∈ S ↔ c.out ∈ InverseDoubleCosetSet w (a + b) (i + j)) :
    ∑ c ∈ S with pj (Ac c) (Bc c) = (α, β), BlockUnipotentIntegral f x y c.out =
      ((qv w : ℂ) ^ (i * j))⁻¹ * flat f (x * α.out) (y * β.out) := by
  have ea : ∀ c, ((Ac c : GLv (Fin a) w) : GLv (Fin a) w ⧸ Kw w a) = α → ∃ κ₁ ∈ Kw w a, α.out = Ac c * κ₁ := fun c h => by
    obtain ⟨κ, hκ', e⟩ := out_mk (U := Kw w a) (Ac c)
    rw [h] at e; exact ⟨κ, hκ', e⟩
  have eb : ∀ c, ((Bc c : GLv (Fin b) w) : GLv (Fin b) w ⧸ Kw w b) = β → ∃ κ₁ ∈ Kw w b, β.out = Bc c * κ₁ := fun c h => by
    obtain ⟨κ, hκ', e⟩ := out_mk (U := Kw w b) (Bc c)
    rw [h] at e; exact ⟨κ, hκ', e⟩
  set F := S.filter fun c => pj (Ac c) (Bc c) = (α, β) with hFd
  have hF : ∀ c, c ∈ F ↔ ∃ u, gB α.out β.out u ∈ InverseDoubleCosetSet w (a + b) (i + j) ∧ c = ((gB α.out β.out u : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) := by
    intro c
    constructor
    · intro hc
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
      obtain ⟨κ₁, a₁, b₁⟩ := ea c (Prod.ext_iff.1 h2).1
      obtain ⟨κ₂, a₂, b₂⟩ := eb c (Prod.ext_iff.1 h2).2
      have e1 : gB (Ac c) (Bc c) (uc c) = gB α.out β.out (uc c * κ₂.val) * gB κ₁⁻¹ κ₂⁻¹ 0 := by
        have m1 : uc c * κ₂.val * (κ₂⁻¹).val = uc c := by rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
        rw [blockTriangularGL_mul₂, b₁, b₂, m1, mul_inv_cancel_right, mul_inv_cancel_right, Matrix.mul_zero, zero_add]
      have hm : gB κ₁⁻¹ κ₂⁻¹ 0 * κc c ∈ Kw w (a + b) := mul_mem (blockTriangularGL_mem_maximalCompact_iff₂.2 ⟨inv_mem a₁, inv_mem a₂, fun r s => by simp⟩) (hκ c)
      have e2 : c.out = gB α.out β.out (uc c * κ₂.val) * (gB κ₁⁻¹ κ₂⁻¹ 0 * κc c) := by
        rw [hcc, e1, mul_assoc]
      refine ⟨uc c * κ₂.val, ?_, ?_⟩
      · have := Cc_K ((hS c).1 h1) (one_mem _) (inv_mem hm)
        rwa [one_mul, e2, mul_inv_cancel_right] at this
      · have e5 : ((c.out : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) = c := Quotient.out_eq' c
        rw [e2, QuotientGroup.mk_mul_of_mem _ hm] at e5
        exact e5.symm
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨κ', a', b'⟩ := out_mk (U := Kw w (a + b)) (gB α.out β.out u)
      set c : GLv (Fin (a + b)) w ⧸ Kw w (a + b) := ((gB α.out β.out u : GLv (Fin (a + b)) w) : GLv (Fin (a + b)) w ⧸ Kw w (a + b)) with hcd
      refine Finset.mem_filter.2 ⟨(hS c).2 ?_, ?_⟩
      · rw [b']; simpa using Cc_K hu (one_mem _) a'
      · have e3 : gB (Ac c) (Bc c) (uc c) = gB α.out β.out u * (κ' * (κc c)⁻¹) := by
          rw [← mul_assoc, ← b', hcc c]; group
        obtain ⟨κ₁, a₁, κ₂, a₂, p, q⟩ := blk_eqv (mul_mem a' (inv_mem (hκ c))) e3
        refine Prod.ext ?_ ?_
        · show ((Ac c : GLv (Fin a) w) : GLv (Fin a) w ⧸ Kw w a) = α
          rw [p, QuotientGroup.mk_mul_of_mem _ a₁]; exact Quotient.out_eq' α
        · show ((Bc c : GLv (Fin b) w) : GLv (Fin b) w ⧸ Kw w b) = β
          rw [q, QuotientGroup.mk_mul_of_mem _ a₂]; exact Quotient.out_eq' β
  have hcard := fib_card hα hβ F hF
  have each : ∀ c ∈ F, BlockUnipotentIntegral f x y c.out = ((qv w ^ (-((a : ℤ) * j)) : ℝ) : ℂ) * flat f (x * α.out) (y * β.out) := by
    intro c hc
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    obtain ⟨κ₁, a₁, b₁⟩ := ea c (Prod.ext_iff.1 h2).1
    obtain ⟨κ₂, a₂, b₂⟩ := eb c (Prod.ext_iff.1 h2).2
    have hB : Bc c ∈ InverseDoubleCosetSet w b j := by
      have := Cc_K hβ (one_mem _) (inv_mem a₂)
      rwa [one_mul, b₂, mul_inv_cancel_right] at this
    rw [hcc c, unipotentIntegral_mul_maximalCompact hb _ _ _ (hκ c), Ph_gB_eq_mul_flat f x y _ hB, b₁, b₂, ← mul_assoc, ← mul_assoc, flat_K hb _ _ a₁ a₂]
  rw [Finset.sum_congr rfl each, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 1
  have hq : (qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  have h2 : (F.card : ℂ) = ((qv w ^ (((a : ℤ) - i) * j) : ℝ) : ℂ) := by
    rw [← hcard]; simp
  rw [h2, ← Complex.ofReal_mul, ← zpow_add₀ (SymplecticTransfer.residueCard_ne_zero₄ w), ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← zpow_natCast, ← zpow_neg]
  congr 2
  push_cast
  ring
end fib
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
open UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b : ℕ}
theorem Cc_uniq {N i j : ℕ} {c : GLv (Fin N) w} (h : c ∈ InverseDoubleCosetSet w N i) (h' : c ∈ InverseDoubleCosetSet w N j) : i = j :=
  pow_right_injective₀ (SymplecticTransfer.residueCard_pos₃ w) (SymplecticTransfer.one_lt_residueCard₇ w).ne' (h.2.2.symm.trans h'.2.2)
theorem flat_heckeOperator (ho : ∀ n, IsOpen (Kw w n : Set (GLv (Fin n) w))) (hc : ∀ n, IsCompact (Kw w n : Set (GLv (Fin n) w)))
    {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (Kw w (a + b)) f) {k : ℕ} (hk : k ≤ a + b)
    (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    flat (hL (tk w _ k) f) x y = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
      ((qv w : ℂ) ^ (p.1 * p.2))⁻¹ * hL (tk w a p.1) (fun x' => hL (tk w b p.2) (flat f x') y) x := by
  set S := (dc_finite_of_isOpen_of_isCompact (ho _) (hc _) (tk w (a + b) k)⁻¹).toFinset with hSd
  have hS : ∀ c, c ∈ S ↔ c.out ∈ InverseDoubleCosetSet w (a + b) k := fun c => by
    rw [hSd, Set.Finite.mem_toFinset, mem_doubleCoset_inv_iff hk]
  have e1 : flat (hL (tk w _ k) f) x y = ∑ c ∈ S, BlockUnipotentIntegral f x y c.out := by
    rw [flat_eq, heckeOperator_eq_sum (dc_finite_of_isOpen_of_isCompact (ho _) (hc _) (tk w (a + b) k)⁻¹)]
    simp only [BlockUnipotentIntegral]
    rw [integral_finset_sum]
    intro c _
    exact integrable_comp_blockTriangularGL (f := fun g => f (g * c.out)) ⟨hf.1.comp_continuous (continuous_mul_const _),
      hf.2.comp_homeomorph (Homeomorph.mulRight c.out)⟩ x y
  choose Ac Bc uc κc hκ hcc using fun c : GLv (Fin (a + b)) w ⧸ Kw w (a + b) => iwasawa_block_decomposition c.out
  set Sa : ℕ → Finset (GLv (Fin a) w ⧸ Kw w a) := fun i => (dc_finite_of_isOpen_of_isCompact (ho _) (hc _) (tk w a i)⁻¹).toFinset with hSa
  set Sb : ℕ → Finset (GLv (Fin b) w ⧸ Kw w b) := fun i => (dc_finite_of_isOpen_of_isCompact (ho _) (hc _) (tk w b i)⁻¹).toFinset with hSb
  have mA : ∀ i z, z ∈ Sa i → i ≤ a → z.out ∈ InverseDoubleCosetSet w a i := fun i z h hi => (mem_doubleCoset_inv_iff hi z).1 ((Set.Finite.mem_toFinset _).1 h)
  have mB : ∀ i z, z ∈ Sb i → i ≤ b → z.out ∈ InverseDoubleCosetSet w b i := fun i z h hi => (mem_doubleCoset_inv_iff hi z).1 ((Set.Finite.mem_toFinset _).1 h)
  set I := (Finset.range (a + 1) ×ˢ Finset.range (b + 1)).filter fun p => p.1 + p.2 = k with hI
  have mI : ∀ p, p ∈ I ↔ p.1 ≤ a ∧ p.2 ≤ b ∧ p.1 + p.2 = k := fun p => by
    simp only [hI, Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
  have hmaps : ∀ c ∈ S, pj (Ac c) (Bc c) ∈ I.biUnion fun p => Sa p.1 ×ˢ Sb p.2 := by
    intro c h
    have h1 := (hS c).1 h
    rw [hcc c] at h1
    have h2 := Cc_K h1 (one_mem _) (inv_mem (hκ c))
    rw [one_mul, mul_inv_cancel_right] at h2
    obtain ⟨i, j, hij, hA, hB, -, -⟩ := exists_of_block_mem_inverseDoubleCosetSet h2
    have hi := (Cc_out hA).1
    have hj := (Cc_out hB).1
    refine Finset.mem_biUnion.2 ⟨(i, j), (mI _).2 ⟨hi, hj, hij⟩, Finset.mem_product.2 ⟨?_, ?_⟩⟩
    · exact (Set.Finite.mem_toFinset _).2 ((mk_C hi).2 hA)
    · exact (Set.Finite.mem_toFinset _).2 ((mk_C hj).2 hB)
  have hdis : (I : Set (ℕ × ℕ)).PairwiseDisjoint fun p => Sa p.1 ×ˢ Sb p.2 := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.2 fun z h h' => hpq ?_
    obtain ⟨p1, p2, -⟩ := (mI p).1 hp
    obtain ⟨q1, q2, -⟩ := (mI q).1 hq
    obtain ⟨z1, z2⟩ := Finset.mem_product.1 h
    obtain ⟨z3, z4⟩ := Finset.mem_product.1 h'
    exact Prod.ext (Cc_uniq (mA _ _ z1 p1) (mA _ _ z3 q1)) (Cc_uniq (mB _ _ z2 p2) (mB _ _ z4 q2))
  rw [e1, ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_biUnion hdis]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨p1, p2, p3⟩ := (mI p).1 hp
  rw [Finset.sum_product, heckeOperator_eq_sum (dc_finite_of_isOpen_of_isCompact (ho _) (hc _) (tk w a p.1)⁻¹), Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [heckeOperator_eq_sum (dc_finite_of_isOpen_of_isCompact (ho _) (hc _) (tk w b p.2)⁻¹), Finset.mul_sum]
  refine Finset.sum_congr rfl fun β hβ => ?_
  exact fib_sum x y Ac Bc uc κc hb hκ hcc (mA _ _ hα p1) (mB _ _ hβ p2) S (fun c => by rw [p3]; exact hS c)
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
section
open scoped NumberField Matrix Topology Classical
open MeasureTheory Filter
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryTraceFormula.HeckeDoubleCosetSums
open UnitaryTraceFormula.UltrametricIntegralMatrices
open SymplecticTransfer (tμ qv unif IsIntegralMatrix₃)
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {a b N : ℕ}
theorem hinv {k : ℕ} (hk : k ≤ N) {φ : GLv (Fin N) w → ℂ} (hφ : ∀ x, ∀ κ ∈ Kw w N, φ (x * κ) = φ x) (x : GLv (Fin N) w) :
    hL (tk w N k)⁻¹ φ x = hL (tk w N (N - k)) (fun g => φ (scalarUniformizerMatrix w N * g)) x := by
  have h := sum_central (U := Kw w N) (tk w N (N - k))⁻¹ (scalarUniformizerMatrix w N) scalarUniformizer_comm (fun g => φ (x * g))
    (fun g κ hκ => by rw [← mul_assoc, hφ _ _ hκ])
  simp only [hL, inv_inv]
  rw [dc_tk_eq_dc_zz_mul_inv_tk hk, ← h]
  refine finsum_mem_congr rfl fun c _ => ?_
  rw [← mul_assoc, ← mul_assoc, scalarUniformizer_comm x]
theorem heckeOperator_const_mul₂ (ho : IsOpen (Kw w N : Set (GLv (Fin N) w))) (hc : IsCompact (Kw w N : Set (GLv (Fin N) w)))
    (t : GLv (Fin N) w) (z : ℂ) (φ : GLv (Fin N) w → ℂ) (x : GLv (Fin N) w) :
    hL t (fun g => z * φ g) x = z * hL t φ x := by
  rw [heckeOperator_eq_sum (dc_finite_of_isOpen_of_isCompact ho hc t⁻¹), heckeOperator_eq_sum (dc_finite_of_isOpen_of_isCompact ho hc t⁻¹), Finset.mul_sum]
theorem flat_z (f : GLv (Fin (a + b)) w → ℂ) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    flat (fun g => f (scalarUniformizerMatrix w (a + b) * g)) x y = ((qv w : ℂ) ^ (a * b)) * flat f (scalarUniformizerMatrix w a * x) (scalarUniformizerMatrix w b * y) := by
  have h := int_T (w := w) (fun _ : Fin a => (1 : ℤ)) (0 : Fin b → ℤ) fun n => f (gB (scalarUniformizerMatrix w a * x) (scalarUniformizerMatrix w b * y) (Matrix.of n))
  rw [SymplecticTransfer.tμ_zero] at h
  have e : ∀ n : LocalMatrixSpace₂ w a b, scalarUniformizerMatrix w (a + b) * gB x y (Matrix.of n) = gB (scalarUniformizerMatrix w a * x) (scalarUniformizerMatrix w b * y) (Matrix.of (TT (scalarUniformizerMatrix w a) 1 n)) := fun n => by
    have t : TT (scalarUniformizerMatrix w a) 1 n = (scalarUniformizerMatrix w a).val * Matrix.of n := by rw [TT_apply]; simp; rfl
    rw [scalarUniformizer_mul_block, t]
    rfl
  rw [flat_eq, flat_eq]
  simp only [e]
  have h' : ∫ n, f (gB (scalarUniformizerMatrix w a * x) (scalarUniformizerMatrix w b * y) (Matrix.of (TT (scalarUniformizerMatrix w a) 1 n))) ∂nu w a b = _ := h
  rw [h', Complex.real_smul]
  congr 1
  have : ∑ r : Fin a, ∑ s : Fin b, ((1 : ℤ) + (0 : Fin b → ℤ) s) = ((a * b : ℕ) : ℤ) := by simp
  rw [this, zpow_natCast]
  simp
theorem flat_mul_maximalCompact_right {f : GLv (Fin (a + b)) w → ℂ} (hb : BiInv (Kw w (a + b)) f) (X : GLv (Fin a) w) (g : GLv (Fin b) w) (κ)
    (hκ : κ ∈ Kw w b) : flat f X (g * κ) = flat f X g := by
  simpa using flat_K hb X g (one_mem _) hκ
theorem step_b (ho : ∀ n, IsOpen (Kw w n : Set (GLv (Fin n) w))) (hc : ∀ n, IsCompact (Kw w n : Set (GLv (Fin n) w)))
    {f : GLv (Fin (a + b)) w → ℂ} (hb : BiInv (Kw w (a + b)) f) {j : ℕ} (hj : j ≤ b) (X : GLv (Fin a) w) (y : GLv (Fin b) w) :
    hL (tk w b (b - j)) (flat (fun g => f (scalarUniformizerMatrix w (a + b) * g)) X) y =
      (qv w : ℂ) ^ (a * b) * hL (tk w b j)⁻¹ (flat f (scalarUniformizerMatrix w a * X)) y := by
  have e : flat (fun g => f (scalarUniformizerMatrix w (a + b) * g)) X = fun g => (qv w : ℂ) ^ (a * b) * flat f (scalarUniformizerMatrix w a * X) (scalarUniformizerMatrix w b * g) :=
    funext (flat_z f X)
  rw [e, heckeOperator_const_mul₂ (ho _) (hc _), hinv hj (fun g κ hκ => flat_mul_maximalCompact_right hb _ g κ hκ)]
theorem step_a (ho : ∀ n, IsOpen (Kw w n : Set (GLv (Fin n) w))) (hc : ∀ n, IsCompact (Kw w n : Set (GLv (Fin n) w)))
    {f : GLv (Fin (a + b)) w → ℂ} (hb : BiInv (Kw w (a + b)) f) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    hL (tk w a (a - i)) (fun x' => hL (tk w b (b - j)) (flat (fun g => f (scalarUniformizerMatrix w (a + b) * g)) x') y) x =
      (qv w : ℂ) ^ (a * b) * hL (tk w a i)⁻¹ (fun x' => hL (tk w b j)⁻¹ (flat f x') y) x := by
  have e : (fun x' => hL (tk w b (b - j)) (flat (fun g => f (scalarUniformizerMatrix w (a + b) * g)) x') y) =
      fun x' => (qv w : ℂ) ^ (a * b) * hL (tk w b j)⁻¹ (flat f (scalarUniformizerMatrix w a * x')) y := funext fun x' => step_b ho hc hb hj x' y
  rw [e, heckeOperator_const_mul₂ (ho _) (hc _), hinv hi (φ := fun x' => hL (tk w b j)⁻¹ (flat f x') y)]
  intro g κ hκ
  refine finsum_mem_congr rfl fun c _ => ?_
  simpa using flat_K hb g (y * c.out) hκ (one_mem _)
theorem term_eq (ho : ∀ n, IsOpen (Kw w n : Set (GLv (Fin n) w))) (hc : ∀ n, IsCompact (Kw w n : Set (GLv (Fin n) w)))
    {f : GLv (Fin (a + b)) w → ℂ} (hb : BiInv (Kw w (a + b)) f) (x : GLv (Fin a) w) (y : GLv (Fin b) w) {i j : ℕ} (hi : i ≤ a) (hj : j ≤ b) :
    ((qv w : ℂ) ^ ((a - i) * (b - j)))⁻¹ * hL (tk w a (a - i)) (fun x' => hL (tk w b (b - j)) (flat (fun g => f (scalarUniformizerMatrix w (a + b) * g)) x') y) x =
      (qv w : ℂ) ^ (i * (b - j) + j * a) * hL (tk w a i)⁻¹ (fun x' => hL (tk w b j)⁻¹ (flat f x') y) x := by
  rw [step_a ho hc hb hi hj, ← mul_assoc]
  congr 1
  have hq : (qv w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SymplecticTransfer.residueCard_ne_zero₄ w)
  have e : a * b = (a - i) * (b - j) + (i * (b - j) + j * a) := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hj
    simp only [Nat.add_sub_cancel_left]
    ring
  rw [e, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hq)]
theorem flat_hLi (ho : ∀ n, IsOpen (Kw w n : Set (GLv (Fin n) w))) (hc : ∀ n, IsCompact (Kw w n : Set (GLv (Fin n) w)))
    {f : GLv (Fin (a + b)) w → ℂ} (hf : IsLocallyConstantCompactSupport₂ f) (hb : BiInv (Kw w (a + b)) f) {k : ℕ} (hk : k ≤ a + b)
    (x : GLv (Fin a) w) (y : GLv (Fin b) w) :
    flat (hL (tk w _ k)⁻¹ f) x y = ∑ p ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) with p.1 + p.2 = k,
      (qv w : ℂ) ^ (p.1 * (b - p.2) + p.2 * a) * hL (tk w a p.1)⁻¹ (fun x' => hL (tk w b p.2)⁻¹ (flat f x') y) x := by
  set fz : GLv (Fin (a + b)) w → ℂ := fun g => f (scalarUniformizerMatrix w (a + b) * g) with hfz
  have l1 : IsLocallyConstantCompactSupport₂ fz := ⟨hf.1.comp_continuous (continuous_const_mul _), hf.2.comp_homeomorph (Homeomorph.mulLeft _)⟩
  have l2 : BiInv (Kw w (a + b)) fz := fun κ hκ g => by
    refine ⟨?_, ?_⟩
    · simp only [hfz]; rw [← mul_assoc, scalarUniformizer_comm κ, mul_assoc, (hb κ hκ _).1]
    · simp only [hfz]; rw [← mul_assoc, (hb κ hκ _).2]
  have e0 : hL (tk w (a + b) k)⁻¹ f = hL (tk w (a + b) (a + b - k)) fz :=
    funext (hinv hk fun g κ hκ => (hb κ hκ g).2)
  rw [e0, flat_heckeOperator ho hc l1 l2 (Nat.sub_le _ _)]
  refine Finset.sum_nbij' (fun p => (a - p.1, b - p.2)) (fun p => (a - p.1, b - p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
    omega
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Prod.ext (by simp; omega) (by simp; omega)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    exact Prod.ext (by simp; omega) (by simp; omega)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    have h := term_eq ho hc hb x y (i := a - p.1) (j := b - p.2) (Nat.sub_le _ _) (Nat.sub_le _ _)
    rw [Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)] at h
    dsimp only
    rw [Nat.sub_sub_self (by omega)]
    exact h
end UnitaryTraceFormula.HeckeDoubleCosetSums
end
end
