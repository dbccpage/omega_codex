import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.NewformZetaIntegrals.Degree

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Polynomial

noncomputable section
namespace GeneralLinearForms.Newforms
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open GeneralLinearForms.GodementJacquet (Mx TsF)
open GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.LocalLevelBound (IsFixedByLastRowCongruence Row IR TruncatedCornerCharacter)
open GeneralLinearForms.SpinorDefinitions (kv od TranslatedInnerProduct)
namespace Least
variable {k : Type} [Field k] [NumberField k] {m : ℕ} {v : Pl k}
open NewformFunctionalEquation NewformZetaDegree

theorem vec_le {κ : GL (Fin (m + 1)) (kv v)} (hκ : κ ∈ KO v (m + 1)) (w : Fin (m + 1) → kv v) : ‖w ᵥ* κ.val‖ ≤ ‖w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun b => (LocalLevelDrop.mul_le (adelic_analysis_basis_statement k) (of fun _ => w) κ.val 0 b (norm_nonneg w) zero_le_one
    (norm_le_pi_norm w) fun i => (LocalLevelDrop.norm_entries_le_one_of_mem_integralGL₂ (adelic_analysis_basis_statement k) hκ i b).1).trans_eq (mul_one _)

theorem vec_eq {κ : GL (Fin (m + 1)) (kv v)} (hκ : κ ∈ KO v (m + 1)) (w : Fin (m + 1) → kv v) : ‖w ᵥ* κ.val‖ = ‖w‖ :=
  (vec_le hκ w).antisymm (by have := vec_le (inv_mem hκ) (w ᵥ* κ.val); rwa [vecMul_vecMul, Units.mul_inv, vecMul_one] at this)

theorem Psi_mul {κ : GL (Fin (m + 1)) (kv v)} (hκ : κ ∈ KO v (m + 1)) {t : kv v} {r r' : Fin (m + 1) → kv v} (h : ‖r' ᵥ* κ.val - r‖ ≤ ‖t‖) (x) :
    Psi v t r (of.symm (of x * κ.val)) = Psi v t r' x := by
  have := LocalLevelDrop.ul (v := v) (adelic_analysis_basis_statement k)
  have e : ∀ a, of.symm (of x * κ.val) a = x a ᵥ* κ.val := fun _ => rfl
  refine if_congr (and_congr ?_ ?_) rfl rfl
  · rw [pi_norm_le_iff_of_nonneg zero_le_one, pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [e, vec_eq hκ]
  · rw [e, ← vec_eq hκ (x _ - r'), sub_vecMul]
    simp only [← dist_eq_norm] at h ⊢
    exact ⟨fun h' => (IsUltrametricDist.dist_triangle_max _ r _).trans (max_le h' ((dist_comm _ _).trans_le h)), fun h' => (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le h' h)⟩

theorem row_iff (t : kv v) (x : Mx (m + 1) (kv v)) : Row v t x ↔ ‖x (Fin.last m) - Pi.single (Fin.last m) 1‖ ≤ ‖t‖ := by
  simp only [Row, pi_norm_le_iff_of_nonneg (norm_nonneg t), Pi.sub_apply, Pi.single_apply]

theorem IR_eq_Psi_single (t : kv v) : IR v t = Psi v t (Pi.single (Fin.last m) 1) := funext fun x => by simp only [IR, Psi, row_iff]

theorem prim {r : Fin (m + 1) → kv v} (h : ‖r‖ = 1) : ∃ κ ∈ KO v (m + 1), r ᵥ* κ⁻¹.val = Pi.single (Fin.last m) 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ‖r i‖ = 1 := by
    by_contra! hn
    exact ((pi_norm_lt_iff one_pos).2 fun i => lt_of_le_of_ne (h ▸ norm_le_pi_norm r i) (hn i)).ne h
  obtain ⟨κ, hκ, e⟩ := LocalLevelDrop.prim (adelic_analysis_basis_statement k) r (fun a => h ▸ norm_le_pi_norm r a) i hi
  refine ⟨⟨κ.valᵀ, κ.invᵀ, by rw [← transpose_mul, κ.inv_val, transpose_one], by rw [← transpose_mul, κ.val_inv, transpose_one]⟩,
    LocalIwasawaDecomposition.mem_integralGL_iff₅.2 fun a b => LocalIwasawaDecomposition.mem_integralGL_iff₅.1 hκ b a, funext fun b => ?_⟩
  have := congrFun₂ κ.inv_val b (Fin.last m)
  rw [mul_apply, one_apply] at this
  rw [Pi.single_apply, ← this]
  show ∑ a, r a * κ.inv b a = _
  simp only [e, mul_comm]

theorem row {r : Fin (m + 1) → kv v} (h : ‖r‖ < 1) : ∃ κ ∈ KO v (m + 1), ∃ s : kv v, ‖s‖ < 1 ∧ r ᵥ* κ⁻¹.val = s • Pi.single (Fin.last m) 1 := by
  obtain ⟨i, hi⟩ : ∃ i, ‖r i‖ = ‖r‖ := by
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖r i‖
    exact ⟨i, (norm_le_pi_norm r i).antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hi)⟩
  by_cases h0 : r = 0
  · exact ⟨1, one_mem _, 0, by simp, by simp [h0]⟩
  have n0 : r i ≠ 0 := norm_ne_zero_iff.1 (hi ▸ norm_ne_zero_iff.2 h0)
  obtain ⟨κ, hκ, e⟩ := prim (r := (r i)⁻¹ • r) (by rw [norm_smul, norm_inv, hi, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)])
  exact ⟨κ, hκ, r i, hi ▸ h, by rw [← e, smul_vecMul, smul_inv_smul₀ n0]⟩

variable [AdeleTopologyProperties k] {F : CuspEigenformOfRank k m} (L : Loc F v)

theorem small (B : L.Base) {s : kv v} (h : ‖s‖ < 1) : ‖s‖ ≤ ‖L.ϖ.val‖ := by
  by_cases h0 : s = 0
  · simp [h0]
  have e : ‖s‖ = _ := ((s_LocalSphericalIntegrals_localHaarMeasureProperties k v).2.2.2.1 (Units.mk0 s h0)).2.1
  have p := B.pow 1
  rw [pow_one, pow_one, ← _root_.zpow_neg_one] at p
  rw [e, zpow_lt_one_iff_right₀ B.q1] at h
  rw [e, p, zpow_le_zpow_iff_right₀ B.q1]; omega

theorem Y_add (B : L.Base) (O : L.Ops) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) (X : ℂ) {ι : Type} (s : Finset ι) (b : ι → ℂ) (φ : ι → _) (h : ∀ i, F.V (φ i)) :
    L.Y Ψ X (∑ i ∈ s, b i • φ i) = ∑ i ∈ s, b i • L.Y Ψ X (φ i) := by
  obtain ⟨U, -, hU⟩ := B.sub
  induction s using Finset.induction_on with
  | empty => simpa using (O.linY _ hΨ _ hΨ 0 0 X 1 (.inl rfl) (.inl rfl)).2.2
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, (O.linY _ hΨ _ hΨ _ _ X _ (h i) ((hU _).1 (U.sum_mem fun i _ => U.smul_mem _ ((hU _).2 (h i))))).2.2, ih]

theorem Y_e (O : L.Ops) (l) {Ψ} (hΨ : Ψ ∈ TsF (kv v) (m + 1)) (h : ∀ κ ∈ KO v (m + 1), Row v (L.ϖ.val ^ l) κ.val → ∀ x, Ψ (of.symm (of x * κ.val)) = Ψ x)
    (X) {φ} (hφ : F.V φ) : L.Y Ψ X φ = L.Y Ψ X (L.e l φ) := by
  have : ∀ r, LocalMatrixIntegral L.μ (finitePlaceEmbedding v) (restrictToDetValuation r Ψ) φ = LocalMatrixIntegral L.μ (finitePlaceEmbedding v) (restrictToDetValuation r Ψ) (L.e l φ) := fun r => O.right l Ψ hΨ h r φ hφ
  simp only [Loc.Y, TA, ← this]

theorem Y_R (O : L.Ops) {t : kv v} (ht : t ≠ 0) {κ} (hκ : κ ∈ KO v (m + 1)) (r) {X : ℂ} (hX : X ≠ 0) {φ} (hφ : F.V φ) :
    L.Y (Psi v t r) X φ = L.Y (Psi v t (r ᵥ* κ⁻¹.val)) X (R v κ φ) := by
  have := (O.moveY _ (Psi_mem_testFunctions ht (r ᵥ* κ⁻¹.val)) φ hφ X hX κ).2.2
  rwa [funext (Psi_mul (inv_mem hκ) (r' := r) (by simp)), show od κ.val.det = 0 from LocalSphericalSections.order_det_eq_zero_of_mem_integralGL κ hκ, zpow_zero, one_smul] at this

theorem e_mem (B : L.Base) (O : L.Ops) (l) {E} (hE : F.Stable v E) {φ} (hφ : φ ∈ E) : L.e l φ ∈ E :=
  E.smul_mem _ (B.spanLeOfStable E hE φ hφ (O.lin _ (O.ft l).1 _ (O.ft l).1 φ φ 0 0 (hE φ hφ).1 (hE φ hφ).1).1)

theorem factor (B : L.Base) (O : L.Ops) {l} {E} (hE : F.Stable v E) (h0 : ∀ l' < l, ∀ φ ∈ E, Fix v l' φ → φ = 0) {r} (hr : ‖r‖ ≤ 1) {φ} (hφ : φ ∈ E) :
    ∃ ψ ∈ E, Fix v l ψ ∧ ∀ X ≠ 0, L.Y (Psi v (L.ϖ.val ^ l) r) X φ = L.Y (L.LevelIndicator₂ l) X ψ := by
  have := LocalLevelDrop.ul (v := v) (adelic_analysis_basis_statement k)
  have t0 := pow_ne_zero l L.ϖ.ne_zero
  have I : ∀ X, ∀ φ ∈ E, L.Y (L.LevelIndicator₂ l) X φ = L.Y (L.LevelIndicator₂ l) X (L.e l φ) := fun X φ hφ => Y_e L O l (O.ft l).1 (fun κ hκ h x => by
    rw [Loc.LevelIndicator₂, IR_eq_Psi_single]; exact Psi_mul hκ (by rw [single_one_vecMul]; exact (row_iff _ _).1 h) x) X (hE φ hφ).1
  rcases hr.eq_or_lt with h1 | h1
  · obtain ⟨κ, hκ, e⟩ := prim h1
    have a := (hE φ hφ).2 κ
    exact ⟨_, e_mem L B O l hE a, (O.proj l _).1, fun X hX => by rw [Y_R L O t0 hκ r hX (hE φ hφ).1, e, ← IR_eq_Psi_single]; exact I X _ a⟩
  rcases l with _ | l
  · refine ⟨_, e_mem L B O 0 hE hφ, (O.proj 0 _).1, fun X _ => .trans (congrArg (L.Y · X φ) (funext fun x => ?_)) (I X φ hφ)⟩
    rw [Loc.LevelIndicator₂, IR_eq_Psi_single, ← Psi_mul (one_mem _) (r' := r) (r := Pi.single (Fin.last m) 1)]
    · simp
    · rw [sub_eq_add_neg]; refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      simp [hr, Pi.norm_single]
  · obtain ⟨κ, hκ, s, hs, e⟩ := row h1
    have a := (hE φ hφ).2 κ
    have z := fun Ψ hΨ X => Y_add L B O (Ψ := Ψ) hΨ X (∅ : Finset Unit) 0 0 fun _ => .inl rfl
    simp only [Finset.sum_empty] at z
    refine ⟨0, E.zero_mem, fun _ _ _ _ _ _ => rfl, fun X hX => ?_⟩
    rw [Y_R L O t0 hκ r hX (hE φ hφ).1, e, Y_e L O l (Psi_mem_testFunctions t0 _) (fun κ hκ h x => Psi_mul hκ ?_ x) X (hE _ a).1,
      h0 l l.lt_succ_self _ (e_mem L B O l hE a) (O.proj l _).1, z _ (Psi_mem_testFunctions t0 _), z _ (O.ft _).1]
    rw [smul_vecMul, single_one_vecMul, ← smul_sub, norm_smul, pow_succ', norm_mul]
    exact mul_le_mul (small L B hs) ((row_iff _ _).1 h) (norm_nonneg _) (norm_nonneg _)

end Least
end GeneralLinearForms.Newforms
