import Gln.Functoriality.SmallRank.LFunctions.UnitaryNonvanishing.MellinArgument
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.Northcott
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom)
theorem card_rows (m k : ℕ) : Fintype.card {i : Fin m // k ≤ i.1} = m - k := by
  rw [Fintype.card_subtype, ← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
  congr 1; ext x
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply, Finset.mem_Ico]
  exact ⟨fun ⟨a, h, e⟩ => e ▸ ⟨h, a.2⟩, fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩
section ring
variable {R R' : Type} [CommRing R] [CommRing R'] {m : ℕ}
theorem bottomMinor_map (f : R →+* R') (a : Matrix (Fin m) (Fin m) R) (k s) : lowerRowsMinor (a.map f) k s = f (lowerRowsMinor a k s) := by
  rw [lowerRowsMinor, lowerRowsMinor, RingHom.map_det]; rfl
theorem bottomMinor_mul (a h : Matrix (Fin m) (Fin m) R) (k s) :
    lowerRowsMinor (a * h) k s = ∑ t : {i : Fin m // k ≤ i.1} → Fin m, (∏ j, h (t j) (s j)) * lowerRowsMinor a k t := by
  rw [lowerRowsMinor, CellEstimates.d_rows_mul, CellEstimates.d_det_mul_sum]; rfl
theorem minor_eq_one_of_le (a : Matrix (Fin m) (Fin m) R) {k : ℕ} (hk : m ≤ k) (s) : lowerRowsMinor a k s = 1 := by
  haveI : IsEmpty {i : Fin m // k ≤ i.1} := ⟨fun i => by have := i.1.2; have := i.2; omega⟩
  exact det_isEmpty
theorem bottomMinor_triangular_mul (ν a : Matrix (Fin m) (Fin m) R) (k : ℕ) (h : ∀ i j : Fin m, k ≤ i.1 → j < i → ν i j = 0) (s) :
    lowerRowsMinor (ν * a) k s = (∏ i : {i : Fin m // k ≤ i.1}, ν i.1 i.1) * lowerRowsMinor a k s := by
  have e : (rowsFrom (ν * a) k).submatrix id s =
      ν.submatrix (Subtype.val : {i : Fin m // k ≤ i.1} → _) Subtype.val * (rowsFrom a k).submatrix id s := by
    ext i j
    simp only [rowsFrom, submatrix_apply, id, mul_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun i : Fin m => k ≤ i.1) (by simp) (fun l => ν i.1 l * a l (s j))]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_).symm
    rw [h i.1 l i.2 (by have := i.2; simp at hl; exact Fin.lt_def.2 (by omega)), zero_mul]
  rw [lowerRowsMinor, e, det_mul, det_of_isUpperTriangular fun i j hij => h i.1 j.1 i.2 hij]; rfl
theorem bottomMinor_unitriangular_mul {ν : GL (Fin m) R} (h : SymplecticTransfer.UniT ν) (a : Matrix (Fin m) (Fin m) R) (k s) :
    lowerRowsMinor (ν.val * a) k s = lowerRowsMinor a k s := by
  rw [bottomMinor_triangular_mul _ _ _ fun i j _ hij => by rw [h i j hij.le, one_apply_ne hij.ne']]
  simp [h _ _ le_rfl]
end ring
section normed
variable {R : Type} [NormedCommRing R] {m : ℕ}
theorem minorSup_nonneg (a : Matrix (Fin m) (Fin m) R) (k : ℕ) : 0 ≤ rh a k := norm_nonneg _
theorem norm_minor_le_minorSup (a : Matrix (Fin m) (Fin m) R) (k s) : ‖lowerRowsMinor a k s‖ ≤ rh a k := norm_le_pi_norm (lowerRowsMinor a k) s
theorem minorNorm_le {a : Matrix (Fin m) (Fin m) R} {k : ℕ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ s, ‖lowerRowsMinor a k s‖ ≤ B) : rh a k ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h
theorem minorSup_unipotent_mul {ν : GL (Fin m) R} (h : SymplecticTransfer.UniT ν) (a : Matrix (Fin m) (Fin m) R) (k : ℕ) :
    rh (ν.val * a) k = rh a k := by
  rw [rh, rh, funext (bottomMinor_unitriangular_mul h a k)]
end normed
section field
variable {R : Type} [NormedField R] {m : ℕ}
theorem minorSup_pos_of_det_ne_zero {a : Matrix (Fin m) (Fin m) R} (ha : a.det ≠ 0) (k : ℕ) : 0 < rh a k := by
  obtain ⟨s, hs⟩ := CellEstimates.d_exists_minor a ha k
  exact (norm_pos_iff.2 hs).trans_le (norm_minor_le_minorSup a k s)
theorem minorSup_eq_one_of_le (a : Matrix (Fin m) (Fin m) R) {k : ℕ} (hk : m ≤ k) : rh a k = 1 := by
  haveI : IsEmpty {i : Fin m // k ≤ i.1} := ⟨fun i => by have := i.1.2; have := i.2; omega⟩
  rw [rh, funext (minor_eq_one_of_le a hk), pi_norm_const, norm_one]
theorem term_le (a : Matrix (Fin m) (Fin m) R) {h : Matrix (Fin m) (Fin m) R} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ i j, ‖h i j‖ ≤ B) (k : ℕ) (s t : {i : Fin m // k ≤ i.1} → Fin m) :
    ‖(∏ j, h (t j) (s j)) * lowerRowsMinor a k t‖ ≤ rh a k * B ^ (m - k) := by
  rw [norm_mul, mul_comm, norm_prod, ← card_rows, ← Finset.card_univ, ← Finset.prod_const]
  exact mul_le_mul (norm_minor_le_minorSup a k t) (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => hh _ _)
    (by positivity) (minorSup_nonneg _ _)
theorem minorSup_mul_le (a : Matrix (Fin m) (Fin m) R) {h : Matrix (Fin m) (Fin m) R} {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ i j, ‖h i j‖ ≤ B) (k : ℕ) : rh (a * h) k ≤ (m : ℝ) ^ (m - k) * rh a k * B ^ (m - k) := by
  have := minorSup_nonneg a k
  refine minorNorm_le (by positivity) fun s => ?_
  rw [bottomMinor_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun t _ => term_le a hB hh k s t).trans_eq ?_)
  rw [Finset.card_univ, Fintype.card_fun, card_rows, nsmul_eq_mul]; simp [mul_assoc]
theorem minorSup_mul_le_of_ultrametric [IsUltrametricDist R] (a : Matrix (Fin m) (Fin m) R) {h : Matrix (Fin m) (Fin m) R} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ i j, ‖h i j‖ ≤ B) (k : ℕ) : rh (a * h) k ≤ rh a k * B ^ (m - k) := by
  have := minorSup_nonneg a k
  refine minorNorm_le (by positivity) fun s => ?_
  rw [bottomMinor_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => term_le a hB hh k s t
theorem minorSup_mul_integral_unit [IsUltrametricDist R] (a : Matrix (Fin m) (Fin m) R) {h h' : Matrix (Fin m) (Fin m) R}
    (e : h * h' = 1) (hh : ∀ i j, ‖h i j‖ ≤ 1) (hh' : ∀ i j, ‖h' i j‖ ≤ 1) (k : ℕ) : rh (a * h) k = rh a k := by
  refine le_antisymm (by simpa using minorSup_mul_le_of_ultrametric a zero_le_one hh k) ?_
  simpa [Matrix.mul_assoc, e] using minorSup_mul_le_of_ultrametric (a * h) zero_le_one hh' k
theorem minorSup_triangular_mul (ν a : Matrix (Fin m) (Fin m) R) (k : ℕ) (h : ∀ i j : Fin m, k ≤ i.1 → j < i → ν i j = 0) :
    rh (ν * a) k = (∏ i : {i : Fin m // k ≤ i.1}, ‖ν i.1 i.1‖) * rh a k := by
  rw [rh, rh, ← norm_prod, ← norm_smul]; congr 1; funext s; exact bottomMinor_triangular_mul ν a k h s
theorem one_le_max_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 1 ≤ max (x / y) (y / x) := by
  rcases le_total x y with h | h
  · exact le_max_of_le_right ((one_le_div hx).2 h)
  · exact le_max_of_le_left ((one_le_div hy).2 h)
theorem one_le_tau {n : ℕ} {a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R} (ha : a.det ≠ 0) : 1 ≤ tau n a :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun _ _ => one_le_max_div (minorSup_pos_of_det_ne_zero ha _) (minorSup_pos_of_det_ne_zero ha _)
end field
variable {K : Type} [Field K] [NumberField K]
theorem hasFiniteMulSupport_norm_toCompletion {x : K} (hx : x ≠ 0) : Function.HasFiniteMulSupport fun v : Pl K => ‖toV v x‖ := by
  simpa only [norm_toV_eq_absv] using CellEstimates.absValue_hasFiniteMulSupport hx
theorem hasFiniteMulSupport_minorNorm {m : ℕ} {a : Matrix (Fin m) (Fin m) K} (ha : a.det ≠ 0) (k : ℕ) :
    Function.HasFiniteMulSupport fun v : Pl K => rh (a.map (toV v)) k := by
  obtain ⟨s, hs⟩ := CellEstimates.d_exists_minor a ha k
  have : ∀ t, {v : Pl K | ¬‖toV v (lowerRowsMinor a k t)‖ ≤ 1}.Finite := fun t => by
    by_cases h : lowerRowsMinor a k t = 0
    · simp [h]
    · exact (hasFiniteMulSupport_norm_toCompletion h).subset fun v hv e => hv e.le
  refine ((Set.finite_iUnion this).union (hasFiniteMulSupport_norm_toCompletion (x := lowerRowsMinor a k s) hs)).subset fun v hv => ?_
  by_contra e
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists, not_not, Function.mem_mulSupport,
    ne_eq] at e
  exact hv (le_antisymm (minorNorm_le zero_le_one fun t => by rw [bottomMinor_map]; exact e.1 t)
    (by rw [← e.2, ← bottomMinor_map]; exact norm_minor_le_minorSup _ _ _))
theorem fin_sub (S : Finset (Pl K)) {f : Pl K → ℝ} (h : Function.HasFiniteMulSupport f) :
    Function.HasFiniteMulSupport fun v : SymplecticTransfer.Pf K S => f v.1 := h.preimage Subtype.val_injective.injOn
theorem fp_split (S : Finset (Pl K)) {f : Pl K → ℝ} (h : Function.HasFiniteMulSupport f) :
    ∏ᶠ v, f v = (∏ v ∈ S, f v) * ∏ᶠ v : SymplecticTransfer.Pf K S, f v.1 := by
  rw [finprod_subtype_eq_finprod_cond, ← finprod_mem_coe_finset, ← finprod_mem_univ, ← Set.union_compl_self (S : Set (Pl K)),
    finprod_mem_union' disjoint_compl_right
      (h.inter_of_right _) (h.inter_of_right _)]
  rfl
theorem fp_empty (f : Pl K → ℝ) : ∏ᶠ v : SymplecticTransfer.Pf K ∅, f v.1 = ∏ᶠ v, f v := by
  rw [finprod_subtype_eq_finprod_cond]; simp
theorem fp_le {ι : Type} {f g : ι → ℝ} (hg : Function.HasFiniteMulSupport g) (h1 : ∀ v, 1 ≤ f v) (h : ∀ v, f v ≤ g v) :
    ∏ᶠ v, f v ≤ ∏ᶠ v, g v :=
  finprod_le_finprod₀ (hg.subset fun v hv e => hv (le_antisymm (e ▸ h v) (h1 v))) (fun v => zero_le_one.trans (h1 v)) hg h
theorem fp_pos {ι : Type} {f : ι → ℝ} (h : ∀ v, 0 < f v) : 0 < ∏ᶠ v, f v :=
  finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) h
theorem one_le_fp {ι : Type} {f : ι → ℝ} (h : ∀ v, 1 ≤ f v) : 1 ≤ ∏ᶠ v, f v :=
  finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) h
theorem det_map_ne {A R : Type} [CommRing A] [Field R] {m : ℕ} (g : GL (Fin m) A) (f : A →+* R) : (g.val.map f).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).map f).ne_zero
variable [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
theorem mv_det (v : Pl K) (γ : RationalUnitaryGroup K n) : (mv v γ).det ≠ 0 := det_map_ne _ _
theorem minorSup_mv_hasFiniteMulSupport (γ : RationalUnitaryGroup K n) (k : ℕ) : Function.HasFiniteMulSupport fun v : Pl K => rh (mv v γ) k :=
  hasFiniteMulSupport_minorNorm (det_map_ne γ.1 (RingHom.id K)) k
theorem finitePlaceProduct_pos (γ : RationalUnitaryGroup K n) : 0 < FiniteMinorNormProduct S γ := fp_pos (f := fun v : SymplecticTransfer.Pf K S => rh (mv v.1 γ) (n + 1)) fun v => minorSup_pos_of_det_ne_zero (mv_det v.1 γ) _
variable (𝒢 : SemilocalUnitaryGroup S n)
theorem SemilocalUnitaryGroup.complexComponent_det_ne_zero (g : 𝒢.G) (w) : (𝒢.mC g w).det ≠ 0 := det_map_ne _ _
theorem SemilocalUnitaryGroup.det_mS_ne_zero (g : 𝒢.G) (v) : (𝒢.mS g v).det ≠ 0 := det_map_ne _ _
theorem SemilocalUnitaryGroup.complexComponent_mul (g h : 𝒢.G) (w) : 𝒢.mC (g * h) w = 𝒢.mC g w * 𝒢.mC h w := by
  simp [SemilocalUnitaryGroup.mC, Matrix.map_mul]
theorem SemilocalUnitaryGroup.finiteComponent_mul (g h : 𝒢.G) (v) : 𝒢.mS (g * h) v = 𝒢.mS g v * 𝒢.mS h v := by
  simp [SemilocalUnitaryGroup.mS, Matrix.map_mul]
theorem SemilocalUnitaryGroup.mS_rho_eq_mv (γ : RationalUnitaryGroup K n) {v : Pl K} (hv : v ∈ S) : 𝒢.mS (𝒢.ρ γ) v = mv v γ :=
  Matrix.ext fun a b => (𝒢.j_ρ γ a b).2 v hv
theorem SemilocalUnitaryGroup.complexComponent_rational (γ : RationalUnitaryGroup K n) (w) : 𝒢.mC (𝒢.ρ γ) w = (mq γ).map ((eC w).comp (φK K)) :=
  Matrix.ext fun a b => congrArg (fun x : ArchimedeanCompletionProduct K => x.2 w) (𝒢.j_ρ γ a b).1
theorem SemilocalUnitaryGroup.one_le_groupNorm (g : 𝒢.G) : 1 ≤ 𝒢.nG g := by
  unfold SemilocalUnitaryGroup.nG; linarith [norm_nonneg fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K),
    norm_nonneg fun a b => (((𝒢.j g⁻¹).val a b).1 : ArchimedeanCompletionProduct K)]
theorem norm_complexEval_le (w) (x : AdeleRingProduct K) : ‖eC w x‖ ≤ ‖x.1‖ := (norm_le_pi_norm x.1.2 w).trans (norm_snd_le _)
theorem SemilocalUnitaryGroup.norm_complexComponent_le_groupNorm (g : 𝒢.G) (w a b) : ‖𝒢.mC g w a b‖ ≤ 𝒢.nG g ∧ ‖𝒢.mC g⁻¹ w a b‖ ≤ 𝒢.nG g := by
  have h : ∀ g : 𝒢.G, ‖𝒢.mC g w a b‖ ≤ ‖fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)‖ := fun g => (norm_complexEval_le w _).trans
    ((norm_le_pi_norm (fun b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)) b).trans
      (norm_le_pi_norm (fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)) a))
  unfold SemilocalUnitaryGroup.nG
  constructor <;> linarith [h g, h g⁻¹, norm_nonneg fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K),
    norm_nonneg fun a b => (((𝒢.j g⁻¹).val a b).1 : ArchimedeanCompletionProduct K)]
theorem norm_le_of_complex_components_le {x : ArchimedeanCompletionProduct K} {B : ℝ} (hB : 0 ≤ B) (h : ∀ w, ‖x.2 w‖ ≤ B) : ‖x‖ ≤ B :=
  max_le ((pi_norm_le_iff_of_nonneg hB).2 fun w => absurd w.2
    (InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1))) ((pi_norm_le_iff_of_nonneg hB).2 h)
theorem SemilocalUnitaryGroup.Hg_pos (γ : RationalUnitaryGroup K n) (g : 𝒢.G) : 0 < 𝒢.CellHeight γ g :=
  mul_pos (mul_pos (finitePlaceProduct_pos γ) (Finset.prod_pos fun _ _ => minorSup_pos_of_det_ne_zero (𝒢.det_mS_ne_zero _ _) _))
    (Finset.prod_pos fun _ _ => pow_pos (minorSup_pos_of_det_ne_zero (𝒢.complexComponent_det_ne_zero _ _) _) _)
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Star
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom)
theorem rows_uni {R : Type} [Field R] {m : ℕ} (n : ℕ) (a a' b : Matrix (Fin m) (Fin m) R) (e : a * b = 1)
    (h : ∀ (k : Fin m) s, n ≤ k.1 → lowerRowsMinor a' k s = lowerRowsMinor a k s) :
    ∀ k : Fin m, n ≤ k.1 → ∀ j ≤ k, (a' * b) k j = if k = j then 1 else 0 := by
  intro k
  induction k using WellFoundedGT.induction with
  | ind k ih =>
    intro hk j hj
    have h1 : ∀ s, lowerRowsMinor (a' * b) k s = lowerRowsMinor 1 k s := fun s => by
      rw [← e, bottomMinor_mul, bottomMinor_mul]; simp only [h k _ hk]
    rw [← CellEstimates.d_unip_aux _ k j hj fun i hi => ih i hi (hk.trans (le_of_lt hi))]
    exact (h1 _).trans ((CellEstimates.d_unip_aux _ k j hj fun i _ j _ => one_apply).trans one_apply)
section seq
variable {R : Type} [NormedField R] {n : ℕ} {a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R}
theorem fac_le (ha : a.det ≠ 0) {t : Finset ℕ} (ht : t ⊆ Finset.Ioo n (2 * n + 1)) :
    ∏ k ∈ t, max (rh a k / rh a (k + 1)) (rh a (k + 1) / rh a k) ≤ tau n a :=
  Finset.prod_le_prod_of_subset_of_one_le₀ ht (fun _ _ => zero_le_one.trans (one_le_max_div (minorSup_pos_of_det_ne_zero ha _) (minorSup_pos_of_det_ne_zero ha _)))
    fun _ _ _ => one_le_max_div (minorSup_pos_of_det_ne_zero ha _) (minorSup_pos_of_det_ne_zero ha _)
theorem minorSup_le_tau (ha : a.det ≠ 0) {k : ℕ} (hk : n < k) : rh a k ≤ tau n a := by
  rcases le_total (2 * n + 1) k with h | h
  · rw [minorSup_eq_one_of_le a h]; exact one_le_tau ha
  have : ∀ l, k ≤ l → rh a k ≤ (∏ j ∈ Finset.Ico k l, max (rh a j / rh a (j + 1)) (rh a (j + 1) / rh a j)) * rh a l := by
    intro l hl
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      rw [Finset.prod_Ico_succ_top hl, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left ((div_le_iff₀ (minorSup_pos_of_det_ne_zero ha _)).1 (le_max_left _ _))
        (Finset.prod_nonneg fun _ _ => zero_le_one.trans (one_le_max_div (minorSup_pos_of_det_ne_zero ha _) (minorSup_pos_of_det_ne_zero ha _))))
  have := this _ h
  rw [minorSup_eq_one_of_le a le_rfl, mul_one] at this
  exact this.trans (fac_le ha fun j hj => by simp at hj ⊢; omega)
theorem one_add_minorNorm_div_le_two_mul_tau (ha : a.det ≠ 0) (hn : 1 ≤ n) : 1 + rh a (n + 2) / rh a (n + 1) ≤ 2 * tau n a := by
  have := fac_le ha (t := {n + 1}) (by simp; omega)
  rw [Finset.prod_singleton] at this
  linarith [one_le_tau ha, (le_max_right _ _).trans this]
theorem fin_loc (ha : a.det ≠ 0) {Q : ℝ} (hQ : 1 ≤ Q) (h0 : rh a n = rh a (n + 1))
    (h : ∀ k, n < k → k ≤ 2 * n → rh a (k + 1) ≤ Q * rh a k) :
    (∀ k, n ≤ k → rh a k ≤ Q ^ n * rh a (n + 1)) ∧ tau n a ≤ (Q ^ n * (Q ^ n * rh a (n + 1))) ^ n := by
  have h1 : ∀ k, n < k → ∀ l, k ≤ l → l ≤ 2 * n + 1 → rh a l ≤ Q ^ (l - k) * rh a k := by
    intro k hk l hl
    induction l, hl using Nat.le_induction with
    | base => simp
    | succ l hl ih =>
      intro hl'
      rw [Nat.succ_sub hl, pow_succ', mul_assoc]
      exact (h l (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith))
  have h2 : ∀ k, n < k → ∀ l, k ≤ l → l ≤ 2 * n + 1 → rh a l ≤ Q ^ n * rh a k := fun k hk l hl hl' =>
    (h1 k hk l hl hl').trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ (by omega)) (minorSup_nonneg _ _))
  have h3 : ∀ k, n ≤ k → rh a k ≤ Q ^ n * rh a (n + 1) := fun k hk => by
    rcases hk.eq_or_lt with rfl | hk
    · rw [h0]; exact le_mul_of_one_le_left (minorSup_nonneg _ _) (one_le_pow₀ hQ)
    rcases le_total (2 * n + 1) k with h | h
    · rw [minorSup_eq_one_of_le a h, ← minorSup_eq_one_of_le a le_rfl]; exact h2 _ (by omega) _ (by omega) le_rfl
    · exact h2 _ (by omega) _ hk h
  have h4 : ∀ k l, n < k → n < l → l ≤ 2 * n + 1 → rh a k / rh a l ≤ Q ^ n * (Q ^ n * rh a (n + 1)) := fun k l hk hl hl' => by
    have := h2 l hl _ hl' le_rfl
    rw [minorSup_eq_one_of_le a le_rfl] at this
    rw [div_le_iff₀ (minorSup_pos_of_det_ne_zero ha _), mul_right_comm]
    exact (h3 k hk.le).trans (le_mul_of_one_le_left (by have := minorSup_nonneg a (n + 1); positivity) this)
  refine ⟨h3, (Finset.prod_le_prod₀ (fun _ _ => zero_le_one.trans (one_le_max_div (minorSup_pos_of_det_ne_zero ha _) (minorSup_pos_of_det_ne_zero ha _)))
    fun k hk => ?_).trans_eq (by rw [Finset.prod_const, Nat.card_Ioo]; congr 1; omega)⟩
  rw [Finset.mem_Ioo] at hk
  exact max_le (h4 _ _ (by omega) (by omega) (by omega)) (h4 _ _ (by omega) (by omega) (by omega))
end seq
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
theorem conj_entry_eq_inv_entry_rev (η : RationalUnitaryGroup K n) (i j) : cj K (mq η i j) = mq η⁻¹ j.rev i.rev := by
  have h : mq η * AntidiagonalMatrix₃ K _ * ((mq η).map (cj K))ᵀ = AntidiagonalMatrix₃ K _ := η.2
  have e : mq η⁻¹ * mq η = 1 := Units.inv_mul η.1
  have := congrArg (fun x => (mq η⁻¹ * x) j.rev i) h
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul] at this
  simpa [AntidiagonalMatrix₃, mul_apply, ← Fin.rev_eq_iff, eq_comm (b := Fin.rev i)] using this
theorem unitriangular_mul_inv_of_minors_eq {γ γ' : RationalUnitaryGroup K n} (h : pv γ = pv γ') : SymplecticTransfer.UniT (γ' * γ⁻¹).1 := by
  have h1 : ∀ (k : Fin (2 * n + 1)) s, n ≤ k.1 → lowerRowsMinor (mq γ') k s = lowerRowsMinor (mq γ) k s := fun k s hk => by
    simpa [pv, hk] using (congrFun h ⟨k, s⟩).symm
  have a := rows_uni n (mq γ) (mq γ') (mq γ⁻¹) (Units.mul_inv γ.1) h1
  have b := rows_uni n (mq γ') (mq γ) (mq γ'⁻¹) (Units.mul_inv γ'.1) fun k s hk => (h1 k s hk).symm
  intro i j hij
  by_cases hi : n ≤ i.1
  · exact (a i hi j hij).trans one_apply.symm
  · apply (cj K).injective
    have := conj_entry_eq_inv_entry_rev (γ' * γ⁻¹) i j
    rw [_root_.mul_inv_rev, inv_inv] at this
    refine this.trans ((b j.rev (by have : j.1 ≤ i.1 := hij; simp; omega) i.rev (Fin.rev_le_rev.2 hij)).trans ?_)
    simp [one_apply, eq_comm, apply_ite]
theorem norm_pv_le_of_minorSup_le {R : Type} [NormedField R] (f : K →+* R) (γ : RationalUnitaryGroup K n) {B : ℝ}
    (h : ∀ k, n ≤ k → rh ((mq γ).map f) k ≤ B) (p) : ‖f (pv γ p)‖ ≤ B := by
  unfold pv; split_ifs with hp
  · rw [← bottomMinor_map]; exact (norm_minor_le_minorSup _ _ _).trans (h _ hp)
  · rw [map_zero, norm_zero]; exact (minorSup_nonneg _ _).trans (h n le_rfl)
theorem finprod_norm_natCast_inv_le (S : Finset (Pl K)) {N : ℕ} (hN : N ≠ 0) :
    ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 (N : K)‖⁻¹ ≤ (N : ℝ) ^ Module.finrank ℚ K := by
  have h0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have h := CellEstimates.prod_S_mul_finiteAbsOutside S h0
  have e : ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 (N : K)‖ = CellEstimates.finiteAbsOutside S (N : K) := by
    simp only [norm_toV_eq_absv]; exact finprod_subtype_eq_finprod_cond (f := fun v => CellEstimates.finitePlaceAbs₂ v (N : K)) _
  have e2 : |((Algebra.norm ℚ (N : K) : ℚ) : ℝ)| = (N : ℝ) ^ Module.finrank ℚ K := by
    rw [← map_natCast (algebraMap ℚ K), Algebra.norm_algebraMap]; simp
  rw [finprod_inv_distrib, e, ← e2, inv_le_comm₀ (CellEstimates.finiteAbsOutside_pos h0) (by rw [e2]; positivity), ← h]
  exact mul_le_of_le_one_left (CellEstimates.finiteAbsOutside_pos h0).le
    (Finset.prod_le_one₀ (fun _ _ => CellEstimates.finitePlaceAbs₂_nonneg _ _) fun v _ => norm_toV_eq_absv v (N : K) ▸ norm_toV_natCast_le_one v N)
theorem height_bound_outside (γ : RationalUnitaryGroup K n) {N : ℕ} (hN : N ≠ 0) {Cv : SymplecticTransfer.Pf K S → ℝ} (hC : Function.HasFiniteMulSupport Cv)
    (h1 : ∀ v, 1 ≤ Cv v) (h : ∀ v : SymplecticTransfer.Pf K S, rh (mv v.1 γ) n = rh (mv v.1 γ) (n + 1) ∧
      ∀ k, n < k → k ≤ 2 * n → ‖toV v.1 (N : K)‖ * rh (mv v.1 γ) (k + 1) ≤ Cv v * rh (mv v.1 γ) k) :
    ∃ q : ℝ, 1 ≤ q ∧ q ≤ (∏ᶠ v, Cv v) * (N : ℝ) ^ Module.finrank ℚ K ∧ hf S (pv γ) ≤ q ^ n * FiniteMinorNormProduct S γ ∧
      ∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 γ) ≤ (q ^ n * (q ^ n * FiniteMinorNormProduct S γ)) ^ n := by
  have h0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 hN
  have p : ∀ v : Pl K, 0 < ‖toV v (N : K)‖ := fun v => norm_pos_iff.2 ((map_ne_zero _).2 h0)
  set Q : SymplecticTransfer.Pf K S → ℝ := fun v => Cv v * ‖toV v.1 (N : K)‖⁻¹ with hQ
  have Q1 : ∀ v, 1 ≤ Q v := fun v => one_le_mul_of_one_le_of_one_le (h1 v) ((one_le_inv₀ (p _)).2 (norm_toV_natCast_le_one _ _))
  have fN : Function.HasFiniteMulSupport fun v : SymplecticTransfer.Pf K S => ‖toV v.1 (N : K)‖⁻¹ :=
    (fin_sub S (hasFiniteMulSupport_norm_toCompletion h0)).subset fun v hv e => hv (by simp only [e, inv_one])
  have fQ : Function.HasFiniteMulSupport Q := hC.mul fN
  have fQn : Function.HasFiniteMulSupport fun v => Q v ^ n := fQ.pow n
  have fr := fin_sub S (minorSup_mv_hasFiniteMulSupport γ (n + 1))
  have fx : Function.HasFiniteMulSupport fun v : SymplecticTransfer.Pf K S => Q v ^ n * rh (mv v.1 γ) (n + 1) := fQn.mul fr
  have fy : Function.HasFiniteMulSupport fun v : SymplecticTransfer.Pf K S => Q v ^ n * (Q v ^ n * rh (mv v.1 γ) (n + 1)) := fQn.mul fx
  have L := fun v : SymplecticTransfer.Pf K S => fin_loc (mv_det v.1 γ) (Q1 v) (h v).1 fun k a b => by
    rw [hQ, mul_right_comm, le_mul_inv_iff₀ (p _), mul_comm]; exact (h v).2 k a b
  have ex : (∏ᶠ v, Q v) ^ n * FiniteMinorNormProduct S γ = ∏ᶠ v : SymplecticTransfer.Pf K S, Q v ^ n * rh (mv v.1 γ) (n + 1) := by
    rw [finprod_mul_distrib fQn fr, finprod_pow fQ, FiniteMinorNormProduct]
  refine ⟨∏ᶠ v, Q v, one_le_fp Q1, ?_, ?_, ?_⟩
  · rw [hQ, finprod_mul_distrib hC fN]
    exact mul_le_mul_of_nonneg_left (finprod_norm_natCast_inv_le S hN) (zero_le_one.trans (one_le_fp h1))
  · rw [ex]
    refine fp_le fx (fun _ => le_max_left _ _) fun v => ?_
    have := (L v).1 _ (show n ≤ 2 * n + 1 by omega)
    rw [minorSup_eq_one_of_le _ le_rfl] at this
    exact max_le this ((pi_norm_le_iff_of_nonneg (zero_le_one.trans this)).2 (norm_pv_le_of_minorSup_le (toV v.1) γ (L v).1))
  · rw [ex, finprod_pow fQ, ← finprod_mul_distrib fQn fx, finprod_pow fy]
    exact fp_le (fy.pow n) (fun v => one_le_tau (mv_det _ _)) fun v => (L v).2
end UnitaryConverseTheorem.Star
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom)
namespace MinorSupNorm
abbrev TailIndex (m k : ℕ) := {i : Fin m // k ≤ i.1}
section ring
variable {R : Type} [CommRing R] {m : ℕ}
def blk (ν : Matrix (Fin m) (Fin m) R) (k : ℕ) : Matrix (TailIndex m k) (TailIndex m k) R := ν.submatrix Subtype.val Subtype.val
theorem row_mul (ν a : Matrix (Fin m) (Fin m) R) (k : ℕ) (i : Fin m) (h : ∀ j : Fin m, j.1 < k → ν i j = 0) (j) :
    (ν * a) i j = ∑ l : TailIndex m k, ν i l.1 * a l.1 j := by
  rw [mul_apply, ← Finset.sum_subtype (Finset.univ.filter fun i : Fin m => k ≤ i.1) (by simp) (fun l => ν i l * a l j)]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun l _ hl => ?_).symm
  rw [h l (by simpa using hl), zero_mul]
theorem bottomMinor_blockTriangular_mul (ν a : Matrix (Fin m) (Fin m) R) (k : ℕ) (h : ∀ i j : Fin m, k ≤ i.1 → j.1 < k → ν i j = 0) (s) :
    lowerRowsMinor (ν * a) k s = (blk ν k).det * lowerRowsMinor a k s := by
  rw [lowerRowsMinor, lowerRowsMinor, ← det_mul]; congr 1; ext i j
  exact row_mul ν a k i.1 (fun j => h _ j i.2) _
theorem bottomMinor_mul_diagonal (a : Matrix (Fin m) (Fin m) R) (d : Fin m → R) (k s) :
    lowerRowsMinor (a * diagonal d) k s = (∏ j, d (s j)) * lowerRowsMinor a k s := by
  rw [lowerRowsMinor, lowerRowsMinor, ← det_mul_row]; congr 1; ext i j; simp [rowsFrom, mul_comm]
theorem injective_of_bottomMinor_ne_zero {a : Matrix (Fin m) (Fin m) R} {k s} (h : lowerRowsMinor a k s ≠ 0) : Function.Injective s := fun i j e => by
  by_contra hij
  exact h (det_zero_of_column_eq hij fun l => by simp [rowsFrom, e])
theorem bottomMinor_update (a : Matrix (Fin m) (Fin m) R) (k s) (i : TailIndex m k) (j : Fin m) :
    lowerRowsMinor a k (Function.update s i j) = cramer ((rowsFrom a k).submatrix id s) (fun l => a l.1 j) i := by
  rw [cramer_apply, lowerRowsMinor]; congr 1; ext p q
  by_cases h : q = i <;> simp [rowsFrom, h]
theorem det_single {k : ℕ} (M : Matrix (TailIndex m k) (TailIndex m k) R) (i0 : TailIndex m k) (h0 : i0.1.1 = k)
    (h : ∀ j, M i0 j = if j = i0 then 1 else 0) :
    M.det = (M.submatrix (fun i : TailIndex m (k + 1) => ⟨i.1, by have := i.2; omega⟩)
      (fun i : TailIndex m (k + 1) => ⟨i.1, by have := i.2; omega⟩)).det := by
  rw [twoBlockTriangular_det M (fun i => i ≠ i0) fun i hi j hj => by
    rw [not_not.1 hi, h, if_neg hj]]
  have u : Unique {i : TailIndex m k // ¬ i ≠ i0} := ⟨⟨⟨i0, by simp⟩⟩, fun a => Subtype.ext (not_not.1 a.2)⟩
  have e1 : (toSquareBlockProp M fun i => ¬ i ≠ i0).det = 1 := by
    rw [det_unique, toSquareBlockProp_def, of_apply, not_not.1 (Subtype.property (default : {i : TailIndex m k // ¬ i ≠ i0})), h]
    simp
  let e : TailIndex m (k + 1) ≃ {i : TailIndex m k // i ≠ i0} :=
    ⟨fun i => ⟨⟨i.1, by have := i.2; omega⟩, fun e => by have := i.2; rw [← e] at h0; simp at h0; omega⟩,
      fun i => ⟨i.1.1, by
        have := i.1.2
        have : i.1.1.1 ≠ k := fun e => i.2 (Subtype.ext (Fin.ext (e.trans h0.symm)))
        omega⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e1, mul_one, ← det_submatrix_equiv_self e]; rfl
end ring
section field
variable {R : Type} [NormedField R] {m : ℕ}
theorem minorSup_block_triangular_mul (ν a : Matrix (Fin m) (Fin m) R) (k : ℕ) (h : ∀ i j : Fin m, k ≤ i.1 → j.1 < k → ν i j = 0) :
    rh (ν * a) k = ‖(blk ν k).det‖ * rh a k := by
  rw [rh, rh, ← norm_smul]; congr 1; funext s; exact bottomMinor_blockTriangular_mul ν a k h s
theorem lap_one (a : Matrix (Fin m) (Fin m) R) {k : ℕ} (s) (i0 j : TailIndex m k) (h0 : i0.1.1 = k) :
    ‖(((rowsFrom a k).submatrix id s).updateRow i0 (Pi.single j 1)).det‖ ≤ rh a (k + 1) := by
  have e := det_permute' (Equiv.swap i0 j) (((rowsFrom a k).submatrix id s).updateRow i0 (Pi.single j 1))
  have e2 := congrArg (‖·‖) e
  simp only [norm_mul] at e2
  rw [show ‖((Equiv.Perm.sign (Equiv.swap i0 j) : ℤ) : R)‖ = 1 by
    rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.swap i0 j)) with h | h <;> simp [h], one_mul] at e2
  rw [← e2, det_single _ i0 h0 fun l => by
    simp only [submatrix_apply, id, updateRow_self, Pi.single_apply, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]]
  refine le_of_eq_of_le ?_ (norm_minor_le_minorSup a (k + 1) fun i => s (Equiv.swap i0 j ⟨i.1, by have := i.2; omega⟩))
  rw [lowerRowsMinor]; congr 2; ext p q
  have : (⟨p.1, by have := p.2; omega⟩ : TailIndex m k) ≠ i0 := fun e => by have := p.2; rw [← e] at h0; simp at h0; omega
  simp [rowsFrom, updateRow_ne this]
theorem lap (a : Matrix (Fin m) (Fin m) R) {k : ℕ} (s) (i0 : TailIndex m k) (h0 : i0.1.1 = k) (r : TailIndex m k → R) {B : ℝ}
    (hB : 0 ≤ B) (hr : ∀ j, ‖r j‖ ≤ B) :
    ‖(((rowsFrom a k).submatrix id s).updateRow i0 r).det‖ ≤ m * B * rh a (k + 1) := by
  have e : (((rowsFrom a k).submatrix id s).updateRow i0 r).det =
      ∑ j, r j * (((rowsFrom a k).submatrix id s).updateRow i0 (Pi.single j 1)).det := by
    rw [← cramer_transpose_apply, cramer_eq_adjugate_mulVec, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← adjugate_transpose, transpose_apply, adjugate_apply, mul_comm]
  have := minorSup_nonneg a (k + 1)
  rw [e]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (B * rh a (k + 1)) fun j _ => ?_).trans ?_)
  · rw [norm_mul]; exact mul_le_mul (hr j) (lap_one a s i0 j h0) (norm_nonneg _) hB
  · rw [Finset.card_univ, card_rows, nsmul_eq_mul, mul_assoc]
    gcongr; omega
theorem lap_main (ν X : Matrix (Fin m) (Fin m) R) {k : ℕ} (i i0 : Fin m) (h0 : i0.1 = k)
    (h : ∀ j : Fin m, j.1 < k → ν i j = 0) {B : ℝ} (hB : 0 ≤ B) (hr : ∀ j, ‖(ν * X) i j‖ ≤ B) :
    ‖ν i i0‖ * rh X k ≤ m * B * rh X (k + 1) := by
  have := minorSup_nonneg X (k + 1)
  rw [rh, ← norm_smul]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun s => ?_
  refine le_of_eq_of_le ?_ (lap X s ⟨i0, h0.ge⟩ h0 (fun j => (ν * X) i (s j)) hB fun j => hr _)
  rw [show (fun j => (ν * X) i (s j)) = ∑ l : TailIndex m k, ν i l.1 • ((rowsFrom X k).submatrix id s) l by
    funext j; rw [row_mul ν X k i h]; simp [rowsFrom], det_updateRow_sum]
  rfl
theorem one_le_minorNorm_one (k : ℕ) : 1 ≤ rh (1 : Matrix (Fin m) (Fin m) R) k := by
  refine le_of_eq_of_le ?_ (norm_minor_le_minorSup 1 k Subtype.val)
  rw [lowerRowsMinor, show (rowsFrom (1 : Matrix (Fin m) (Fin m) R) k).submatrix id Subtype.val = 1 by
    ext i j; simp [rowsFrom, one_apply, Subtype.ext_iff]]; simp
theorem minorNorm_one [IsUltrametricDist R] (k : ℕ) : rh (1 : Matrix (Fin m) (Fin m) R) k = 1 := by
  refine le_antisymm (minorNorm_le zero_le_one fun s => ?_) (one_le_minorNorm_one k)
  rw [lowerRowsMinor, det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (by positivity)
    (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_)
  simp only [rowsFrom, submatrix_apply, one_apply]; split_ifs <;> simp
end field
theorem exists_minor {R : Type} [Field R] {m : ℕ} {a : Matrix (Fin m) (Fin m) R} (ha : a.det ≠ 0) {k : ℕ}
    (i : TailIndex m k) (j : Fin m) (h : a i.1 j ≠ 0) : ∃ s l, s l = j ∧ lowerRowsMinor a k s ≠ 0 := by
  obtain ⟨s, hs⟩ := CellEstimates.d_exists_minor a ha k
  by_contra e
  push Not at e
  have e0 : cramer ((rowsFrom a k).submatrix id s) (fun l => a l.1 j) = 0 := funext fun l => by
    rw [← bottomMinor_update]; exact e _ l (Function.update_self ..)
  have := congrFun (mulVec_cramer ((rowsFrom a k).submatrix id s) (fun l => a l.1 j)) i
  rw [e0, mulVec_zero] at this
  exact mul_ne_zero hs h this.symm
end MinorSupNorm
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom PrimeTo)
namespace MinorSupNorm
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
theorem JA_mul_apply {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (i j) : (AntidiagonalMatrix₃ K m * A) i j = A i.rev j := by
  simp [AntidiagonalMatrix₃, mul_apply]
theorem mul_antidiagonalMatrix_apply₂ {m : ℕ} (A : Matrix (Fin m) (Fin m) K) (i j) : (A * AntidiagonalMatrix₃ K m) i j = A i j.rev := by
  simp only [AntidiagonalMatrix₃, mul_apply, of_apply, eq_comm (a := j), Fin.rev_eq_iff]; simp
theorem inv_entry (γ : RationalUnitaryGroup K n) (i j) : mq γ⁻¹ i j = cj K (mq γ j.rev i.rev) := by
  have h : γ.1.val * AntidiagonalMatrix₃ K _ * (γ.1.val.map (cj K))ᵀ = AntidiagonalMatrix₃ K _ := γ.2
  have hJ : AntidiagonalMatrix₃ K (2 * n + 1) * AntidiagonalMatrix₃ K _ = 1 := by ext i j; rw [JA_mul_apply]; simp [AntidiagonalMatrix₃, one_apply, eq_comm]
  have e : mq γ⁻¹ = AntidiagonalMatrix₃ K _ * (γ.1.val.map (cj K))ᵀ * AntidiagonalMatrix₃ K _ := by
    have : γ.1.val * (AntidiagonalMatrix₃ K _ * (γ.1.val.map (cj K))ᵀ * AntidiagonalMatrix₃ K _) = 1 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, hJ]
    rw [← Matrix.one_mul (AntidiagonalMatrix₃ K _ * _ * _), ← γ.1.inv_mul, Matrix.mul_assoc, this, Matrix.mul_one]; rfl
  rw [e, mul_antidiagonalMatrix_apply₂, JA_mul_apply]; rfl
theorem rev_hi (i : Fin n) : (hi n i).rev = lo n i.rev := Fin.ext (by simp [hi, lo]; omega)
def eh (n : ℕ) : Fin n ≃ TailIndex (2 * n + 1) (n + 1) :=
  ⟨fun i => ⟨hi n i, by simp [hi]⟩, fun i => ⟨i.1.1 - (n + 1), by have := i.1.2; have := i.2; omega⟩,
    fun i => Fin.ext (by simp [hi]), fun i => Subtype.ext (Fin.ext (by have := i.2; simp [hi]; omega))⟩
theorem entry_eq_zero_of_isLeviEmbedding {a : GL (Fin n) K} {γ : RationalUnitaryGroup K n} (h : IsLeviEmbedding a γ) {k : ℕ} (hn : n ≤ k) (hk : k ≤ n + 1)
    (i j : Fin (2 * n + 1)) (hi : k ≤ i.1) (hj : j.1 < k) : mq γ i j = 0 := by
  rw [h.2 i j (by omega) (by omega), if_neg (by rintro rfl; omega)]
theorem blk_mid {a : GL (Fin n) K} {γ : RationalUnitaryGroup K n} (h : IsLeviEmbedding a γ) : (blk (mq γ) n).det = (blk (mq γ) (n + 1)).det := by
  exact det_single (blk (mq γ) n) ⟨mid n, le_rfl⟩ rfl fun j => by
    rw [blk, submatrix_apply, h.2 _ _ (Or.inl le_rfl) (Or.inl le_rfl)]; simp [Subtype.ext_iff, eq_comm]
variable {mm : GL (Fin n) K →* RationalUnitaryGroup K n} (hm : ∀ a, IsLeviEmbedding a (mm a))
include hm
theorem mq_mm_hi_hi (a : GL (Fin n) K) (i j) : mq (mm a) (hi n i) (hi n j) = cj K ((a⁻¹).val j.rev i.rev) := by
  rw [← inv_inv (mm a), inv_entry, rev_hi, rev_hi, ← map_inv, (hm _).1]
theorem blk_det (a : GL (Fin n) K) : (blk (mq (mm a)) (n + 1)).det = (cj K a.val.det)⁻¹ := by
  rw [← det_submatrix_equiv_self (eh n), show (blk (mq (mm a)) (n + 1)).submatrix (eh n) (eh n) =
    ((cj K).mapMatrix (a⁻¹).val)ᵀ.submatrix Fin.revPerm Fin.revPerm by ext i j; exact mq_mm_hi_hi hm a i j,
    det_submatrix_equiv_self, det_transpose, ← RingHom.map_det, ← map_inv₀]
  simp
theorem mq_mm_inv_hi_column (hn : 1 ≤ n) (a : GL (Fin n) K) (i : Fin n) :
    mq (mm a)⁻¹ (hi n i.rev) (hi n ⟨0, hn⟩) = cj K ((SymplecticTransfer.eA n K ᵥ* a.val) i) := by
  rw [← map_inv, mq_mm_hi_hi hm, inv_inv, Fin.rev_rev]
  congr 1
  rw [vecMul, dotProduct, Finset.sum_eq_single (Fin.rev ⟨0, hn⟩)]
  · rw [SymplecticTransfer.eA, if_pos (by simp; omega), one_mul]
  · intro b _ hb; rw [SymplecticTransfer.eA, if_neg (fun e => hb (Fin.ext (by simp; omega))), zero_mul]
  · simp
omit hm in
def dT (n : ℕ) {R : Type} [Field R] (t : R) (i : Fin (2 * n + 1)) : R := if i.1 < n then t else if i.1 = n then 1 else t⁻¹
theorem mq_mm_scalar_eq_diagonal (T : ℕ) (t : Kˣ) (ht : t.val = T) :
    mq (mm (GeneralLinearGroup.scalar (Fin n) t)) = diagonal (dT n (T : K)) := by
  ext i j
  by_cases h1 : i.1 < n ∧ j.1 < n
  · have := (hm (GeneralLinearGroup.scalar (Fin n) t)).1 ⟨i, h1.1⟩ ⟨j, h1.2⟩
    refine this.trans ?_
    simp [GeneralLinearGroup.scalar, diagonal_apply, dT, h1.1, ht, Fin.ext_iff, Matrix.natCast_apply]
  by_cases h2 : n < i.1 ∧ n < j.1
  · have := mq_mm_hi_hi hm (GeneralLinearGroup.scalar (Fin n) t) ((eh n).symm ⟨i, h2.1⟩) ((eh n).symm ⟨j, h2.2⟩)
    rw [show hi n _ = i from congrArg Subtype.val ((eh n).apply_symm_apply ⟨i, h2.1⟩),
      show hi n _ = j from congrArg Subtype.val ((eh n).apply_symm_apply ⟨j, h2.2⟩), ← map_inv] at this
    rw [this]
    by_cases e : i = j
    · subst e; simp [GeneralLinearGroup.scalar, dT, h2.1.ne', h2.1.le.not_gt, ht]
    · simp [GeneralLinearGroup.scalar, e, Ne.symm e]
  rw [(hm _).2 i j (by omega) (by omega), diagonal_apply]
  split_ifs with e
  · subst e; rw [dT, if_neg (by omega), if_pos (by omega)]
  · rfl
theorem minorSup_map_mm_mul {R : Type} [NormedField R] (f : K →+* R) (a : GL (Fin n) K) (X) :
    rh ((mq (mm a)).map f * X) (n + 1) = ‖f (cj K a.val.det)‖⁻¹ * rh X (n + 1) := by
  rw [minorSup_block_triangular_mul _ _ _ fun i j hi hj => by rw [map_apply, entry_eq_zero_of_isLeviEmbedding (hm a) n.le_succ le_rfl i j hi hj, map_zero],
    ← norm_inv, ← map_inv₀, ← blk_det hm, RingHom.map_det]; rfl
theorem minorSup_mv_mm_eq_inv_norm_det (v : Pl K) (a : GL (Fin n) K) : rh (mv v (mm a)) (n + 1) = ‖toV v (cj K a.val.det)‖⁻¹ := by
  simpa [minorNorm_one, mv] using minorSup_map_mm_mul hm (toV v) a 1
theorem minorSup_mv_mm_eq_succ (v : Pl K) (a : GL (Fin n) K) : rh (mv v (mm a)) n = rh (mv v (mm a)) (n + 1) := by
  have := minorSup_block_triangular_mul (mv v (mm a)) 1 n fun i j hi hj => by
    rw [mv, map_apply, entry_eq_zero_of_isLeviEmbedding (hm a) le_rfl n.le_succ i j hi hj, map_zero]
  rw [Matrix.mul_one, minorNorm_one, mul_one] at this
  rw [this, minorSup_mv_mm_eq_inv_norm_det hm, ← norm_inv, ← map_inv₀, ← blk_det hm, ← blk_mid (hm a), RingHom.map_det]; rfl
theorem norm_conj_mul_minorNorm_le {R : Type} [NormedField R] (f : K →+* R) (hn : 1 ≤ n) (a : GL (Fin n) K) (g) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ i j, ‖g i j‖ ≤ B) (i : Fin n) : ‖f (cj K ((SymplecticTransfer.eA n K ᵥ* a.val) i))‖ * rh ((mq (mm a)).map f * g) (n + 1) ≤
      (2 * n + 1 : ℕ) * B * rh ((mq (mm a)).map f * g) (n + 2) := by
  rw [← mq_mm_inv_hi_column hm hn]
  refine lap_main ((mq (mm a)⁻¹).map f) _ (hi n i.rev) (hi n ⟨0, hn⟩) rfl (fun j hj => ?_) hB fun j => ?_
  · rw [map_apply, ← map_inv, entry_eq_zero_of_isLeviEmbedding (hm _) n.le_succ le_rfl _ j (by simp [hi]) hj, map_zero]
  · rw [← Matrix.mul_assoc, ← Matrix.map_mul, show mq (mm a)⁻¹ * mq (mm a) = 1 from (mm a).1.inv_mul]
    simpa using hg _ _
theorem finiteHeightProd_mm (h : CjS S) (a : GL (Fin n) K) : FiniteMinorNormProduct S (mm a) = (dS S a)⁻¹ := by
  simp only [FiniteMinorNormProduct, minorSup_mv_mm_eq_inv_norm_det hm]
  rw [finprod_inv_distrib, h a.val.det (det_map_ne a (RingHom.id K)), dS]
end MinorSupNorm
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom PrimeTo)
namespace MinorSupNorm
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
abbrev σ (w : AutomorphicRepresentationsGL.CP K) : K →+* ℂ := (eC w).comp (φK K)
def cpE (K : Type) [Field K] [NumberField K] [IsCMField K] : AutomorphicRepresentationsGL.CP K ≃ InfinitePlace K :=
  Equiv.subtypeUnivEquiv fun w => IsTotallyComplex.isComplex w
theorem card_complexPlaces_mul_two : Fintype.card (AutomorphicRepresentationsGL.CP K) * 2 = Module.finrank ℚ K := by
  rw [IsTotallyComplex.finrank K, mul_comm, InfinitePlace.nrComplexPlaces]; convert rfl
theorem prod_const_sq (x : ℝ) : ∏ _w : AutomorphicRepresentationsGL.CP K, x ^ 2 = x ^ Module.finrank ℚ K := by
  rw [Finset.prod_const, Finset.card_univ, ← pow_mul, mul_comm, card_complexPlaces_mul_two]
theorem pf {x : K} (hx : x ≠ 0) : (∏ᶠ v, ‖toV v x‖) * ∏ w, ‖σ w x‖ ^ 2 = 1 := by
  have h := NumberField.prod_abs_eq_one hx
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm, ← (cpE K).prod_comp, mul_comm] at h
  rw [← h]
  congr 1
  exact Finset.prod_congr rfl fun w _ => by
    rw [IsTotallyComplex.mult_eq]; exact congrArg (· ^ 2) (w.1.norm_embedding_eq x)
theorem finiteComponent_mul_inv (𝒢 : SemilocalUnitaryGroup S n) (g : 𝒢.G) (v) : 𝒢.mS g v * 𝒢.mS g⁻¹ v = 1 := by
  rw [← 𝒢.finiteComponent_mul, mul_inv_cancel]; simp [SemilocalUnitaryGroup.mS]
theorem complexComponent_mul_inv (𝒢 : SemilocalUnitaryGroup S n) (g : 𝒢.G) (v) : 𝒢.mC g v * 𝒢.mC g⁻¹ v = 1 := by
  rw [← 𝒢.complexComponent_mul, mul_inv_cancel]; simp [SemilocalUnitaryGroup.mC]
theorem map_diagonal_leviScalar {R : Type} [Field R] (f : K →+* R) (t : K) :
    (diagonal (dT n t)).map f = diagonal (dT n (f t)) := by
  rw [diagonal_map (map_zero f)]; congr 1; funext i; unfold dT; split_ifs <;> simp
theorem sub_eq (n : ℕ) : 2 * n + 1 - (n + 1) = n := by omega
def Q (γ : RationalUnitaryGroup K n) (T : ℕ) : ℝ := (∏ᶠ v, rh (mv v γ) (n + 1)) *
  ∏ w, rh ((mq γ).map (σ w) * diagonal (dT n (T : ℂ))) (n + 1) ^ 2
theorem Q_le (𝒢 : SemilocalUnitaryGroup S n) (CS : ℝ) (γ : RationalUnitaryGroup K n) (T : ℕ) (t : Kˣ) (g) (ht : t.val = T) (hT : PrimeTo S (T : 𝓞 K))
    (hg : 𝒢.IsBoundedAtPlaces CS g) : Q γ T ≤ ((max 1 CS ^ n) ^ S.card * ((2 * n + 1 : ℕ) ^ n) ^ Module.finrank ℚ K) *
      (𝒢.nG g ^ n) ^ Module.finrank ℚ K * 𝒢.CellHeight γ (𝒢.mT t * g) := by
  have h1 : ∏ v ∈ S, rh (mv v γ) (n + 1) ≤ ∏ v ∈ S, max 1 CS ^ n * rh (𝒢.mS (𝒢.ρ γ * (𝒢.mT t * g)) v) (n + 1) := by
    refine Finset.prod_le_prod₀ (fun _ _ => minorSup_nonneg _ _) fun v hv => ?_
    have e : ‖toV v (T : K)‖ = 1 := by rw [norm_toV_eq_absv]; simpa using hT.absValue_eq_one_of_primeTo hv
    have e0 : toV v (T : K) ≠ 0 := norm_pos_iff.1 (by rw [e]; exact one_pos)
    have hd : ∀ i, ‖dT n (toV v (T : K)) i‖ = 1 := fun i => by unfold dT; split_ifs <;> simp only [norm_inv, e, inv_one, norm_one]
    have := minorSup_mul_le_of_ultrametric (𝒢.mS (𝒢.ρ γ * (𝒢.mT t * g)) v) (B := max 1 CS) (by positivity)
      (fun i j => (hg v hv i j).2.trans (le_max_right _ _)) (n + 1)
    rw [← 𝒢.finiteComponent_mul, ← mul_assoc, mul_inv_cancel_right, 𝒢.finiteComponent_mul, SemilocalUnitaryGroup.mT, 𝒢.mS_rho_eq_mv _ hv, 𝒢.mS_rho_eq_mv _ hv, mv, mv,
      mq_mm_scalar_eq_diagonal 𝒢.isM T t ht, map_diagonal_leviScalar, minorSup_mul_integral_unit _ (h' := diagonal fun i => (dT n (toV v (T : K)) i)⁻¹), sub_eq,
      mul_assoc (𝒢.ρ γ)] at this
    · exact this.trans_eq (mul_comm _ _)
    · rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i
      exact mul_inv_cancel₀ (norm_pos_iff.1 (by rw [hd]; exact one_pos))
    · intro i j; rw [diagonal_apply]; split_ifs <;> simp only [hd, norm_zero, le_refl, zero_le_one]
    · intro i j; rw [diagonal_apply]; split_ifs <;> simp only [hd, norm_zero, le_refl, zero_le_one, norm_inv, inv_one]
  have hG := 𝒢.one_le_groupNorm g
  have h2 : ∏ w, rh ((mq γ).map (σ w) * diagonal (dT n (T : ℂ))) (n + 1) ^ 2 ≤ ∏ w,
      (((2 * n + 1 : ℕ) : ℝ) ^ n) ^ 2 * (𝒢.nG g ^ n) ^ 2 * rh (𝒢.mC (𝒢.ρ γ * (𝒢.mT t * g)) w) (n + 1) ^ 2 := by
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun w _ => ?_
    have := minorSup_mul_le (𝒢.mC (𝒢.ρ γ * (𝒢.mT t * g)) w) (B := 𝒢.nG g) (by positivity)
      (fun i j => (𝒢.norm_complexComponent_le_groupNorm g w i j).2) (n + 1)
    rw [← 𝒢.complexComponent_mul, ← mul_assoc, mul_inv_cancel_right, 𝒢.complexComponent_mul, SemilocalUnitaryGroup.mT, 𝒢.complexComponent_rational, 𝒢.complexComponent_rational,
      mq_mm_scalar_eq_diagonal 𝒢.isM T t ht, map_diagonal_leviScalar, map_natCast, sub_eq, mul_right_comm, mul_assoc (𝒢.ρ γ)] at this
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (minorSup_nonneg _ _) this 2
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_const_sq, prod_const_sq] at h2
  rw [Q, fp_split S (minorSup_mv_hasFiniteMulSupport γ _), SemilocalUnitaryGroup.CellHeight]
  have hP := (finitePlaceProduct_pos (S := S) γ).le
  refine (mul_le_mul (mul_le_mul_of_nonneg_right h1 hP) h2 (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => minorSup_nonneg _ _)) hP)).trans_eq ?_
  ring
theorem Q_ge (γ : RationalUnitaryGroup K n) (T : ℕ) {x : K} (hx : x ≠ 0) {L : Pl K → ℝ} (hL : Function.HasFiniteMulSupport L)
    (L0 : ∀ v, 0 ≤ L v) (h1 : ∀ v, ‖toV v x‖ * L v ≤ rh (mv v γ) (n + 1)) {M : AutomorphicRepresentationsGL.CP K → ℝ} (M0 : ∀ w, 0 ≤ M w)
    (h2 : ∀ w, ‖σ w x‖ * M w ≤ rh ((mq γ).map (σ w) * diagonal (dT n (T : ℂ))) (n + 1)) :
    (∏ᶠ v, L v) * ∏ w, M w ^ 2 ≤ Q γ T := by
  have a1 := finprod_le_finprod₀ ((hasFiniteMulSupport_norm_toCompletion hx).mul hL) (fun v => mul_nonneg (norm_nonneg _) (L0 v)) (minorSup_mv_hasFiniteMulSupport γ _) h1
  have a2 : ∏ w, (‖σ w x‖ * M w) ^ 2 ≤ _ := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => sq_nonneg _) fun w _ =>
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (M0 w)) (h2 w) 2
  refine le_of_eq_of_le ?_ (mul_le_mul a1 a2 (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (finprod_nonneg fun _ => minorSup_nonneg _ _))
  simp only [Pi.mul_apply, mul_pow]
  rw [finprod_mul_distrib (hasFiniteMulSupport_norm_toCompletion hx) hL, Finset.prod_mul_distrib, mul_mul_mul_comm, pf hx, one_mul]
theorem le_minorNorm_mul_diagonal (γ : RationalUnitaryGroup K n) (T : ℕ) (w) (s) : ‖σ w (lowerRowsMinor (mq γ) (n + 1) s)‖ * ∏ j, ‖dT n (T : ℂ) (s j)‖ ≤
    rh ((mq γ).map (σ w) * diagonal (dT n (T : ℂ))) (n + 1) := by
  refine le_of_eq_of_le ?_ (norm_minor_le_minorSup _ _ s)
  rw [bottomMinor_mul_diagonal, norm_mul, norm_prod, bottomMinor_map, mul_comm]
theorem Q_minor (γ : RationalUnitaryGroup K n) (T : ℕ) (s) (hs : lowerRowsMinor (mq γ) (n + 1) s ≠ 0) {M : ℝ} (M0 : 0 ≤ M)
    (h : M ≤ ∏ j, ‖dT n (T : ℂ) (s j)‖) : M ^ Module.finrank ℚ K ≤ Q γ T := by
  have := Q_ge γ T hs (L := fun _ => 1) (by simp [Function.HasFiniteMulSupport]) (fun _ => zero_le_one)
    (fun v => by rw [mul_one, ← bottomMinor_map]; exact norm_minor_le_minorSup _ _ _) (M := fun _ => M) (fun _ => M0)
    fun w => (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_minorNorm_mul_diagonal γ T w s)
  rwa [finprod_one, one_mul, prod_const_sq] at this
theorem inv_le_norm_dT {T : ℕ} (hT : 1 ≤ T) (i) : (T : ℝ)⁻¹ ≤ ‖dT n (T : ℂ) i‖ ∧ (i.1 ≤ n → 1 ≤ ‖dT n (T : ℂ) i‖) := by
  have h : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h' := inv_le_one_of_one_le₀ h
  unfold dT; split_ifs
  · simp only [Complex.norm_natCast]; exact ⟨h'.trans h, fun _ => h⟩
  · simp [h']
  · exact ⟨by simp, fun _ => by omega⟩
theorem Q_a (γ : RationalUnitaryGroup K n) {T : ℕ} (hT : 1 ≤ T) : ((T : ℝ)⁻¹ ^ n) ^ Module.finrank ℚ K ≤ Q γ T := by
  obtain ⟨s, hs⟩ := CellEstimates.d_exists_minor (mq γ) (det_map_ne γ.1 (RingHom.id K)) (n + 1)
  refine Q_minor γ T s hs (by positivity) (le_of_eq_of_le ?_ (Finset.prod_le_prod₀ (f := fun _ => (T : ℝ)⁻¹)
    (fun _ _ => by positivity) fun j _ => (inv_le_norm_dT hT _).1))
  rw [Finset.prod_const, Finset.card_univ, card_rows, sub_eq]
theorem Q_b (γ : RationalUnitaryGroup K n) {T : ℕ} (hT : 1 ≤ T) (h : ¬ InP γ) : (T * (T : ℝ)⁻¹ ^ n) ^ Module.finrank ℚ K ≤ Q γ T := by
  simp only [InP, not_forall] at h
  obtain ⟨i, j, hj, h⟩ := h
  obtain ⟨s, l, rfl, hs⟩ := exists_minor (a := mq γ) (det_map_ne γ.1 (RingHom.id K)) (eh n i) j h
  have h0 : (T : ℝ) ≠ 0 := by positivity
  refine Q_minor γ T s hs (by positivity) (le_of_eq_of_le ?_ (Finset.prod_le_prod₀
    (f := fun j => (if j = l then (T : ℝ) else 1) * (T : ℝ)⁻¹) (fun _ _ => by positivity) fun j _ => ?_))
  · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_rows, sub_eq]; simp
  · split_ifs with e
    · rw [mul_inv_cancel₀ h0, e]; exact (inv_le_norm_dT hT _).2 hj
    · rw [one_mul]; exact (inv_le_norm_dT hT _).1
end MinorSupNorm
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom PrimeTo)
namespace MinorSupNorm
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
theorem bottomMinor_eq_det (γ : RationalUnitaryGroup K n) (s) : lowerRowsMinor (mq γ) (n + 1) s = (of fun i j => mq γ (hi n i) (s (eh n j))).det := by
  rw [lowerRowsMinor, ← det_submatrix_equiv_self (eh n)]; rfl
def s0 (n : ℕ) (l : TailIndex (2 * n + 1) (n + 1)) : Fin (2 * n + 1) := lo n ((eh n).symm l)
theorem minor_eq_det_block (γ : RationalUnitaryGroup K n) : lowerRowsMinor (mq γ) (n + 1) (s0 n) = (lowerLeftBlock₂ γ).det := by
  rw [bottomMinor_eq_det]; congr 1; ext i j; simp [s0, lowerLeftBlock₂]
theorem minor_update_eq_det_mul_fB (γ : RationalUnitaryGroup K n) (h : (lowerLeftBlock₂ γ).det ≠ 0) (i j) :
    lowerRowsMinor (mq γ) (n + 1) (Function.update (s0 n) (eh n i) j) = (lowerLeftBlock₂ γ).det * fB γ (i, j) := by
  have := congrFun (det_smul_inv_mulVec_eq_cramer (lowerLeftBlock₂ γ) (fun l => mq γ (hi n l) j) (isUnit_iff_ne_zero.2 h)) i
  refine Eq.trans ?_ this.symm
  rw [bottomMinor_eq_det, cramer_apply]; congr 1; ext p q
  by_cases e : q = i <;> simp [e, s0, lowerLeftBlock₂]
theorem norm_dT_s0 (T : ℕ) (l) : ‖dT n (T : ℂ) (s0 n l)‖ = T := by
  rw [dT, if_pos (by simp [s0, lo]), Complex.norm_natCast]
theorem archimedeanSupNorm_le_of_embeddings {ι : Type} [Fintype ι] {x : ι → K} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i w, ‖σ w (x i)‖ ≤ B) : nA x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun i => norm_le_of_complex_components_le hB (h i)
theorem le_prod_one {ι : Type} [Fintype ι] {f : ι → ℝ} (h : ∀ i, 1 ≤ f i) (i) : f i ≤ ∏ j, f j := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact le_mul_of_one_le_right (zero_le_one.trans (h i))
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => h _)
theorem Q_c (γ : RationalUnitaryGroup K n) {T : ℕ} (hT : 1 ≤ T) (h : (lowerLeftBlock₂ γ).det ≠ 0) :
    ((T : ℝ) ^ n) ^ Module.finrank ℚ K * (hf ∅ (fB γ) * max 1 (nA fun i => fv γ i / T)) ≤ Q γ T := by
  have h0 : (0 : ℝ) < T := by positivity
  have hfin : Function.HasFiniteMulSupport fun v : Pl K => max 1 ‖fun p => toV v (fB γ p)‖ :=
    ((hf_fin ∅ (fB γ)).image Subtype.val).subset fun v hv => ⟨⟨v, by simp⟩, hv, rfl⟩
  have := Q_ge γ T h hfin (fun _ => by positivity) (fun v => by
      have hd : 0 < ‖toV v (lowerLeftBlock₂ γ).det‖ := norm_pos_iff.2 ((_root_.map_ne_zero _).2 h)
      rw [← le_div_iff₀' hd]
      refine max_le ?_ ((pi_norm_le_iff_of_nonneg (div_nonneg (minorSup_nonneg _ _) hd.le)).2 fun p => ?_)
      · rw [one_le_div hd, ← minor_eq_det_block, ← bottomMinor_map]; exact norm_minor_le_minorSup _ _ _
      · rw [le_div_iff₀' hd, ← norm_mul, ← map_mul, ← minor_update_eq_det_mul_fB γ h, ← bottomMinor_map]; exact norm_minor_le_minorSup _ _ _)
    (M := fun w => (T : ℝ) ^ n * max 1 ‖fun i => σ w (fv γ i / T)‖) (fun _ => by positivity) fun w => by
      have hd : 0 < ‖σ w (lowerLeftBlock₂ γ).det‖ * (T : ℝ) ^ n := mul_pos (norm_pos_iff.2 ((_root_.map_ne_zero _).2 h)) (by positivity)
      rw [← mul_assoc, ← le_div_iff₀' hd]
      refine max_le ?_ ((pi_norm_le_iff_of_nonneg (div_nonneg (minorSup_nonneg _ _) hd.le)).2 fun i => ?_)
      · rw [one_le_div hd, ← minor_eq_det_block]
        refine le_of_eq_of_le ?_ (le_minorNorm_mul_diagonal γ T w (s0 n))
        simp only [norm_dT_s0]; rw [Finset.prod_const, Finset.card_univ, card_rows, sub_eq]
      · rw [le_div_iff₀' hd]
        refine le_of_eq_of_le ?_ (le_minorNorm_mul_diagonal γ T w (Function.update (s0 n) (eh n i) (mid n)))
        rw [Finset.prod_congr rfl (g := fun l => (if l = eh n i then (T : ℝ)⁻¹ else 1) * T) fun l _ => by
          split_ifs with e
          · rw [e, Function.update_self, inv_mul_cancel₀ h0.ne']; simp [dT, mid]
          · rw [Function.update_of_ne e, norm_dT_s0, one_mul],
          Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, card_rows, sub_eq, minor_update_eq_det_mul_fB γ h, map_mul, norm_mul,
          map_div₀, norm_div, map_natCast, Complex.norm_natCast, fv]
        simp only [Finset.prod_ite_eq', Finset.mem_univ, if_true]; ring
  refine le_trans ?_ this
  simp only [mul_pow]
  rw [Finset.prod_mul_distrib, prod_const_sq, hf, fp_empty fun v => max 1 ‖fun p => toV v (fB γ p)‖, mul_left_comm]
  have h1 : ∀ w, (1 : ℝ) ≤ max 1 ‖fun i => σ w (fv γ i / T)‖ ^ 2 := fun w => one_le_pow₀ (le_max_left _ _)
  have h2 : (1 : ℝ) ≤ ∏ w, max 1 ‖fun i => σ w (fv γ i / T)‖ ^ 2 :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ => h1 _
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (max_le h2 (archimedeanSupNorm_le_of_embeddings (by positivity) fun i w => ?_))
    (by positivity)) (finprod_nonneg fun _ => by positivity)
  exact ((norm_le_pi_norm (fun i => σ w (fv γ i / T)) i).trans ((le_max_right 1 _).trans
    (le_self_pow₀ (le_max_left _ _) two_ne_zero))).trans (le_prod_one h1 w)
theorem norm_embedding_conj (w : AutomorphicRepresentationsGL.CP K) (x : K) : ‖σ w (cj K x)‖ = ‖σ w x‖ :=
  (congrArg (‖·‖) (IsCMField.complexEmbedding_complexConj K w.1.embedding x)).trans (Complex.norm_conj _)
theorem nA_vecMul_le_nG_mul_br (𝒢 : SemilocalUnitaryGroup S n) (hn : 1 ≤ n) (a) (g) :
    nA (SymplecticTransfer.eA n K ᵥ* a.val) ≤ (2 * n + 1 : ℕ) * 𝒢.nG g * 𝒢.br (𝒢.ρ (𝒢.mm a) * g) := by
  have hG := 𝒢.one_le_groupNorm g
  have h1 : ∀ w, 1 ≤ 1 + rh (𝒢.mC (𝒢.ρ (𝒢.mm a) * g) w) (n + 2) / rh (𝒢.mC (𝒢.ρ (𝒢.mm a) * g) w) (n + 1) :=
    fun w => le_add_of_nonneg_right (div_nonneg (minorSup_nonneg _ _) (minorSup_nonneg _ _))
  refine archimedeanSupNorm_le_of_embeddings (mul_nonneg (by positivity) (Finset.prod_nonneg fun w _ => zero_le_one.trans (h1 w))) fun i w => ?_
  have := norm_conj_mul_minorNorm_le 𝒢.isM (σ w) hn a (𝒢.mC g w) (by positivity) (fun i j => (𝒢.norm_complexComponent_le_groupNorm g w i j).1) i
  rw [norm_embedding_conj, ← 𝒢.complexComponent_rational, ← 𝒢.complexComponent_mul, ← le_div_iff₀ (minorSup_pos_of_det_ne_zero (𝒢.complexComponent_det_ne_zero _ _) _), mul_div_assoc] at this
  exact this.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left zero_le_one).trans (le_prod_one h1 w))
    (by positivity))
theorem Hg_le (𝒢 : SemilocalUnitaryGroup S n) (CS : ℝ) (a) (g) (hg : 𝒢.IsBoundedAtPlaces CS g) : 𝒢.CellHeight (𝒢.mm a) g ≤ ((max 1 CS ^ n) ^ S.card *
    ((2 * n + 1 : ℕ) ^ n * rh (1 : Matrix (Fin (2 * n + 1)) _ ℂ) (n + 1)) ^ Module.finrank ℚ K) *
      (𝒢.nG g ^ n) ^ Module.finrank ℚ K := by
  have hx : (cj K a.val.det)⁻¹ ≠ 0 := inv_ne_zero ((_root_.map_ne_zero _).2 (det_map_ne a (RingHom.id K)))
  have hG := 𝒢.one_le_groupNorm g
  have h1 : ∏ v ∈ S, rh (𝒢.mS (𝒢.ρ (𝒢.mm a) * g) v) (n + 1) ≤ ∏ v ∈ S, ‖toV v (cj K a.val.det)⁻¹‖ * max 1 CS ^ n := by
    refine Finset.prod_le_prod₀ (fun _ _ => minorSup_nonneg _ _) fun v hv => ?_
    have := minorSup_mul_le_of_ultrametric 1 (B := max 1 CS) (by positivity) (fun i j => (hg v hv i j).1.trans (le_max_right _ _)) (n + 1)
    rw [Matrix.one_mul, minorNorm_one, one_mul, sub_eq] at this
    rw [𝒢.finiteComponent_mul, 𝒢.mS_rho_eq_mv _ hv, mv, minorSup_map_mm_mul 𝒢.isM, map_inv₀, norm_inv]
    gcongr
  have h2 : ∏ w, rh (𝒢.mC (𝒢.ρ (𝒢.mm a) * g) w) (n + 1) ^ 2 ≤ ∏ w, ‖σ w (cj K a.val.det)⁻¹‖ ^ 2 *
      (((2 * n + 1 : ℕ) ^ n * rh (1 : Matrix (Fin (2 * n + 1)) _ ℂ) (n + 1)) ^ 2 * (𝒢.nG g ^ n) ^ 2) := by
    refine Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun w _ => ?_
    have := minorSup_mul_le 1 (B := 𝒢.nG g) (by positivity) (fun i j => (𝒢.norm_complexComponent_le_groupNorm g w i j).1) (n + 1)
    rw [Matrix.one_mul, sub_eq] at this
    rw [← mul_pow, ← mul_pow]
    refine pow_le_pow_left₀ (minorSup_nonneg _ _) ?_ 2
    rw [𝒢.complexComponent_mul, 𝒢.complexComponent_rational, minorSup_map_mm_mul 𝒢.isM, map_inv₀, norm_inv]
    gcongr
  have e := pf hx
  rw [fp_split S (hasFiniteMulSupport_norm_toCompletion hx)] at e
  have e2 : FiniteMinorNormProduct S (𝒢.mm a) = ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 (cj K a.val.det)⁻¹‖ := by
    simp only [FiniteMinorNormProduct, minorSup_mv_mm_eq_inv_norm_det 𝒢.isM, map_inv₀, norm_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, prod_const_sq, prod_const_sq] at h2
  have hP := (finitePlaceProduct_pos (S := S) (𝒢.mm a)).le
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 hP) h2 (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg hP (mul_nonneg (Finset.prod_nonneg fun _ _ => norm_nonneg _) (by positivity)))).trans_eq ?_
  rw [e2]; exact Eq.trans (by ring) ((congrArg (· * _) e).trans (one_mul _))
theorem aux {c C G H q : ℝ} (hc : c ≤ C⁻¹) (hC : 0 < C) (hG : 0 < G) (hq : 0 ≤ q) (h : q ≤ C * G * H) :
    c * (G⁻¹ * q) ≤ H :=
  (mul_le_mul_of_nonneg_right hc (by positivity)).trans (by
    rw [← mul_assoc, ← mul_inv, inv_mul_le_iff₀ (by positivity)]; exact h)
end MinorSupNorm
open MinorSupNorm in
theorem t41 : UniformCellHeightBound := fun n d hn K _ _ _ S 𝒢 hd CS => by
  subst hd
  set C1 : ℝ := (max 1 CS ^ n) ^ S.card * ((2 * n + 1 : ℕ) ^ n) ^ Module.finrank ℚ K
  have hr := one_le_minorNorm_one (R := ℂ) (m := 2 * n + 1) (n + 1)
  set C2 : ℝ := (max 1 CS ^ n) ^ S.card *
    ((2 * n + 1 : ℕ) ^ n * rh (1 : Matrix (Fin (2 * n + 1)) _ ℂ) (n + 1)) ^ Module.finrank ℚ K
  have p1 : 0 < C1 := by positivity
  have p2 : 0 < C2 := by positivity
  have p3 : (0 : ℝ) < (2 * n + 1 : ℕ) * max 1 CS := by positivity
  refine ⟨min (min C1⁻¹ C2⁻¹) ((2 * n + 1 : ℕ) * max 1 CS)⁻¹, by positivity, fun γ T t g ht hT hg => ?_⟩
  have T1 : 1 ≤ T := Nat.pos_of_ne_zero fun h0 => hT.1 (by simp [h0])
  have T0 : (0 : ℝ) < T := by positivity
  have hG := 𝒢.one_le_groupNorm g
  have hq := Q_le 𝒢 CS γ T t g ht hT hg
  have rp : ∀ x : ℝ, 0 ≤ x → x ^ (-(n * Module.finrank ℚ K : ℝ)) = ((x ^ n) ^ Module.finrank ℚ K)⁻¹ := fun x hx => by
    rw [Real.rpow_neg hx, ← Nat.cast_mul, Real.rpow_natCast, pow_mul]
  have c1 := (min_le_left _ ((2 * n + 1 : ℕ) * max 1 CS)⁻¹).trans (min_le_left C1⁻¹ C2⁻¹)
  refine ⟨?_, fun h => ?_, fun h => ?_, fun a => ⟨?_, fun v hv i => ?_, ?_, fun h => finiteHeightProd_mm 𝒢.isM h a⟩⟩
  · refine le_of_eq_of_le ?_ (aux c1 p1 (by positivity) (by positivity) ((Q_a γ T1).trans hq))
    rw [rp _ (by positivity)]; simp only [mul_pow, mul_inv, inv_pow]
  · refine le_of_eq_of_le ?_ (aux c1 p1 (by positivity) (by positivity) ((Q_b γ T1 h).trans hq))
    rw [rp _ (by positivity)]; simp only [mul_pow, mul_inv, inv_pow]; ring
  · have := (tDen K ∅ _ (fB γ)).1
    refine le_of_eq_of_le ?_ (aux c1 p1 (by positivity) (by positivity) ((Q_c γ T1 h).trans hq))
    rw [rp _ (by positivity), pow_mul]; ring
  · rw [div_eq_inv_mul]
    exact aux ((min_le_right _ _).trans (inv_anti₀ (by positivity)
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _)))) (by positivity) (by positivity) (norm_nonneg _)
      (nA_vecMul_le_nG_mul_br 𝒢 hn a g)
  · have := norm_conj_mul_minorNorm_le 𝒢.isM (toV v) hn a (𝒢.mS g v) (B := max 1 CS) (by positivity)
      (fun i j => (hg v hv i j).1.trans (le_max_right _ _)) i
    rw [𝒢.finiteComponent_mul, 𝒢.mS_rho_eq_mv _ hv, mul_assoc]
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg (norm_nonneg _) (minorSup_nonneg _ _))).trans
      ((inv_mul_le_iff₀ p3).2 this)
  · rw [pow_mul]
    exact (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) (𝒢.Hg_pos _ _).le).trans
      ((inv_mul_le_iff₀ p2).2 (Hg_le 𝒢 CS a g hg))
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (rowsFrom PrimeTo)
namespace MinorSupNorm
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
theorem le_prod_mul_of_succ_le {f c : ℕ → ℝ} (n j : ℕ) (c0 : ∀ k, 0 ≤ c k) (h : ∀ k, n < k → k < n + 1 + j → f (k + 1) ≤ c k * f k) :
    f (n + 1 + j) ≤ (∏ k ∈ Finset.Ico (n + 1) (n + 1 + j), c k) * f (n + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (by omega), mul_right_comm, mul_comm]
    exact (h _ (by omega) (by omega)).trans (mul_le_mul_of_nonneg_left (ih fun k a b => h k a (by omega)) (c0 _))
theorem one_le_prod_mul_minorSup {R : Type} [NormedField R] (a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R) {c : ℕ → ℝ}
    (c0 : ∀ k, 0 ≤ c k) (h : ∀ k, n < k → k ≤ 2 * n → rh a (k + 1) ≤ c k * rh a k) :
    1 ≤ (∏ k ∈ Finset.Ioo n (2 * n + 1), c k) * rh a (n + 1) := by
  have := le_prod_mul_of_succ_le (f := rh a) n n c0 fun k p q => h k p (by omega)
  rwa [minorSup_eq_one_of_le a (by omega), show Finset.Ico (n + 1) (n + 1 + n) = Finset.Ioo n (2 * n + 1) by
    ext; simp; omega] at this
theorem one_le_tau_mul_minorNorm {R : Type} [NormedField R] {a : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) R} (ha : a.det ≠ 0) :
    1 ≤ tau n a * rh a (n + 1) :=
  one_le_prod_mul_minorSup a (fun _ => le_max_of_le_left (div_nonneg (minorSup_nonneg _ _) (minorSup_nonneg _ _))) fun k _ _ =>
    (div_le_iff₀ (minorSup_pos_of_det_ne_zero ha k)).1 (le_max_right _ _)
variable (𝒢 : SemilocalUnitaryGroup S n)
theorem j_cont (a b) : Continuous fun g => (𝒢.j g).val a b :=
  (Units.continuous_val.comp 𝒢.j_cont).matrix_elem a b
theorem continuous_minorNorm (x k) : Continuous fun g => rh (𝒢.mC g x) k :=
  (continuous_pi fun _ => Continuous.matrix_det (continuous_matrix fun _ _ =>
    (LocalHarmonicAnalysis.FlathNumberField.continuous_complexComponent x).comp (j_cont 𝒢 _ _))).norm
def tt (g : 𝒢.G) : ℝ := ∏ x, tau n (𝒢.mC g x)
theorem one_le_tt (g) : 1 ≤ tt 𝒢 g := Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
  fun _ _ => one_le_tau (𝒢.complexComponent_det_ne_zero _ _)
theorem tt_cont : Continuous (tt 𝒢) := continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun _ _ =>
  ((continuous_minorNorm 𝒢 x _).div (continuous_minorNorm 𝒢 x _) fun _ => (minorSup_pos_of_det_ne_zero (𝒢.complexComponent_det_ne_zero _ _) _).ne').max
    ((continuous_minorNorm 𝒢 x _).div (continuous_minorNorm 𝒢 x _) fun _ => (minorSup_pos_of_det_ne_zero (𝒢.complexComponent_det_ne_zero _ _) _).ne')
theorem tt_uni {ν : RationalUnitaryGroup K n} (h : SymplecticTransfer.UniT ν.1) (g) : tt 𝒢 (𝒢.ρ ν * g) = tt 𝒢 g := by
  refine Finset.prod_congr rfl fun x _ => ?_
  have : ∀ k, rh (𝒢.mC (𝒢.ρ ν * g) x) k = rh (𝒢.mC g x) k := fun k => by
    rw [𝒢.complexComponent_mul, 𝒢.complexComponent_rational]; exact minorSup_unipotent_mul (h.map (σ x)) _ k
  simp only [tau, this]
theorem whittakerClass_mul_rpow {χ κ w} (h : 𝒢.W2 χ κ w) (r : ℝ) : 𝒢.W2 χ (κ - r) fun g => w g * (tt 𝒢 g ^ r : ℝ) := by
  have p : ∀ g, 0 < tt 𝒢 g := fun g => one_pos.trans_le (one_le_tt 𝒢 g)
  refine ⟨h.cont.mul (Complex.continuous_ofReal.comp ((tt_cont 𝒢).rpow_const fun g => Or.inl (p g).ne')),
    fun ν hν g => by rw [h.eqv ν hν, tt_uni 𝒢 hν, mul_assoc], ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h.inf
    refine ⟨C, fun g => ?_⟩
    have := Real.rpow_pos_of_pos (p g) r
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg this.le, neg_sub, sub_eq_neg_add]
    refine (mul_le_mul_of_nonneg_right (hC g) this.le).trans_eq ?_
    rw [mul_assoc]; exact congrArg _ (Real.rpow_add (p g) _ _).symm
  · obtain ⟨C, hC⟩ := h.fin
    exact ⟨C, fun g hg => hC g (left_ne_zero_of_mul hg)⟩
theorem exists_nhds (g₀ : 𝒢.G) : ∃ U ∈ nhds g₀, ∃ CS Λ : ℝ, ∀ g ∈ U, 𝒢.IsBoundedAtPlaces CS g ∧ 𝒢.nG g ≤ Λ := by
  have c1 : Continuous 𝒢.nG := (continuous_const.add (continuous_pi fun a => continuous_pi fun b =>
    (j_cont 𝒢 a b).fst).norm).add (continuous_pi fun a => continuous_pi fun b =>
      ((j_cont 𝒢 a b).comp continuous_inv).fst).norm
  let F : 𝒢.G → ℝ := fun g => ∑ v ∈ S, (‖fun a b => 𝒢.mS g v a b‖ + ‖fun a b => 𝒢.mS g⁻¹ v a b‖)
  have c2 : Continuous F := continuous_finsetSum _ fun v _ => (continuous_pi fun a => continuous_pi fun b =>
    (LocalHarmonicAnalysis.FlathNumberField.eV_cont v).comp (j_cont 𝒢 a b)).norm.add (continuous_pi fun a => continuous_pi fun b =>
      (LocalHarmonicAnalysis.FlathNumberField.eV_cont v).comp ((j_cont 𝒢 a b).comp continuous_inv)).norm
  refine ⟨_, Filter.inter_mem (c1.continuousAt.eventually (gt_mem_nhds (lt_add_one (𝒢.nG g₀))))
    (c2.continuousAt.eventually (gt_mem_nhds (lt_add_one (F g₀)))), F g₀ + 1, _, fun g hg => ⟨fun v hv a b => ?_, le_of_lt hg.1⟩⟩
  have h1 := (Finset.single_le_sum (f := fun v => ‖fun a b => 𝒢.mS g v a b‖ + ‖fun a b => 𝒢.mS g⁻¹ v a b‖)
    (fun _ _ => by positivity) hv).trans (le_of_lt hg.2)
  have h : ∀ g : 𝒢.G, ‖𝒢.mS g v a b‖ ≤ ‖fun a b => 𝒢.mS g v a b‖ := fun g =>
    (norm_le_pi_norm (fun b => 𝒢.mS g v a b) b).trans (norm_le_pi_norm (fun a b => 𝒢.mS g v a b) a)
  constructor <;> linarith [h g, h g⁻¹, norm_nonneg fun a b => 𝒢.mS g v a b, norm_nonneg fun a b => 𝒢.mS g⁻¹ v a b]
theorem P_le {C : ℝ} (γ : RationalUnitaryGroup K n) (g) (h : ∀ v ∈ S, C⁻¹ ≤ rh (𝒢.mS (𝒢.ρ γ * g) v) (n + 1) ∧
    rh (𝒢.mS (𝒢.ρ γ * g) v) (n + 1) ≤ C) : FiniteMinorNormProduct S γ ≤ max 1 C ^ S.card * 𝒢.CellHeight γ g * tt 𝒢 (𝒢.ρ γ * g) ^ 2 := by
  have h1 : 1 ≤ ∏ v ∈ S, max 1 C * rh (𝒢.mS (𝒢.ρ γ * g) v) (n + 1) :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v hv =>
      ((inv_le_iff_one_le_mul₀' ((minorSup_pos_of_det_ne_zero (𝒢.det_mS_ne_zero _ _) _).trans_le (h v hv).2)).1 (h v hv).1).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (minorSup_nonneg _ _))
  have h2 : 1 ≤ ∏ x, (tau n (𝒢.mC (𝒢.ρ γ * g) x) * rh (𝒢.mC (𝒢.ρ γ * g) x) (n + 1)) ^ 2 :=
    Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ =>
      one_le_pow₀ (one_le_tau_mul_minorNorm (𝒢.complexComponent_det_ne_zero _ _))
  simp only [mul_pow] at h2
  rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at h2
  refine (le_mul_of_one_le_right (finitePlaceProduct_pos γ).le (one_le_mul_of_one_le_of_one_le h1 h2)).trans_eq ?_
  rw [SemilocalUnitaryGroup.CellHeight, tt]; ring
theorem P_ge (γ : RationalUnitaryGroup K n) {Cv : SymplecticTransfer.Pf K S → ℝ} (hf : {v | Cv v ≠ 1}.Finite) (h1 : ∀ v, 1 ≤ Cv v)
    (h : ∀ v k, n < k → k ≤ 2 * n → rh (mv v.1 γ) (k + 1) ≤ Cv v * rh (mv v.1 γ) k) :
    (FiniteMinorNormProduct S γ)⁻¹ ≤ ∏ᶠ v, Cv v ^ n := by
  have hf' : Function.HasFiniteMulSupport fun v => Cv v ^ n := hf.subset fun v hv e => hv (by simp [e])
  rw [inv_le_iff_one_le_mul₀ (finitePlaceProduct_pos γ), FiniteMinorNormProduct, ← finprod_mul_distrib hf' (fin_sub S (minorSup_mv_hasFiniteMulSupport γ _))]
  refine one_le_fp fun v => ?_
  have := one_le_prod_mul_minorSup (mv v.1 γ) (c := fun _ => Cv v) (fun _ => zero_le_one.trans (h1 v)) (h v)
  rwa [Finset.prod_const, Nat.card_Ioo, show 2 * n + 1 - n - 1 = n by omega] at this
def rel (K : Type) [Field K] [NumberField K] [IsCMField K] (n : ℕ) : Setoid (RationalUnitaryGroup K n) :=
  ⟨fun γ γ' => ∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ γ = ν * γ', fun γ => ⟨1, SymplecticTransfer.UniT.one, (one_mul _).symm⟩,
    fun ⟨ν, h, e⟩ => ⟨ν⁻¹, h.inv, by rw [e, inv_mul_cancel_left]⟩,
    fun ⟨ν, h, e⟩ ⟨ν', h', e'⟩ => ⟨ν * ν', h.mul h', by rw [e, e', mul_assoc]⟩⟩
theorem reps : IsRepsN (Set.range (Quotient.out (s := rel K n))) := fun γ =>
  ⟨(Quotient.mk (rel K n) γ).out, ⟨⟨_, rfl⟩, (rel K n).symm (Quotient.mk_out (s := rel K n) γ)⟩, by
    rintro _ ⟨⟨q, rfl⟩, h⟩
    rw [Quotient.sound (s := rel K n) h, Quotient.out_eq]⟩
theorem ht_rel {γ γ' : RationalUnitaryGroup K n} (h : rel K n γ γ') : ht γ = ht γ' := by
  obtain ⟨ν, h, rfl⟩ := h
  have : pv (ν * γ') = pv γ' := funext fun p => by
    unfold pv; split_ifs
    · exact bottomMinor_unitriangular_mul h _ _ _
    · rfl
  rw [ht, ht, this]
theorem summable_height_levi_rpow {C1 : ℝ} (hs : ∀ Rp : Set (RationalUnitaryGroup K n), IsRepsN Rp → Summable fun γ : Rp => ht γ.1 ^ (-C1))
    (ha : ∀ a a', (∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ 𝒢.mm a = ν * 𝒢.mm a') → ∃ ν, SymplecticTransfer.UniT ν ∧ a = ν * a')
    {Rep : (Fin n → K) → Set (GL (Fin n) K)} (hR : IsReps Rep) (y) :
    Summable fun a : Rep y => ht (𝒢.mm a.1) ^ (-C1) := by
  have := (hs _ reps).comp_injective (i := fun a : Rep y => ⟨(Quotient.mk (rel K n) (𝒢.mm a.1)).out, _, rfl⟩)
    fun a a' e => by
      have e0 : Quotient.mk (rel K n) (𝒢.mm a.1) = Quotient.mk (rel K n) (𝒢.mm a'.1) :=
        Quotient.out_injective (congrArg Subtype.val e)
      have e1 := ha _ _ (Quotient.exact e0)
      exact Subtype.ext (((hR y).2 a.1 ((hR y).1 _ a.2)).unique ⟨a.2, 1, SymplecticTransfer.UniT.one, (one_mul _).symm⟩ ⟨a'.2, e1⟩)
  exact this.congr fun a => by simp only [Function.comp]; rw [ht_rel (Quotient.mk_out (s := rel K n) _)]
open Classical in
def Kx (W : GL (Fin n) K → ℂ) (ς b1 : ℝ) (_ : ℕ) (γ : RationalUnitaryGroup K n) (_ : ℝ) : ℂ :=
  if ∃ a, SymplecticTransfer.eA n K ᵥ* a.val = SymplecticTransfer.eA n K ∧ W a ≠ 0 ∧ γ = 𝒢.mm a then
    (FiniteMinorNormProduct S γ ^ (-(ς + 1 + n / 2)) * (∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 γ)) ^ b1 : ℝ) else 0
theorem finprod_tau_pos (γ : RationalUnitaryGroup K n) : 0 < ∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 γ) :=
  fp_pos fun _ => one_pos.trans_le (one_le_tau (mv_det _ _))
theorem fin1 {W b1} (h : W1 𝒢 b1 W) (ς : ℝ) : Fin1 S 1 0 ς b1 (Kx 𝒢 W ς b1) := by
  obtain ⟨Cv, C, hf, h1, h⟩ := h
  refine ⟨fun _ _ => continuousOn_const, Cv, 1, hf, h1, fun N _ _ γ u _ hK => ?_⟩
  unfold Kx at hK ⊢
  split_ifs at hK ⊢ with e
  · obtain ⟨a, ea, Wa, rfl⟩ := e
    refine ⟨fun v => ⟨⟨Pi.single (mid n) 1, by simp, fun i hi => ?_⟩, minorSup_mv_mm_eq_succ 𝒢.isM _ _, fun k p q =>
      (mul_le_of_le_one_left (minorSup_nonneg _ _) (norm_toV_natCast_le_one _ _)).trans ((h a ea Wa).1 v k p q)⟩, ?_⟩
    · rw [mulVec_single_one, col_apply, mv, map_apply, (𝒢.isM a).2 i _ (Or.inr le_rfl) (Or.inl hi)]
      split_ifs <;> simp
    · have := finitePlaceProduct_pos (S := S) (𝒢.mm a)
      have := finprod_tau_pos (S := S) (𝒢.mm a)
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; simp
  · exact absurd rfl hK
end MinorSupNorm
open MinorSupNorm in
theorem tAsmU : SeriesMajorantFromCells := fun hC hS _ hA n d b1 ς hn hb hς => by
  obtain ⟨C1, p1, hC⟩ := hC n d
  obtain ⟨C3, b3, p3, pb, hS⟩ := hS n d b1 C1 hn hb p1
  refine ⟨2 * n * C3 + C1 * n + 2 * C3, fun κ hκ K _ _ _ S 𝒢 hd χ w W Rep hcj hw hW hR g₀ => ?_⟩
  obtain ⟨U, hU, CS, Λ, hU'⟩ := exists_nhds 𝒢 g₀
  obtain ⟨C, hS⟩ := hS C3 le_rfl 0 le_rfl (κ - 2 * C3) (by linarith) K S 𝒢 hd χ _ 1 0 _ (whittakerClass_mul_rpow 𝒢 hw _)
    (fin1 𝒢 hW C3) CS
  obtain ⟨Cv, CW, hf, h1, hW⟩ := hW
  obtain ⟨CF, hF⟩ := hw.fin
  obtain ⟨E, hE⟩ : ∃ E : ℝ, ∀ a, ∀ g ∈ U, 𝒢.CellHeight (𝒢.mm a) g ≤ E := ⟨_, fun a g hg => (Hg_le 𝒢 CS a g (hU' g hg).1).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by have := 𝒢.one_le_groupNorm g; positivity) (pow_le_pow_left₀
      (by have := 𝒢.one_le_groupNorm g; positivity) (hU' g hg).2 _) _) (by
        have := minorSup_nonneg (1 : Matrix (Fin (2 * n + 1)) _ ℂ) (n + 1); positivity))⟩
  have hD : 1 ≤ ∏ᶠ v, Cv v ^ n := one_le_fp fun v => one_le_pow₀ (h1 v)
  refine ⟨U, hU, fun a => (max 1 CF ^ S.card * |E|) ^ C3 * (∏ᶠ v, Cv v ^ n) ^ ς * |CW| * (|C| * |Λ| ^ b3) *
    ht (𝒢.mm a.1) ^ (-C1), (summable_height_levi_rpow 𝒢 (hC K hd) (fun a a' => ((hA K n 𝒢.mm hn 𝒢.isM).2.2.2.2 a a').1) hR _).mul_left _,
    fun g hg x hx a => ?_⟩
  have hh : 0 ≤ ht (𝒢.mm a.1) := mul_nonneg (zero_le_one.trans (tDen K ∅ _ _).1) (by positivity)
  by_cases h0 : w (𝒢.ρ (𝒢.mm a.1) * g) = 0 ∨ W a.1 = 0
  · rcases h0 with h0 | h0 <;> (simp only [h0, norm_zero, zero_mul, mul_zero]; positivity)
  push Not at h0
  have ea := (hR _).1 _ a.2
  have hP := finitePlaceProduct_pos (S := S) (𝒢.mm a.1)
  have htf := finprod_tau_pos (S := S) (𝒢.mm a.1)
  have hτ := one_le_tt 𝒢 (𝒢.ρ (𝒢.mm a.1) * g)
  have hG := 𝒢.one_le_groupNorm g
  have s1 := hS 1 dvd_rfl one_ne_zero (𝒢.mm a.1) g 1 one_pos (hU' g hg).1
  rw [Kx, if_pos ⟨a.1, ea, h0.2, rfl⟩, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at s1
  simp only [Real.one_rpow, sub_self, neg_zero, Real.rpow_zero, mul_one, Nat.cast_one, one_mul] at s1
  have s2 : C * 𝒢.nG g ^ b3 * ht (𝒢.mm a.1) ^ (-C1) ≤ |C| * |Λ| ^ b3 * ht (𝒢.mm a.1) ^ (-C1) := by
    gcongr
    exacts [le_abs_self _, (hU' g hg).2.trans (le_abs_self _)]
  have s3 : FiniteMinorNormProduct S (𝒢.mm a.1) ^ C3 ≤ (max 1 CF ^ S.card * |E|) ^ C3 * tt 𝒢 (𝒢.ρ (𝒢.mm a.1) * g) ^ (2 * C3) := by
    rw [Real.rpow_mul (by positivity), ← Real.mul_rpow (by positivity) (by positivity), Real.rpow_two]
    refine Real.rpow_le_rpow hP.le ((P_le 𝒢 _ g fun v hv => hF _ h0.1 v hv _ n.le_succ).trans ?_) p3
    gcongr
    exact (hE _ g hg).trans (le_abs_self _)
  have s4 : (FiniteMinorNormProduct S (𝒢.mm a.1))⁻¹ ^ x ≤ (∏ᶠ v, Cv v ^ n) ^ ς :=
    (Real.rpow_le_rpow (by positivity) (P_ge _ hf h1 (hW a.1 ea h0.2).1) hx.1).trans
      (Real.rpow_le_rpow_of_exponent_le hD hx.2)
  have s5 : ‖W a.1‖ ≤ |CW| * (∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 (𝒢.mm a.1))) ^ b1 :=
    (hW a.1 ea h0.2).2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have e : dS S a.1 ^ (x + 1 + n / 2) = FiniteMinorNormProduct S (𝒢.mm a.1) ^ C3 * (FiniteMinorNormProduct S (𝒢.mm a.1))⁻¹ ^ x *
      FiniteMinorNormProduct S (𝒢.mm a.1) ^ (-(C3 + 1 + n / 2)) := by
    rw [← inv_inv (dS S a.1), ← finiteHeightProd_mm 𝒢.isM hcj, Real.inv_rpow hP.le, Real.inv_rpow hP.le, ← Real.rpow_neg hP.le,
      ← Real.rpow_neg hP.le, ← Real.rpow_add hP, ← Real.rpow_add hP]
    congr 1; ring
  rw [e]
  calc _ ≤ ‖w (𝒢.ρ (𝒢.mm a.1) * g)‖ * ((max 1 CF ^ S.card * |E|) ^ C3 * tt 𝒢 (𝒢.ρ (𝒢.mm a.1) * g) ^ (2 * C3) *
        (∏ᶠ v, Cv v ^ n) ^ ς * FiniteMinorNormProduct S (𝒢.mm a.1) ^ (-(C3 + 1 + n / 2))) *
        (|CW| * (∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 (𝒢.mm a.1))) ^ b1) := by gcongr
    _ = (max 1 CF ^ S.card * |E|) ^ C3 * (∏ᶠ v, Cv v ^ n) ^ ς * |CW| * (‖w (𝒢.ρ (𝒢.mm a.1) * g)‖ *
        tt 𝒢 (𝒢.ρ (𝒢.mm a.1) * g) ^ (2 * C3) * (FiniteMinorNormProduct S (𝒢.mm a.1) ^ (-(C3 + 1 + n / 2)) *
        (∏ᶠ v : SymplecticTransfer.Pf K S, tau n (mv v.1 (𝒢.mm a.1))) ^ b1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (s1.trans s2) (by positivity)).trans_eq (by ring)
end UnitaryConverseTheorem
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
section gen
variable {K : Type} [Field K] [NumberField K] {S : Finset (Pl K)} {n : ℕ} {χ : AddChar (AdeleRingProduct K) ℂ}
def chA (S : Finset (Pl K)) (χ : AddChar (AdeleRingProduct K) ℂ) : AddChar K ℂ where
  toFun := semilocalAddCharRational S χ
  map_zero_eq_one' := by simp [semilocalAddCharRational]; exact Cell.semilocalAddChar_zero
  map_add_eq_mul' := Cell.semilocalAddCharRational_add
theorem addChar_map_sum_complex {ι : Type} (ψ : AddChar K ℂ) (s : Finset ι) (f : ι → K) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, ψ.map_add_eq_mul, ih]
theorem norm_semilocalChar (h : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (x : K) : ‖semilocalAddCharRational S χ x‖ = 1 := h.nrm _
abbrev IntegralBasisIndex₄ (K : Type) [Field K] [NumberField K] := Module.Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev ResidueVectorReps (K : Type) [Field K] [NumberField K] (n N : ℕ) := Fin n × IntegralBasisIndex₄ K → Fin N
def cX {N : ℕ} (k : ResidueVectorReps K n N) (i : Fin n) : 𝓞 K := ∑ b, (k (i, b) : ℕ) • RingOfIntegers.basis K b
theorem nA_vector_nonneg {ι : Type} [Fintype ι] (x : ι → K) : 0 ≤ nA x := norm_nonneg _
theorem le_archimedeanSupNorm {ι : Type} [Fintype ι] (x : ι → K) (i) : ‖P.φ (x i)‖ ≤ nA x :=
  norm_le_pi_norm (fun i => ((φK K (x i)).1 : ArchimedeanCompletionProduct K)) i
theorem archimedeanSupNorm_le {ι : Type} [Fintype ι] {x : ι → K} {B : ℝ} (hB : 0 ≤ B) (h : ∀ i, ‖P.φ (x i)‖ ≤ B) : nA x ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 h
theorem φ_nat (T : ℕ) (x : K) : ‖P.φ (T * x)‖ = T * ‖P.φ x‖ := by
  rw [← nsmul_eq_mul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul]; simp
theorem exists_nA_cX_le_mul (K : Type) [Field K] [NumberField K] (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (k : ResidueVectorReps K n N),
    nA (fun i => (cX k i : K)) ≤ C * N := by
  refine ⟨∑ b, ‖P.φ (RingOfIntegers.basis K b : K)‖, by positivity, fun N k => archimedeanSupNorm_le (by positivity) fun i => ?_⟩
  simp only [cX, RingOfIntegers.coe_eq_algebraMap, map_sum, map_nsmul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, mul_comm, Real.norm_natCast]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast (k (i, b)).2.le) (norm_nonneg _)
theorem avg (ψ : AddChar K ℂ) {N : ℕ} (z : Fin n → K) (h : ∀ x : Fin n → 𝓞 K, ψ (N * (z ⬝ᵥ fun i => (x i : K))) = 1)
    (h0 : ∑ k : ResidueVectorReps K n N, ψ (z ⬝ᵥ fun i => (cX k i : K)) ≠ 0) (i : Fin n) (x : 𝓞 K) : ψ (z i * x) = 1 := by
  classical
  let w : Fin n × IntegralBasisIndex₄ K → K := fun p => z p.1 * (RingOfIntegers.basis K p.2 : K)
  have e : ∀ k : ResidueVectorReps K n N, ψ (z ⬝ᵥ fun i => (cX k i : K)) = ∏ p, ψ (w p) ^ (k p : ℕ) := fun k => by
    simp only [← ψ.map_nsmul_eq_pow, ← addChar_map_sum_complex, Fintype.sum_prod_type, dotProduct, cX, w,
      RingOfIntegers.coe_eq_algebraMap, map_sum, map_nsmul, Finset.mul_sum, mul_smul_comm]
  simp only [e] at h0
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) fun p (j : Fin N) => ψ (w p) ^ (j : ℕ),
    Finset.prod_ne_zero_iff] at h0
  have h1 : ∀ p, ψ (w p) = 1 := fun p => by
    have a := h (Pi.single p.1 (RingOfIntegers.basis K p.2))
    rw [show (z ⬝ᵥ fun i => ((Pi.single p.1 (RingOfIntegers.basis K p.2) : Fin n → 𝓞 K) i : K)) = w p by
      simp [dotProduct, Pi.single_apply, apply_ite ((↑) : 𝓞 K → K), w], ← nsmul_eq_mul, ψ.map_nsmul_eq_pow] at a
    have b := geom_sum_mul (ψ (w p)) N
    rw [a, sub_self, Finset.sum_range] at b
    exact sub_eq_zero.1 ((mul_eq_zero.1 b).resolve_left (h0 p (Finset.mem_univ _)))
  rw [← (RingOfIntegers.basis K).sum_repr x]
  simp only [map_sum, map_zsmul, Finset.mul_sum, mul_smul_comm, addChar_map_sum_complex,
    ψ.map_zsmul_eq_zpow]
  exact Finset.prod_eq_one fun b _ => by rw [show ψ _ = 1 from h1 (i, b), _root_.one_zpow]
theorem low (S : Finset (Pl K)) (Cs : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ SIntegerRing₂ S, x ≠ 0 → (∀ v ∈ S, ‖toV v x‖ ≤ Cs) →
    c ≤ ‖P.φ x‖ := by
  obtain ⟨m, hm, h⟩ := CellEstimates.exists_clear S Cs
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨m⁻¹, by positivity, fun x hx h0 hb => ?_⟩
  obtain ⟨a, ha⟩ := h x hx fun v hv => (norm_toV_eq_absv v x).symm.trans_le (hb v hv)
  have a0 : a ≠ 0 := fun e => by
    rw [e] at ha; exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) h0 (ha.symm.trans (by simp))
  have := (CellEstimates.one_le_nrm a0).trans (P.nrm_le a)
  rw [one_le_pow_iff_of_nonneg (norm_nonneg _) Module.finrank_pos.ne', ha, φ_nat] at this
  rwa [inv_le_iff_one_le_mul₀' m0]
theorem ex_T (S : Finset (Pl K)) : ∃ l : ℝ, 1 ≤ l ∧ ∀ X : ℝ, 1 ≤ X → ∃ T : ℕ, PrimeTo S (T : 𝓞 K) ∧ X < T ∧ T ≤ l * X := by
  obtain ⟨l, hl, h⟩ := CellEstimates.exists_prime_isPrimeToExceptionalSet S
  have l1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  refine ⟨l, l1.le, fun X hX => ?_⟩
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near hX l1
  refine ⟨l ^ (k + 1), h.pow _, by exact_mod_cast h2, ?_⟩
  push_cast; rw [pow_succ']; gcongr
theorem norm_natCast_eq_one_of_primeTo {T : ℕ} (hT : PrimeTo S (T : 𝓞 K)) {v} (hv : v ∈ S) : ‖toV v (T : K)‖ = 1 := by
  rw [norm_toV_eq_absv]; simpa using hT.absValue_eq_one_of_primeTo hv
theorem one_le_T {T : ℕ} (hT : PrimeTo S (T : 𝓞 K)) : 1 ≤ T := Nat.pos_of_ne_zero fun e => hT.1 (by simp [e])
theorem mem_sIntegers_iff {x : K} : x ∈ SIntegerRing₂ S ↔ ∀ v ∉ S, ‖toV v x‖ ≤ 1 := by simp only [norm_toV_eq_absv]; exact CellEstimates.mem_sIntegerRing_iff_finitePlaceAbs_le_one x
theorem split_sum {ι κ : Type} {G : ι → ℂ} {μ : ι → ℝ} {E : ℝ} {φ : κ → ι} (hφ : Function.Injective φ) (hG : Summable G)
    (hμ : Summable μ) (h0 : ∀ i, 0 ≤ μ i) (hE : 0 ≤ E) (h : ∀ i ∉ Set.range φ, ‖G i‖ ≤ E * μ i) :
    ‖∑' a, G (φ a) - ∑' i, G i‖ ≤ E * ∑' i, μ i := by
  rw [← hG.tsum_subtype_add_tsum_subtype_compl (Set.range φ), tsum_range G hφ, sub_add_cancel_left, norm_neg,
    ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((hμ.mul_left E).subtype _).hasSum fun i => h i.1 i.2).trans ?_
  exact (hμ.mul_left E).tsum_subtype_le _ _ (fun i => mul_nonneg hE (h0 i))
end gen
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} (𝒢 : SemilocalUnitaryGroup S n)
def nI (g : 𝒢.G) : ℝ := ‖fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)‖
theorem archimedeanEntryNorm_le {g : 𝒢.G} {B : ℝ} (hB : 0 ≤ B) (h : ∀ a b, ‖(((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)‖ ≤ B) : nI 𝒢 g ≤ B :=
  (pi_norm_le_iff_of_nonneg hB).2 fun a => (pi_norm_le_iff_of_nonneg hB).2 (h a)
theorem le_archimedeanEntryNorm (g : 𝒢.G) (a b) : ‖(((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)‖ ≤ nI 𝒢 g :=
  (norm_le_pi_norm (fun b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)) b).trans
    (norm_le_pi_norm (fun a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K)) a)
theorem archimedeanEntryNorm_mul_le (g h : 𝒢.G) : nI 𝒢 (g * h) ≤ (2 * n + 1) * (nI 𝒢 g * nI 𝒢 h) := by
  have : 0 ≤ nI 𝒢 g := norm_nonneg _
  have : 0 ≤ nI 𝒢 h := norm_nonneg _
  refine archimedeanEntryNorm_le 𝒢 (by positivity) fun a b => ?_
  rw [map_mul, Units.val_mul, mul_apply, Prod.fst_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (nI 𝒢 g * nI 𝒢 h) fun k _ => (norm_mul_le _ _).trans
    (mul_le_mul (le_archimedeanEntryNorm 𝒢 g _ _) (le_archimedeanEntryNorm 𝒢 h _ _) (norm_nonneg _) ‹_›)).trans_eq (by simp))
theorem groupNorm_mul_le (g h : 𝒢.G) : 𝒢.nG (g * h) ≤ (2 * n + 1) * (𝒢.nG g * 𝒢.nG h) := by
  have h1 := archimedeanEntryNorm_mul_le 𝒢 g h
  have h2 := archimedeanEntryNorm_mul_le 𝒢 h⁻¹ g⁻¹
  rw [← _root_.mul_inv_rev] at h2
  have a1 : 0 ≤ nI 𝒢 g := norm_nonneg _
  have a2 : 0 ≤ nI 𝒢 h := norm_nonneg _
  have a3 : 0 ≤ nI 𝒢 g⁻¹ := norm_nonneg _
  have a4 : 0 ≤ nI 𝒢 h⁻¹ := norm_nonneg _
  change 1 + nI 𝒢 _ + nI 𝒢 _ ≤ _ * ((1 + nI 𝒢 _ + nI 𝒢 _) * (1 + nI 𝒢 _ + nI 𝒢 _))
  have : (2 * n + 1 : ℝ) * (1 + nI 𝒢 g * nI 𝒢 h + nI 𝒢 h⁻¹ * nI 𝒢 g⁻¹) ≤
      (2 * n + 1) * ((1 + nI 𝒢 g + nI 𝒢 g⁻¹) * (1 + nI 𝒢 h + nI 𝒢 h⁻¹)) :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg a1 a4, mul_nonneg a3 a2]) (by positivity)
  have : (0 : ℝ) ≤ n := by positivity
  nlinarith
theorem nG_rho_le_of_norm_entries_le {γ : RationalUnitaryGroup K n} {B : ℝ} (hB : 1 ≤ B) (h : ∀ a b, ‖P.φ (mq γ a b)‖ ≤ B ∧ ‖P.φ (mq γ⁻¹ a b)‖ ≤ B) :
    𝒢.nG (𝒢.ρ γ) ≤ 3 * B := by
  have h1 : nI 𝒢 (𝒢.ρ γ) ≤ B := archimedeanEntryNorm_le 𝒢 (by linarith) fun a b => by rw [(𝒢.j_ρ γ a b).1]; exact (h a b).1
  have h2 : nI 𝒢 (𝒢.ρ γ⁻¹) ≤ B := archimedeanEntryNorm_le 𝒢 (by linarith) fun a b => by rw [(𝒢.j_ρ _ a b).1]; exact (h a b).2
  rw [map_inv] at h2
  change 1 + nI 𝒢 _ + nI 𝒢 _ ≤ _
  linarith
theorem boundedAtPlaces_integral_mul {γ : RationalUnitaryGroup K n} (h : ∀ v ∈ S, ∀ a b, ‖toV v (mq γ a b)‖ ≤ 1 ∧ ‖toV v (mq γ⁻¹ a b)‖ ≤ 1) {C : ℝ} {g : 𝒢.G}
    (hg : 𝒢.IsBoundedAtPlaces C g) : 𝒢.IsBoundedAtPlaces C (𝒢.ρ γ * g) := fun v hv a b => by
  have : 0 ≤ C := (norm_nonneg _).trans (hg v hv a b).1
  rw [_root_.mul_inv_rev, ← map_inv, 𝒢.finiteComponent_mul, 𝒢.finiteComponent_mul, 𝒢.mS_rho_eq_mv _ hv, 𝒢.mS_rho_eq_mv _ hv, mul_apply, mul_apply]
  refine ⟨IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun k _ => ?_,
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg this fun k _ => ?_⟩ <;> rw [norm_mul]
  · exact (mul_le_mul (h v hv a k).1 (hg v hv k b).1 (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  · exact (mul_le_mul (hg v hv a k).2 (h v hv k b).2 (norm_nonneg _) this).trans_eq (mul_one _)
theorem j_cont (a b) : Continuous fun g : 𝒢.G => (𝒢.j g).val a b :=
  (Units.continuous_val.comp 𝒢.j_cont).matrix_elem a b
theorem continuous_groupNorm : Continuous 𝒢.nG := by
  have : Continuous fun (g : 𝒢.G) a b => (((𝒢.j g).val a b).1 : ArchimedeanCompletionProduct K) :=
    continuous_pi fun a => continuous_pi fun b => (j_cont 𝒢 a b).fst
  exact (continuous_const.add this.norm).add (this.comp continuous_inv).norm
theorem loc_bd (g₀ : 𝒢.G) : ∃ C : ℝ, ∀ᶠ g in nhds g₀, 𝒢.IsBoundedAtPlaces C g ∧ 𝒢.nG g ≤ C := by
  have c1 : Continuous fun (g : 𝒢.G) (v : S) a b => 𝒢.mS g v.1 a b :=
    continuous_pi fun v => continuous_pi fun a => continuous_pi fun b => (LocalHarmonicAnalysis.FlathNumberField.eV_cont _).comp (j_cont 𝒢 a b)
  let F := fun g : 𝒢.G => ‖fun (v : S) a b => 𝒢.mS g v.1 a b‖
  have hF : ∀ g v (hv : v ∈ S) a b, ‖𝒢.mS g v a b‖ ≤ F g := fun g v hv a b =>
    ((norm_le_pi_norm (fun b => 𝒢.mS g v a b) b).trans (norm_le_pi_norm (fun a b => 𝒢.mS g v a b) a)).trans
      (norm_le_pi_norm (fun (v : S) a b => 𝒢.mS g v.1 a b) ⟨v, hv⟩)
  have c : Continuous fun g => F g + F g⁻¹ + 𝒢.nG g := (c1.norm.add (c1.comp continuous_inv).norm).add (continuous_groupNorm 𝒢)
  refine ⟨F g₀ + F g₀⁻¹ + 𝒢.nG g₀ + 1, (c.continuousAt.eventually (gt_mem_nhds (lt_add_one (F g₀ + F g₀⁻¹ + 𝒢.nG g₀)))).mono fun g hg => ?_⟩
  have : 0 ≤ F g := norm_nonneg _
  have : 0 ≤ F g⁻¹ := norm_nonneg _
  have := 𝒢.one_le_groupNorm g
  exact ⟨fun v hv a b => ⟨by linarith [hF g v hv a b], by linarith [hF g⁻¹ v hv a b]⟩, by linarith⟩
end UnitaryConverseTheorem.D
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ}
theorem rationalMatrix_mul (γ u : RationalUnitaryGroup K n) : mq (γ * u) = mq γ * mq u := rfl
theorem mv_mul (v : Pl K) (γ u : RationalUnitaryGroup K n) : mv v (γ * u) = mv v γ * mv v u := by
  simp only [mv, rationalMatrix_mul, Matrix.map_mul]
theorem sub_hi_mul (X Y : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) K) :
    (X * Y).submatrix (hi n) id = X.submatrix (hi n) id * Y := by
  ext a b; simp [mul_apply]
theorem sum_rev {m : ℕ} (b : Fin m) (f : Fin m → K) : ∑ j, (if b = j.rev then f j else 0) = f b.rev := by
  rw [Finset.sum_eq_single b.rev]
  · simp
  · intro j _ hj; rw [if_neg]; intro e; exact hj (by rw [e, Fin.rev_rev])
  · simp
theorem antidiagonal_mul_self : AntidiagonalMatrix₃ K (2 * n + 1) * AntidiagonalMatrix₃ K (2 * n + 1) = 1 := by
  ext a b; simp only [AntidiagonalMatrix₃, mul_apply, of_apply, one_apply, mul_ite, mul_one, mul_zero]
  rw [sum_rev]; simp [Fin.rev_inj, eq_comm]
theorem mq_inv_apply (γ : RationalUnitaryGroup K n) (a b) : mq γ⁻¹ a b = cj K (mq γ b.rev a.rev) := by
  have hγ : mq γ * AntidiagonalMatrix₃ K _ * ((mq γ).map (cj K))ᵀ = AntidiagonalMatrix₃ K _ := γ.2
  have h1 : mq γ⁻¹ * mq γ = 1 := by
    show ((γ⁻¹ * γ : RationalUnitaryGroup K n).1.val) = 1; rw [inv_mul_cancel]; rfl
  have e : mq γ⁻¹ = AntidiagonalMatrix₃ K _ * ((mq γ).map (cj K))ᵀ * AntidiagonalMatrix₃ K _ := by
    calc mq γ⁻¹ = mq γ⁻¹ * (mq γ * AntidiagonalMatrix₃ K _ * ((mq γ).map (cj K))ᵀ) * AntidiagonalMatrix₃ K _ := by
          rw [hγ, Matrix.mul_assoc, antidiagonal_mul_self, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc]
  rw [e]; simp [AntidiagonalMatrix₃, mul_apply]; rw [sum_rev]
theorem mid_rev : (mid n).rev = mid n := by ext; simp [mid, Fin.val_rev]; omega
def eN (n : ℕ) : Fin (n + 1) ≃ {i : Fin (2 * n + 1) // n ≤ i.1} where
  toFun k := ⟨⟨n + k, by omega⟩, by simp⟩
  invFun i := ⟨i.1.1 - n, by omega⟩
  left_inv k := by ext; simp
  right_inv i := by ext; simp; omega
def upperIndexEquiv (n : ℕ) : Fin n ≃ {i : Fin (2 * n + 1) // n + 1 ≤ i.1} where
  toFun k := ⟨⟨n + 1 + k, by omega⟩, by simp⟩
  invFun i := ⟨i.1.1 - n - 1, by omega⟩
  left_inv k := by ext; simp; omega
  right_inv i := by ext; simp; omega
theorem eps_fin {γ : RationalUnitaryGroup K n} (h : InP γ) (v : Pl K) (y : Fin (2 * n + 1) → Fv K v)
    (hy : ∀ i : Fin (2 * n + 1), n ≤ i.1 → (mv v γ *ᵥ y) i = if i = mid n then 1 else 0) :
    y (mid n) = toV v (cj K (mq γ (mid n) (mid n))) := by
  have h1 : mv v γ⁻¹ * mv v γ = 1 := by
    rw [← mv_mul, inv_mul_cancel, mv, show mq (1 : RationalUnitaryGroup K n) = 1 from rfl]; simp
  have e : y = mv v γ⁻¹ *ᵥ (mv v γ *ᵥ y) := by rw [mulVec_mulVec, h1, one_mulVec]
  rw [e, mulVec, dotProduct, Finset.sum_eq_single (mid n)]
  · rw [hy _ le_rfl, if_pos rfl, mul_one, mv, map_apply, mq_inv_apply, mid_rev]
  · intro k _ hk
    by_cases hn : n ≤ k.1
    · rw [hy _ hn, if_neg hk, mul_zero]
    · have : k.rev = hi n ⟨n - 1 - k.1, by omega⟩ := by ext; simp [hi, Fin.val_rev]; omega
      rw [mv, map_apply, mq_inv_apply, this, h _ _ (by simp [Fin.val_rev, mid]; omega), map_zero, map_zero, zero_mul]
  · simp
theorem minorSup_le_norm_mid_mul_succ {γ : RationalUnitaryGroup K n} (h : InP γ) (h' : ∀ j, mq γ (mid n) (lo n j) = 0) (v : Pl K) :
    rh (mv v γ) n ≤ ‖toV v (mq γ (mid n) (mid n))‖ * rh (mv v γ) (n + 1) := by
  set A := mv v γ with hA
  have hz1 : ∀ r j : Fin (2 * n + 1), n ≤ r.1 → j.1 < n → A r j = 0 := fun r j hr hj => by
    rw [hA, mv, map_apply]
    by_cases e : r.1 = n
    · rw [show r = mid n from Fin.ext e, show j = lo n ⟨j, hj⟩ from Fin.ext rfl, h', map_zero]
    · rw [show r = hi n ⟨r.1 - n - 1, by omega⟩ from Fin.ext (by simp [hi]; omega), h _ _ hj.le, map_zero]
  have hz2 : ∀ r : Fin (2 * n + 1), n < r.1 → A r (mid n) = 0 := fun r hr => by
    rw [hA, mv, map_apply, show r = hi n ⟨r.1 - n - 1, by omega⟩ from Fin.ext (by simp [hi]; omega),
      h _ _ (by simp [mid]), map_zero]
  have hR : 0 ≤ ‖toV v (mq γ (mid n) (mid n))‖ * rh A (n + 1) := mul_nonneg (norm_nonneg _) (minorSup_nonneg _ _)
  refine minorNorm_le hR fun s => ?_
  by_cases hc : ∃ c, s c = mid n
  · obtain ⟨c0, hc0⟩ := hc
    set M := (rowsFrom A n).submatrix id s with hM
    have e1 : lowerRowsMinor A n s = (M.submatrix (eN n) (eN n)).det := by rw [lowerRowsMinor, det_submatrix_equiv_self]
    rw [e1, det_succ_column _ ((eN n).symm c0), Finset.sum_eq_single 0]
    · set s' : {i : Fin (2 * n + 1) // n + 1 ≤ i.1} → Fin (2 * n + 1) :=
        fun r => s (eN n (((eN n).symm c0).succAbove ((upperIndexEquiv n).symm r))) with hs'
      have e2 : (M.submatrix (eN n) (eN n)).submatrix (Fin.succAbove 0) (((eN n).symm c0).succAbove) =
          ((rowsFrom A (n + 1)).submatrix id s').submatrix (upperIndexEquiv n) (upperIndexEquiv n) := by
        ext i k
        simp only [hM, hs', submatrix_apply, rowsFrom, id, Equiv.symm_apply_apply, Fin.succAbove_zero]
        congr 2; ext; simp [eN, upperIndexEquiv]; omega
      have e3 : (M.submatrix (eN n) (eN n)) 0 ((eN n).symm c0) = toV v (mq γ (mid n) (mid n)) := by
        simp only [hM, submatrix_apply, rowsFrom, id, Equiv.apply_symm_apply, hc0]
        rw [show ((eN n 0).1 : Fin (2 * n + 1)) = mid n from Fin.ext (by simp [eN, mid])]; rfl
      rw [e2, det_submatrix_equiv_self, e3, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_minor_le_minorSup A (n + 1) s') (norm_nonneg _)
    · intro i _ hi0
      have : (M.submatrix (eN n) (eN n)) i ((eN n).symm c0) = 0 := by
        simp only [hM, submatrix_apply, rowsFrom, id, Equiv.apply_symm_apply, hc0]
        exact hz2 _ (by simp [eN]; exact Nat.pos_of_ne_zero fun e => hi0 (Fin.ext e))
      rw [this, mul_zero, zero_mul]
    · simp
  simp only [not_exists] at hc
  by_cases hl : ∃ c, (s c).1 < n
  · obtain ⟨c, hc'⟩ := hl
    rw [lowerRowsMinor, det_eq_zero_of_column_eq_zero c fun r => hz1 _ _ r.2 hc', norm_zero]; exact hR
  simp only [not_exists, not_lt] at hl
  have hgt : ∀ c, n + 1 ≤ (s c).1 := fun c => by
    have := hl c; have := hc c
    by_contra e; exact this (Fin.ext (by simp [mid]; omega))
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun c => (⟨s c, hgt c⟩ : {i : Fin (2 * n + 1) // n + 1 ≤ i.1})) (by rw [card_rows, card_rows]; omega)
  have hf' : s x = s y := congrArg Subtype.val hf
  rw [lowerRowsMinor, det_zero_of_column_eq hxy fun r => by simp [rowsFrom, hf'], norm_zero]; exact hR
theorem finitePlaceProduct_mul_of_isIntegral (γ u : RationalUnitaryGroup K n) (hu : ∀ a b, IsIntegral ℤ (mq u a b) ∧ IsIntegral ℤ (mq u⁻¹ a b)) :
    FiniteMinorNormProduct S (γ * u) = FiniteMinorNormProduct S γ := by
  unfold FiniteMinorNormProduct
  refine finprod_congr fun v => ?_
  rw [mv_mul]
  refine minorSup_mul_integral_unit (h := mv v.1 u) (h' := mv v.1 u⁻¹) _ ?_ (fun a b => SymplecticTransfer.norm_toCompletion_integer_le_one (v := v.1) ⟨mq u a b, (hu a b).1⟩)
    (fun a b => SymplecticTransfer.norm_toCompletion_integer_le_one (v := v.1) ⟨mq u⁻¹ a b, (hu a b).2⟩) _
  rw [← mv_mul, mul_inv_cancel, mv, show mq (1 : RationalUnitaryGroup K n) = 1 from rfl]
  simp
theorem leviScalar_entry_cases {t : Kˣ} {γ : RationalUnitaryGroup K n} (h : IsLeviEmbedding (GeneralLinearGroup.scalar (Fin n) t) γ) (a b) :
    mq γ a b = 0 ∨ mq γ a b = 1 ∨ mq γ a b = t ∨ mq γ a b = (cj K t)⁻¹ := by
  have hs : ∀ i j, (GeneralLinearGroup.scalar (Fin n) t).val i j = if i = j then (t : K) else 0 := fun i j => by
    simp [Matrix.diagonal_apply]
  have hlo : ∀ i j : Fin (2 * n + 1), i.1 < n → j.1 < n → mq γ i j = if i = j then (t : K) else 0 := fun i j hi hj => by
    have := h.1 ⟨i, hi⟩ ⟨j, hj⟩
    rw [show lo n ⟨i, hi⟩ = i from Fin.ext rfl, show lo n ⟨j, hj⟩ = j from Fin.ext rfl, hs] at this
    rw [this]; simp [Fin.ext_iff]
  have h1 : mq γ⁻¹ * mq γ = 1 := by
    show ((γ⁻¹ * γ : RationalUnitaryGroup K n).1.val) = 1; rw [inv_mul_cancel]; rfl
  have hinv : ∀ d c : Fin (2 * n + 1), c.1 < n → mq γ⁻¹ d c = if d = c then (t : K)⁻¹ else 0 := fun d c hc => by
    have e : (mq γ⁻¹ * mq γ) d c = (1 : Matrix _ _ K) d c := by rw [h1]
    rw [mul_apply, Finset.sum_eq_single c, hlo c c hc hc, if_pos rfl, one_apply] at e
    · have e' : mq γ⁻¹ d c = (if d = c then 1 else 0) * (t : K)⁻¹ := by
        rw [← e, mul_inv_cancel_right₀ t.ne_zero]
      rw [e']; split_ifs <;> simp
    · intro k _ hk
      by_cases hkn : k.1 < n
      · rw [hlo k c hkn hc, if_neg hk, mul_zero]
      · rw [h.2 k c (Or.inr hc.le) (Or.inl (not_lt.1 hkn)), if_neg hk, mul_zero]
    · simp
  by_cases hab : a.1 < n ∧ b.1 < n
  · rw [hlo a b hab.1 hab.2]; split_ifs
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  by_cases hab' : n < a.1 ∧ n < b.1
  · have := mq_inv_apply γ⁻¹ a b
    rw [inv_inv] at this
    rw [this, hinv _ _ (by simp [Fin.val_rev]; omega)]
    by_cases e : a = b
    · subst e; right; right; right; simp
    · rw [if_neg (fun e' => e (Fin.rev_injective e'.symm)), map_zero]; exact Or.inl rfl
  rw [h.2 a b (by omega) (by omega)]; split_ifs
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
theorem cell_f {γ : RationalUnitaryGroup K n} (v : Pl K) (y : Fin (2 * n + 1) → Fv K v) {ε B : ℝ}
    (h1 : ‖y - Pi.single (mid n) 1‖ ≤ ε)
    (hy : ∀ i : Fin (2 * n + 1), n ≤ i.1 → (mv v γ *ᵥ y) i = if i = mid n then 1 else 0)
    (m : K) (hB : ∀ p, ‖toV v (m * fB γ p)‖ ≤ B) (i) : ‖toV v (m * fv γ i)‖ ≤ ε * B := by
  have hz : ∀ k, ∑ j, toV v (mq γ (hi n k) j) * y j = 0 := fun k => by
    have := hy (hi n k) (by simp [hi]; omega)
    rw [if_neg (fun e => by have := congrArg Fin.val e; simp [hi, mid] at this; omega)] at this
    simpa [mulVec, dotProduct, mv] using this
  have key : ∑ j, toV v (m * fB γ (i, j)) * y j = 0 := by
    simp only [fB, mul_apply, submatrix_apply, id, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    have := hz k
    calc _ = toV v m * toV v ((lowerLeftBlock₂ γ)⁻¹ i k) * ∑ j, toV v (mq γ (hi n k) j) * y j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have e2 : toV v (m * fv γ i) = -∑ j, toV v (m * fB γ (i, j)) * (y - Pi.single (mid n) 1 : Fin (2 * n + 1) → Fv K v) j := by
    simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, key, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_sub, neg_neg]; rfl
  have hε : 0 ≤ ε := (norm_nonneg _).trans h1
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (i, mid n))
  rw [e2, norm_neg]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun j _ => ?_
  rw [norm_mul, mul_comm ε]
  exact mul_le_mul (hB _) ((norm_le_pi_norm _ j).trans h1) (norm_nonneg _) hB0
theorem fB_eq_sum_fB_mul {γ u : RationalUnitaryGroup K n} (h : lowerLeftBlock₂ (γ * u) = lowerLeftBlock₂ γ) (i j) :
    fB γ (i, j) = ∑ k, fB (γ * u) (i, k) * mq u⁻¹ k j := by
  have e : mq γ = mq (γ * u) * mq u⁻¹ := by rw [← rationalMatrix_mul, mul_inv_cancel_right]
  simp only [fB, h]
  rw [← mul_apply, Matrix.mul_assoc, ← sub_hi_mul, ← e]
theorem br_unipotent_mul (𝒢 : SemilocalUnitaryGroup S n) {ν : RationalUnitaryGroup K n} (h : SymplecticTransfer.UniT ν.1) (g) : 𝒢.br (𝒢.ρ ν * g) = 𝒢.br g := by
  have key : ∀ w k, rh (𝒢.mC (𝒢.ρ ν * g) w) k = rh (𝒢.mC g w) k := fun w k => by
    rw [SemilocalUnitaryGroup.complexComponent_mul, SemilocalUnitaryGroup.complexComponent_rational, minorSup_triangular_mul _ _ _ fun i j _ hij => ?_]
    · simp [h _ _ le_rfl]
    · simp [h i j hij.le, one_apply_ne hij.ne']
  simp only [SemilocalUnitaryGroup.br, key]
theorem detNormOutside_pos_gl (a : GL (Fin n) K) : 0 < dS S a := 
  fp_pos fun _ => norm_pos_iff.2 ((map_ne_zero _).2 (det_map_ne a (RingHom.id K)))
theorem dS_eq_dS_scalar_mul_mul_pow {T : ℕ} {t : Kˣ} (ht : t.val = T) (hT : PrimeTo S (T : 𝓞 K)) (a : GL (Fin n) K) :
    dS S a = dS S (GeneralLinearGroup.scalar (Fin n) t * a) * (T : ℝ) ^ (Module.finrank ℚ K * n) := by
  have hT0 : (T : K) ≠ 0 := by have := hT.1; exact_mod_cast fun h => this (by exact_mod_cast h)
  have hs : (GeneralLinearGroup.scalar (Fin n) t).val = Matrix.diagonal fun _ => (T : K) := by
    ext i j; simp [ht, Matrix.diagonal_apply, ← Matrix.diagonal_natCast']
  have hd : ∀ v : SymplecticTransfer.Pf K S, ‖toV v.1 (GeneralLinearGroup.scalar (Fin n) t * a).val.det‖ =
      ‖toV v.1 (T : K)‖ ^ n * ‖toV v.1 a.val.det‖ := fun v => by
    rw [Units.val_mul, det_mul, hs, det_diagonal]
    simp
  have hP : ∏ᶠ v : SymplecticTransfer.Pf K S, ‖toV v.1 (T : K)‖ = ((T : ℝ) ^ Module.finrank ℚ K)⁻¹ := by
    simp only [norm_toV_eq_absv]
    rw [finprod_subtype_eq_finprod_cond (f := fun v => CellEstimates.finitePlaceAbs₂ v (T : K)) (fun v => v ∉ S)]
    have := hT.finiteAbsOutside_eq
    rw [CellEstimates.nrm_natCast] at this
    simpa [CellEstimates.finiteAbsOutside] using this
  have ha0 : a.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 a.isUnit).ne_zero
  have hfa := fin_sub S (hasFiniteMulSupport_norm_toCompletion ha0)
  have hft := fin_sub S (hasFiniteMulSupport_norm_toCompletion hT0)
  unfold dS
  rw [finprod_congr hd, finprod_mul_distrib (f := fun v : SymplecticTransfer.Pf K S => ‖toV v.1 (T : K)‖ ^ n) (hft.pow n) hfa,
    ← finprod_pow hft, hP]
  have : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero fun e => hT.1 (by simp [e])
  rw [pow_mul, inv_pow, mul_comm ((_ : ℝ)⁻¹), mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
theorem le_hf {ι : Type} [Fintype ι] (x : ι → K) (v : Pl K) (i) : ‖toV v (x i)‖ ≤ hf ∅ x := by
  classical
  let v' : SymplecticTransfer.Pf K ∅ := ⟨v, by simp⟩
  have h1 : ∏ᶠ w : SymplecticTransfer.Pf K ∅, (if w = v' then max 1 ‖fun i => toV w.1 (x i)‖ else 1) = max 1 ‖fun i => toV v'.1 (x i)‖ :=
    (finprod_eq_single _ v' fun w hw => if_neg hw).trans (if_pos rfl)
  refine (le_max_of_le_right (norm_le_pi_norm (fun i => toV v (x i)) i)).trans (h1 ▸ fp_le (hf_fin ∅ x) (fun w => ?_) fun w => ?_)
  · split_ifs <;> simp
  · split_ifs with h
    · exact le_rfl
    · exact le_max_left _ _
end UnitaryConverseTheorem.D
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
def MonomialBoundFactor (e ς b0 b3 C3 Λ N T : ℝ) : ℝ := Λ ^ (e * ς + ς + b3) * (N * T) ^ (3 * b3 + e + e * b0 + e * C3)
section num
variable {N T Λ G c c' u e d σ C3 b0 b3 Δ : ℝ} (hN : 1 ≤ N) (hT : 1 ≤ T) (hG : 1 ≤ G) (hΛ : G ≤ Λ) (hc : 0 < c) (hu : 0 < u)
  (he : 0 ≤ e) (hσ : 0 ≤ σ) (h3 : 0 ≤ C3) (h0 : 0 ≤ b0) (hb : 0 ≤ b3)
theorem ex_exp {x : ℝ} (h : 0 < x) : ∃ a, x = Real.exp a := ⟨_, (Real.exp_log h).symm⟩
include hN hT hG hΛ hc hu he hσ h3 h0 hb
theorem rpow_mul_le_monomialBoundFactor (hd : 1 ≤ d) : N ^ e * T ^ (e * b0) * ((u / T ^ e) ^ (1 * (σ + C3)) * (c * (G * T) ^ (-e) * T ^ d) ^ (-σ) *
    ((N * T) ^ (3 : ℝ) * Λ) ^ b3) ≤ c ^ (-σ) * u ^ (σ + C3) * MonomialBoundFactor e (σ + C3) b0 b3 C3 Λ N T * T ^ (-σ) := by
  obtain ⟨N, rfl⟩ := ex_exp (one_pos.trans_le hN)
  obtain ⟨T, rfl⟩ := ex_exp (one_pos.trans_le hT)
  obtain ⟨Λ, rfl⟩ := ex_exp (one_pos.trans_le (hG.trans hΛ))
  obtain ⟨G, rfl⟩ := ex_exp (one_pos.trans_le hG)
  obtain ⟨c, rfl⟩ := ex_exp hc
  obtain ⟨u, rfl⟩ := ex_exp hu
  simp only [MonomialBoundFactor, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp, Real.one_le_exp_iff] at *
  have hΛ0 := hG.trans hΛ
  nlinarith [mul_nonneg (mul_nonneg he hσ) (sub_nonneg.2 hΛ), mul_nonneg (mul_nonneg he h3) hΛ0, mul_nonneg hσ hΛ0,
    mul_nonneg h3 hΛ0, mul_nonneg (mul_nonneg he h3) hT, mul_nonneg (mul_nonneg he h3) hN, mul_nonneg he hT,
    mul_nonneg (mul_nonneg he h0) hN, mul_nonneg (mul_nonneg hσ hT) (sub_nonneg.2 hd)]
theorem rpow_mul_le_monomialBoundFactor_two_constants (hc' : 0 < c') : N ^ e * T ^ (e * b0) * ((u / T ^ e) ^ (1 * (σ + C3)) * (c * (G * T) ^ (-e)) ^ (-σ) *
    ((N * T) ^ (3 : ℝ) * Λ) ^ b3 * (c' * T / Λ) ^ (-(σ + C3))) ≤
      c ^ (-σ) * c' ^ (-(σ + C3)) * u ^ (σ + C3) * MonomialBoundFactor e (σ + C3) b0 b3 C3 Λ N T * T ^ (-σ) := by
  obtain ⟨N, rfl⟩ := ex_exp (one_pos.trans_le hN)
  obtain ⟨T, rfl⟩ := ex_exp (one_pos.trans_le hT)
  obtain ⟨Λ, rfl⟩ := ex_exp (one_pos.trans_le (hG.trans hΛ))
  obtain ⟨G, rfl⟩ := ex_exp (one_pos.trans_le hG)
  obtain ⟨c, rfl⟩ := ex_exp hc
  obtain ⟨c', rfl⟩ := ex_exp hc'
  obtain ⟨u, rfl⟩ := ex_exp hu
  simp only [MonomialBoundFactor, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp, Real.one_le_exp_iff] at *
  have hΛ0 := hG.trans hΛ
  nlinarith [mul_nonneg (mul_nonneg he hσ) (sub_nonneg.2 hΛ), mul_nonneg (mul_nonneg he h3) hΛ0,
    mul_nonneg (mul_nonneg he h3) hT, mul_nonneg (mul_nonneg he h3) hN, mul_nonneg he hT,
    mul_nonneg (mul_nonneg he h0) hN, mul_nonneg h3 hT]
theorem rpow_mul_le_monomialBoundFactor_neg_exponent (hΔ : 0 < Δ) : N ^ e * T ^ (e * b0) * ((u / T ^ e) ^ (-1 * (σ + C3)) * (c * G ^ (-e) * T ^ e * Δ) ^ (-σ) *
    ((N * T) ^ (3 : ℝ) * Λ) ^ b3) ≤ c ^ (-σ) * u ^ (-(σ + C3)) * MonomialBoundFactor e (σ + C3) b0 b3 C3 Λ N T * Δ ^ (-σ) := by
  obtain ⟨N, rfl⟩ := ex_exp (one_pos.trans_le hN)
  obtain ⟨T, rfl⟩ := ex_exp (one_pos.trans_le hT)
  obtain ⟨Λ, rfl⟩ := ex_exp (one_pos.trans_le (hG.trans hΛ))
  obtain ⟨G, rfl⟩ := ex_exp (one_pos.trans_le hG)
  obtain ⟨c, rfl⟩ := ex_exp hc
  obtain ⟨Δ, rfl⟩ := ex_exp hΔ
  obtain ⟨u, rfl⟩ := ex_exp hu
  simp only [MonomialBoundFactor, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp, Real.one_le_exp_iff] at *
  have hΛ0 := hG.trans hΛ
  nlinarith [mul_nonneg (mul_nonneg he hσ) (sub_nonneg.2 hΛ), mul_nonneg (mul_nonneg he h3) hΛ0, mul_nonneg hσ hΛ0,
    mul_nonneg h3 hΛ0, mul_nonneg (mul_nonneg he h3) hN, mul_nonneg he hT, mul_nonneg (mul_nonneg he h0) hN]
end num
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} (𝒢 : SemilocalUnitaryGroup S n)
def KernelMinorEstimate (w : 𝒢.G → ℂ) (Kx : ℕ → RationalUnitaryGroup K n → ℝ → ℂ) (lev : ℕ) (sg σ C1 C3 b3 : ℝ) : Prop :=
  ∀ CS : ℝ, ∃ C : ℝ, ∀ N, lev ∣ N → N ≠ 0 → ∀ (γ : RationalUnitaryGroup K n) g, ∀ u > 0, 𝒢.IsBoundedAtPlaces CS g →
    ‖w (𝒢.ρ γ * g) * Kx N γ u‖ ≤ C * u ^ (sg * (σ + C3)) * 𝒢.CellHeight γ g ^ (-σ) * (N * 𝒢.nG g) ^ b3 * ht γ ^ (-C1) *
      𝒢.br (𝒢.ρ γ * g) ^ (-(σ + C3))
def Gd (C : ℝ) (N : ℕ) (u : RationalUnitaryGroup K n) : Prop := (∀ a b, IsIntegral ℤ (mq u a b) ∧ IsIntegral ℤ (mq u⁻¹ a b)) ∧
  ∀ a b, ‖P.φ (mq u a b)‖ ≤ C * N ^ 2 ∧ ‖P.φ (mq u⁻¹ a b)‖ ≤ C * N ^ 2
theorem int_le {x : K} (h : IsIntegral ℤ x) (v : Pl K) : ‖toV v x‖ ≤ 1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := v) (⟨x, h⟩ : 𝓞 K)
theorem φ_one : ‖P.φ (1 : K)‖ = 1 := by rw [map_one, norm_one]
theorem Gd_one_of_one_le {C : ℝ} (hC : 1 ≤ C) {N : ℕ} (hN : N ≠ 0) : Gd C N (1 : RationalUnitaryGroup K n) := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h : (1 : ℝ) ≤ C * N ^ 2 := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ this)
  have e : ∀ a b, mq (1 : RationalUnitaryGroup K n) a b = if a = b then 1 else 0 := fun a b => one_apply
  rw [Gd, inv_one]
  refine ⟨fun a b => and_self_iff.2 ?_, fun a b => and_self_iff.2 ?_⟩ <;> rw [e] <;> split_ifs
  exacts [isIntegral_one, isIntegral_zero, φ_one.trans_le h, by simp; positivity]
theorem ht_pos (γ : RationalUnitaryGroup K n) : 0 < ht γ := mul_pos (one_pos.trans_le (tDen K ∅ _ _).1) (one_pos.trans_le (le_max_left _ _))
theorem one_le_bracket₂ (g : 𝒢.G) : 1 ≤ 𝒢.br g :=
  Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun _ _ => le_add_of_nonneg_right (div_nonneg (minorSup_nonneg _ _) (minorSup_nonneg _ _))
theorem leviScalar_entry_and_inv_entry_of_cases {T : ℕ} {t : Kˣ} (ht : t.val = T) (a b) (Q : K → Prop) (h0 : Q 0) (h1 : Q 1) (h2 : Q T) (h3 : Q (T : K)⁻¹) :
    Q (mq (𝒢.mm (GeneralLinearGroup.scalar (Fin n) t)) a b) ∧ Q (mq (𝒢.mm (GeneralLinearGroup.scalar (Fin n) t))⁻¹ a b) := by
  rw [← map_inv, ← map_inv]
  constructor
  · rcases leviScalar_entry_cases (𝒢.isM (GeneralLinearGroup.scalar (Fin n) t)) a b with h | h | h | h <;> rw [h] <;> simpa [ht]
  · rcases leviScalar_entry_cases (𝒢.isM (GeneralLinearGroup.scalar (Fin n) t⁻¹)) a b with h | h | h | h <;> rw [h] <;> simpa [ht]
theorem boundedAtPlaces_leviScalar_mul {T : ℕ} {t : Kˣ} (ht : t.val = T) (hT : PrimeTo S (T : 𝓞 K)) {C : ℝ} {g : 𝒢.G} (hg : 𝒢.IsBoundedAtPlaces C g) :
    𝒢.IsBoundedAtPlaces C (𝒢.mT t * g) := boundedAtPlaces_integral_mul 𝒢 (fun v hv a b => leviScalar_entry_and_inv_entry_of_cases 𝒢 ht a b (fun x => ‖toV v x‖ ≤ 1) (by simp) (by simp)
      (norm_natCast_eq_one_of_primeTo hT hv).le (by rw [map_inv₀, norm_inv, norm_natCast_eq_one_of_primeTo hT hv, inv_one])) hg
theorem nG_mT_le {T : ℕ} {t : Kˣ} (ht : t.val = T) (hT : 1 ≤ T) : 𝒢.nG (𝒢.mT t) ≤ 3 * T := by
  have h : (1 : ℝ) ≤ T := by exact_mod_cast hT
  refine nG_rho_le_of_norm_entries_le 𝒢 h fun a b => leviScalar_entry_and_inv_entry_of_cases 𝒢 ht a b (fun x => ‖P.φ x‖ ≤ T) (by simp) (φ_one.trans_le h)
    (by simpa only [mul_one, φ_one] using (φ_nat T (1 : K)).le) ?_
  have := φ_nat T (T : K)⁻¹
  rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 (by omega)), φ_one] at this
  nlinarith [norm_nonneg (P.φ (T : K)⁻¹)]
theorem Hg_mul (γ : RationalUnitaryGroup K n) {u : RationalUnitaryGroup K n} (hu : ∀ a b, IsIntegral ℤ (mq u a b) ∧ IsIntegral ℤ (mq u⁻¹ a b)) (g) :
    𝒢.CellHeight γ (𝒢.ρ u * g) = 𝒢.CellHeight (γ * u) g := by
  simp only [SemilocalUnitaryGroup.CellHeight, finitePlaceProduct_mul_of_isIntegral γ u hu, map_mul, mul_assoc]
variable {𝒢} {w : 𝒢.G → ℂ} {Kx : ℕ → RationalUnitaryGroup K n → ℝ → ℂ} {lev : ℕ} {sg σ C1 C3 b3 : ℝ}
theorem term_estimate_height_decay (h : KernelMinorEstimate 𝒢 w Kx lev sg σ C1 C3 b3) (hσ : 0 ≤ σ) (h3 : 0 ≤ C3) (hb : 0 ≤ b3) (CS : ℝ) {Cu : ℝ} (hu : 1 ≤ Cu) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, lev ∣ N → N ≠ 0 → ∀ (γ u : RationalUnitaryGroup K n) (T : ℕ) (t : Kˣ) g (Λ x H β : ℝ), Gd Cu N u → t.val = T →
      PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ → 0 < x → 0 < H → H ≤ 𝒢.CellHeight (γ * u) (𝒢.mT t * g) → 0 < β →
      β ≤ 𝒢.br (𝒢.ρ γ * (𝒢.ρ u * (𝒢.mT t * g))) → ‖w (𝒢.ρ γ * (𝒢.ρ u * (𝒢.mT t * g))) * Kx N γ x‖ ≤
        C * ht γ ^ (-C1) * (x ^ (sg * (σ + C3)) * H ^ (-σ) * (((N : ℝ) * T) ^ (3 : ℝ) * Λ) ^ b3 * β ^ (-(σ + C3))) := by
  obtain ⟨C, hC⟩ := h CS
  refine ⟨|C| * (9 * (2 * n + 1) ^ 2 * Cu) ^ b3, by positivity,
    fun N hl hN γ u T t g Λ x H β hu' ht hT hg hΛ hx hH hH' hβ hβ' => ?_⟩
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast one_le_T hT
  have := hC N hl hN γ _ x hx (boundedAtPlaces_integral_mul 𝒢 (fun v _ a b => ⟨int_le (hu'.1 a b).1 v, int_le (hu'.1 a b).2 v⟩)
    (boundedAtPlaces_leviScalar_mul 𝒢 ht hT hg))
  rw [Hg_mul 𝒢 γ hu'.1] at this
  have g1 := 𝒢.one_le_groupNorm g
  have g2 := 𝒢.one_le_groupNorm (𝒢.ρ u)
  have g3 := 𝒢.one_le_groupNorm (𝒢.mT t)
  have g4 := 𝒢.one_le_groupNorm (𝒢.mT t * g)
  have g5 := 𝒢.one_le_groupNorm (𝒢.ρ u * (𝒢.mT t * g))
  have s : N * 𝒢.nG (𝒢.ρ u * (𝒢.mT t * g)) ≤ (9 * (2 * n + 1) ^ 2 * Cu) * (((N : ℝ) * T) ^ (3 : ℝ) * Λ) := by
    have a1 := nG_rho_le_of_norm_entries_le 𝒢 (one_le_mul_of_one_le_of_one_le hu (one_le_pow₀ N1)) hu'.2
    have a2 := nG_mT_le 𝒢 ht (one_le_T hT)
    have a3 : (T : ℝ) ≤ T ^ 3 := le_self_pow₀ T1 (by norm_num)
    calc _ ≤ N * ((2 * n + 1) * (3 * (Cu * N ^ 2) * ((2 * n + 1) * (3 * (T : ℝ) ^ 3 * Λ)))) := by
          refine mul_le_mul_of_nonneg_left ((groupNorm_mul_le 𝒢 _ _).trans ?_) (by positivity)
          gcongr
          refine (groupNorm_mul_le 𝒢 _ _).trans ?_
          gcongr; linarith
      _ = _ := by rw [show (3 : ℝ) = (3 : ℕ) from by norm_num, Real.rpow_natCast]; push_cast; ring
  have p := ht_pos γ
  have Λ0 : 0 ≤ Λ := by linarith
  refine this.trans ?_
  calc _ ≤ |C| * x ^ (sg * (σ + C3)) * H ^ (-σ) * ((9 * (2 * n + 1) ^ 2 * Cu) * (((N : ℝ) * T) ^ (3 : ℝ) * Λ)) ^ b3 *
        UnitaryConverseTheorem.ht γ ^ (-C1) * β ^ (-(σ + C3)) := by
        have := 𝒢.Hg_pos (γ * u) (𝒢.mT t * g)
        have := hβ.trans_le hβ'
        gcongr ?_ * _ * ?_ * ?_ * _ * ?_
        exacts [le_abs_self _, Real.rpow_le_rpow_of_nonpos hH hH' (by linarith), by gcongr,
          Real.rpow_le_rpow_of_nonpos hβ hβ' (by linarith)]
    _ = _ := by rw [Real.mul_rpow (by positivity) (by positivity)]; ring
end UnitaryConverseTheorem.D
end
end
section
open NumberField IsDedekindDomain Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.D
open AdelicSymplecticBasics (Pl Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct ArchimedeanCompletionProduct φK eC eV)
open CellEstimates (SIntegerRing₂ PrimeTo nrm rowsFrom)
variable {K : Type} [Field K] [NumberField K] [IsCMField K] {S : Finset (Pl K)} {n : ℕ} (𝒢 : SemilocalUnitaryGroup S n)
abbrev ea (a : GL (Fin n) K) : Fin n → K := SymplecticTransfer.eA n K ᵥ* a.val
abbrev ee (K : Type) [Field K] [NumberField K] (n : ℕ) : ℝ := n * Module.finrank ℚ K
abbrev sc (n : ℕ) (t : Kˣ) : GL (Fin n) K := GeneralLinearGroup.scalar (Fin n) t
def CellHeightLowerBound : Prop := ∀ CS : ℝ, ∃ c : ℝ, 0 < c ∧
  ∀ (γ : RationalUnitaryGroup K n) (T : ℕ) (t : Kˣ) g, t.val = T → PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g →
    c * (𝒢.nG g * T) ^ (-ee K n) ≤ 𝒢.CellHeight γ (𝒢.mT t * g) ∧
    (¬ InP γ → c * (𝒢.nG g * T) ^ (-ee K n) * (T : ℝ) ^ (Module.finrank ℚ K : ℝ) ≤ 𝒢.CellHeight γ (𝒢.mT t * g)) ∧
    ((lowerLeftBlock₂ γ).det ≠ 0 → c * 𝒢.nG g ^ (-ee K n) * (T : ℝ) ^ ee K n * (hf ∅ (fB γ) *
      max 1 (nA fun i => fv γ i / T)) ≤ 𝒢.CellHeight γ (𝒢.mT t * g)) ∧
    ∀ a, c * (nA (ea a) / 𝒢.nG g) ≤ 𝒢.br (𝒢.ρ (𝒢.mm a) * g) ∧
      (∀ v ∈ S, ∀ i, c * ‖toV v (cj K (ea a i))‖ * rh (𝒢.mS (𝒢.ρ (𝒢.mm a) * g) v) (n + 1) ≤
        rh (𝒢.mS (𝒢.ρ (𝒢.mm a) * g) v) (n + 2))
variable {𝒢} {b0 b1 σ C3 κ : ℝ}
structure Hy (𝒟 : Data 𝒢 b0 b1 (σ + C3) κ) (C1 b3 Cu : ℝ) (uc : (Fin n → 𝓞 K) → RationalUnitaryGroup K n) : Prop where
  hn : 1 ≤ n
  h0 : 0 ≤ b0
  hσ : 0 ≤ σ
  h3 : 0 ≤ C3
  hb : 0 ≤ b3
  hu : 1 ≤ Cu
  sA : KernelMinorEstimate 𝒢 𝒟.wA 𝒟.KA 𝒟.lev 1 σ C1 C3 b3
  sB : KernelMinorEstimate 𝒢 𝒟.wB 𝒟.KB 𝒟.lev (-1) σ C1 C3 b3
  l41 : CellHeightLowerBound 𝒢
  cnt : Summable fun γ : 𝒟.Rp => ht γ.1 ^ (-C1)
  gd : ∀ N, N ≠ 0 → ∀ k : ResidueVectorReps K n N, Gd Cu N (uc (cX k))
  conj : ∀ c a, SymplecticTransfer.UniT (𝒢.mm a * uc c * (𝒢.mm a)⁻¹).1 ∧
    rationalSuperdiagSum (𝒢.mm a * uc c * (𝒢.mm a)⁻¹) = ea a ⬝ᵥ fun i => 2 * (c i : K)
  cell : ∀ c, ∀ γ : RationalUnitaryGroup K n, (InP (γ * uc c) ↔ InP γ) ∧ lowerLeftBlock₂ (γ * uc c) = lowerLeftBlock₂ γ ∧
    ((lowerLeftBlock₂ γ).det ≠ 0 → ∀ i, fv (γ * uc c) i = fv γ i + 2 * (c i : K))
  inP : ∀ γ : RationalUnitaryGroup K n, InP γ → mq γ (mid n) (mid n) * cj K (mq γ (mid n) (mid n)) = 1 ∧ (∀ j, mq γ (mid n) (lo n j) = 0) ∧
    (mq γ (mid n) (mid n) = 1 → ∃ (ν : RationalUnitaryGroup K n) (a : _), SymplecticTransfer.UniT ν.1 ∧ γ = ν * 𝒢.mm a)
  mmN : ∀ a a', (∃ ν : RationalUnitaryGroup K n, SymplecticTransfer.UniT ν.1 ∧ 𝒢.mm a = ν * 𝒢.mm a') ↔ ∃ ν, SymplecticTransfer.UniT ν ∧ a = ν * a'
variable (𝒟 : Data 𝒢 b0 b1 (σ + C3) κ)
def FirstKernelTerm (N : ℕ) (g : 𝒢.G) (x : ℝ) (γ : RationalUnitaryGroup K n) : ℂ := 𝒟.wA (𝒢.ρ γ * g) * 𝒟.KA N γ x
def SecondKernelTerm (N : ℕ) (g : 𝒢.G) (x : ℝ) (γ : RationalUnitaryGroup K n) : ℂ := 𝒟.wB (𝒢.ρ γ * g) * 𝒟.KB N γ x
def rho (N T : ℕ) : ℂ := (𝒟.V N : ℂ)⁻¹ * ((((T : ℝ) ^ ee K n) ^ (1 + n / 2 : ℝ) : ℝ) : ℂ)⁻¹ * 𝒟.ω T
theorem FA_unipotent_mul (N g x γ) {ν : RationalUnitaryGroup K n} (h : SymplecticTransfer.UniT ν.1) : FirstKernelTerm 𝒟 N g x (ν * γ) = FirstKernelTerm 𝒟 N g x γ := by
  rw [FirstKernelTerm, FirstKernelTerm, map_mul, mul_assoc, 𝒟.hA.eqv ν h, ← 𝒟.kernel_unipotent_mul N ν h γ]; ring
theorem rho_le {N T : ℕ} (hl : 𝒟.lev ∣ N) (hN : N ≠ 0) {t : Kˣ} (ht : t.val = T) (hT : 1 ≤ T) :
    ‖rho 𝒟 N T‖ ≤ (N : ℝ) ^ ee K n * (T : ℝ) ^ (ee K n * b0) := by
  have T1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  obtain ⟨a, b⟩ := 𝒟.hV N hl hN
  have c := (𝒟.hω T t ht).2.1
  rw [← Real.rpow_natCast] at b
  have d : (1 : ℝ) ≤ ((T : ℝ) ^ ee K n) ^ (1 + n / 2 : ℝ) :=
    Real.one_le_rpow (Real.one_le_rpow T1 (by positivity)) (by positivity)
  rw [rho, norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg a.le,
    Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul (((mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ d) (by positivity)).trans_eq (mul_one _)).trans
    (b.trans_eq ?_)) (c.trans_eq ?_) (norm_nonneg _) (by positivity) <;> congr 1 <;> push_cast <;> ring
theorem ea_sc_mul (t : Kˣ) (a : GL (Fin n) K) (i) : ea (sc n t * a) i = t * ea a i := by
  simp [ea, sc, GeneralLinearGroup.scalar, vecMul, dotProduct, Finset.mul_sum, mul_left_comm]
theorem sc_comm (t : Kˣ) (a : GL (Fin n) K) : a * sc n t = sc n t * a :=
  Units.ext (Matrix.scalar_commute t.val (fun _ => Commute.all _ _) a.val).eq.symm
theorem rho_mm_mul_mT_mul (t : Kˣ) (a g) : 𝒢.ρ (𝒢.mm a) * (𝒢.mT t * g) = 𝒢.ρ (𝒢.mm (sc n t * a)) * g := by
  rw [← sc_comm, map_mul, map_mul, mul_assoc]; rfl
theorem rho_mul_FA_eq_tm {N T : ℕ} (hl : 𝒟.lev ∣ N) (hN : N ≠ 0) {t : Kˣ} (ht : t.val = T) (hT : PrimeTo S (T : 𝓞 K))
    (a : GL (Fin n) K) (ha : ∀ i, N * ea a i ∈ SIntegerRing₂ S) (g) {u : ℝ} (hu : 0 < u) :
    rho 𝒟 N T * FirstKernelTerm 𝒟 N (𝒢.mT t * g) (u / (T : ℝ) ^ ee K n) (𝒢.mm a) = 𝒟.tm g u (sc n t * a) := by
  have T0 : (0 : ℝ) < T := by exact_mod_cast one_le_T hT
  have E0 : 0 < (T : ℝ) ^ ee K n := by positivity
  have e : dS S a = dS S (sc n t * a) * (T : ℝ) ^ ee K n := by
    rw [dS_eq_dS_scalar_mul_mul_pow ht hT a, ← Real.rpow_natCast]; congr 2; push_cast; ring
  rw [FirstKernelTerm, 𝒟.cell N hl hN a _ (by positivity), if_pos, rho_mm_mul_mT_mul, Data.tm, (𝒟.hω T t ht).2.2, rho, e,
    Real.mul_rpow (detNormOutside_pos_gl _).le E0.le, show u / (T : ℝ) ^ ee K n * (dS S (sc n t * a) * (T : ℝ) ^ ee K n) =
      u * dS S (sc n t * a) by field_simp]
  · have : (𝒟.V N : ℂ) ≠ 0 := by exact_mod_cast (𝒟.hV N hl hN).1.ne'
    have : ((((T : ℝ) ^ ee K n) ^ (1 + n / 2 : ℝ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
    rw [Complex.ofReal_mul]
    generalize (1 + n / 2 : ℝ) = z at *
    field_simp
  · intro x
    refine Cell.semilocalAddCharRational_of_mem_sIntegers 𝒟.ps 𝒟.triv ?_
    rw [dotProduct, Finset.mul_sum]
    exact sum_mem fun i _ => by rw [← mul_assoc]; exact mul_mem (ha i) (CellEstimates.coe_ringOfIntegers_mem_sIntegerRing _)
variable {𝒟} {C1 b3 Cu : ℝ} {uc : (Fin n → 𝓞 K) → RationalUnitaryGroup K n} (H : Hy 𝒟 C1 b3 Cu uc)
include H
theorem Hy.FA_rho_uc_mul (N g x c a) : FirstKernelTerm 𝒟 N (𝒢.ρ (uc c) * g) x (𝒢.mm a) =
    chA S 𝒟.χ (ea a ⬝ᵥ fun i => 2 * (c i : K)) * FirstKernelTerm 𝒟 N g x (𝒢.mm a) := by
  have := 𝒟.hA.eqv _ (H.conj c a).1 (𝒢.ρ (𝒢.mm a) * g)
  rw [(H.conj c a).2] at this
  rw [FirstKernelTerm, FirstKernelTerm, ← mul_assoc, ← mul_assoc]
  erw [← this]
  simp [mul_assoc]
theorem Hy.exists_bound_norm_entry_of_ne_zero (CS : ℝ) : ∃ C : ℝ, ∀ a g, 𝒢.IsBoundedAtPlaces CS g → 𝒟.wA (𝒢.ρ (𝒢.mm a) * g) ≠ 0 → ∀ v ∈ S, ∀ i,
    ‖toV v (ea a i)‖ ≤ C := by
  obtain ⟨c, c0, hc⟩ := H.l41 CS
  obtain ⟨C, hC⟩ := 𝒟.hA.fin
  refine ⟨C * C / c, fun a g hg hw v hv i => ?_⟩
  obtain ⟨v, hv, e⟩ := 𝒢.cjS v hv
  have a1 := ((hc 1 1 1 g (by simp) (by simpa using CellEstimates.primeTo_one) hg).2.2.2 a).2 v hv i
  have a2 := (hC _ hw v hv (n + 1) (by omega)).1
  have a3 := (hC _ hw v hv (n + 2) (by omega)).2
  have C0 := (minorSup_pos_of_det_ne_zero (𝒢.det_mS_ne_zero _ _) _).trans_le a3
  have := (mul_le_mul_of_nonneg_left a2 (by positivity)).trans (a1.trans a3)
  rw [e, le_div_iff₀ c0]
  rw [← div_eq_mul_inv, div_le_iff₀ C0] at this
  linarith
theorem Hy.eps (CS : ℝ) : ∃ e : ℕ, e ≠ 0 ∧ ∀ N, 𝒟.lev ∣ N → e ∣ N → N ≠ 0 → ∀ γ g x, InP γ → 𝒢.IsBoundedAtPlaces CS g → 0 < x →
    FirstKernelTerm 𝒟 N g x γ ≠ 0 → mq γ (mid n) (mid n) = 1 := by
  obtain ⟨C, hC⟩ := 𝒟.hA.fin
  obtain ⟨c, c0, hc⟩ := low S (max (C * CS ^ (2 * n + 1 - (n + 1)) * (C * CS ^ (2 * n + 1 - n))) 1)
  obtain ⟨l, -, hl⟩ := ex_T S
  obtain ⟨e, he, he', -⟩ := hl (1 + 2 / c) (le_add_of_nonneg_right (by positivity))
  obtain ⟨Cv, C', -, -, hF⟩ := 𝒟.fA.bd
  have e1 := one_le_T he
  have eK : (e : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨e, by omega, fun N h1 ⟨q, h2⟩ hN γ g x hγ hg hx h0 => ?_⟩
  obtain ⟨p1, p2, -⟩ := H.inP γ hγ
  set ε := mq γ (mid n) (mid n) with hε
  by_contra ne
  have ne' : cj K ε - 1 ≠ 0 := fun e => ne (by rwa [sub_eq_zero.1 e, mul_one] at p1)
  have := hc ((cj K ε - 1) / e) (mem_sIntegers_iff.2 fun v hv => ?_) (div_ne_zero ne' eK) fun v hv => ?_
  · have a := φ_nat e ((cj K ε - 1) / e)
    rw [mul_div_cancel₀ _ eK] at a
    have b : ‖P.φ (cj K ε - 1)‖ ≤ 2 := P.norm_φ_le zero_le_two fun w => by
      have a := congrArg w p1
      have b : w (cj K ε) = w ε := IsCMField.infinitePlace_complexConj K w ε
      rw [map_mul, map_one, b] at a
      have := w.1.sub_le_add (cj K ε) 1
      have c := apply_nonneg w ε
      change w _ ≤ w _ + w _ at this
      rw [map_one, b] at this
      nlinarith
    have : 2 / c < e := by linarith
    rw [div_lt_iff₀ c0] at this
    nlinarith
  · obtain ⟨y, y1, y2⟩ := ((hF N h1 hN γ x hx (right_ne_zero_of_mul h0)).1 ⟨v, hv⟩).1
    have a := (norm_le_pi_norm _ (mid n)).trans y1
    rw [Pi.sub_apply, eps_fin hγ v y y2, Pi.single_eq_same, h2, Nat.cast_mul, map_mul, norm_mul] at a
    rw [map_div₀, norm_div, map_sub, map_one, div_le_one (norm_pos_iff.2 ((map_ne_zero _).2 eK))]
    exact a.trans (mul_le_of_le_one_right (norm_nonneg _) (norm_toV_natCast_le_one v q))
  · have w0 := left_ne_zero_of_mul h0
    have CS0 : 0 ≤ CS := (norm_nonneg _).trans (hg v hv 0 0).1
    have a1 := (hC _ w0 v hv n le_rfl).1
    have a2 := (hC _ w0 v hv (n + 1) (by omega)).2
    have C0 := (minorSup_pos_of_det_ne_zero (𝒢.det_mS_ne_zero _ _) _).trans_le a2
    have b2 := minorSup_mul_le_of_ultrametric (𝒢.mS (𝒢.ρ γ * g) v) CS0 (fun a b => (hg v hv a b).2) (n + 1)
    rw [← 𝒢.finiteComponent_mul, mul_inv_cancel_right, 𝒢.mS_rho_eq_mv _ hv] at b2
    rw [𝒢.finiteComponent_mul, 𝒢.mS_rho_eq_mv _ hv] at a1
    have b1 := a1.trans (minorSup_mul_le_of_ultrametric _ CS0 (fun a b => (hg v hv a b).1) n)
    have b3 := minorSup_le_norm_mid_mul_succ hγ p2 v
    have b4 : ‖toV v ε‖ * ‖toV v (cj K ε)‖ = 1 := by rw [← norm_mul, ← map_mul, p1, map_one, norm_one]
    have b5 : C⁻¹ ≤ ‖toV v ε‖ * (C * CS ^ (2 * n + 1 - (n + 1))) * CS ^ (2 * n + 1 - n) := by
      refine b1.trans (mul_le_mul_of_nonneg_right (b3.trans (mul_le_mul_of_nonneg_left (b2.trans ?_) (norm_nonneg _)))
        (by positivity))
      gcongr
    rw [map_div₀, norm_div, norm_natCast_eq_one_of_primeTo he hv, div_one, map_sub, map_one, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max ?_ (by simp))
    rw [inv_le_iff_one_le_mul₀ C0] at b5
    have := mul_le_mul_of_nonneg_left b5 (norm_nonneg (toV v (cj K ε)))
    rw [mul_one] at this
    refine this.trans_eq ?_
    linear_combination (C * CS ^ (2 * n + 1 - (n + 1)) * (C * CS ^ (2 * n + 1 - n))) * b4
theorem Hy.oth (CS CO : ℝ) : ∃ c : ℝ, 0 < c ∧ ∀ (T : ℕ) (t : Kˣ) a g (r : Fin n → K) (Λ : ℝ), t.val = T →
    PrimeTo S (T : 𝓞 K) → 𝒢.IsBoundedAtPlaces CS g → 𝒢.nG g ≤ Λ → nA r ≤ Λ → (∀ v ∈ S, ∀ i, ‖toV v (r i)‖ ≤ CO) →
    ea a ≠ (fun i => r i / T) → (∀ i (x : 𝓞 K), semilocalAddCharRational S 𝒟.χ (2 * (ea a i - r i / T) * x) = 1) →
    𝒟.wA (𝒢.ρ (𝒢.mm a) * (𝒢.mT t * g)) ≠ 0 → c * T / Λ ≤ 𝒢.br (𝒢.ρ (𝒢.mm a) * (𝒢.mT t * g)) := by
  obtain ⟨c, c0, hc⟩ := H.l41 CS
  obtain ⟨C, hC⟩ := H.exists_bound_norm_entry_of_ne_zero CS
  obtain ⟨e, e1, he⟩ := 𝒟.cond
  obtain ⟨c', c0', hc'⟩ := low S (max C CO)
  have e0 : (0 : ℝ) < e := by exact_mod_cast e1
  refine ⟨min c 1 * (c' / (e * 2)) / 2, by positivity, fun T t a g r Λ ht hT hg hΛ hr hO ne hχ hw => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ne
  have T0 : (0 : ℝ) < T := by exact_mod_cast one_le_T hT
  have TK : (T : K) ≠ 0 := ht ▸ t.ne_zero
  have g1 := 𝒢.one_le_groupNorm g
  have a1 := hc' _ (he _ (hχ i)) (mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) (mul_ne_zero two_ne_zero (sub_ne_zero.2 hi)))
    fun v hv => by
      rw [map_mul, map_mul, norm_mul, norm_mul, map_sub, sub_eq_add_neg]
      refine (mul_le_of_le_one_left (by positivity) (norm_toV_natCast_le_one v e)).trans
        ((mul_le_of_le_one_left (by positivity) (by simpa using norm_toV_natCast_le_one v 2)).trans
        ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hC a _ (boundedAtPlaces_leviScalar_mul 𝒢 ht hT hg) hw v hv i) ?_)))
      rw [norm_neg, map_div₀, norm_div, norm_natCast_eq_one_of_primeTo hT hv, div_one]; exact hO v hv i
  rw [← mul_assoc, ← Nat.cast_ofNat, ← Nat.cast_mul, φ_nat] at a1
  have a2 := φ_nat T (ea a i - r i / T)
  rw [mul_sub, mul_div_cancel₀ _ TK, show (T : K) * ea a i = ea (sc n t * a) i by rw [ea_sc_mul, ht], map_sub] at a2
  have a3 := (norm_sub_le _ _).trans (add_le_add (le_archimedeanSupNorm _ i) ((le_archimedeanSupNorm r i).trans hr)) |> a2.ge.trans
  have a4 := ((hc 1 1 1 g (by simp) (by simpa using CellEstimates.primeTo_one) hg).2.2.2 (sc n t * a)).1
  have a5 := one_le_bracket₂ 𝒢 (𝒢.ρ (𝒢.mm (sc n t * a)) * g)
  rw [rho_mm_mul_mT_mul, div_le_iff₀ (by linarith)]
  have a6 : c' / (e * 2) ≤ ‖P.φ (ea a i - r i / T)‖ := by
    rw [div_le_iff₀' (by positivity)]; exact_mod_cast a1
  have a7 := (mul_le_mul_of_nonneg_left a6 T0.le).trans a3
  have a8 := nA_vector_nonneg (ea (sc n t * a))
  rw [← mul_div_assoc, div_le_iff₀ (by linarith)] at a4
  set B := 𝒢.br (𝒢.ρ (𝒢.mm (sc n t * a)) * g)
  have m1 := min_le_left c 1
  have m2 := min_le_right c 1
  have m0 : 0 ≤ min c 1 := by positivity
  have := mul_le_mul_of_nonneg_left a7 m0
  have := mul_le_mul_of_nonneg_left hΛ (by linarith : 0 ≤ B)
  have := mul_le_mul_of_nonneg_right m1 a8
  have := mul_le_mul_of_nonneg_right (m2.trans a5) (by linarith : 0 ≤ Λ)
  nlinarith
end UnitaryConverseTheorem.D
end
end
