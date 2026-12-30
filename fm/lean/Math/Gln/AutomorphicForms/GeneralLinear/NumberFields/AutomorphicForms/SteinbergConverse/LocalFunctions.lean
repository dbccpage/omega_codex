import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Basic

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong SimpleSupercuspidalTypeProps)
open GeneralLinearForms.Main.Top Base GeneralLinearForms.Proofs₂.LocalWhittakerTest
open GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_kl (norm_sum_le_ultrametric)
namespace Loc
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable {R : Type} [CommRing R]
lemma lastRow_eq_last (g : GL (Fin (n + 1)) R) : lastRow₄ g = g.val (Fin.last n) := GeneralLinearForms.Proofs₂.ArchimedeanIwasawaBlocks.lastRow_eq_val_last₂ g
lemma lastRow_unipotent_mul₅ {y : GL (Fin n) R} (h : Uni y) (g) : lastRow₄ (y * g) = lastRow₄ g := GeneralLinearForms.Proofs₂.TestVectorSupport.lastRow_unipotent_mul₁₀ reductionTheory_matrix_holds h
abbrev N (R : Type) [CommRing R] (n : ℕ) : Subgroup (GL (Fin n) R) := UpperUnipotentSubgroup₂ (reductionTheory_matrix_holds R n)
lemma uni_inv {y : GL (Fin n) R} (h : Uni y) : Uni y⁻¹ := (N R n).inv_mem h
lemma det_uni {y : GL (Fin n) R} (h : Uni y) : y.val.det = 1 := congrArg Units.val (((reductionTheory_matrix_holds R n).z0 y).2.2.2.2.2.2 h)
end

variable {v : Pl k}
lemma norm_entry_le_one_of_mem_integral {x : AdicGeneralLinear v n} (h : x ∈ KO v n) (a b) : ‖x.val a b‖ ≤ 1 := (((adelicAnalysis_aux_three_holds k n).ko v x).1 h a b).1
lemma norm_vec (ξ : Fin n → v.adicCompletion k) (x : AdicGeneralLinear v n) {B : ℝ} (h0 : 0 ≤ B) (h : ∀ a b, ‖x.val a b‖ ≤ B) : ‖ξ ᵥ* x.val‖ ≤ ‖ξ‖ * B :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => norm_sum_le_ultrametric (adelic_analysis_basis_statement k) _ _ (by positivity) fun a _ => by
    rw [norm_mul]; exact mul_le_mul (norm_le_pi_norm ξ a) (h a b) (norm_nonneg _) (norm_nonneg _)
lemma norm_lastRow_mul_le (g x : AdicGeneralLinear v n) {B : ℝ} (h0 : 0 ≤ B) (h : ∀ a b, ‖x.val a b‖ ≤ B) : ‖lastRow₄ (g * x)‖ ≤ ‖lastRow₄ g‖ * B := by
  rw [(reductionTheory_matrix_holds _ n).lrow]; exact norm_vec _ x h0 h
lemma one_le_norm_lastRow_of_mem_KO {x : AdicGeneralLinear v (n + 1)} (h : x ∈ KO v (n + 1)) : 1 ≤ ‖lastRow₄ x‖ := by
  have := norm_lastRow_mul_le x x⁻¹ zero_le_one (norm_entry_le_one_of_mem_integral (inv_mem h))
  rw [mul_inv_cancel, mul_one] at this
  refine le_trans ?_ ((norm_le_pi_norm _ (Fin.last n)).trans this)
  simp [lastRow_eq_last]
lemma norm_det_scalarMatrix (z : (v.adicCompletion k)ˣ) : ‖(blockScalarDiagonal n z : AdicGeneralLinear v n).val.det‖ = ‖z.val‖ ^ n := by simp [scalarMatrix_val₃]
lemma scalarMatrix_mem_maximalCompact₂ {z : (v.adicCompletion k)ˣ} (h : ‖z.val‖ = 1) : blockScalarDiagonal n z ∈ KO v n := ((adelicAnalysis_aux_three_holds k n).ko v _).2 fun a b => by
  have e : (blockScalarDiagonal n z : AdicGeneralLinear v n).inv = (z⁻¹).val • 1 := scalarMatrix_val₃ z⁻¹
  rw [e, scalarMatrix_val₃]; by_cases c : a = b <;> simp [c, h]
lemma scalarMatrix_mem_iwahori {z : (v.adicCompletion k)ˣ} (h : ‖z.val‖ = 1) : blockScalarDiagonal n z ∈ iwahoriSet₅ v n := ⟨by simp [norm_det_scalarMatrix, h], fun a b => by
  rw [scalarMatrix_val₃]; by_cases c : a = b
  · simp [c, h]
  · simpa [c] using (Real.rpow_pos_of_pos (q_pos v) _).le⟩
lemma norm_det_eq_one_of_maximalCompact {x : AdicGeneralLinear v n} (h : x ∈ KO v n) : ‖x.val.det‖ = 1 := by
  have a {x : AdicGeneralLinear v n} (h : x ∈ KO v n) : ‖x.val.det‖ ≤ 1 := by
    simpa [scalarMatrix_val₃] using norm_entry_le_one_of_mem_integral ((s_Ve_uniformiserAndDetCompatibility k n v).2.2.2.1 x h) 0 0
  have e : ‖x.val.det‖ * ‖(x⁻¹).val.det‖ = 1 := by rw [← norm_mul, ← det_mul, Units.mul_inv]; simp
  exact le_antisymm (a h) (by nlinarith [a (inv_mem h), norm_nonneg x.val.det])

lemma mem_K0 {τ} {x : AdicGeneralLinear v (n + 1)} : x ∈ K0 v (n + 1) τ ↔ x ∈ KO v (n + 1) ∧ ∀ b ≠ Fin.last n, ‖x.val (Fin.last n) b‖ ≤ ‖τ‖ :=
  and_congr_right' (forall_congr' fun b => by
    rw [lastRow_eq_last]; exact imp_congr_left (by rw [Ne, Fin.ext_iff, Fin.val_last]; omega))
variable (v n) in
def LocalLevelGroup (τ : v.adicCompletion k) : Subgroup (AdicGeneralLinear v (n + 1)) where
  carrier := K0 v (n + 1) τ
  one_mem' := mem_K0.2 ⟨one_mem _, fun b h => by simp [h.symm]⟩
  mul_mem' {x y} hx hy := by
    rw [mem_K0] at *
    refine ⟨mul_mem hx.1 hy.1, fun b h => norm_sum_le_ultrametric (adelic_analysis_basis_statement k) _ _ (norm_nonneg _) fun c _ => ?_⟩
    rw [norm_mul]
    by_cases e : c = Fin.last n
    · subst e; exact (mul_le_of_le_one_left (norm_nonneg _) (norm_entry_le_one_of_mem_integral hx.1 _ _)).trans (hy.2 b h)
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_entry_le_one_of_mem_integral hy.1 _ _)).trans (hx.2 c e)
  inv_mem' {x} hx := by
    rw [mem_K0] at *
    have w := norm_entry_le_one_of_mem_integral (inv_mem hx.1)
    refine ⟨inv_mem hx.1, fun b h => ?_⟩
    have e (b) : ∑ c, x.val (Fin.last n) c * (x⁻¹).val c b = (1 : Matrix _ _ _) (Fin.last n) b := congrArg (· (Fin.last n) b) x.mul_inv
    have s (b c) (hc : c ≠ Fin.last n) : ‖x.val (Fin.last n) c * (x⁻¹).val c b‖ ≤ ‖τ‖ := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (w _ _)).trans (hx.2 c hc)
    rw [← mul_one (x⁻¹.val _ b), ← (e (Fin.last n)).trans (one_apply_eq _), Finset.mul_sum]
    refine norm_sum_le_ultrametric (adelic_analysis_basis_statement k) _ _ (norm_nonneg _) fun c _ => ?_
    by_cases d : c = Fin.last n
    · subst d
      have := e b
      rw [one_apply_ne h.symm, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last n))] at this
      rw [← mul_assoc, mul_comm (x⁻¹.val _ b), eq_neg_of_add_eq_zero_left this, norm_mul, norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _) (w _ _)).trans
        (norm_sum_le_ultrametric (adelic_analysis_basis_statement k) _ _ (norm_nonneg _) fun c hc => s b c (Finset.ne_of_mem_erase hc))
    · rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (w _ _)).trans (s _ c d)
lemma K0_nhds {τ : v.adicCompletion k} (h : τ ≠ 0) : K0 v (n + 1) τ ∈ 𝓝 1 := by
  refine mem_of_superset ((GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_klS.isOpen_congruenceSubgroup₄ (adelic_analysis_basis_statement k) (adelicAnalysis_aux_three_holds k _) v h).mem_nhds (one_mem _)) fun x hx => mem_K0.2 ⟨hx.1, fun b e => ?_⟩
  simpa [e.symm] using hx.2 (Fin.last n) b
lemma K0_one {x : AdicGeneralLinear v (n + 1)} (h : x ∈ KO v (n + 1)) : x ∈ K0 v (n + 1) 1 := mem_K0.2 ⟨h, fun b _ => by simpa using norm_entry_le_one_of_mem_integral h _ b⟩

variable (v) in
structure LF (J : Set (AdicGeneralLinear v m)) (f : AdicGeneralLinear v m → ℂ) : Prop where
  wh : IsLocalWhittakerFunction v f
  nrm : ∀ g, ‖f g‖ ≤ 1
  nb : ∃ U ∈ 𝓝 (1 : AdicGeneralLinear v m), Fix v (.id _) U f
  supp : ∀ g, f g ≠ 0 → ∃ y, Uni y ∧ y⁻¹ * g ∈ J
  cen : ∀ z, ‖z.val‖ = 1 → f (blockScalarDiagonal m z) = 1
  cpt : IsCompact J
  det : ∀ x ∈ J, ‖x.val.det‖ = 1
namespace LF
variable {J : Set (AdicGeneralLinear v m)} {f : AdicGeneralLinear v m → ℂ} (h : LF v J f)
include h
lemma cont : Continuous f := continuous_iff_continuousAt.2 fun g => by
  obtain ⟨U, hU, e⟩ := h.nb
  have : (g⁻¹ * ·) ⁻¹' U ∈ 𝓝 g := (continuous_const_mul _).continuousAt.preimage_mem_nhds (by rwa [inv_mul_cancel])
  exact (continuousAt_const (y := f g)).congr (mem_of_superset this fun x hx => by simpa using (e _ hx g).symm)
lemma det_one {g} (e : f g ≠ 0) : ‖g.val.det‖ = 1 := by
  obtain ⟨y, hy, c⟩ := h.supp g e
  have := h.det _ c
  rwa [Units.val_mul, det_mul, det_uni (uni_inv hy), one_mul] at this
lemma apply_scalarMatrix_eq_ite (hm : m ≠ 0) (z) : f (blockScalarDiagonal m z) = if ‖z.val‖ = 1 then 1 else 0 := by
  split_ifs with c
  · exact h.cen z c
  · by_contra e
    exact c ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hm).1 (norm_det_scalarMatrix z ▸ h.det_one e))
end LF
lemma exists_norm_lastRow_le_of_isCompact {J : Set (AdicGeneralLinear v m)} (h : IsCompact J) : ∃ C ≥ (0 : ℝ), ∀ f, LF v J f → ∀ g, f g ≠ 0 → ‖lastRow₄ g‖ ≤ C := by
  have c : Continuous (lastRow₄ : AdicGeneralLinear v m → _) := by
    unfold lastRow₄ lastEntry
    refine continuous_finsetSum _ fun a _ => ?_
    split_ifs; exacts [continuous_pi fun b => Units.continuous_val.matrix_elem a b, continuous_const]
  obtain ⟨C, hC⟩ := h.exists_bound_of_continuousOn c.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun f hf g e => ?_⟩
  obtain ⟨y, hy, d⟩ := hf.supp g e
  exact lastRow_unipotent_mul₅ (uni_inv hy) g ▸ (hC _ d).trans (le_max_left _ _)

lemma localFactor_of_compact_subgroup {J : Subgroup (AdicGeneralLinear v m)} {J' : Set (AdicGeneralLinear v m)} {χ} (c : CompatibleCharacterPair (N _ m) J (localUnipotentCharacter₂ v) χ) (hn : ∀ x ∈ J, ‖χ x‖ = 1) (ho : {x | x ∈ J ∧ χ x = 1} ∈ 𝓝 1)
    (hz : ∀ z, ‖z.val‖ = 1 → blockScalarDiagonal m z ∈ J ∧ χ (blockScalarDiagonal m z) = 1) (le : ↑J ⊆ J') (hc : IsCompact J') (hd : ∀ x ∈ J', ‖x.val.det‖ = 1) :
    LF v J' (loc (N _ m) J (localUnipotentCharacter₂ v) χ) where
  wh y g hy := loc_left c hy g
  nrm g := by
    by_cases e : loc (N _ m) J (localUnipotentCharacter₂ v) χ g = 0
    · simp [e]
    · obtain ⟨y, j, hy, hj, rfl⟩ := loc_ne e
      rw [loc_val c hy hj, norm_mul, hn j hj, localUnipotentCharacter₂, (adelic_analysis_additive_character k).2.1, one_mul]
  nb := ⟨_, ho, fun x hx g => by rw [MonoidHom.id_apply, loc_right c hx.1, hx.2, one_mul]⟩
  supp g e := by
    obtain ⟨y, j, hy, hj, rfl⟩ := loc_ne e
    exact ⟨y, hy, le (by simpa using hj)⟩
  cen z e := by
    rw [← one_mul (blockScalarDiagonal m z), loc_val c (one_mem _) (hz z e).1, (hz z e).2, localUnipotentCharacter₂, sup_one (reductionTheory_matrix_holds _ m), ev_zero, psi_zero adelic_analysis_additive_character, one_mul]
  cpt := hc
  det := hd

lemma ex_type {δ ϖ : (v.adicCompletion k)ˣ} (hm : 2 ≤ m) (h : HasAddCharConductorMaximalIdeal v δ) (h' : Unif v ϖ) : ∃ J f, LF (m := m) v J f ∧
    (∀ u x g, InJ v δ u x → f (g * x) = chi v δ ϖ u x * f g) ∧ {x : AdicGeneralLinear v m | ∃ u, InJ v δ u x ∧ chi v δ ϖ u x = 1} ∈ 𝓝 1 := by
  obtain ⟨J, χ, γ, T⟩ := converseParameterLists_ty_holds k m v δ ϖ hm h h'
  have c := cp s_converseTheoremPreliminaries_St_base T
  have o := T.top.2.mem_nhds (show 1 ∈ _ from ⟨one_mem _, chi_one T⟩)
  refine ⟨J, _, localFactor_of_compact_subgroup c (fun x hx => (T.mul x hx).1) o (fun z e => ?_) subset_rfl T.top.1 fun x hx => (T.mul x hx).2.1,
    fun u x g e => by rw [loc_right c ((T.mem x).2 ⟨u, e⟩), T.val u x e], mem_of_superset o fun x hx => ?_⟩
  · have i : InJ v δ z.val (blockScalarDiagonal m z : AdicGeneralLinear v m) := ⟨e, fun a b => by
      have := zpow_pos (norm_pos_iff.2 δ.ne_zero) ((b.val : ℤ) - a.val)
      rw [scalarMatrix_val₃]; split_ifs with p r
      · simpa [p.ne] using this.le
      · simp [r]
      · simpa [r] using this⟩
    refine ⟨(T.mem _).2 ⟨_, i⟩, ?_⟩
    rw [T.val _ _ i, chi, sup, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero, zero_div, ev_zero, psi_zero adelic_analysis_additive_character]
    all_goals
      refine fun a _ => Finset.sum_eq_zero fun b _ => ?_
      split_ifs with p; swap; rfl
      have : a ≠ b := by rintro rfl; omega
      simp [scalarMatrix_val₃, this]
  · obtain ⟨u, e⟩ := (T.mem x).1 hx.1
    exact ⟨u, e, T.val u x e ▸ hx.2⟩

lemma cpK (τ : v.adicCompletion k) : CompatibleCharacterPair (N _ (n + 1)) (LocalLevelGroup n v τ) (localUnipotentCharacter₂ v) 1 where
  hψ y hy y' hy' := by rw [localUnipotentCharacter₂, (reductionTheory_matrix_holds _ _).sup 0 y y' hy hy', ev_add, (adelic_analysis_additive_character k).1]; rfl
  hχ := by simp
  ag z _ hz := by
    have B := adelic_analysis_basis_statement k
    rw [localUnipotentCharacter₂, (adelic_analysis_additive_character k).2.2.2.2, (B.ev v _).1]
    · simp [ee]
    · intro w
      by_cases e : w = v
      · subst e; rw [(B.ev w _).2.1]
        refine norm_sum_le_ultrametric B _ _ zero_le_one fun a _ => norm_sum_le_ultrametric B _ _ zero_le_one fun b _ => ?_
        split_ifs; exacts [norm_entry_le_one_of_mem_integral hz.1 a b, by simp]
      · simp [(B.ev v _).2.2 w e]
variable (v n) in
def fK (τ : v.adicCompletion k) : AdicGeneralLinear v (n + 1) → ℂ := loc (N _ (n + 1)) (LocalLevelGroup n v τ) (localUnipotentCharacter₂ v) 1
lemma lf_KO_fK {τ : v.adicCompletion k} (h : τ ≠ 0) : LF v (KO v (n + 1)) (fK n v τ) :=
  localFactor_of_compact_subgroup (cpK τ) (by simp) (mem_of_superset (K0_nhds h) fun _ hx => ⟨hx, rfl⟩)
    (fun z e => ⟨mem_K0.2 ⟨scalarMatrix_mem_maximalCompact₂ e, fun b c => by simp [scalarMatrix_val₃, c.symm]⟩, rfl⟩) (fun _ hx => hx.1) (s_converseTheoremPreliminaries_St_f1 k v _).2.1 fun _ => norm_det_eq_one_of_maximalCompact
lemma fix_K (τ : v.adicCompletion k) : Fix v (.id _) (K0 v (n + 1) τ) (fK n v τ) := fun x hx g => (loc_right (cpK τ) hx g).trans (one_mul _)
lemma line_K {τ : v.adicCompletion k} {g} (h : fK n v τ g ≠ 0) : 1 ≤ ‖lastRow₄ g‖ ∧ ∀ b : Fin (n + 1), b.val + 1 < n + 1 → ‖lastRow₄ g b‖ ≤ ‖τ‖ := by
  obtain ⟨y, j, hy, hj, rfl⟩ := loc_ne h
  rw [lastRow_unipotent_mul₅ hy]; exact ⟨one_le_norm_lastRow_of_mem_KO hj.1, hj.2⟩
lemma same_K (τ : v.adicCompletion k) (z) {p : AdicGeneralLinear v (n + 1)} (hp : IsUnipotentFromRow n p) : fK n v τ (blockScalarDiagonal (n + 1) z * p) = fK n v 1 (blockScalarDiagonal (n + 1) z * p) := by
  by_cases e : ∃ y j, Uni y ∧ j ∈ KO v (n + 1) ∧ blockScalarDiagonal (n + 1) z * p = y * j
  · obtain ⟨y, j, hy, hj, e⟩ := e
    have this (s) : j ∈ LocalLevelGroup n v s := mem_K0.2 ⟨hj, fun b c => by
      rw [← lastRow_eq_last, ← lastRow_unipotent_mul₅ hy, ← e, lastRow_eq_last]
      simp [scalarMatrix_val₃, hp (Fin.last n) b le_rfl (Fin.le_last b), c.symm]⟩
    rw [e, fK, fK, loc_val (cpK _) hy (this _), loc_val (cpK _) hy (this _)]
  · have this (s) : fK n v s (blockScalarDiagonal (n + 1) z * p) = 0 := by
      by_contra c
      obtain ⟨y, j, hy, hj, c⟩ := loc_ne c
      exact e ⟨y, j, hy, hj.1, c⟩
    rw [this, this]

lemma localFactor_iwahori (B : IwahoriBraidRelations v m) (h : IsLocalWhittakerFunction v (unit v (iwahoriSet₅ v m))) (hf : Fix v (.id _) (iwahoriSet₅ v m) (unit v (iwahoriSet₅ v m))) (h1 : unit v (iwahoriSet₅ v m) 1 = 1) :
    iwahoriSet₅ v m ∈ 𝓝 1 ∧ LF v (iwahoriSet₅ v m) (unit v (iwahoriSet₅ v m)) := by
  obtain ⟨⟨I, e⟩, c, -⟩ := B.grp
  have o : iwahoriSet₅ v m ∈ 𝓝 1 := e ▸ I.mem_nhds_one
  refine ⟨o, h, fun g => ?_, ⟨_, o, hf⟩, fun g e => ?_, fun z e => ?_, c, fun x hx => hx.1⟩
  · rw [unit]; split_ifs; exacts [((adelic_analysis_additive_character k).2.1 _).le, by simp]
  · by_contra c; exact e (dite_eq_right c)
  · simpa [h1] using hf _ (scalarMatrix_mem_iwahori e) 1

end Loc
end GeneralLinearForms.Steinberg
