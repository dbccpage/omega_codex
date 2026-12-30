import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.IwasawaDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.EventuallyConstantIntegrals
import Gln.Functoriality.SmallRank.PadicGroups.MetaplecticCover.SignedPermutations
import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.TensorRepresentation
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {lam lam' : Fin n → ℤ} {g h : Sp n (Fv F v)}
abbrev DoubledIndex₂ (n : ℕ) := Fin n ⊕ Fin n
def mask (lam : Fin n → ℤ) (g : Matrix (DoubledIndex₂ n) (DoubledIndex₂ n) (Fv F v)) : Matrix (DoubledIndex₂ n) (DoubledIndex₂ n) (Fv F v) :=
  of fun a b => if wtL lam a = wtL lam b then g a b else 0
theorem mask_mul (hg : g ∈ parabolicSp v lam) (hh : h ∈ parabolicSp v lam) :
    mask lam (g * h).val = mask lam g.val * mask lam h.val := by
  refine Matrix.ext fun a b => ?_
  simp only [mask, of_apply, Submonoid.coe_mul, mul_apply]
  split_ifs with e
  · refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (wtL lam a) (wtL lam c) with d | d | d
    · simp [mem_parabolicSp.1 hg a c d]
    · simp [d, ← e]
    · simp [mem_parabolicSp.1 hh c b (e ▸ d)]
  · refine (Finset.sum_eq_zero fun c _ => ?_).symm
    split_ifs with d d' <;> simp; exact absurd (d.trans d') e
theorem mem_symplecticGroup_of_mul_adjoint_eq_one {A : Matrix (DoubledIndex₂ n) (DoubledIndex₂ n) (Fv F v)}
    (h : A * (of fun a b => sg _ a * sg _ b * A b.swap a.swap) = 1) :
    A ∈ Matrix.symplecticGroup (Fin n) (Fv F v) := by
  have e : (of fun a b => sg _ a * sg _ b * A b.swap a.swap) = -J _ _ * Aᵀ * J _ _ := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [Matrix.J, Matrix.mul_apply, sg, Matrix.one_apply]
  rw [e] at h
  rw [SymplecticGroup.mem_iff]
  have : A * J _ _ * Aᵀ * (J (Fin n) (Fv F v) * J _ _) = -(A * (-J _ _ * Aᵀ * J _ _)) * J _ _ := by
    simp [Matrix.mul_assoc]
  rw [h, J_squared] at this
  simpa using this
theorem mask_mem_symplecticGroup (hg : g ∈ parabolicSp v lam) : mask lam g.val ∈ Matrix.symplecticGroup (Fin n) (Fv F v) := by
  refine mem_symplecticGroup_of_mul_adjoint_eq_one ?_
  have := mask_mul hg (inv_mem hg)
  rw [mul_inv_cancel] at this
  convert this.symm using 2
  · ext a b; simp [mask, symplectic_inv_apply, doubledWeight_swap, eq_comm]
  · ext a b; simp only [mask, of_apply, OneMemClass.coe_one, one_apply]; split_ifs <;> simp_all
open Classical in
def pj (lam : Fin n → ℤ) (g : Sp n (Fv F v)) : Sp n (Fv F v) :=
  if h : g ∈ parabolicSp v lam then ⟨mask lam g.val, mask_mem_symplecticGroup h⟩ else 1
theorem leviProjection_apply (hg : g ∈ parabolicSp v lam) (a b) :
    (pj lam g).val a b = if wtL lam a = wtL lam b then g.val a b else 0 := by simp [pj, hg, mask]
theorem leviProjection_mul (hg : g ∈ parabolicSp v lam) (hh : h ∈ parabolicSp v lam) : pj lam (g * h) = pj lam g * pj lam h := by
  apply Subtype.ext
  simp only [pj, hg, hh, mul_mem hg hh, dif_pos, Submonoid.coe_mul]
  exact mask_mul hg hh
theorem leviProjection_mem_leviSp (hg : g ∈ parabolicSp v lam) : pj lam g ∈ leviSp v lam :=
  mem_leviSp.2 fun a b e => by simp [leviProjection_apply hg, e]
theorem pj_eq_self_of_mem_leviSp (hg : g ∈ leviSp v lam) : pj lam g = g := by
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [leviProjection_apply (leviSp_le _ hg)]; split_ifs with e
  · rfl
  · exact (mem_leviSp.1 hg a b e).symm
theorem leviProjection_one : pj lam (1 : Sp n (Fv F v)) = 1 := pj_eq_self_of_mem_leviSp (one_mem _)
theorem leviProjection_inv (hg : g ∈ parabolicSp v lam) : pj lam g⁻¹ = (pj lam g)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← leviProjection_mul (inv_mem hg) hg, inv_mul_cancel, leviProjection_one])
theorem mem_u_iff : g ∈ localUnipotentRadicalSp v lam ↔ g ∈ parabolicSp v lam ∧ pj lam g = 1 := by
  constructor
  · intro h
    refine ⟨uSp_le _ h, Subtype.ext (Matrix.ext fun a b => ?_)⟩
    rw [leviProjection_apply (uSp_le _ h)]; split_ifs with e
    · exact mem_uSp.1 h a b e.le
    · exact (one_apply_ne fun d => e (by rw [d])).symm
  · rintro ⟨h, e⟩
    refine mem_uSp.2 fun a b d => ?_
    rcases d.lt_or_eq with d | d
    · rw [mem_parabolicSp.1 h a b d, one_apply_ne fun c => by simp [c] at d]
    · have := leviProjection_apply h a b; rw [e, if_pos d] at this; exact this.symm
theorem pj_eq_one_of_mem_uSp (hg : g ∈ localUnipotentRadicalSp v lam) : pj lam g = 1 := (mem_u_iff.1 hg).2
theorem pj_mem_parabolicSp (hg : g ∈ parabolicSp v lam) : pj lam g ∈ parabolicSp v lam := leviSp_le _ (leviProjection_mem_leviSp hg)
theorem pj_inv_mul_mem_uSp (hg : g ∈ parabolicSp v lam) : (pj lam g)⁻¹ * g ∈ localUnipotentRadicalSp v lam :=
  mem_u_iff.2 ⟨mul_mem (inv_mem (pj_mem_parabolicSp hg)) hg, by
    rw [leviProjection_mul (inv_mem (pj_mem_parabolicSp hg)) hg, pj_eq_self_of_mem_leviSp (inv_mem (leviProjection_mem_leviSp hg)), inv_mul_cancel]⟩
theorem mul_leviProjection_inv_mem_radical (hg : g ∈ parabolicSp v lam) : g * (pj lam g)⁻¹ ∈ localUnipotentRadicalSp v lam :=
  mem_u_iff.2 ⟨mul_mem hg (inv_mem (pj_mem_parabolicSp hg)), by
    rw [leviProjection_mul hg (inv_mem (pj_mem_parabolicSp hg)), pj_eq_self_of_mem_leviSp (inv_mem (leviProjection_mem_leviSp hg)), mul_inv_cancel]⟩
theorem u_conj (hg : g ∈ parabolicSp v lam) (hh : h ∈ localUnipotentRadicalSp v lam) : g * h * g⁻¹ ∈ localUnipotentRadicalSp v lam := by
  have := uSp_le _ hh
  refine mem_u_iff.2 ⟨mul_mem (mul_mem hg this) (inv_mem hg), ?_⟩
  rw [leviProjection_mul (mul_mem hg this) (inv_mem hg), leviProjection_mul hg this, pj_eq_one_of_mem_uSp hh, leviProjection_inv hg]; simp
theorem pj_mem_Kvc {m} (hg : g ∈ parabolicSp v lam) (hk : g ∈ Kvc n v m) : pj lam g ∈ Kvc n v m := fun a b => by
  have := hk a b
  rw [Matrix.sub_apply] at this ⊢
  rw [leviProjection_apply hg]; split_ifs with e
  · exact this
  · rw [one_apply_ne fun d => e (by rw [d])]; simpa using (pow_pos (inv_residueCard_pos₂ v) m).le
theorem leviProjection_mem_maximalCompact (hg : g ∈ parabolicSp v lam) (hk : g ∈ Kv n v) : pj lam g ∈ Kv n v := by
  rw [← Kvc_zero] at hk ⊢; exact pj_mem_Kvc hg hk
theorem pj_mem_parabolicSp_of_mem_parabolicSp (hg : g ∈ parabolicSp v lam) (h : g ∈ parabolicSp v lam') : pj lam g ∈ parabolicSp v lam' :=
  mem_parabolicSp.2 fun a b e => by rw [leviProjection_apply hg, mem_parabolicSp.1 h a b e, ite_self]
theorem pj_mem_uSp_of_mem_uSp (hg : g ∈ parabolicSp v lam) (h : g ∈ localUnipotentRadicalSp v lam') : pj lam g ∈ localUnipotentRadicalSp v lam' :=
  mem_uSp.2 fun a b e => by
    rw [leviProjection_apply hg, mem_uSp.1 h a b e]; split_ifs with d
    · rfl
    · exact (one_apply_ne fun c => d (by rw [c])).symm
theorem continuousOn_leviProjection : ContinuousOn (pj lam) (parabolicSp v lam : Set (Sp n (Fv F v))) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_symplectic_of_entries fun a b => ?_
  simp only [Set.domRestrict_apply, fun x : (parabolicSp v lam : Set (Sp n (Fv F v))) => leviProjection_apply x.2 a b]
  split_ifs
  · exact (continuous_symplectic_entry a b).comp continuous_subtype_val
  · exact continuous_const
variable (v) in
abbrev tt (μ : Fin n → ℤ) : Sp n (Fv F v) := mS (tμ n v μ)
theorem tt_add (μ μ' : Fin n → ℤ) : tt v (μ + μ') = tt v μ * tt v μ' := by rw [tt, tμ_add, siegelLevi_mul]
theorem tt_neg (μ : Fin n → ℤ) : tt v (-μ) = (tt v μ)⁻¹ := by rw [tt, tμ_neg, siegelLevi_inv]
theorem tt_lev (μ : Fin n → ℤ) : tt v μ ∈ leviSp v lam := mem_leviSp.2 fun a b e => by
  rw [torusElement_val_eq_diagonal_unif_zpow, diagonal_apply_ne _ fun d => e (by rw [d])]
theorem tt_par (μ : Fin n → ℤ) : tt v μ ∈ parabolicSp v lam := leviSp_le _ (tt_lev μ)
theorem doubledWeight_neg (μ : Fin n → ℤ) (a) : wtL (-μ) a = -wtL μ a := by cases a <;> simp [wtL]
theorem doubledWeight_add (μ μ' : Fin n → ℤ) (a) : wtL (μ + μ') a = wtL μ a + wtL μ' a := by
  cases a <;> simp [wtL]; ring
theorem doubledWeight_smul (c : ℤ) (μ : Fin n → ℤ) (a) : wtL (c • μ) a = c * wtL μ a := by cases a <;> simp [wtL]
theorem tt_conj (μ : Fin n → ℤ) (g : Sp n (Fv F v)) (a b) : (tt v μ * g * (tt v μ)⁻¹).val a b =
    (unif v ^ (wtL μ a - wtL μ b)).val * g.val a b := by
  rw [← tt_neg, Submonoid.coe_mul, Submonoid.coe_mul, torusElement_val_eq_diagonal_unif_zpow, torusElement_val_eq_diagonal_unif_zpow, mul_diagonal, diagonal_mul,
    doubledWeight_neg, _root_.zpow_sub, _root_.zpow_neg, Units.val_mul]; ring
theorem tt_comm (hg : g ∈ leviSp v lam) : tt v lam * g = g * tt v lam := by
  rw [← mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Matrix.ext fun a b => ?_)
  rw [tt_conj]
  by_cases e : wtL lam a = wtL lam b
  · simp [e]
  · simp [mem_leviSp.1 hg a b e]
theorem lev_of_comm (h : tt v lam * g = g * tt v lam) : g ∈ leviSp v lam := mem_leviSp.2 fun a b e => by
  have := tt_conj lam g a b
  rw [h, mul_inv_cancel_right] at this
  by_contra c
  have d := congrArg norm this
  rw [norm_mul, norm_unif_zpow, eq_comm, mul_eq_right₀ (norm_ne_zero_iff.2 c),
    ← zpow_zero (qv v)] at d
  have := LA.q_inj d; omega
theorem ev_conj_K (hg : g ∈ localUnipotentRadicalSp v lam) : ∃ k : ℕ, ∀ j : ℕ, k ≤ j →
    tt v ((j : ℤ) • lam) * g * (tt v ((j : ℤ) • lam))⁻¹ ∈ Kv n v := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (matrixEntrySupNorm g.val) (one_lt_residueCard₇ v)
  refine ⟨m, fun j hj => mem_integralSp_iff.2 fun a b => ?_⟩
  rw [tt_conj, norm_mul, norm_unif_zpow, doubledWeight_smul, doubledWeight_smul]
  rcases le_or_gt (wtL lam a) (wtL lam b) with e | e
  · rw [mem_uSp.1 hg a b e]
    by_cases d : a = b
    · subst d; rw [one_apply_eq, norm_one]; simp
    · simp [one_apply_ne d]
  · have h1 : ‖g.val a b‖ ≤ qv v ^ (m : ℤ) := by simpa using (le_mnorm g.val a b).trans hm.le
    refine (mul_le_mul_of_nonneg_left h1 (zpow_pos (residueCard_pos₃ v) _).le).trans ?_
    rw [← zpow_add₀ (residueCard_ne_zero₄ v)]
    exact zpow_le_one_of_nonpos₀ (one_lt_residueCard₇ v).le (by nlinarith)
end SymplecticTransfer.G4
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {lam lam' : Fin n → ℤ} {g h : Sp n (Fv F v)}
def rf (lam : Fin n → ℤ) : Fin n → ℤ := fun a => (2 * n + 1) * lam a + (a + 1)
def ep (n : ℕ) : Fin n → ℤ := fun a => a + 1
theorem doubledWeight_refinement (a) : wtL (rf lam) a = (2 * n + 1) * wtL lam a + wtL (ep n) a := by
  cases a <;> simp [wtL, rf, ep]; ring
theorem wtL_ep_mem_bounds (a) : -(n : ℤ) ≤ wtL (ep n) a ∧ wtL (ep n) a ≤ n := by
  rcases a with a | a <;> simp only [wtL, ep, Sum.elim_inl, Sum.elim_inr] <;> omega
theorem doubledWeight_perturbation_injective : Function.Injective (wtL (ep n)) := by
  rintro (a | a) (b | b) <;> simp only [wtL, ep, Sum.elim_inl, Sum.elim_inr] <;> intro h <;>
    congr 1 <;> omega
theorem wtL_rf_lt_iff_lex (a b) : wtL (rf lam) a < wtL (rf lam) b ↔
    wtL lam a < wtL lam b ∨ (wtL lam a = wtL lam b ∧ wtL (ep n) a < wtL (ep n) b) := by
  rw [doubledWeight_refinement, doubledWeight_refinement]
  have := wtL_ep_mem_bounds a; have := wtL_ep_mem_bounds b
  rcases lt_trichotomy (wtL lam a) (wtL lam b) with e | e | e
  · exact iff_of_true (by nlinarith) (.inl e)
  · simp [e]
  · exact iff_of_false (by nlinarith) (by omega)
theorem doubledWeight_refinement_injective : Function.Injective (wtL (rf lam)) := fun a b e => by
  have h1 := wtL_rf_lt_iff_lex (lam := lam) a b; have h2 := wtL_rf_lt_iff_lex (lam := lam) b a
  exact doubledWeight_perturbation_injective (by omega)
theorem radical_refinement_le_parabolicSp : localUnipotentRadicalSp v (rf lam) ≤ parabolicSp v lam := fun g h => mem_parabolicSp.2 fun a b e =>
  mem_parabolicSp.1 (uSp_le _ h) a b ((wtL_rf_lt_iff_lex a b).2 (.inl e))
theorem iwasawa_decomposition_parabolicSp₂ (lam) (g : Sp n (Fv F v)) : ∃ p ∈ parabolicSp v lam, ∃ k ∈ Kv n v, g = p * k := by
  obtain ⟨u, hu, μ, k, hk, e⟩ := iwasawa_decomposition_of_injective_wtL (doubledWeight_refinement_injective (lam := lam)) g
  exact ⟨_, mul_mem (radical_refinement_le_parabolicSp hu) (tt_par μ), k, hk, e⟩
def IsCh (lam : Fin n → ℤ) (χ : Sp n (Fv F v) → ℂ) : Prop :=
  (∀ g ∈ parabolicSp v lam, ∀ h ∈ parabolicSp v lam, χ (g * h) = χ g * χ h) ∧ ∀ k ∈ parabolicSp v lam, k ∈ Kv n v → χ k = 1
theorem IsCh.conj {χ} (c : IsCh (v := v) lam χ) (hg : g ∈ parabolicSp v lam) (hh : h ∈ parabolicSp v lam) :
    χ (g * h * g⁻¹) = χ h := by
  rw [c.1 _ (mul_mem hg hh) _ (inv_mem hg), c.1 _ hg _ hh, mul_right_comm, ← c.1 _ hg _ (inv_mem hg),
    mul_inv_cancel, c.2 1 (one_mem _) (one_mem _), one_mul]
theorem IsCh.ne {χ} (c : IsCh (v := v) lam χ) (hg : g ∈ parabolicSp v lam) : χ g ≠ 0 := fun e => by
  have := c.1 _ hg _ (inv_mem hg)
  rw [mul_inv_cancel, c.2 1 (one_mem _) (one_mem _), e] at this; simp at this
theorem IsCh.u {χ} (c : IsCh (v := v) lam χ) (hg : g ∈ parabolicSp v lam) (hu : g ∈ localUnipotentRadicalSp v lam') : χ g = 1 := by
  obtain ⟨k, hk⟩ := ev_conj_K hu
  rw [← c.conj (tt_par _) hg]
  exact c.2 _ (mul_mem (mul_mem (tt_par _) hg) (inv_mem (tt_par _))) (hk k le_rfl)
theorem IsCh.mono {χ} (c : IsCh (v := v) lam χ) (h : parabolicSp v lam' ≤ parabolicSp v lam) : IsCh lam' χ :=
  ⟨fun _ a _ b => c.1 _ (h a) _ (h b), fun _ a => c.2 _ (h a)⟩
theorem IsCh.ext {χ χ'} (c : IsCh (v := v) lam χ) (c' : IsCh (v := v) lam χ')
    (e : ∀ μ, χ (tt v μ) = χ' (tt v μ)) (hg : g ∈ parabolicSp v lam) : χ g = χ' g := by
  obtain ⟨u, hu, μ, k, hk, rfl⟩ := iwasawa_decomposition_of_injective_wtL (doubledWeight_refinement_injective (lam := lam)) g
  have a := mul_mem (radical_refinement_le_parabolicSp hu) (tt_par μ)
  have b : k ∈ parabolicSp v lam := (Subgroup.mul_mem_cancel_left _ a).1 hg
  rw [c.1 _ a _ b, c'.1 _ a _ b, c.1 _ (radical_refinement_le_parabolicSp hu) _ (tt_par μ), c'.1 _ (radical_refinement_le_parabolicSp hu) _ (tt_par μ),
    c.u (radical_refinement_le_parabolicSp hu) hu, c'.u (radical_refinement_le_parabolicSp hu) hu, c.2 k b hk, c'.2 k b hk, e]
theorem IsCh.mul {χ χ'} (c : IsCh (v := v) lam χ) (c' : IsCh (v := v) lam χ') :
    IsCh lam fun g => χ g * χ' g :=
  ⟨fun g a h b => by simp only [c.1 g a h b, c'.1 g a h b]; ring, fun k a b => by simp [c.2 k a b, c'.2 k a b]⟩
theorem IsCh.prod {κ : Type} (s : Finset κ) {χ : κ → Sp n (Fv F v) → ℂ} (c : ∀ i ∈ s, IsCh lam (χ i)) :
    IsCh lam fun g => ∏ i ∈ s, χ i g :=
  ⟨fun g a h b => by rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i hi => (c i hi).1 g a h b,
    fun k a b => Finset.prod_eq_one fun i hi => (c i hi).2 k a b⟩
section sub
variable {κ : Type} [Fintype κ] [DecidableEq κ] {e : κ → DoubledIndex₂ n} {c : ℤ}
def Lev (lam : Fin n → ℤ) (c : ℤ) (e : κ → DoubledIndex₂ n) : Prop :=
  Function.Injective e ∧ ∀ a, wtL lam a = c ↔ a ∈ Set.range e
theorem Lev.mul (L : Lev lam c e) (hg : g ∈ parabolicSp v lam) (hh : h ∈ parabolicSp v lam) :
    (g * h).val.submatrix e e = g.val.submatrix e e * h.val.submatrix e e := by
  refine Matrix.ext fun a b => ?_
  have w : ∀ x, wtL lam (e x) = c := fun x => (L.2 _).2 ⟨x, rfl⟩
  simp only [submatrix_apply, Submonoid.coe_mul, mul_apply]
  refine (Finset.sum_of_injOn e L.1.injOn (fun _ _ => Finset.mem_univ _) (fun d _ hd => ?_) fun _ _ => rfl).symm
  have : wtL lam d ≠ c := fun x => hd (by simpa using (L.2 d).1 x)
  rcases this.lt_or_gt with x | x
  · rw [mem_parabolicSp.1 hh d _ (by rw [w]; exact x), mul_zero]
  · rw [mem_parabolicSp.1 hg _ d (by rw [w]; exact x), zero_mul]
theorem Lev.inv (L : Lev lam c e) (hg : g ∈ parabolicSp v lam) :
    g.val.submatrix e e * (g⁻¹).val.submatrix e e = 1 := by
  rw [← L.mul hg (inv_mem hg), mul_inv_cancel]; exact submatrix_one e L.1
theorem Lev.ch (L : Lev lam c e) (s : ℂ) :
    IsCh (v := v) lam fun g => ((‖(g.val.submatrix e e).det‖ : ℝ) : ℂ) ^ s := by
  refine ⟨fun g a h b => ?_, fun k a b => ?_⟩
  · simp only [L.mul a b, det_mul, norm_mul, Complex.ofReal_mul]
    exact Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _) _
  · have h1 : ‖(k.val.submatrix e e).det‖ ≤ 1 := IsIntegralMatrix₃.det fun i j => mem_integralSp_iff.1 b _ _
    have h2 : ‖((k⁻¹).val.submatrix e e).det‖ ≤ 1 := IsIntegralMatrix₃.det fun i j => mem_integralSp_iff.1 (inv_mem b) _ _
    have h3 := congrArg (fun x => ‖det x‖) (L.inv a)
    simp only [det_mul, norm_mul, det_one, norm_one] at h3
    have : ‖(k.val.submatrix e e).det‖ = 1 := by nlinarith [norm_nonneg (k.val.submatrix e e).det]
    simp [this]
theorem q_prod {ι : Type} (s : Finset ι) (f : ι → ℤ) : ∏ i ∈ s, qv v ^ f i = qv v ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.prod_insert h, Finset.sum_insert h, ih, zpow_add₀ (residueCard_ne_zero₄ v)]
theorem det_tt (he : Function.Injective e) (μ) (s : ℂ) : ((‖((tt v μ).val.submatrix e e).det‖ : ℝ) : ℂ) ^ s =
    (((qv v : ℝ) : ℂ) ^ s) ^ (-∑ a, wtL μ (e a)) := by
  rw [torusElement_val_eq_diagonal_unif_zpow, submatrix_diagonal _ _ he, det_diagonal, ← LA.zpow_cpow]
  congr 2
  simp only [norm_prod, Function.comp, norm_unif_zpow, q_prod, Finset.sum_neg_distrib]
end sub
variable {𝔣 : Fam n v} {l l' : 𝔣.Ch}
def eB (𝔣 : Fam n v) (i) : 𝔣.β.B i → DoubledIndex₂ n := fun a => .inl a.1
theorem lev_blockEmbedding (hl : 𝔣.Reg l) (i) : Lev (𝔣.up l) (l i) (eB 𝔣 i) := by
  refine ⟨fun a b h => Subtype.ext (Sum.inl_injective h), ?_⟩
  rintro (a | a) <;> simp only [wtL, Fam.up, eB, Sum.elim_inl, Sum.elim_inr, Set.mem_range]
  · exact ⟨fun h => ⟨⟨a, by_contra fun c => (hl _ _).2 c h⟩, rfl⟩, fun ⟨b, h⟩ => by cases h; rw [b.2]⟩
  · have := (hl (𝔣.β.blk a) i).1
    exact iff_of_false (by omega) (by simp)
open Classical in
def bl (𝔣 : Fam n v) (g : Sp n (Fv F v)) : LL 𝔣 := fun i =>
  if h : IsUnit (g.val.submatrix (eB 𝔣 i) (eB 𝔣 i)) then h.unit else 1
theorem leviBlock_val_eq_submatrix (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) (i) :
    (bl 𝔣 g i).val = g.val.submatrix (eB 𝔣 i) (eB 𝔣 i) := by
  have : IsUnit (g.val.submatrix (eB 𝔣 i) (eB 𝔣 i)) := IsUnit.of_mul_eq_one _ ((lev_blockEmbedding hl i).inv hg)
  simp [bl, this]
theorem leviBlock_mul (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) (hh : h ∈ parabolicSp v (𝔣.up l)) :
    bl 𝔣 (g * h) = bl 𝔣 g * bl 𝔣 h := funext fun i => Units.ext (by
  rw [Pi.mul_apply, Units.val_mul, leviBlock_val_eq_submatrix hl hg, leviBlock_val_eq_submatrix hl hh, leviBlock_val_eq_submatrix hl (mul_mem hg hh), (lev_blockEmbedding hl i).mul hg hh])
theorem leviBlock_eq_of_submatrix_eq {b : LL 𝔣} (h : ∀ i, g.val.submatrix (eB 𝔣 i) (eB 𝔣 i) = (b i).val) : bl 𝔣 g = b :=
  funext fun i => Units.ext (by simp [bl, h i])
theorem bl_mS_eq_of_inQ {b p} (h : 𝔣.β.HasLeviComponent b p) : bl 𝔣 (mS p) = b :=
  leviBlock_eq_of_submatrix_eq fun i => Matrix.ext fun x y => by simpa [eB, siegelLevi_val] using h.2 i x y
theorem leviBlock_eq_one_of_mem_radical (hl : 𝔣.Reg l) (hu : g ∈ localUnipotentRadicalSp v (𝔣.up l)) : bl 𝔣 g = 1 :=
  leviBlock_eq_of_submatrix_eq fun i => Matrix.ext fun x y => by
    rw [submatrix_apply, mem_uSp.1 hu _ _ (by simp [eB, wtL, Fam.up, x.2, y.2])]
    simp [eB, one_apply, Subtype.ext_iff]
theorem bl_tt_eq_tB (μ) : bl 𝔣 (tt v μ) = tB 𝔣 μ := leviBlock_eq_of_submatrix_eq fun i => by
  rw [torusElement_val_eq_diagonal_unif_zpow, submatrix_diagonal _ (eB 𝔣 i) fun a b h => Subtype.ext (Sum.inl_injective h)]; rfl
theorem bl_pj_eq_of_mem_parabolicSp (hl : 𝔣.Reg l) (hg : g ∈ parabolicSp v (𝔣.up l)) : bl 𝔣 (pj (𝔣.up l) g) = bl 𝔣 g :=
  leviBlock_eq_of_submatrix_eq fun i => Matrix.ext fun x y => by
    rw [leviBlock_val_eq_submatrix hl hg, submatrix_apply, leviProjection_apply hg, if_pos (by simp [eB, wtL, Fam.up, x.2, y.2])]; rfl
theorem mS_mem_leviSp_of_blockDiagonal {p : GL (Fin n) (Fv F v)} (h : ∀ i j, 𝔣.β.blk i ≠ 𝔣.β.blk j → p.val i j = 0) (l) :
    mS p ∈ leviSp v (𝔣.up l) := by
  refine lev_of_comm ?_
  rw [tt, ← siegelLevi_mul, ← siegelLevi_mul]; congr 1
  refine Units.ext (Matrix.ext fun a b => ?_)
  simp only [Units.val_mul, tμ, diagonalGL_val, mul_diagonal, diagonal_mul]
  by_cases e : 𝔣.β.blk a = 𝔣.β.blk b
  · simp [Fam.up, e, mul_comm]
  · simp [h a b e]
theorem levi_off (b : LL 𝔣) (i j) (h : 𝔣.β.blk i ≠ 𝔣.β.blk j) : (𝔣.β.levi b).val i j = 0 := by
  simp [Blocks.levi_val, Blocks.leviMatrix, h.symm]
theorem lev_eq (hl : 𝔣.Reg l) (hg : g ∈ leviSp v (𝔣.up l)) : g = mS (𝔣.β.levi (bl 𝔣 g)) := by
  have z := mem_leviSp.1 hg
  have o : ∀ a b, 𝔣.up l a ≠ -𝔣.up l b := fun a b e => (hl (𝔣.β.blk a) (𝔣.β.blk b)).1 (by
    simp only [Fam.up] at e; omega)
  obtain ⟨a, b, e⟩ := exists_eq_siegelLevi_mul_siegelUnipotent (g := g) (Matrix.ext fun x y => z (.inr x) (.inl y) (o y x).symm)
  have hb : b = 0 := by
    have : a.val * b.1 = 0 := Matrix.ext fun x y => by
      have := z (.inl x) (.inr y) (o x y)
      rw [e, siegelLevi_mul_siegelUnipotent_val] at this; exact this
    exact Subtype.ext ((Units.mul_right_eq_zero a).1 this)
  rw [hb, siegelUnipotent_zero₂, mul_one] at e
  have off : ∀ i j, 𝔣.β.blk i ≠ 𝔣.β.blk j → a.val i j = 0 := fun i j h => by
    simpa [e, siegelLevi_val] using z (.inl i) (.inl j) ((hl _ _).2 h)
  obtain ⟨b', hb'⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := a) fun x y h => off x y h.ne'
  rw [e, bl_mS_eq_of_inQ hb']; congr 1
  refine Units.ext (Matrix.ext fun x y => ?_)
  by_cases c : 𝔣.β.blk x = 𝔣.β.blk y
  · exact (hb'.2 _ ⟨x, c⟩ ⟨y, rfl⟩).trans ((𝔣.β.hasLeviComponent_levi b').2 _ ⟨x, c⟩ ⟨y, rfl⟩).symm
  · rw [off x y c, levi_off _ _ _ c]
theorem lev_lev (hl : 𝔣.Reg l) (l') (hg : g ∈ leviSp v (𝔣.up l)) : g ∈ leviSp v (𝔣.up l') := by
  rw [lev_eq hl hg]; exact mS_mem_leviSp_of_blockDiagonal (levi_off _) _
theorem tendsto_bl_nhdsWithin_one (hl : 𝔣.Reg l) : Tendsto (bl 𝔣) (𝓝[parabolicSp v (𝔣.up l)] 1) (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun i => ((Kvc_basis.inf_principal _).tendsto_iff principalCongruenceSubgroupGL_basis).2 fun m _ =>
    ⟨m + 1, trivial, fun g hg => principalCongruenceSubgroupGL_anti (Nat.le_succ m) ((mem_principalCongruenceSubgroupGL_pos m.succ_pos).2 fun x y => ?_)⟩
  have := hg.1 (eB 𝔣 i x) (eB 𝔣 i y)
  rw [leviBlock_val_eq_submatrix hl hg.2]
  simpa [eB, one_apply, Subtype.ext_iff] using this
end SymplecticTransfer.G4
end
end
