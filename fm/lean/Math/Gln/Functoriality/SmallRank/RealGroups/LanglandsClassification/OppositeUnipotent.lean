import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.SmoothIwasawa
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff ComplexOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.Lr.B
open SymplecticTransfer AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification AutomorphicRepresentationsGL.Loc LocalHarmonicAnalysis.NumberFieldFlath
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
section eig
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
theorem eig (Y : Matrix ι κ 𝕜) : ∃ l : ι → ℝ, (∀ i, 0 ≤ l i) ∧
    (∀ s : ℝ, (1 + (s • Y) * (s • Y)ᴴ).det = ((∏ i, (1 + s ^ 2 * l i) : ℝ) : 𝕜)) ∧ ∑ i, l i = ∑ a, ∑ b, ‖Y a b‖ ^ 2 := by
  have h := posSemidef_self_mul_conjTranspose Y
  refine ⟨_, h.eigenvalues_nonneg, fun s => ?_, ?_⟩
  · have e := h.1.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at e
    set U := h.1.eigenvectorUnitary
    have hU : (U : Matrix ι ι 𝕜) * star (U : Matrix ι ι 𝕜) = 1 := U.2.2
    have : 1 + (s • Y) * (s • Y)ᴴ = (U : Matrix ι ι 𝕜) * diagonal (fun i => ((1 + s ^ 2 * h.1.eigenvalues i : ℝ) : 𝕜)) *
        star (U : Matrix ι ι 𝕜) := by
      have e2 : diagonal (fun i => ((1 + s ^ 2 * h.1.eigenvalues i : ℝ) : 𝕜)) =
          1 + (s ^ 2) • diagonal (RCLike.ofReal ∘ h.1.eigenvalues) := by
        ext a b; by_cases e : a = b
        · subst e; simp [RCLike.real_smul_eq_coe_mul]
        · simp [e]
      rw [e2, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul (s ^ 2), ← e,
        conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, star_trivial, sq]
    rw [this, det_mul, det_mul, mul_right_comm, ← det_mul, hU, det_one, one_mul, det_diagonal]
    simp
  · have := h.1.trace_eq_sum_eigenvalues
    apply RCLike.ofReal_injective (K := 𝕜)
    push_cast
    rw [← this]
    simp [trace, mul_apply, RCLike.mul_conj]
theorem one_add_sum (l : ι → ℝ) (h : ∀ i, 0 ≤ l i) (s : Finset ι) : 1 + ∑ i ∈ s, l i ≤ ∏ i ∈ s, (1 + l i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    nlinarith [h a, Finset.sum_nonneg fun i (_ : i ∈ s) => h i, mul_nonneg (h a) (sub_nonneg.2 ih)]
def DD (Y : Matrix ι κ 𝕜) : ℝ := RCLike.re (1 + Y * Yᴴ).det
theorem det_one_add_mul_conjTranspose_eq (Y : Matrix ι κ 𝕜) : (1 + Y * Yᴴ).det = (DD Y : 𝕜) := by
  obtain ⟨l, -, h, -⟩ := eig Y
  have := h 1
  rw [one_smul] at this
  rw [DD, this, RCLike.ofReal_re]
theorem one_add_sum_norm_sq_le_DD (Y : Matrix ι κ 𝕜) : 1 + ∑ a, ∑ b, ‖Y a b‖ ^ 2 ≤ DD Y := by
  obtain ⟨l, h0, h, e⟩ := eig Y
  have := h 1
  rw [one_smul] at this
  rw [DD, this, RCLike.ofReal_re, ← e]
  simpa using one_add_sum l h0 Finset.univ
theorem one_add_norm_sq_le_DD (Y : Matrix ι κ 𝕜) (a b) : 1 + ‖Y a b‖ ^ 2 ≤ DD Y := by
  refine le_trans (add_le_add_right ?_ _) (one_add_sum_norm_sq_le_DD Y)
  exact (Finset.single_le_sum (f := fun b => ‖Y a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖Y a b‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a))
theorem one_le_DD (Y : Matrix ι κ 𝕜) : 1 ≤ DD Y := le_trans (le_add_of_nonneg_right (by positivity)) (one_add_sum_norm_sq_le_DD Y)
theorem DD_smul_le_and_pow_mul_le (Y : Matrix ι κ 𝕜) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    DD (t • Y) ≤ DD Y ∧ (t ^ Fintype.card ι) ^ 2 * DD Y ≤ DD (t • Y) := by
  obtain ⟨l, hl, h, -⟩ := eig Y
  have := h 1
  rw [one_smul] at this
  have t2 : t ^ 2 ≤ 1 := by nlinarith
  rw [DD, DD, this, h t, RCLike.ofReal_re, RCLike.ofReal_re]
  refine ⟨Finset.prod_le_prod₀ (fun i _ => by have := hl i; positivity) fun i _ => by nlinarith [hl i], ?_⟩
  rw [← pow_mul, mul_comm _ 2, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => by have := hl i; positivity) fun i _ => by nlinarith [hl i]
end eig
def cut (j i : ℕ) (X : LowerLeftBlockIndex n j → 𝕜) : LowerLeftBlockIndex n j → 𝕜 := fun p => if i ≤ p.1.1.val ∧ p.1.2.val < i then X p else 0
theorem nilpotentMatrix_add (j) (X Y : LowerLeftBlockIndex n j → 𝕜) : nM j (X + Y) = nM j X + nM j Y := by
  ext a b; simp only [nM, Matrix.add_apply]; split_ifs <;> simp
theorem nM_real_smul (j) (t : ℝ) (X : LowerLeftBlockIndex n j → 𝕜) : nM j (t • X) = t • nM j X := by
  ext a b; simp only [nM, Matrix.smul_apply]; split_ifs <;> simp
theorem oppositeUnipotent_val (j) (X : LowerLeftBlockIndex n j → 𝕜) : (nb j X).val = 1 + nM j X := rfl
theorem oppositeUnipotent_map_add (j) (X Y : LowerLeftBlockIndex n j → 𝕜) : nb j (X + Y) = nb j X * nb j Y := Units.ext (by
  simp only [Units.val_mul, oppositeUnipotent_val, nilpotentMatrix_add, mul_add, add_mul, nM_mul_nM, one_mul, mul_one]; abel)
theorem det_pad_oppositeUnipotent (j) (X : LowerLeftBlockIndex n j → 𝕜) (p : Fin n → Prop) [DecidablePred p] : (pad p (nb j X).val).det = 1 := by
  rw [det_of_isLowerTriangular _ (fun a b (e : a < b) => by
    have : ¬ (b.val < j ∧ j ≤ a.val) := by rw [Fin.lt_def] at e; omega
    simp [pad, oppositeUnipotent_val, nM, this, one_apply_ne e.ne])]
  refine Finset.prod_eq_one fun a _ => ?_
  have : ¬ (a.val < j ∧ j ≤ a.val) := by omega
  simp [pad, oppositeUnipotent_val, nM, this]
theorem nM_cut_apply (j i) (X : LowerLeftBlockIndex n j → 𝕜) (a b) :
    nM j (cut j i X) a b = if i ≤ a.val ∧ b.val < i then nM j X a b else 0 := by
  simp only [nM, cut]; split_ifs <;> rfl
theorem Dl_nb_sq (j i) (X : LowerLeftBlockIndex n j → 𝕜) : RowExteriorNorm i (nb j X) ^ 2 = DD (nM j (cut j i X)) := by
  have e : X = (X - cut j i X) + cut j i X := by simp
  have hP : MemMaximalParabolic i (nb j (X - cut j i X)) := fun a b h1 h2 => by
    have : a ≠ b := by rintro rfl; omega
    simp only [oppositeUnipotent_val, Matrix.add_apply, one_apply_ne this, nM, zero_add]
    split_ifs <;> simp [cut, h1, h2]
  conv_lhs => rw [e, oppositeUnipotent_map_add, Dl_mul_of_memMaximalParabolic hP, det_pad_oppositeUnipotent, norm_one, one_mul]
  apply RCLike.ofReal_injective (K := 𝕜)
  rw [← det_Gm, ← det_one_add_mul_conjTranspose_eq, RowGramMatrix, oppositeUnipotent_val]
  congr 1
  set Y := nM j (cut j i X)
  have y1 (a b : Fin n) (h : ¬ i ≤ a.val) : Y a b = 0 := by simp [Y, nM_cut_apply, h]
  have y2 (a b : Fin n) (h : i ≤ b.val) : Y a b = 0 := by simp [Y, nM_cut_apply, h.not_gt]
  ext a b
  rw [conjTranspose_add, conjTranspose_one, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one]
  simp only [pad, Matrix.add_apply, conjTranspose_apply]
  split_ifs with h
  · simp [y2 _ _ h.1, y2 _ _ h.2]
  · rcases not_and_or.1 h with h | h <;> simp [mul_apply, y1 _ _ h]
theorem cut_smul (j i) (t : ℝ) (X : LowerLeftBlockIndex n j → 𝕜) : cut j i (t • X) = t • cut j i X := by
  funext p; simp [cut]
theorem cut_self (j) (X : LowerLeftBlockIndex n j → 𝕜) : cut j j X = X := by
  funext p; simp [cut, p.2.1, p.2.2]
theorem mon' : Mon 𝕜 := fun n j i X t h0 h1 => by
  have pos (i) (X : LowerLeftBlockIndex n j → 𝕜) := (zero_lt_rowExteriorNorm i (nb j X)).le
  have m := DD_smul_le_and_pow_mul_le (nM j (cut j i X)) h0 h1
  rw [← nM_real_smul, ← cut_smul, ← Dl_nb_sq, ← Dl_nb_sq, Fintype.card_fin, ← mul_pow] at m
  refine ⟨?_, (pow_le_pow_iff_left₀ (pos _ _) (pos _ _) two_ne_zero).1 m.1,
    (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg h0 _) (pos _ _)) (pos _ _) two_ne_zero).1 m.2, ?_, ?_⟩
  · rw [← one_le_sq_iff₀ (pos _ _), Dl_nb_sq]; exact one_le_DD _
  · rw [← sq_eq_sq₀ (pos _ _) zero_le_one, Dl_nb_sq]
    have : nM j (cut j 0 X) = 0 := by ext a b; simp [nM_cut_apply]
    simp [this, DD]
  · rw [Dl_nb_sq, cut_self]
    have h := one_le_DD (nM j X)
    have : ‖X‖ ≤ √(DD (nM j X) - 1) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun p => by
      apply Real.le_sqrt_of_sq_le
      have := one_add_norm_sq_le_DD (nM j X) p.1.1 p.1.2
      simp only [nM, p.2.1, p.2.2, and_self, dif_pos] at this
      exact le_sub_iff_add_le'.2 this
    have := pow_le_pow_left₀ (norm_nonneg _) this 2
    rw [Real.sq_sqrt (by linarith)] at this
    linarith
def IsRightKFiniteAlgebraValued {A : Type} [CommRing A] [Algebra ℝ A] (f : G 𝕜 n → A) : Prop :=
  ∃ W : Submodule ℝ (G 𝕜 n → A), W.FG ∧ ∀ k ∈ MaximalCompactGL 𝕜 n, rt k f ∈ W
section
variable {A A' : Type} [CommRing A] [Algebra ℝ A] [CommRing A'] [Algebra ℝ A'] {f f' : G 𝕜 n → A}
theorem IsRightKFiniteAlgebraValued.mul (h : IsRightKFiniteAlgebraValued f) (h' : IsRightKFiniteAlgebraValued f') : IsRightKFiniteAlgebraValued (f * f') :=
  let ⟨W, a, b⟩ := h; let ⟨W', a', b'⟩ := h'; ⟨W * W', a.mul a', fun k hk => Submodule.mul_mem_mul (b k hk) (b' k hk)⟩
theorem IsRightKFiniteAlgebraValued.add (h : IsRightKFiniteAlgebraValued f) (h' : IsRightKFiniteAlgebraValued f') : IsRightKFiniteAlgebraValued (f + f') :=
  let ⟨W, a, b⟩ := h; let ⟨W', a', b'⟩ := h'; ⟨W ⊔ W', a.sup a', fun k hk => Submodule.add_mem_sup (b k hk) (b' k hk)⟩
theorem IsRightKFiniteAlgebraValued.inv (h : ∀ k ∈ MaximalCompactGL 𝕜 n, rt k f = f) : IsRightKFiniteAlgebraValued f :=
  ⟨_, Submodule.fg_span_singleton f, fun k hk => by rw [h k hk]; exact Submodule.mem_span_singleton_self f⟩
theorem IsRightKFiniteAlgebraValued.map (h : IsRightKFiniteAlgebraValued f) (L : A →ₗ[ℝ] A') : IsRightKFiniteAlgebraValued fun g => L (f g) :=
  let ⟨W, a, b⟩ := h; ⟨W.map (L.compLeft _), a.map _, fun k hk => ⟨_, b k hk, rfl⟩⟩
theorem IsRightKFiniteAlgebraValued.sum {ι : Type} (s : Finset ι) {f : ι → G 𝕜 n → A} (h : ∀ i, IsRightKFiniteAlgebraValued (f i)) : IsRightKFiniteAlgebraValued fun g => ∑ i ∈ s, f i g := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ _ (fun _ _ => IsRightKFiniteAlgebraValued.add) (IsRightKFiniteAlgebraValued.inv fun _ _ => rfl) fun i _ => h i
theorem IsRightKFiniteAlgebraValued.prod {ι : Type} (s : Finset ι) {f : ι → G 𝕜 n → A} (h : ∀ i, IsRightKFiniteAlgebraValued (f i)) : IsRightKFiniteAlgebraValued fun g => ∏ i ∈ s, f i g := by
  rw [← Finset.prod_fn]
  exact Finset.prod_induction _ _ (fun _ _ => IsRightKFiniteAlgebraValued.mul) (IsRightKFiniteAlgebraValued.inv fun _ _ => rfl) fun i _ => h i
end
theorem IsRightKFiniteAlgebraValued.ent (a b) : IsRightKFiniteAlgebraValued fun g : G 𝕜 n => g.val a b := by
  let L : (Fin n → 𝕜) →ₗ[ℝ] (G 𝕜 n → 𝕜) :=
    ⟨⟨fun v g => ∑ c, g.val a c * v c, fun v w => by funext g; simp [mul_add, Finset.sum_add_distrib]⟩,
      fun t v => by funext g; simp [Finset.smul_sum]⟩
  exact ⟨Submodule.map L ⊤, (Module.Finite.fg_top).map _, fun k _ => ⟨fun c => k.val c b, trivial, rfl⟩⟩
theorem IsRightKFiniteAlgebraValued.fin {f : G 𝕜 n → ℂ} (h : IsRightKFiniteAlgebraValued f) : IsRightTranslationFinite (MaximalCompactGL 𝕜 n : Set (G 𝕜 n)) f := by
  obtain ⟨W, ⟨s, e⟩, b⟩ := h
  have := FiniteDimensional.span_finset ℂ s
  refine BadulescuRenardClassification.finiteUnder_of_rightTranslate_mem (Submodule.span ℂ (s : Set (G 𝕜 n → ℂ))) fun k hk => ?_
  have h := b k hk
  rw [← e] at h
  exact Submodule.span_subset_span ℝ ℂ _ h
theorem psi' : Psi 𝕜 := fun n j => by
  let D : G 𝕜 n → 𝕜 := fun g => (pad (fun a => j ≤ a.val) g.val).det
  have e (g) : ((‖D g‖ ^ 2 : ℝ) : ℂ) = RCLike.re (D g * star (D g)) := by
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, RCLike.ofReal_re]
  have inv (p g) (h : MemMaximalParabolic j p) : ((‖D (p * g)‖ ^ 2 : ℝ) : ℂ) * (((RowExteriorNorm j (p * g) ^ 2)⁻¹ : ℝ) : ℂ) =
      ((‖D g‖ ^ 2 : ℝ) : ℂ) * (((RowExteriorNorm j g ^ 2)⁻¹ : ℝ) : ℂ) := by
    have h1 := Dl_mul_of_memMaximalParabolic h g
    have h2 : ‖(pad (fun a => j ≤ a.val) p.val).det‖ ≠ 0 := fun z => (zero_lt_rowExteriorNorm j (p * g)).ne' (by rw [h1, z, zero_mul])
    have h3 := (zero_lt_rowExteriorNorm j g).ne'
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, h1]
    simp only [D, Units.val_mul, pad_mul (fun a c h1 h2 => h a c (not_le.1 h2) h1), det_mul, norm_mul]
    congr 1; field_simp
  refine ⟨fun g => ((‖D g‖ ^ 2 : ℝ) : ℂ) * (((RowExteriorNorm j g ^ 2)⁻¹ : ℝ) : ℂ), ⟨?_, ?_, fun b g hb => ?_⟩, inv, fun X => ?_⟩
  · have hD : IsSmoothInEntries₂ D := IsSmoothInEntries₂.of (contDiff_det_of_entries (contDiff_pad_apply (M := fun x => of x) (fun a b => by simp only [of_apply]; fun_prop) _))
    simp only [e]
    refine IsSmoothInEntries₂.mul (((hD.mul (hD.comp' contDiff_star_rclike)).comp' RCLike.reCLM.contDiff).comp' Complex.ofRealCLM.contDiff) ?_
    exact ((((sm_fun_Dl j).comp' (φ := fun x => x ^ 2) (by fun_prop))).comp (contDiffOn_inv ℝ)
      fun g => (pow_pos (zero_lt_rowExteriorNorm _ g) 2).ne').comp' Complex.ofRealCLM.contDiff
  · have hD : IsRightKFiniteAlgebraValued D := by
      simp only [D, det_apply']
      refine IsRightKFiniteAlgebraValued.sum _ fun σ => IsRightKFiniteAlgebraValued.mul (IsRightKFiniteAlgebraValued.inv fun _ _ => rfl) (IsRightKFiniteAlgebraValued.prod _ fun a => ?_)
      unfold pad; split_ifs
      · exact IsRightKFiniteAlgebraValued.ent _ _
      · exact IsRightKFiniteAlgebraValued.inv fun _ _ => rfl
    simp only [e]
    exact IsRightKFiniteAlgebraValued.fin (IsRightKFiniteAlgebraValued.mul (((hD.mul (hD.map RCLike.conjAe.toLinearMap)).map RCLike.reLm).map Complex.ofRealAm.toLinearMap)
      (IsRightKFiniteAlgebraValued.inv fun k hk => funext fun g => by simp only [rt, Dl_mul_of_mem_KK j g hk]))
  · simp only
    rw [inv b g fun a c h1 h2 => tri_P hb j a c h2 (by omega), Finset.prod_eq_one, one_mul]
    intro a _
    rw [← Complex.cpow_add _ _ (by simpa using tri_ne hb a)]; simp
  · simp [D, det_pad_oppositeUnipotent]
end LocalHarmonicAnalysis.Lr.B
namespace LocalHarmonicAnalysis.Lr
theorem mon {𝕜 : Type} [RCLike 𝕜] : Mon 𝕜 := B.mon'
theorem psi {𝕜 : Type} [RCLike 𝕜] : Psi 𝕜 := B.psi'
end LocalHarmonicAnalysis.Lr
