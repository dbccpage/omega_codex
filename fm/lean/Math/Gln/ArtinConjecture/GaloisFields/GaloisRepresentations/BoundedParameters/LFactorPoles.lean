import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BoundedParameters.NormTwist
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical Matrix
noncomputable section
namespace ArtinGaloisProofs.e_l1c
open ArtinGalois.Par ArtinGalois.EL ArtinGalois.ConverseMainTheoremsReduction
open LocalCorrespondence (WD)

section bdd
variable {x y : LocalCorrespondence.LF}

theorem entry_mul {n : ℕ} (A B : LocalCorrespondence.Mat n) (a b : ℝ) (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b)
    (i j : Fin n) : ‖(A * B) i j‖ ≤ n * (a * b) := by
  rw [Matrix.mul_apply]
  calc ‖∑ k, A i k * B k j‖ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
        rw [norm_mul]; exact mul_le_mul (ha i k) (hb k j) (norm_nonneg _) ((norm_nonneg _).trans (ha i k))
    _ = n * (a * b) := by simp

theorem entry_bound {n : ℕ} (A : LocalCorrespondence.Mat n) : ∃ c : ℝ, ∀ i j, ‖A i j‖ ≤ c :=
  ⟨∑ i, ∑ j, ‖A i j‖, fun i j => (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))⟩

theorem bdd_conj {n : ℕ} (P Q : LocalCorrespondence.Mat n) {ι : Type} (f g : ι → LocalCorrespondence.Mat n) (hfg : ∀ w, f w = P * g w * Q)
    (hg : ∃ C : ℝ, ∀ w i j, ‖g w i j‖ ≤ C) : ∃ C : ℝ, ∀ w i j, ‖f w i j‖ ≤ C := by
  obtain ⟨C, hC⟩ := hg
  obtain ⟨p, hp⟩ := entry_bound P
  obtain ⟨q, hq⟩ := entry_bound Q
  refine ⟨n * ((n * (p * C)) * q), fun w i j => ?_⟩
  rw [hfg]
  exact entry_mul _ _ _ _ (entry_mul _ _ _ _ hp (hC w)) hq i j

theorem bdd_res (hS : ∀ (e : LocalCorrespondence.Ext x y) (w' : y.W), ∃ w, e.Im w' w) {e : LocalCorrespondence.Ext x y} {n : ℕ} {V : WD x n}
    {U : WD y n} (h : WD.IsRes e V U) (hV : Bdd V) : Bdd U := by
  obtain ⟨X, -, hX⟩ := h
  choose im him using hS e
  have key : ∀ w', U.ρ w' = X.val * V.ρ (im w') * (X⁻¹ : GL (Fin n) ℂ).val := by
    intro w'
    have h1 := hX w' (im w') (him w')
    calc U.ρ w' = U.ρ w' * X.val * (X⁻¹ : GL (Fin n) ℂ).val := by
            rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = _ := by rw [h1]
  exact bdd_conj _ _ _ (fun w' => V.ρ (im w')) key (by obtain ⟨C, hC⟩ := hV; exact ⟨C, fun w => hC _⟩)

theorem rho_mul_inv {n : ℕ} (V : WD x n) (w : x.W) : V.ρ w * V.ρ w⁻¹ = 1 := by
  rw [← map_mul, mul_inv_cancel, map_one]

theorem bdd_dual {n : ℕ} {V U : WD x n} (h : V.IsDual U) (hV : Bdd V) : Bdd U := by
  obtain ⟨B, -, hB⟩ := h
  have key : ∀ w, U.ρ w = (B⁻¹ : GL (Fin n) ℂ).val * (V.ρ w⁻¹)ᵀ * B.val := by
    intro w
    have h1 : (V.ρ w⁻¹)ᵀ * (V.ρ w)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, rho_mul_inv, Matrix.transpose_one]
    calc U.ρ w = (B⁻¹ : GL (Fin n) ℂ).val * ((V.ρ w⁻¹)ᵀ * ((V.ρ w)ᵀ * B.val * U.ρ w)) := by
            rw [← Matrix.mul_assoc (V.ρ w⁻¹)ᵀ, ← Matrix.mul_assoc (V.ρ w⁻¹)ᵀ, h1, Matrix.one_mul,
              ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul]
      _ = _ := by rw [hB w, Matrix.mul_assoc]
  obtain ⟨C, hC⟩ := hV
  refine bdd_conj _ _ (fun w => U.ρ w) (fun w => (V.ρ w⁻¹)ᵀ) key ⟨C, fun w i j => ?_⟩
  simpa using hC w⁻¹ j i
end bdd

section bdd2
variable {x : LocalCorrespondence.LF}

theorem fin_bound {ι : Type} [Fintype ι] (g : ι → ℂ) : ∃ c : ℝ, ∀ p, ‖g p‖ ≤ c :=
  ⟨∑ p, ‖g p‖, fun p => Finset.single_le_sum (f := fun p => ‖g p‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ p)⟩

theorem norm_sum_le_card {ι : Type} [Fintype ι] (g : ι → ℂ) (B : ℝ) (h : ∀ p, ‖g p‖ ≤ B) :
    ‖∑ p, g p‖ ≤ Fintype.card ι * B := by
  calc ‖∑ p, g p‖ ≤ ∑ p, ‖g p‖ := norm_sum_le _ _
    _ ≤ ∑ _p : ι, B := Finset.sum_le_sum fun p _ => h p
    _ = _ := by simp

theorem bounded_tensor₂ {n m l : ℕ} {V : WD x n} {V' : WD x m} {T : WD x l} (h : V.IsTensorProductWD V' T) (hV : Bdd V)
    (hV' : Bdd V') : Bdd T := by
  obtain ⟨-, t, hsp, ht⟩ := h
  let f : Fin n × Fin m → (Fin l → ℂ) := fun p => t (Pi.single p.1 1) (Pi.single p.2 1)
  have hexp : ∀ a b, t a b = ∑ p : Fin n × Fin m, (a p.1 * b p.2) • f p := by
    intro a b
    conv_lhs => rw [← Finset.univ_sum_single a, ← Finset.univ_sum_single b]
    simp only [map_sum, LinearMap.sum_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
    have e1 : (Pi.single i (a i) : Fin n → ℂ) = a i • (Pi.single i 1 : Fin n → ℂ) := by
      ext k; by_cases hk : k = i <;> simp [hk]
    have e2 : (Pi.single j (b j) : Fin m → ℂ) = b j • (Pi.single j 1 : Fin m → ℂ) := by
      ext k; by_cases hk : k = j <;> simp [hk]
    rw [e1, e2]
    simp only [map_smul, LinearMap.smul_apply, smul_smul, f]
    rw [mul_comm]
  have hspan : Submodule.span ℂ (Set.range f) = ⊤ := by
    rw [eq_top_iff, ← hsp, Submodule.span_le]
    rintro c ⟨a, b, rfl⟩
    rw [hexp]; exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  have hcoef : ∀ k : Fin l, ∃ c : Fin n × Fin m → ℂ, ∑ p, c p • f p = Pi.single k 1 := fun k =>
    (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hspan ▸ Submodule.mem_top)
  choose c hc using hcoef
  obtain ⟨CV, hCV⟩ := hV
  obtain ⟨CV', hCV'⟩ := hV'
  obtain ⟨cc, hcc⟩ := fin_bound (fun kp : Fin l × (Fin n × Fin m) => c kp.1 kp.2)
  obtain ⟨cf, hcf⟩ := fin_bound (fun pi : (Fin n × Fin m) × Fin l => f pi.1 pi.2)
  set N := Fintype.card (Fin n × Fin m)
  refine ⟨N * (cc * (N * ((CV * CV') * cf))), fun w i k => ?_⟩
  have hcol : T.ρ w i k = (T.ρ w *ᵥ Pi.single k 1) i := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hcol, ← hc k, Matrix.mulVec_sum, Finset.sum_apply]
  refine norm_sum_le_card _ _ fun p => ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
  refine mul_le_mul (hcc (k, p)) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hcc (k, p)))
  rw [(ht _ _).2 w, hexp, Finset.sum_apply]
  refine norm_sum_le_card _ _ fun q => ?_
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul]
  have h1 : ‖(V.ρ w *ᵥ Pi.single p.1 1) q.1‖ ≤ CV := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hCV w q.1 p.1
  have h2 : ‖(V'.ρ w *ᵥ Pi.single p.2 1) q.2‖ ≤ CV' := by
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hCV' w q.2 p.2
  exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)) (hcf (q, i)) (norm_nonneg _)
    (mul_nonneg ((norm_nonneg _).trans h1) ((norm_nonneg _).trans h2))
end bdd2

section linv
variable {x : LocalCorrespondence.LF}

theorem eig_pow {n : ℕ} (V : WD x n) (w : x.W) (c : ℂ) (y : Fin n → ℂ) (h : V.ρ w *ᵥ y = c • y) (k : ℕ) :
    V.ρ (w ^ k) *ᵥ y = c ^ k • y := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']

theorem norm_le_one_of_eig {n : ℕ} (V : WD x n) (hV : Bdd V) (w : x.W) (c : ℂ) (y : Fin n → ℂ) (hy : y ≠ 0)
    (h : V.ρ w *ᵥ y = c • y) : ‖c‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := hV
  obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
    by_contra hh; push Not at hh; exact hy (funext hh)
  have hyi : 0 < ‖y i‖ := norm_pos_iff.2 hi
  by_contra hc; push Not at hc
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ j, C * ‖y j‖) / ‖y i‖) hc
  have hb : ‖c‖ ^ k * ‖y i‖ ≤ ∑ j, C * ‖y j‖ := by
    have h1 := congrFun (eig_pow V w c y h k) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at h1
    calc ‖c‖ ^ k * ‖y i‖ = ‖c ^ k * y i‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ j, V.ρ (w ^ k) i j * y j‖ := by rw [h1]
      _ ≤ ∑ j, ‖V.ρ (w ^ k) i j * y j‖ := norm_sum_le _ _
      _ ≤ ∑ j, C * ‖y j‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _ i j) (norm_nonneg _)
  rw [div_lt_iff₀ hyi] at hk
  linarith

theorem norm_eq_one_of_eig {n : ℕ} (V : WD x n) (hV : Bdd V) (w : x.W) (c : ℂ) (y : Fin n → ℂ) (hy : y ≠ 0)
    (h : V.ρ w *ᵥ y = c • y) : ‖c‖ = 1 := by
  have hinv : y = c • (V.ρ w⁻¹ *ᵥ y) := by
    rw [← Matrix.mulVec_smul, ← h, Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  have hc : c ≠ 0 := by
    rintro rfl; apply hy; rw [hinv, zero_smul]
  have h2 : V.ρ w⁻¹ *ᵥ y = c⁻¹ • y := by
    conv_rhs => rw [hinv]
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  have h1 := norm_le_one_of_eig V hV w c y hy h
  have h3 := norm_le_one_of_eig V hV w⁻¹ c⁻¹ y hy h2
  rw [norm_inv] at h3
  have hpos : 0 < ‖c‖ := norm_pos_iff.2 hc
  have : 1 ≤ ‖c‖ := by
    by_contra hh; push Not at hh
    have := (one_lt_inv₀ hpos).2 hh
    linarith
  linarith

theorem monodromyInvariants_stable_of_smul_one_add {n : ℕ} (V : WD x n) (A : LocalCorrespondence.Mat n) (hA : ∃ (a b : ℂ) (Φ : x.W), A = a • 1 + b • V.ρ Φ) :
    ∀ y ∈ V.inertiaInvariantsKerMonodromy, A.mulVecLin y ∈ V.inertiaInvariantsKerMonodromy := by
  obtain ⟨a, b, Φ, rfl⟩ := hA
  intro y hy
  simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy ⊢
  obtain ⟨hy1, hy2⟩ := hy
  have hΦ : V.ρ Φ *ᵥ y ∈ (⨅ w, ⨅ _ : LocalCorrespondence.LF.deg w = 0, LinearMap.ker (V.ρ w - 1).mulVecLin :
      Submodule ℂ (Fin n → ℂ)) ∧ V.N *ᵥ (V.ρ Φ *ᵥ y) = 0 := by
    constructor
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
        Matrix.one_mulVec, sub_eq_zero]
      intro w hw
      have hd : LocalCorrespondence.LF.deg (Φ⁻¹ * w * Φ) = 0 := by rw [deg_mul, deg_mul, deg_inv, hw]; ring
      have : V.ρ w * V.ρ Φ = V.ρ Φ * V.ρ (Φ⁻¹ * w * Φ) := by
        rw [← map_mul, ← map_mul]; congr 1; group
      rw [Matrix.mulVec_mulVec, this, ← Matrix.mulVec_mulVec, hy1 _ hd]
    · have hr := V.rel Φ
      have hc : LocalCorrespondence.LF.nrm 1 Φ ≠ 0 := nrm_ne_zero 1 Φ
      have : V.N * V.ρ Φ = (LocalCorrespondence.LF.nrm 1 Φ)⁻¹ • (V.ρ Φ * V.N) := by
        rw [hr, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [Matrix.mulVec_mulVec, this, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hy2, Matrix.mulVec_zero,
        smul_zero]
  obtain ⟨h1, h2⟩ := hΦ
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, sub_eq_zero] at h1
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.one_mulVec, hy1 w hw, h1 w hw]
  · rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.one_mulVec, hy2, h2, smul_zero, smul_zero, add_zero]
end linv

section linv2
variable {x : LocalCorrespondence.LF}

theorem exists_ker_of_det_zero {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E)
    (h : LinearMap.det f = 0) : ∃ y, y ≠ 0 ∧ f y = 0 := by
  by_contra hh
  push Not at hh
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy; by_contra hy0; exact hh y hy0 hy
  have hu : IsUnit f := (Module.End.isUnit_iff f).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have := (LinearMap.isUnit_iff_isUnit_det f).1 hu
  rw [h] at this; exact not_isUnit_zero this

theorem det_zero_of_ker {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] (f : E →ₗ[ℂ] E)
    (y : E) (hy : y ≠ 0) (hf : f y = 0) : LinearMap.det f = 0 := by
  by_contra h
  have hu : IsUnit f := (LinearMap.isUnit_iff_isUnit_det f).2 (Ne.isUnit h)
  have hinj := ((Module.End.isUnit_iff f).1 hu).1
  exact hy (hinj (by rw [hf, map_zero]))

theorem one_sub_frobenius_maps_invN {n : ℕ} (V : WD x n) (Φ : x.W) (s : ℂ) :
    ∀ a ∈ V.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • V.ρ Φ).mulVecLin a ∈ V.inertiaInvariantsKerMonodromy :=
  monodromyInvariants_stable_of_smul_one_add V _ ⟨1, -((x.q : ℂ) ^ (-s)), Φ, by rw [one_smul, neg_smul, sub_eq_add_neg]⟩

theorem re_eq_zero_of_inverse_lFactor_zero {n : ℕ} (V : WD x n) (hV : Bdd V) (Ψ : x.W) (s : ℂ) (h : V.WeilDeligneLFactorInv Ψ s = 0) :
    s.re = 0 := by
  unfold LocalCorrespondence.WD.WeilDeligneLFactorInv LocalCorrespondence.detOn at h
  rw [dif_pos (one_sub_frobenius_maps_invN V Ψ s)] at h
  obtain ⟨⟨y, hyS⟩, hy0, hy⟩ := exists_ker_of_det_zero _ h
  have hy0' : y ≠ 0 := fun h' => hy0 (Subtype.ext h')
  have hy' : (1 - (x.q : ℂ) ^ (-s) • V.ρ Ψ) *ᵥ y = 0 := congrArg Subtype.val hy
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_zero] at hy'
  have hq := q_ne_zero x
  have hc : V.ρ Ψ *ᵥ y = (x.q : ℂ) ^ s • y := by
    conv_rhs => rw [hy', smul_smul, ← Complex.cpow_add _ _ hq, add_neg_cancel, Complex.cpow_zero, one_smul]
  have hn := norm_eq_one_of_eig V hV Ψ _ y hy0' hc
  have hq1 : (1 : ℝ) < x.q := by exact_mod_cast one_lt_q x
  rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (q_ne_zero_nat x))] at hn
  rcases lt_trichotomy s.re 0 with hr | hr | hr
  · have := Real.rpow_lt_one_of_one_lt_of_neg hq1 hr; linarith
  · exact hr
  · have := Real.one_lt_rpow hq1 hr; linarith

theorem rho_Npow {n : ℕ} (V : WD x n) (w : x.W) (j : ℕ) :
    V.ρ w * V.N ^ j = (LocalCorrespondence.LF.nrm 1 w) ^ j • (V.N ^ j * V.ρ w) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc V.ρ w * V.N ^ (j + 1) = (V.ρ w * V.N ^ j) * V.N := by rw [pow_succ, Matrix.mul_assoc]
      _ = (LocalCorrespondence.LF.nrm 1 w) ^ j • (V.N ^ j * (V.ρ w * V.N)) := by rw [ih, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by rw [V.rel w, Matrix.mul_smul, smul_smul, ← pow_succ, ← Matrix.mul_assoc, ← pow_succ]

theorem nrm_pow_mul (t : ℂ) (w : x.W) (j : ℕ) :
    (LocalCorrespondence.LF.nrm 1 w) ^ j * LocalCorrespondence.LF.nrm t w = LocalCorrespondence.LF.nrm (t + j) w := by
  rw [nrm_add, mul_comm]
  congr 1
  unfold LocalCorrespondence.LF.nrm
  rw [← Complex.cpow_nat_mul]
  ring_nf

theorem inverse_lFactor_zero_of_mult_ne_zero {n : ℕ} (V : WD x n) (t : ℂ) (Φ : x.W) (hΦ : LocalCorrespondence.LF.deg Φ = -1)
    (h : mult V (normQuasiCharacter t) ≠ 0) : ∃ k : ℕ, V.WeilDeligneLFactorInv Φ (-(t + k)) = 0 := by
  rw [mult_eq, Ne, Submodule.finrank_eq_zero] at h
  obtain ⟨y₀, hy₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  rw [mem_eig] at hy₀
  obtain ⟨m, hm⟩ := V.nil
  have hex : ∃ k, V.N ^ (k + 1) *ᵥ y₀ = 0 := ⟨m, by rw [pow_succ', hm, Matrix.mul_zero, Matrix.zero_mulVec]⟩
  classical
  set k := Nat.find hex with hkdef
  have hk : V.N ^ (k + 1) *ᵥ y₀ = 0 := Nat.find_spec hex
  have hy : V.N ^ k *ᵥ y₀ ≠ 0 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, Matrix.one_mulVec]; exact hne
    · have := Nat.find_min hex (show k - 1 < k by omega)
      rwa [show k - 1 + 1 = k by omega] at this
  set y := V.N ^ k *ᵥ y₀
  have heig : ∀ w, V.ρ w *ᵥ y = LocalCorrespondence.LF.nrm (t + k) w • y := by
    intro w
    rw [Matrix.mulVec_mulVec, rho_Npow, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hy₀ w, normQuasiCharacter_val,
      Matrix.mulVec_smul, smul_smul, nrm_pow_mul]
  have hN : V.N *ᵥ y = 0 := by rw [Matrix.mulVec_mulVec, ← pow_succ', hk]
  have hyS : y ∈ V.inertiaInvariantsKerMonodromy := by
    simp only [WD.inertiaInvariantsKerMonodromy, WD.inv, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
      Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero]
    refine ⟨fun w hw => ?_, hN⟩
    rw [heig w]; unfold LocalCorrespondence.LF.nrm; rw [hw]; simp
  refine ⟨k, ?_⟩
  unfold LocalCorrespondence.WD.WeilDeligneLFactorInv LocalCorrespondence.detOn
  rw [dif_pos (one_sub_frobenius_maps_invN V Φ _)]
  refine det_zero_of_ker _ ⟨y, hyS⟩ (fun h' => hy (congrArg Subtype.val h')) (Subtype.ext ?_)
  show (1 - (x.q : ℂ) ^ (-(-(t + k))) • V.ρ Φ) *ᵥ y = 0
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig Φ, smul_smul, neg_neg]
  unfold LocalCorrespondence.LF.nrm
  rw [hΦ, ← Complex.cpow_add _ _ (q_ne_zero x)]
  push_cast
  rw [show (t + k) + (-1 : ℂ) * (t + k) = 0 by ring, Complex.cpow_zero, one_smul, sub_self]
end linv2
end ArtinGaloisProofs.e_l1c
