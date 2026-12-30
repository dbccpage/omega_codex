import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.UnipotentInvariance
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.ArchimedeanFactor.BlockBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.IdeleNorm

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinSectionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.EisensteinSums_Lib_blk
open GeneralLinearForms.Proofs₂.EisensteinArchimedeanFactor (sub_le)
open GeneralLinearForms.Proofs₂.UnfoldingShear (cont_uni)
open GeneralLinearForms.Proofs₂.UnipotentColumn (uni_add)

section
variable {R : Type} [CommRing R] {i l : ℕ}
theorem blocks_eq_submatrix_unipotent_mul_blockDiag (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) : a.val = (uni u * bl a d : GL (Fin (i + l)) R).val.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl) ∧
    d.val = (uni u * bl a d : GL (Fin (i + l)) R).val.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) := by
  rw [parabolic_val_eq_fromBlocks]; constructor <;> (ext r s; simp)
theorem inv_blocks_eq_submatrix_inv_unipotent_mul_blockDiag (u : Blk (i + l) i → R) (a : GL (Fin i) R) (d : GL (Fin l) R) : a.inv = (uni u * bl a d : GL (Fin (i + l)) R).inv.submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl) ∧
    d.inv = (uni u * bl a d : GL (Fin (i + l)) R).inv.submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) := by
  obtain ⟨w, hw⟩ := par_inv u a d
  have e : (uni u * bl a d : GL (Fin (i + l)) R).inv = (uni w * bl a⁻¹ d⁻¹ : GL (Fin (i + l)) R).val := by rw [← hw]; rfl
  rw [e]; exact blocks_eq_submatrix_unipotent_mul_blockDiag w a⁻¹ d⁻¹
end

variable {k : Type} [Field k] [NumberField k] {i l : ℕ}

theorem szv_le_of_submatrix (v : Pl k) {n m : ℕ} (a : GL (Fin m) (v.adicCompletion k)) (P : GL (Fin n) (v.adicCompletion k)) (f : Fin m → Fin n) (h1 : a.val = P.val.submatrix f f) (h2 : a.inv = P.inv.submatrix f f) : localMatrixSize v a ≤ localMatrixSize v P := by
  unfold localMatrixSize
  refine max_le_max le_rfl (max_le_max ?_ ?_)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
    rw [h1]; exact norm_le_pi_norm (fun p : Fin n × Fin n => P.val p.1 p.2) (f p.1, f p.2)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun p => ?_
    rw [h2]; exact norm_le_pi_norm (fun p : Fin n × Fin n => P.inv p.1 p.2) (f p.1, f p.2)
theorem height_le_height_of_submatrix (hb : St_bas) {n m : ℕ} (a : G k m) (P : G k n) (f : Fin m → Fin n) (hf : Function.Injective f) (h1 : ∀ {R : Type} [CommRing R] (φ : Ad k →+* R), (GeneralLinearGroup.map φ a).val = (GeneralLinearGroup.map φ P).val.submatrix f f ∧
    (GeneralLinearGroup.map φ a).inv = (GeneralLinearGroup.map φ P).inv.submatrix f f) : hh a ≤ hh P := by
  unfold hh
  have s1 : (Function.mulSupport fun v => localMatrixSize v (gv v a)).Finite := GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.hasFiniteMulSupport_localMatrixSize (hb k) a
  have s2 : (Function.mulSupport fun v => localMatrixSize v (gv v P)).Finite := GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.hasFiniteMulSupport_localMatrixSize (hb k) P
  have p1 : ∏ᶠ v, localMatrixSize v (gv v a) ≤ ∏ᶠ v, localMatrixSize v (gv v P) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := s1.toFinset ∪ s2.toFinset) (by intro v hv; exact Finset.mem_coe.2 (Finset.mem_union_left _ (s1.mem_toFinset.2 hv))),
      finprod_eq_prod_of_mulSupport_subset _ (s := s1.toFinset ∪ s2.toFinset) (by intro v hv; exact Finset.mem_coe.2 (Finset.mem_union_right _ (s2.mem_toFinset.2 hv)))]
    exact Finset.prod_le_prod₀ (fun v _ => zero_le_one.trans (GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.localMatrixSize_ge_one v _)) fun v _ => szv_le_of_submatrix v _ _ f (h1 (pv v)).1 (h1 (pv v)).2
  have p2 : nm (glInfiniteComponent a) ≤ nm (glInfiniteComponent P) := by
    unfold nm
    refine add_le_add ?_ ?_
    · rw [show (glInfiniteComponent a).val = _ from (h1 pinf).1]; exact sub_le _ _ _ hf
    · rw [show (glInfiniteComponent a).inv = _ from (h1 pinf).2]; exact sub_le _ _ _ hf
  have p3 : 0 ≤ ∏ᶠ v, localMatrixSize v (gv v a) := finprod_nonneg fun v => zero_le_one.trans (GeneralLinearForms.GodementJacquet.HeightBoundsDeterminant.localMatrixSize_ge_one v _)
  have p4 : 0 ≤ nm (glInfiniteComponent P) := by unfold nm; positivity
  exact mul_le_mul (by linarith) p1 p3 (by linarith)
theorem height_blocks_le_height_parabolic (hb : St_bas) (u : Blk (i + l) i → Ad k) (a : G k i) (d : G k l) : hh a ≤ hh (uni u * bl a d) ∧ hh d ≤ hh (uni u * bl a d) := by
  constructor
  · refine height_le_height_of_submatrix hb a _ _ (finSumFinEquiv.injective.comp Sum.inl_injective) fun φ => ?_
    rw [map_mul, map_uni, map_blockDiag₂]; exact ⟨(blocks_eq_submatrix_unipotent_mul_blockDiag _ _ _).1, (inv_blocks_eq_submatrix_inv_unipotent_mul_blockDiag _ _ _).1⟩
  · refine height_le_height_of_submatrix hb d _ _ (finSumFinEquiv.injective.comp Sum.inr_injective) fun φ => ?_
    rw [map_mul, map_uni, map_blockDiag₂]; exact ⟨(blocks_eq_submatrix_unipotent_mul_blockDiag _ _ _).2, (inv_blocks_eq_submatrix_inv_unipotent_mul_blockDiag _ _ _).2⟩
theorem height_eq_one_add_nm_one_of_mem_KO (hc : St_cmp) {n : ℕ} (κ : G k n) (h1 : glInfiniteComponent κ = 1) (h2 : ∀ v, gv v κ ∈ KO v n) : hh κ = 1 + nm (1 : GL (Fin n) (EE k)) := by
  unfold hh
  have : ∀ v, localMatrixSize v (gv v κ) = 1 := fun v => by
    unfold localMatrixSize
    refine max_eq_left (max_le ?_ ?_)
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => (((hc k n).ko v _).1 (h2 v) p.1 p.2).1
    · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => (((hc k n).ko v _).1 (h2 v) p.1 p.2).2
  simp only [this, finprod_one, mul_one, h1]
theorem exp_mul_abs_logNormDet_le_height_pow {n : ℕ} (c : ℕ) (g : G k n) (h1 : 1 ≤ hh g) (h : |lnd g| ≤ c * (1 + Real.log (hh g))) (j : ℕ) : Real.exp (j * |lnd g|) ≤ Real.exp (j * c) * hh g ^ (j * c) := by
  have : Real.exp (j * c) * hh g ^ (j * c) = Real.exp (j * (c * (1 + Real.log (hh g)))) := by
    rw [← Real.exp_log (lt_of_lt_of_le one_pos h1 : 0 < hh g), ← Real.exp_nat_mul, ← Real.exp_add, Real.log_exp]; congr 1; push_cast; ring
  rw [this]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg j))

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_box → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → GodementJacquet.St_ht → GodementJacquet.St_ht2 → BigCellSectionBound := by
  intro _ hb hbox hc _ _ ht ht2 k _ _ i l S M b Φ Φ' r hS hΦ hΦ'
  obtain ⟨ρ₀, hρ₀⟩ := isBounded_iff_forall_norm_le.1 hS.cpt.isCompact.isBounded
  have box0 : ∀ x : Blk (i + l) l → Ad k, rho S M b x ≠ 0 → ∀ p, (∀ v ∉ S, pv v (x p) = 0) → x p ∈ box (max ρ₀ 0) := by
    intro x hx p hp
    unfold rho at hx
    split_ifs at hx with hc1
    · refine ⟨((norm_le_pi_norm (fun p => pinf (x p)) p).trans (hρ₀ _ (subset_tsupport _ hx))).trans (le_max_left _ _), fun v => ?_⟩
      by_cases hv : v ∈ S
      · exact (hc1 v hv p).trans (hS.md.2.1 v)
      · rw [hp v hv]; simp
    · exact absurd rfl hx
  refine ⟨⟨_, box0⟩, ?_⟩
  obtain ⟨bm, hbm⟩ := hS.cont.2.2.bounded_above_of_compact_support hS.cpt
  obtain ⟨C₁, hC₁⟩ := hΦ.2
  obtain ⟨C₂, hC₂⟩ := hΦ'.2
  obtain ⟨c₁, hc₁, _⟩ := ht2 k i
  obtain ⟨c₂, hc₂, _⟩ := ht2 k l
  have H := ht k (i + l)
  have hK : IsCompact (Set.univ.pi fun _ : Blk (i + l) l => box (k := k) (max ρ₀ 0)) := isCompact_univ_pi fun _ => hbox k _
  obtain ⟨Cx, hCx⟩ := (hK.image (H.cont.comp (cont_uni (k := k) (n := i + l) (l := l)))).bddAbove
  obtain ⟨n1, hn1⟩ : ∃ x : ℝ, x = 1 + nm (1 : GL (Fin (i + l)) (EE k)) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ x : ℝ, x = hh (wb i l : G k (i + l)) := ⟨_, rfl⟩
  have n10 : 0 ≤ n1 := by rw [hn1]; unfold nm; exact add_nonneg zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have w0 : 0 ≤ w := by rw [hw]; exact zero_le_one.trans (H.one _).1
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = n1 * Cx * w := ⟨_, rfl⟩
  refine ⟨Real.exp (l * c₁) * Real.exp (i * c₂) * |C₁| * |C₂| * bm * K₀ ^ (l * c₁ + i * c₂ + r + r), l * c₁ + i * c₂ + r + r, fun z D oD => ?_⟩
  have h1 : ∀ {n : ℕ} (g : G k n), 1 ≤ hh g := fun {n} g => ((ht k n).one g).1
  have bm0 : 0 ≤ bm := (norm_nonneg _).trans (hbm 0)
  have Cx0 : 0 ≤ Cx := (zero_le_one.trans (h1 _)).trans (hCx ⟨0, fun _ _ => ⟨by simp, fun v => by simp⟩, rfl⟩)
  have K00 : 0 ≤ K₀ := by rw [hK₀]; exact mul_nonneg (mul_nonneg n10 Cx0) w0
  obtain ⟨A, hA⟩ : ∃ x : ℝ, x = hh D.el := ⟨_, rfl⟩
  have A0 : 0 ≤ A := by rw [hA]; exact zero_le_one.trans (h1 D.el)
  rw [← hA]
  by_cases hr : rho S M b D.x = 0
  · unfold BigCellDecomposition₂.vl; rw [hr]; simp only [Complex.ofReal_zero, mul_zero, norm_zero]
    positivity
  have hx : D.x ∈ Set.univ.pi fun _ : Blk (i + l) l => box (k := k) (max ρ₀ 0) := fun p _ => box0 D.x hr p fun v hv => oD.1 v hv p
  have eP : uni D.u * bl D.a D.d = D.el * D.κ⁻¹ * (uni D.x)⁻¹ * (wb i l)⁻¹ := by unfold BigCellDecomposition₂.el; group
  have hP : hh (uni D.u * bl D.a D.d) ≤ K₀ * A := by
    rw [eP]
    have q1 := (H.one (D.el * D.κ⁻¹ * (uni D.x)⁻¹)).2.2.2 (wb i l)⁻¹
    have q2 := (H.one (D.el * D.κ⁻¹)).2.2.2 (uni D.x)⁻¹
    have q3 := (H.one D.el).2.2.2 D.κ⁻¹
    rw [(H.one (wb i l)).2.1, ← hw] at q1
    rw [(H.one (uni D.x)).2.1] at q2
    rw [(H.one D.κ).2.1, height_eq_one_add_nm_one_of_mem_KO hc D.κ oD.2.1 oD.2.2.2, ← hn1, ← hA] at q3
    have q4 : hh (uni D.x : G k (i + l)) ≤ Cx := hCx ⟨D.x, hx, rfl⟩
    calc _ ≤ hh (D.el * D.κ⁻¹ * (uni D.x)⁻¹) * w := q1
      _ ≤ (hh (D.el * D.κ⁻¹) * hh (uni D.x : G k (i + l))) * w := mul_le_mul_of_nonneg_right q2 w0
      _ ≤ ((A * n1) * Cx) * w := mul_le_mul_of_nonneg_right (mul_le_mul q3 q4 (zero_le_one.trans (h1 _)) (mul_nonneg A0 n10)) w0
      _ = K₀ * A := by rw [hK₀]; ring
  obtain ⟨pa, pd⟩ := height_blocks_le_height_parabolic hb D.u D.a D.d
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = K₀ * A := ⟨_, rfl⟩
  have ha : hh D.a ≤ T := by rw [hT]; exact pa.trans hP
  have hd : hh D.d ≤ T := by rw [hT]; exact pd.trans hP
  have a0 := zero_le_one.trans (h1 D.a)
  have d0 := zero_le_one.trans (h1 D.d)
  have T0 : 0 ≤ T := a0.trans ha
  unfold BigCellDecomposition₂.vl
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
  have re1 : (((l : ℂ) * lnd D.a - i * lnd D.d) / 2 - z * lnd D.d).re = ((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - z.re * lnd D.d := by
    have : ((l : ℂ) * lnd D.a - i * lnd D.d) / 2 = ((((l : ℝ) * lnd D.a - i * lnd D.d) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]; simp
  rw [re1]
  have x1 : Real.exp (((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - z.re * lnd D.d) ≤ (Real.exp (l * c₁) * T ^ (l * c₁)) * (Real.exp (i * c₂) * T ^ (i * c₂)) * Real.exp (-z.re * lnd D.d) := by
    have y1 := (exp_mul_abs_logNormDet_le_height_pow c₁ D.a (h1 _) (hc₁ D.a) l).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 ha _) (Real.exp_pos _).le)
    have y2 := (exp_mul_abs_logNormDet_le_height_pow c₂ D.d (h1 _) (hc₂ D.d) i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ d0 hd _) (Real.exp_pos _).le)
    have y3 : ((l : ℝ) * lnd D.a - i * lnd D.d) / 2 - z.re * lnd D.d ≤ l * |lnd D.a| + i * |lnd D.d| + -z.re * lnd D.d := by
      have u1 := le_abs_self (lnd D.a); have u2 := neg_abs_le (lnd D.d)
      have u3 := abs_nonneg (lnd D.a); have u4 := abs_nonneg (lnd D.d)
      have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      nlinarith [mul_le_mul_of_nonneg_left u1 l0, mul_le_mul_of_nonneg_left u2 i0, mul_nonneg l0 u3, mul_nonneg i0 u4]
    refine (Real.exp_le_exp.2 y3).trans ?_
    rw [Real.exp_add, Real.exp_add]
    exact mul_le_mul_of_nonneg_right (mul_le_mul y1 y2 (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
  have x2 : ‖Φ D.a‖ ≤ |C₁| * T ^ r := (hC₁ D.a).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ a0 ha r) (by positivity) (abs_nonneg _))
  have x3 : ‖Φ' D.d‖ ≤ |C₂| * T ^ r := (hC₂ D.d).trans (mul_le_mul (le_abs_self _) (pow_le_pow_left₀ d0 hd r) (by positivity) (abs_nonneg _))
  have x4 : ‖(rho S M b D.x : ℂ)‖ ≤ bm := by
    rw [Complex.norm_real]; unfold rho; split_ifs
    · exact hbm _
    · simpa using bm0
  calc _ ≤ ((Real.exp (l * c₁) * T ^ (l * c₁)) * (Real.exp (i * c₂) * T ^ (i * c₂)) * Real.exp (-z.re * lnd D.d)) * (|C₁| * T ^ r) * (|C₂| * T ^ r) * bm :=
        mul_le_mul (mul_le_mul (mul_le_mul x1 x2 (norm_nonneg _) (by positivity)) x3 (norm_nonneg _) (by positivity)) x4 (norm_nonneg _) (by positivity)
    _ = _ := by rw [hT]; simp only [mul_pow, pow_add]; ring

end GeneralLinearForms.Proofs₂.EisensteinSectionBound
