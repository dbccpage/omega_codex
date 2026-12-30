import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.MaassNewformsLeastEigenvalue.HeckeEulerFactor

open NumberField Filter RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Least.SphericalCharacterParity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ClassicalForms GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top GeneralLinearForms.Newforms
open GeneralLinearForms.MainTheorems₃.MaassForms₂ (int_le)
open GeneralLinearForms.SpinorDefinitions (kv)
open LaplaceEigenvalues (sy)
open GeneralLinearForms.Proofs₂.MatrixChangeOfRing (map_col map_up)
variable {n m N k p : ℕ} {v : Pl ℚ} {χ : DirichletCharacter ℂ N} {M : (Ad ℚ)ˣ} {Φ : G ℚ (m + 1) → ℂ} {τ : ℚ →+* ℂ}

theorem signExtension_sum {ι : Type} (s : Finset ι) (a : ι → ℂ) (x : ι → GL (Fin n) ℝ) (h : ∀ i ∈ s, 0 < (x i).val.det) (c : ℂ) (ψ : GL (Fin n) ℝ → ℂ) :
    (fun g => c * ∑ i ∈ s, a i * sy ψ (x i * g)) = syLinearMap fun g => c * ∑ i ∈ s, a i * ψ (x i * g) := by
  rw [show (fun g => c * ∑ i ∈ s, a i * ψ (x i * g)) = c • ∑ i ∈ s, a i • fun g => ψ (x i * g) by ext; simp, map_smul, map_sum]
  funext g
  rw [Pi.smul_apply, Finset.sum_apply]
  exact congrArg _ (Finset.sum_congr rfl fun i hi => by rw [map_smul, signExtension_mul_left _ (h i hi)]; rfl)

theorem localPart_rat (γ : GL (Fin n) ℚ) : gv v (rat γ) = GeneralLinearGroup.map ((pv v).comp (algebraMap ℚ _)) γ := rfl
theorem realMatrix_antiTranspose_eq {C : Fin n → Fin n → ℕ} (h : C ∈ HermiteNormalForms n k) (hk : k ≠ 0) : realGLOfMatrix (anti C) = AntiTransposeUnit ℝ C := by
  have e : (AntiTransposeUnit ℝ C).val = of fun a b => (anti C a b : ℝ) := Matrix.ext (antiTransposeUnit_val h (Nat.cast_ne_zero.2 hk).isUnit)
  rw [realGLOfMatrix, dite_eq_left (e ▸ (AntiTransposeUnit ℝ C).isUnit)]
  exact Units.ext e.symm

theorem Hk_prime_pow_cl (e : CompletionRealEquiv τ) (L : IsLevelFunctionWithCharacter χ M Φ) (hq : q v = p) (i : ℕ) : HeckeOperatorOfDeterminant χ (p ^ i) (cl e Φ) = cl e (AdelicHeckeOperator N p v i Φ) := by
  have hp := q_prime hq
  have p0 := pow_ne_zero i hp.ne_zero
  refine (signExtension_sum _ _ _ (fun C h => ?_) _ _).trans (congrArg syLinearMap (funext fun x => ?_))
  · rw [realMatrix_antiTranspose_eq h p0, Matrix.coe_units_inv, det_nonsing_inv, det_antiTransposeUnit h (Nat.cast_ne_zero.2 p0).isUnit, Ring.inverse_eq_inv']
    exact inv_pos.2 (Nat.cast_pos.2 p0.pos)
  rw [AdelicHeckeOperator, Pi.smul_apply, Finset.sum_apply, Finset.sum_filter, Nat.cast_pow, show √((p : ℝ) ^ i) = √p ^ i by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, Real.mul_self_sqrt p.cast_nonneg], Complex.ofReal_pow, ← inv_pow, ← pow_mul]
  refine congrArg _ (Finset.sum_congr rfl fun C h => ?_)
  split_ifs with c
  · have := move (v := v) L (c := C 0 0) (Nat.isCoprime_iff_coprime.2 c) e (AntiTransposeUnit ℚ C) ?_ (fun w hw => ?_) ((AntiTransposeUnit ℝ C)⁻¹ * x)
    · rw [localPart_rat, map_antiTransposeUnit _ h p0, map_antiTransposeUnit _ h p0, mul_inv_cancel_left, Int.cast_natCast] at this
      rw [realMatrix_antiTranspose_eq h p0, ← this, R]
    · by_cases d : p ∣ N
      · rw [one_of hp (((s_ClassicalHecke_hermiteFormTriangularDet _ _ C h).2 p0).2 0).2 (hp.coprime_iff_not_dvd.1 (c.symm.coprime_dvd_left d))]
        exact row_one
      · exact row_unit ((nrm_nat hq).2 d) _
    · rw [localPart_rat, map_antiTransposeUnit _ h p0]
      refine ⟨mem_maximalCompact_of_integral_of_norm_det (antiTransposeUnit_integral h p0) (by rw [det_antiTransposeUnit h (unit_nat p0), Nat.cast_pow, norm_pow, (s_ClassicalHecke_St_q3 v p hp hq).2.1 w hw, one_pow]), fun b => ?_⟩
      have := antiTransposeUnit_mul_last_row h (unit_nat (v := w) p0) 1 b
      rw [mul_one] at this
      simp [this]
  · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).1 c), zero_mul]

theorem Tm_sy_comm (hk : k ≠ 0) (ψ : GL (Fin (m + 1)) ℝ → ℂ) : Tm χ k (sy ψ) = syLinearMap (Tm χ k ψ) := signExtension_sum _ _ _ (fun C h => by
  rw [((s_ClassicalHecke_hermiteFormTriangularDet _ _ C h).2 hk).1, ((s_ClassicalHecke_hermiteFormTriangularDet _ _ C h).1 ℝ).2]; exact Nat.cast_pos.2 hk.pos) _ _

theorem esymm_pred (b : Multiset ℂ) (h : 0 ∉ b) : ∀ m, b.card = m + 1 → b.esymm m = b.prod * (b.map (·⁻¹)).sum := by
  induction b using Multiset.induction_on with
  | empty => simp
  | cons z b ih =>
    rw [Multiset.mem_cons, not_or] at h
    have := mul_inv_cancel₀ (Ne.symm h.1)
    rintro (_ | m) c <;> rw [Multiset.card_cons, add_left_inj] at c
    · simp [Multiset.card_eq_zero.1 c, this]
    · rw [Proofs₂.HeckeRecurrence.esymm_cons, ih h.2 m c, ← c, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, show b.esymm b.card = b.prod by simp [Multiset.esymm]]
      linear_combination -b.prod * this

def HeckeColumnMatrix (p : ℕ) (b : Fin m → ℕ) (a c : Fin (m + 1)) : ℕ := if c = Fin.last m then Fin.snoc (α := fun _ => ℕ) b p a else if a = c then 1 else 0
theorem Cb_mem_Her (hp : p.Prime) (b : Fin m → Fin p) : HeckeColumnMatrix p (b ·) ∈ HermiteNormalForms (m + 1) p := by
  simp only [HermiteNormalForms, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Fin.prod_univ_castSucc, Fin.forall_fin_succ', HeckeColumnMatrix]
  have := hp.one_lt
  simp [Fin.le_last]
  grind
theorem her (hp : p.Prime) (h0 : p ∣ N) (F : (Fin (m + 1) → Fin (m + 1) → ℕ) → ℂ) :
    ∑ C ∈ HermiteNormalForms (m + 1) p, χ (∏ a : Fin m, C a.castSucc a.castSucc : ℕ) * F C = ∑ b : Fin m → Fin p, F (HeckeColumnMatrix p (b ·)) := by
  symm
  refine Finset.sum_bij_ne_zero (fun (b : Fin m → Fin p) _ _ => HeckeColumnMatrix p (b ·)) (fun b _ _ => Cb_mem_Her hp b)
    (fun b _ _ c _ _ h => funext fun a => Fin.ext (by simpa [HeckeColumnMatrix] using congrFun₂ h a.castSucc (Fin.last m))) (fun C hC n => ?_) fun b _ _ => by simp [HeckeColumnMatrix]
  obtain ⟨-, e, l⟩ := Finset.mem_filter.1 hC
  rw [Fin.prod_univ_castSucc] at e
  have o := ((Nat.dvd_prime hp).1 (Dvd.intro _ e)).resolve_right fun x => n (by
    rw [x, χ.map_nonunit (mt (ZMod.isUnit_iff_coprime _ _).1 fun c => hp.coprime_iff_not_dvd.1 c h0), zero_mul])
  rw [o, one_mul] at e
  replace o := fun a => Nat.eq_one_of_dvd_one (o ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ a))
  have E : HeckeColumnMatrix p (fun a => C a.castSucc (Fin.last m)) = C := by
    funext a c
    induction c using Fin.lastCases with
    | last => induction a using Fin.lastCases <;> simp [HeckeColumnMatrix, e]
    | cast c =>
      have := l a c.castSucc
      have := o c
      simp only [HeckeColumnMatrix, Fin.castSucc_ne_last, ite_false]
      grind
  exact ⟨fun a => ⟨_, e ▸ (l _ _).2 a.castSucc_lt_last⟩, Finset.mem_univ _, by rw [E]; exact right_ne_zero_of_mul n, E⟩

theorem row_col {b : Fin m → kv v} (h : ∀ a, ‖b a‖ ≤ 1) : IsIntegralWithLastRowModN (n := m) v N (col m b) 1 :=
  ⟨⟨col m fun a => ⟨b a, ((adelic_analysis_basis_statement ℚ).nrm v _).1.1 (h a)⟩, map_col ..⟩, fun c => by simp [RankinSelbergDefinitions.col, uni, blk]⟩
theorem embed_succ_partialScalar {A : Type} [CommRing A] (t : Aˣ) : up m.le_succ (blockScalarDiagonal m t) = (blockScalarDiagonal m t : GL (Fin (m + 1)) A) := Units.ext (Matrix.ext fun a b => by
  rw [((reductionTheory_matrix_holds A _).up m _ _).2.2.2.2]
  simp only [blockScalarDiagonal, diagonal_apply]
  grind)

theorem heckeOperator_eq_sum_mod_prime (L : IsLevelFunctionWithCharacter χ M Φ) (hq : q v = p) {ϖ} (u : Unif v ϖ) (g) :
    IwahoriForms.IwahoriHeckeOperator₇ v ϖ m Φ g = ∑ b : Fin m → Fin p, Φ (g * finitePlaceEmbedding v (col m (fun a => -(b a : kv v)) * blockScalarDiagonal m ϖ)) := by
  obtain ⟨fi, -, r, -, d⟩ := s_IwahoriForms_St_res ℚ v
  have := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
  have A := reductionTheory_matrix_holds (kv v) (m + 1)
  have J := fun x => ((adelicAnalysis_aux_three_holds ℚ m).jF v x).2.1
  choose σ hσ using fun b : Fin p => r (-b) (by simpa using int_le v b)
  have b : σ.Bijective := (Fintype.bijective_iff_injective_and_card σ).2 ⟨fun i j h => Fin.ext (by
    have := (Rows.ultrametric_norm_sub_le_max₁₄ _ _).trans_lt (max_lt (hσ i) (h ▸ hσ j))
    have := not_not.1 (mt ((s_ClassicalHecke_St_q3 v p (q_prime hq) hq).2.2.1 (-i + j)).2.2 (by simpa using this.ne))
    have := Int.eq_zero_of_abs_lt_dvd this (by rw [abs_lt]; omega)
    omega), by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]; exact (Nat.cast_injective (R := ℝ) hq).symm⟩
  rw [IwahoriForms.IwahoriHeckeOperator₇, finsum_eq_sum_of_fintype, ← b.comp_left.sum_comp]
  refine Finset.sum_congr rfl fun c _ => ?_
  have := Proofs₂.BandIdentityComparison.hecke_cen v ϖ (fun h : G ℚ m => Φ (g * finitePlaceEmbedding v (col m (IwahoriForms.lf v (σ ∘ c)) * up m.le_succ (gv v h)))) (by
    rintro _ ⟨κ, rfl⟩ h
    simp only [map_mul, J, ← mul_assoc]
    exact atV L ⟨⟨_, map_up ..⟩, fun c => by simp [(A.up m _ _).2.2.2.2, one_apply]⟩ _) 1
  simp only [hecke, one_mul, J] at this
  rw [this, ← atV L (row_col (b := fun a => (-(c a : kv v) - IwahoriForms.lf v (σ ∘ c) a) / ϖ.val) fun a => by
    rw [norm_div]; exact div_le_one_of_le₀ (d ϖ _ u (hσ _)) (norm_nonneg _)), mul_assoc, ← map_mul, mul_assoc, (A.cj ..).1, ← mul_assoc (RankinSelbergDefinitions.col _ _), ← (A.col ..).2.1, embed_succ_partialScalar]
  congr 5
  funext a
  simp [blockScalarDiagonal, mul_div_cancel₀]

theorem Tm_jInf_eq_mul_of_eigen [AdeleTopologyProperties ℚ] (e : CompletionRealEquiv τ) (L : IsLevelFunctionWithCharacter χ M Φ) (z : IsPositiveScalarInvariant Φ) (hq : q v = p) (d : p ∣ N) {c : ℂ} (h : ∀ ϖ, Unif v ϖ → IwahoriForms.IwahoriHeckeOperator₇ v ϖ m Φ = ((√p : ℂ) ^ m * c) • Φ) (x) :
    Tm χ p (fun x => Φ (infinitePlaceEmbedding _ e x)) x = c * Φ (infinitePlaceEmbedding _ e x) := by
  have hp := q_prime hq
  obtain ⟨⟨ϖ, e1, u⟩, o, -⟩ := s_ClassicalHecke_St_q3 v p hp hq
  have p0 : (0 : ℝ) < p := Nat.cast_pos.2 hp.pos
  rw [Tm, her hp d, inv_pow, inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 p0).ne')), ← mul_assoc, ← zi e z (t := .mk0 p p0.ne') p0 x]
  refine .trans (Finset.sum_congr rfl fun b _ => ?_) ((heckeOperator_eq_sum_mod_prime L hq u _).symm.trans (congrFun (h ϖ u) _))
  have := move (v := v) L isCoprime_one_left e (col m (fun a => -(b a : ℚ)) * blockScalarDiagonal m (.mk0 (p : ℚ) (Nat.cast_ne_zero.2 hp.ne_zero))) row_one (fun w hw => by
    rw [localPart_rat, map_mul, map_col, map_partialScalar]
    exact ((s_ClassicalHecke_St_row m N w 1 1).1 _ _ (row_col fun a => by simpa using int_le w (b a))).1 (rowV_dia_of_norm_eq_one le_rfl (by simpa using o w hw))) (realGLOfMatrix (HeckeColumnMatrix p (b ·)) * x)
  rw [Int.cast_one, map_one, one_mul, localPart_rat, ← mul_assoc, map_mul _ (RankinSelbergDefinitions.col _ _), map_mul _ (RankinSelbergDefinitions.col _ _), map_col, map_col, map_partialScalar, map_partialScalar] at this
  rw [← this]
  congr 4
  · rw [mul_assoc, ← eq_inv_mul_iff_mul_eq]
    ext a c
    rw [Units.val_mul, Units.val_mul, ((s_ClassicalHecke_hermiteFormTriangularDet _ _ _ (Cb_mem_Her hp b)).2 hp.ne_zero).1]
    induction a using Fin.lastCases <;> induction c using Fin.lastCases <;> simp [blockScalarDiagonal, RankinSelbergDefinitions.col, uni, blk, cst, HeckeColumnMatrix, one_apply, mul_comm, Fin.ext_iff, (Fin.is_lt _).ne, (Fin.is_lt _).ne', -Matrix.coe_units_inv]
  · exact congrArg _ (funext fun a => by simp)
  · exact congrArg _ (Units.ext (by simp [e1]))

theorem _root_.GeneralLinearForms.Least.s_hecke (dict : CharacterParityCorrespondence) : St_hecke := fun m F X hm S s N hN d χ D Φ h p hp n => by
  obtain ⟨-, pr, B⟩ := dict.2 m F X hm S s N hN d
  rcases eq_or_ne Φ 0 with rfl | h0
  · rw [← classicalFunctionLinearMap_apply, map_zero]
    exact ⟨⟨_, s_ClassicalHecke_completeHomogeneousGeneratingSeries _, fun j => funext fun g => by simp [HeckeOperatorOfDeterminant]⟩, funext fun g => by simp [Tm]⟩
  obtain ⟨M, hM⟩ := exists_M hN
  obtain ⟨v, hq⟩ := s_ClassicalHecke_St_q3a.1 p hp
  have A := (B Φ h).1 M hM
  have L : IsLevelFunctionWithCharacter χ M Φ := ⟨hN, hM, A.cu.1, A.lev, ((B Φ h).2.1 h0 χ).2 D⟩
  have P := X.full.choose_spec.place v
  have z := (full_roots X.full.choose_spec v).1
  rw [← new_at X hN d hq n] at P
  rw [← (X.names.2.2 p v hq).2] at P z
  refine ⟨⟨_, s_ClassicalHecke_completeHomogeneousGeneratingSeries _, fun j => by rw [Hk_prime_pow_cl X.er L hq, adelicHeckeOperator_eq_smul hN hq P h.1 (h.2.2 p v hq) (s_ClassicalHecke_completeHomogeneousGeneratingSeries _)]; exact (clL _).map_smul ..⟩,
    (Tm_sy_comm hp.ne_zero _).trans ((congrArg syLinearMap ?_).trans (syLinearMap.map_smul ..))⟩
  by_cases k : p ∣ N
  · exact funext (Tm_jInf_eq_mul_of_eigen X.er L A.zi hq k fun ϖ u => by simpa [hq] using ((P.hecke Φ (h.1.resolve_left h0) (h.2.2 p v hq)).2 (hp.factorization_pos_of_dvd hN k)).2 ϖ u m le_rfl)
  · have t := sat X hN d hq k h h0
    have := hecke_prime_power_satake_action m N χ _ X.er M Φ p 1 v _ L hp hq k t z
    rw [pow_one] at this
    rw [this, esymm_pred _ z m t.1, pr χ D p hp k]
    funext x
    simp [SphericalZetaIntegral.hZ, EigenvectorFromZeros.hs, t.1, Multiset.esymm, Multiset.powersetCard_one]

end GeneralLinearForms.Least.SphericalCharacterParity
