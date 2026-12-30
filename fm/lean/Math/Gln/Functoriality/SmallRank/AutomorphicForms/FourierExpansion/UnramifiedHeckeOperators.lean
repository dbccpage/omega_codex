import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.GroupChunk
import Gln.Functoriality.SmallRank.PadicGroups.SmoothRepresentations.SchurLemmaHeisenberg
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.JacobiTrudi
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem sq_one {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] (δ : SqInt v ι) : ∃ c : ℂ, ‖c‖ = 1 ∧
    ∀ (k : ℤ) (g : GL ι (Fv F v)), g.val default default = (unif v ^ k).val → δ.π g = c ^ k • 1 := by
  have ext : ∀ g g' : GL ι (Fv F v), g.val default default = g'.val default default → g = g' := fun g g' e =>
    Units.ext (Matrix.ext fun i j => by rw [Subsingleton.elim i default, Subsingleton.elim j default, e])
  have ml : ∀ g g' : GL ι (Fv F v), (g * g').val default default = g.val default default * g'.val default default :=
    fun g g' => by rw [Units.val_mul, mul_apply, Fintype.sum_unique]
  let g₀ : GL ι (Fv F v) := GeneralLinearGroup.scalar ι (unif v)
  obtain ⟨c, hc⟩ := inSchur F v ι δ g₀ fun h => ext _ _ (by rw [ml, ml, mul_comm])
  have := δ.irr.1
  obtain ⟨x, hx⟩ := exists_ne (0 : δ.V)
  have hn : ‖c‖ = 1 := by
    have h1 := δ.ip_inv g₀ x x
    have h2 : δ.ip x x ≠ 0 := fun h => by simpa [h] using δ.ip_pos x hx
    rw [hc] at h1
    simp only [LinearMap.smul_apply, Module.End.one_apply, map_smulₛₗ, smul_eq_mul, RingHom.id_apply] at h1
    have h3 : c * starRingEnd ℂ c = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; linear_combination h1)
    have := congrArg norm h3
    simp only [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg c]
  have h0 : c ≠ 0 := fun h => by simp [h] at hn
  have hi : δ.π g₀⁻¹ = c⁻¹ • 1 := by
    have := δ.π.map_mul g₀⁻¹ g₀
    rw [inv_mul_cancel, map_one, hc, mul_smul_comm, mul_one] at this
    rw [this, smul_smul, inv_mul_cancel₀ h0, one_smul]
  refine ⟨c, hn, fun k g hg => ?_⟩
  rw [ext g (g₀ ^ k) (by rw [hg, ← map_zpow]; exact (diagonal_apply_eq (fun _ => (unif v ^ k).val) default).symm)]
  clear hg
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [_root_.zpow_add_one, map_mul, ih, hc, smul_mul_smul_comm, mul_one, zpow_add_one₀ h0]
  | pred k ih => rw [_root_.zpow_sub_one, map_mul, ih, hi, smul_mul_smul_comm, mul_one, zpow_sub_one₀ h0]
theorem ind_val (𝔣 : Fam n v) (hu : 𝔣.Unr) (z : 𝔣.Z) : ∃ x : Fin n → ℂ,
    (∀ a, ‖x a‖ = qv v ^ (-((z (𝔣.β.blk a)).re + (((n : ℝ) - 1) / 2 - a)))) ∧ ∀ ξ ∈ 𝔣.InducedFamilySpace z, ∀ u, UniT u → ∀ μ g,
      ξ (u * tμ n v μ * g) = (∏ a, x a ^ μ a) • ξ g := by
  have sm : StrictMono 𝔣.β.blk := 𝔣.β.mono.strictMono_of_injective hu.1
  let e := Equiv.ofBijective _ ⟨hu.1, 𝔣.β.surj⟩
  have U : ∀ i, Unique (𝔣.β.B i) := fun i => ⟨⟨⟨e.symm i, e.apply_symm_apply i⟩⟩, fun a =>
    Subtype.ext (hu.1 (a.2.trans (e.apply_symm_apply i).symm))⟩
  choose c h1 h2 using fun i => sq_one (𝔣.δ i)
  have rho : ∀ a, 𝔣.β.rho (𝔣.β.blk a) = ((((n : ℝ) - 1) / 2 - a : ℝ) : ℂ) := fun a => by
    rw [Blocks.rho, show (Finset.univ.filter fun b => 𝔣.β.blk a < 𝔣.β.blk b) = Finset.Ioi a from
      Finset.ext fun b => by simp [sm.lt_iff_lt], show (Finset.univ.filter fun b => 𝔣.β.blk b < 𝔣.β.blk a) =
      Finset.Iio a from Finset.ext fun b => by simp [sm.lt_iff_lt], Fin.card_Ioi, Fin.card_Iio,
      Nat.sub_sub, Nat.cast_sub (by have := a.2; omega)]
    push_cast; ring
  refine ⟨fun a => Complex.exp (-Real.log (qv v) * (z (𝔣.β.blk a) + 𝔣.β.rho (𝔣.β.blk a))) * c (𝔣.β.blk a),
    fun a => ?_, fun ξ hξ u hu' μ g => ?_⟩
  · rw [norm_mul, h1, mul_one, Complex.norm_exp, rho, Real.rpow_def_of_pos (residueCard_pos₃ v)]
    congr 1; simp; ring
  obtain ⟨l, hl⟩ := Blocks.exists_hasLeviComponent (β := 𝔣.β) (p := u * tμ n v μ) fun a b h => by
    rw [mul_t, hu' a b (sm.lt_iff_lt.1 h).le, one_apply_ne (sm.lt_iff_lt.1 h).ne', zero_mul]
  have lv : ∀ i, (l i).val default default = (unif v ^ μ (default : 𝔣.β.B i).1).val := fun i => by
    rw [← hl.2, mul_t, hu' _ _ le_rfl, one_apply_eq, one_mul]
  rw [(Fam.mem_Pi.1 hξ).2 l _ g hl]
  have : (PiTensorProduct.map fun i => (𝔣.δ i).π (l i)) = (∏ i, c i ^ μ (default : 𝔣.β.B i).1) • 1 := by
    simp only [fun i => h2 i _ _ (lv i)]
    ext y
    simp [MultilinearMap.map_smul_univ]
  beta_reduce
  rw [this, LinearMap.smul_apply, Module.End.one_apply, smul_smul, ← Finset.prod_mul_distrib, ← e.prod_comp]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  have d : (default : 𝔣.β.B (e a)).1 = a := hu.1 (default : 𝔣.β.B (e a)).2
  rw [det_unique, lv, d, norm_unif_zpow, mul_zpow, ← Complex.exp_int_mul,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast (zpow_pos (residueCard_pos₃ v) _).ne'),
    ← Complex.ofReal_log (zpow_pos (residueCard_pos₃ v) _).le, Real.log_zpow]
  congr 2
  push_cast [-Complex.ofReal_log]
  show _ = _ * (_ * (z (e a) + 𝔣.β.rho (e a)))
  ring
theorem card_Hs (μ : Fin n → ℕ) : ((UpperTriangularResidueArrays v μ).card : ℝ) = ∏ a : Fin n, (qv v ^ (n - 1 - a)) ^ μ a := by
  classical
  simp only [UpperTriangularResidueArrays, Fintype.card_piFinset, Nat.cast_prod]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [apply_ite Finset.card, Finset.card_singleton, Nat.cast_ite, (R_spec v _).1, Nat.cast_one]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, Finset.filter_lt_eq_Ioi, Fin.card_Ioi,
    ← pow_mul, ← pow_mul, mul_comm]
theorem sum_antidiagonalTuple_prod_pow_eq_HH (y : Fin n → ℂ) (k : ℕ) : ∑ μ ∈ Finset.Nat.antidiagonalTuple n k, ∏ a, y a ^ μ a = CompleteHomogeneousEval y k := by
  rw [CompleteHomogeneousEval, ← Finset.sum_coe_sort]
  refine (Fintype.sum_equiv ((Sym.equivNatSumOfFintype (Fin n) k).trans
    (Equiv.subtypeEquivRight fun μ => Finset.Nat.mem_antidiagonalTuple.symm)) _ _ fun s => ?_).symm
  rw [Finset.prod_multiset_map_count, Finset.prod_subset (Finset.subset_univ _) fun a _ ha => by
    rw [Multiset.count_eq_zero.2 (mt Multiset.mem_toFinset.2 ha), pow_zero]]
  rfl
theorem norm_le_of_completeHomogeneous_bound {ρ : ℝ} (hρ : 0 < ρ) (N : ℕ) : ∀ y : Fin N → ℂ, (∃ C, ∀ k, ‖CompleteHomogeneousEval y k‖ ≤ C * ρ ^ k) → ∀ a, ‖y a‖ ≤ ρ := by
  induction N with
  | zero => exact fun _ _ a => a.elim0
  | succ N ih =>
    rintro y ⟨C, hC⟩ a
    cases N with
    | zero =>
      have e : ∀ k, CompleteHomogeneousEval y k = y 0 ^ k := fun k => by
        rw [← sum_antidiagonalTuple_prod_pow_eq_HH, Finset.Nat.antidiagonalTuple_one]; simp
      rw [Subsingleton.elim (α := Fin 1) a 0]
      by_contra! h
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C ((one_lt_div hρ).2 h)
      have := hC k
      rw [e, norm_pow, ← div_le_iff₀ (pow_pos hρ _), ← div_pow] at this
      linarith
    | succ N =>
      let σ := Equiv.swap a 1
      have := ih (fun i => (y ∘ σ) i.succ) ⟨max 1 (|C| + ‖y (σ 0)‖ * |C| / ρ), fun k => by
        cases k with
        | zero => simp [completeHomogeneous_zero₂]
        | succ k =>
          have h := completeHomogeneous_succ (y ∘ σ) k
          rw [completeHomogeneous_comp_equiv, completeHomogeneous_comp_equiv] at h
          rw [eq_sub_of_add_eq' h.symm]
          refine (norm_sub_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
          have a1 := (hC (k + 1)).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          have a2 := (hC k).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
          rw [norm_mul, add_mul]
          refine add_le_add a1 ((mul_le_mul_of_nonneg_left a2 (norm_nonneg _)).trans_eq ?_)
          rw [pow_succ]; simp only [Function.comp]; field_simp⟩ 0
      simpa [σ] using this
theorem sum_translate_eq_card_mul_integral {X : Type} [AddCommGroup X] [Module ℂ X] {ξ : GL (Fin n) (Fv F v) → X} (h : FSmooth ξ) :
    ∃ (T : Finset (IntegralGLSubgroup v (Fin n))), T.Nonempty ∧ (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (∑ t ∈ T, rt t.1 ξ) = ∑ t ∈ T, rt t.1 ξ) ∧
      ∀ (L : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] ℂ) g, L (rt g (∑ t ∈ T, rt t.1 ξ)) =
        T.card * ∫ k : IntegralGLSubgroup v (Fin n), L (rt (g * k) ξ) ∂normalizedHaar _ Set.univ := by
  obtain ⟨T, h1, -, h2⟩ := integral_avg (μ := normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) (J := (stab ξ).comap (IntegralGLSubgroup v _).subtype)
    (IsOpen.preimage continuous_subtype_val h)
  have k : ∀ (L : (GL (Fin n) (Fv F v) → X) →ₗ[ℂ] ℂ) g, L (rt g (∑ t ∈ T, rt t.1 ξ)) =
      T.card * ∫ k : IntegralGLSubgroup v (Fin n), L (rt (g * k) ξ) ∂normalizedHaar _ Set.univ := fun L g => by
    rw [h2 _ fun b j hj => by rw [Subgroup.coe_mul, ← mul_assoc, rightTranslate_mul₂, show rt j.1 ξ = ξ from hj], rightTranslate_sum, map_sum,
      Complex.real_smul, ← mul_assoc]
    simp [rightTranslate_rightTranslate, h1.card_pos.ne']
  refine ⟨T, h1, fun κ hκ => ?_, k⟩
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro L
  have := k L 1
  rw [rightTranslate_one₃] at this
  rw [map_sub, k, this, ← integral_mul_left_eq_self (fun k : IntegralGLSubgroup v (Fin n) => L (rt (1 * k) ξ)) ⟨κ, hκ⟩]
  simp
theorem hecke {ψ : AddChar (Fv F v) Circle} (𝔣 : Fam n v) {z : 𝔣.Z} {x : Fin n → ℂ} (hx : ∀ ξ ∈ 𝔣.InducedFamilySpace z, ∀ u, UniT u → ∀ μ g,
      ξ (u * tμ n v μ * g) = (∏ a, x a ^ μ a) • ξ g) (du : Bool) (k : ℕ) {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z) (hs : IsNormalizedSphericalGL W) :
    ∑ p ∈ HeckeIndexSet n v k, W (tw du (hM p.1 p.2)) =
      CompleteHomogeneousEval (fun a : Fin n => (qv v : ℂ) ^ (n - 1 - a) * if du then (x a.rev)⁻¹ else x a) k := by
  set lam := CompleteHomogeneousEval (fun a : Fin n => (qv v : ℂ) ^ (n - 1 - a) * if du then (x a.rev)⁻¹ else x a) k
  have tm : ∀ a b : GL (Fin n) (Fv F v), tw du (a * b) = tw du a * tw du b := fun a b => by
    cases du <;> simp [tw, starGL_mul]
  have tt : ∀ a : GL (Fin n) (Fv F v), tw du (tw du a) = a := fun a => by cases du <;> simp [tw]
  have tK : ∀ a ∈ IntegralGLSubgroup v (Fin n), tw du a ∈ IntegralGLSubgroup v (Fin n) := fun a h => by cases du <;> simpa [tw, starGL_mem_integralGLSubgroup] using h
  have eig : ∀ ξ ∈ 𝔣.InducedFamilySpace z, (∀ κ ∈ IntegralGLSubgroup v (Fin n), rt κ ξ = ξ) → ∑ p ∈ HeckeIndexSet n v k, rt (tw du (hM p.1 p.2)) ξ = lam • ξ :=
    fun ξ hξ hK => by
    have hK' : ∀ g, ∀ κ ∈ IntegralGLSubgroup v (Fin n), ξ (g * κ) = ξ g := fun g κ h => congrFun (hK κ h) g
    have e1 : ∑ p ∈ HeckeIndexSet n v k, ξ (tw du (hM p.1 p.2)) = lam • ξ 1 := by
      have : ∀ p : Σ _ : Fin n → ℕ, Fin n → Fin n → Fv F v, ξ (tw du (hM p.1 p.2)) =
          (∏ a, (if du then (x a.rev)⁻¹ else x a) ^ p.1 a) • ξ 1 := fun p => by
        cases du
        · simpa [tw, cst, hM] using hx ξ hξ (hU p.1 p.2) (uniT_uU _) (cst p.1) 1
        · have := hx ξ hξ _ (show UniT (hU p.1 p.2) from uniT_uU _).star (fun i => -cst p.1 i.rev) 1
          rw [← starGL_tμ, mul_one, ← starGL_mul, ← Equiv.prod_comp Fin.revPerm] at this
          simpa [tw, cst, hM] using this
      simp only [this]
      rw [← Finset.sum_smul, HeckeIndexSet, Finset.sum_sigma, show lam = _ from (sum_antidiagonalTuple_prod_pow_eq_HH _ _).symm]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      have := congrArg Complex.ofReal (card_Hs (v := v) μ)
      push_cast at this
      simp only [Finset.sum_const, nsmul_eq_mul, this, mul_pow, Finset.prod_mul_distrib]
    funext g
    obtain ⟨u, μ, κ, hκ, hu, rfl⟩ := iwasawa_GL g
    rw [Finset.sum_apply]
    simp only [rightTranslate_apply₂, mul_assoc _ κ, hx ξ hξ u hu, Pi.smul_apply]
    rw [← Finset.smul_sum, smul_comm, ← one_mul κ, hK' 1 κ hκ, ← e1, one_mul]
    congr 1
    simpa only [tm, tt] using sum_Tk_integral_mul_eq_sum (φ := fun g => ξ (tw du g)) (fun g κ h => by rw [tm, hK' _ _ (tK κ h)]) k (tK κ hκ)
  let A : (GL (Fin n) (Fv F v) → ℂ) → GL (Fin n) (Fv F v) → ℂ := fun W g =>
    ∫ k : IntegralGLSubgroup v (Fin n), W (g * k) ∂normalizedHaar _ Set.univ
  have ig : ∀ W ∈ 𝔣.FamilyWhittakerModel ψ z, ∀ g, Integrable (fun k : IntegralGLSubgroup v (Fin n) => W (g * k)) (normalizedHaar _ Set.univ) := fun W h g =>
    ((Fam.fSmooth_of_mem_whittakerModel h).isLocallyConstant.continuous.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have key : ∑ p ∈ HeckeIndexSet n v k, A W (tw du (hM p.1 p.2)) = lam * A W 1 := by
    clear hs
    induction hW using Submodule.span_induction with
    | mem W h =>
      obtain ⟨Λ, hΛ, ξ, hξ, rfl⟩ := h
      obtain ⟨T, t1, t2, t3⟩ := sum_translate_eq_card_mul_integral (Fam.smooth_of_mem_inducedFamilySpace hξ)
      have := congrArg Λ (eig _ (Submodule.sum_mem _ fun t _ => 𝔣.isRightInvariantSpace_inducedFamilySpace z _ ξ hξ) t2)
      rw [map_sum, map_smul, ← rightTranslate_one₃ (∑ t ∈ T, rt t.1 ξ)] at this
      simp only [rightTranslate_rightTranslate, mul_one, t3, ← Finset.mul_sum, smul_eq_mul, mul_left_comm lam] at this
      exact mul_left_cancel₀ (by exact_mod_cast t1.card_pos.ne') this
    | zero => simp [A]
    | add a b ha hb h1 h2 =>
      simp only [A, Pi.add_apply, integral_add (ig a ha _) (ig b hb _), Finset.sum_add_distrib, mul_add] at h1 h2 ⊢
      rw [h1, h2]
    | smul c a ha h1 =>
      simp only [A, Pi.smul_apply, smul_eq_mul, integral_const_mul, ← Finset.mul_sum] at h1 ⊢
      rw [h1]; ring
  have e : ∀ g, A W g = W g := fun g => by
    simp only [A, fun k : IntegralGLSubgroup v (Fin n) => show W (g * k) = W g from congrFun (hs.2 _ k.2) g]; simp
  simpa only [e, hs.1, mul_one] using key
end LocalHarmonicAnalysis.Four
end
end
section
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace LocalHarmonicAnalysis.Four
open SymplecticTransfer AdelicSymplecticBasics WhittakerFunctionals
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
theorem char_sum {ψ : AddChar (Fv F v) ℂ} {m : ℕ} (h : ∀ x, ‖x‖ ≤ (qv v)⁻¹ ^ m → ψ x = 1) {y} (hy : ‖y‖ ≤ 1)
    (h1 : ψ y ≠ 1) : ∑ r ∈ RR' v m, ψ r = 0 := by
  obtain ⟨-, a2, a3, a4⟩ := R_spec v m
  choose σ s1 s2 using fun r : RR' v m => a4 (r.1 + y) (norm_add_le_of_le_local (a2 _ r.2) hy)
  have inj : Function.Injective fun r => (⟨σ r, s1 r⟩ : RR' v m) := fun r r' e => Subtype.ext (a3 _ r.2 _ r'.2 (by
    have := norm_sub_le_of_le_local (s2 r) (s2 r')
    rw [show σ r = σ r' from congrArg Subtype.val e] at this
    exact le_of_eq_of_le (by congr 1; ring) this))
  have := Fintype.sum_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj))
    (fun r => ψ r.1 * ψ y) (fun r => ψ r.1) fun r => by
      have := h _ (s2 r)
      rw [← AddChar.map_add_eq_mul, ← sub_add_cancel (r.1 + y) (σ r), AddChar.map_add_eq_mul, this, one_mul]; rfl
  rw [← Finset.sum_mul] at this
  rw [← Finset.sum_coe_sort]
  by_contra e
  exact h1 (mul_left_cancel₀ e (this.trans (mul_one _).symm))
theorem ac_sum {ι : Type} (ψ : AddChar (Fv F v) ℂ) (s : Finset ι) (f : ι → Fv F v) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, AddChar.map_add_eq_mul, ih]
theorem term_zero {ψ : AddChar (Fv F v) ℂ} {W : GL (Fin n) (Fv F v) → ℂ}
    (hW : ∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g) (hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), W (g * k) = W g)
    {y : Fv F v} (hy : ψ y ≠ 1) {μ : Fin n → ℕ} {b c : Fin n} (hbc : (c : ℕ) = b + 1) (h : ‖y‖ ≤ qv v ^ μ c) :
    ∑ f ∈ UpperTriangularResidueArrays v μ, W (hM μ f) = 0 := by
  classical
  by_cases W0 : W (tμ n v (cst μ)) = 0
  · exact Finset.sum_eq_zero fun f _ => by rw [hM, hW (hU μ f) (uniT_uU _), W0, mul_zero]
  have lt : ∀ {i j : Fin n}, (j : ℕ) = i + 1 → i < j := fun e => Fin.lt_def.2 (by omega)
  let χ : AddChar (Fv F v) ℂ := ψ.mulShift ((unif v ^ μ c)⁻¹).val
  have e : ∀ f, W (hM μ f) = (∏ i : Fin n, ∏ j : Fin n, if (j : ℕ) = i + 1 then ψ (((unif v ^ μ j)⁻¹).val * f i j) else 1) *
      W (tμ n v (cst μ)) := fun f => by
    rw [hM, hW (hU μ f) (uniT_uU _), superdiagonalSum_fin, ac_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => (ac_sum _ _ _).trans (Finset.prod_congr rfl fun j _ => ?_)
    split_ifs with e
    · rw [hU, unitriangular_val, if_pos (lt e), mul_comm]
    · simp
  simp only [e]
  rw [← Finset.sum_mul, UpperTriangularResidueArrays, ← Finset.prod_univ_sum (f := fun (i : Fin n) (r : Fin n → Fv F v) =>
    ∏ j : Fin n, if (j : ℕ) = i + 1 then ψ (((unif v ^ μ j)⁻¹).val * r j) else 1), Finset.prod_eq_zero (Finset.mem_univ b), zero_mul]
  rw [← Finset.prod_univ_sum (f := fun (j : Fin n) (r : Fv F v) =>
    if (j : ℕ) = b + 1 then ψ (((unif v ^ μ j)⁻¹).val * r) else 1), Finset.prod_eq_zero (Finset.mem_univ c)]
  simp only [hbc, if_true, if_pos (lt hbc)]
  refine char_sum (ψ := χ) (y := (unif v).val ^ μ c * y) (fun x hx => ?_) ?_ (by simpa [χ] using hy)
  · let X : Fv F v → GL (Fin n) (Fv F v) := fun s => uU fun i j => if i = b ∧ j = c then s else 0
    have k1 : X (x * ((unif v ^ μ b)⁻¹).val) ∈ IntegralGLSubgroup v (Fin n) := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
      simp only [X, unitriangular_val]; split_ifs
      · rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, Units.val_pow_eq_pow_val, norm_uniformizer_pow₃, ← div_eq_mul_inv,
          div_le_one (pow_pos (inv_residueCard_pos₂ v) _)]; exact hx
      all_goals simp, by rw [(uniT_uU _).det, norm_one]⟩
    have k2 : tμ n v (cst μ) * X (x * ((unif v ^ μ b)⁻¹).val) = X (((unif v ^ μ c)⁻¹).val * x) * tμ n v (cst μ) :=
      Units.ext (Matrix.ext fun i j => by
        rw [mul_t, Units.val_mul, tμ, dg, diagonal_mul]
        simp only [X, unitriangular_val, cst, zpow_natCast]
        split_ifs with h1 h2 h2
        · obtain ⟨rfl, rfl⟩ := h2
          have := (unif v).ne_zero
          simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]; field_simp
        · simp
        · simp [h2]
        · simp)
    have k3 := hK (tμ n v (cst μ)) _ k1
    rw [k2, hW _ (uniT_uU _), superdiagonalSum_fin, Finset.sum_eq_single b (fun i _ hi => Finset.sum_eq_zero fun j _ => by
      split_ifs with e
      · rw [unitriangular_val, if_pos (lt e), if_neg fun h => hi h.1]
      · rfl) (by simp), Finset.sum_eq_single c (fun j _ hj => if_neg fun e => hj (Fin.ext (by omega))) (by simp),
      if_pos hbc, unitriangular_val, if_pos (lt hbc), if_pos ⟨rfl, rfl⟩] at k3
    exact mul_right_cancel₀ W0 (k3.trans (one_mul _).symm)
  · rw [norm_mul, norm_uniformizer_pow₃, inv_pow, inv_mul_le_iff₀ (pow_pos (residueCard_pos₃ v) _), mul_one]; exact h
variable [NeZero n]
def e0 (n : ℕ) [NeZero n] (k : ℕ) : Fin n → ℕ := Pi.single 0 k
theorem sum_bd' {ψ : AddChar (Fv F v) ℂ} (h1 : ∀ x, ‖ψ x‖ = 1) {y} (hy : ψ y ≠ 1) {W : GL (Fin n) (Fv F v) → ℂ}
    (hW : ∀ u, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g) (hK : ∀ g, ∀ k ∈ IntegralGLSubgroup v (Fin n), W (g * k) = W g)
    (hG : ∀ h, ∃ C, ∀ m : ℕ, ‖W (tμ n v (cst (e0 n (m * n))) * h)‖ ^ 2 * qv v ^ (m * n * (n - 1)) ≤ C * qv v ^ (m * n)) :
    ∃ C, ∀ k, ‖∑ p ∈ HeckeIndexSet n v k, W (hM p.1 p.2)‖ ≤ C * (√(qv v) ^ n) ^ k := by
  classical
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt ‖y‖ (one_lt_residueCard₇ v)
  choose C hC using fun ν : Fin n → ℕ => hG (tμ n v (cst ν))
  let B := Fintype.piFinset fun _ : Fin n => Finset.range (d + n)
  set s := √(qv v) with hs
  have s1 : 1 ≤ s := Real.one_le_sqrt.2 (one_lt_residueCard₇ v).le
  have s2 : qv v = s ^ 2 := (Real.sq_sqrt (residueCard_pos₃ v).le).symm
  have n0 := NeZero.pos n
  refine ⟨B.card * ((∑ ν ∈ B, √(C ν)) * s ^ ((n * d + n) * (n - 1))), fun k => ?_⟩
  let tl : (Fin n → ℕ) → Fin n → ℕ := fun μ => Function.update μ 0 (μ 0 % n)
  let A := (Finset.Nat.antidiagonalTuple n k).filter fun μ => ∀ a, a ≠ 0 → μ a < d
  have mB : ∀ μ ∈ A, tl μ ∈ B := fun μ hμ => Fintype.mem_piFinset.2 fun a => Finset.mem_range.2 (by
    by_cases e : a = 0
    · subst e; simp only [tl, Function.update_self]; have := Nat.mod_lt (μ 0) n0; omega
    · simp only [tl, Function.update_of_ne e]; have := (Finset.mem_filter.1 hμ).2 a e; omega)
  have sp : ∀ μ ∈ A, μ 0 + (Finset.univ.erase 0).sum μ = k := fun μ hμ => by
    show μ 0 + ∑ a ∈ Finset.univ.erase 0, μ a = k
    rw [Finset.add_sum_erase _ _ (Finset.mem_univ _)]
    exact Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 hμ).1
  rw [HeckeIndexSet, Finset.sum_sigma, ← Finset.sum_subset (Finset.filter_subset (fun μ => ∀ a, a ≠ 0 → μ a < d) _)
    fun μ h h' => ?_]
  swap
  · simp only [Finset.mem_filter, h, true_and, not_forall, not_lt] at h'
    obtain ⟨a, a0, ha⟩ := h'
    have : (a : ℕ) ≠ 0 := fun e => a0 (Fin.ext (by simpa using e))
    exact term_zero hW hK hy (b := ⟨a - 1, by omega⟩) (c := a) (by simp only; omega)
      (hd.le.trans (pow_le_pow_right₀ (one_lt_residueCard₇ v).le ha))
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul A _
    ((∑ ν ∈ B, √(C ν)) * s ^ ((n * d + n) * (n - 1)) * (s ^ n) ^ k) fun μ hμ => ?_).trans ?_)
  · have t1 : ‖∑ f ∈ UpperTriangularResidueArrays v μ, W (hM μ f)‖ ≤ qv v ^ ((n - 1) * k) * ‖W (tμ n v (cst μ))‖ := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ ‖W (tμ n v (cst μ))‖ fun f _ => ?_).trans ?_)
      · rw [hM, hW (hU μ f) (uniT_uU _), norm_mul, h1, one_mul]
      · rw [nsmul_eq_mul, card_Hs, ← Finset.Nat.mem_antidiagonalTuple.1 (Finset.mem_filter.1 hμ).1, pow_mul,
          ← Finset.prod_pow_eq_pow_sum]
        refine mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => by have := residueCard_pos₃ v; positivity) fun a _ =>
          pow_le_pow_left₀ (by have := residueCard_pos₃ v; positivity) (pow_le_pow_right₀ (one_lt_residueCard₇ v).le (by omega)) _)
          (norm_nonneg _)
    set j := μ 0 / n * n with hj
    have t2 := hC (tl μ) (μ 0 / n)
    rw [← tμ_add, show cst (e0 n j) + cst (tl μ) = cst μ from funext fun a => by
      by_cases e : a = 0
      · subst e; simp only [cst, e0, tl, Pi.add_apply, Pi.single_eq_same, Function.update_self, hj]
        exact_mod_cast Nat.div_add_mod' (μ 0) n
      · simp [cst, e0, tl, e], ← hj] at t2
    have t3 : ‖W (tμ n v (cst μ))‖ * s ^ (j * (n - 1)) ≤ √(C (tl μ)) * s ^ j := by
      refine (Real.le_sqrt_of_sq_le (y := C (tl μ) * (s ^ j) ^ 2) ?_).trans_eq ?_
      · rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm _ 2, mul_comm _ 2, pow_mul, pow_mul s 2, ← s2]; exact t2
      · rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have j1 : j ≤ k := by have := sp μ hμ; have := Nat.div_mul_le_self (μ 0) n; omega
    have j2 : k ≤ j + (n * d + n) := by
      have a := sp μ hμ
      have b := Finset.sum_le_card_nsmul (Finset.univ.erase (0 : Fin n)) μ d fun a ha =>
        ((Finset.mem_filter.1 hμ).2 a (Finset.ne_of_mem_erase ha)).le
      have c : (Finset.univ.erase (0 : Fin n)).card • d ≤ n * d :=
        Nat.mul_le_mul_right _ (by simpa using Finset.card_le_univ _)
      have := Nat.div_add_mod' (μ 0) n
      have := Nat.mod_lt (μ 0) n0
      omega
    have t4 : √(C (tl μ)) ≤ ∑ ν ∈ B, √(C ν) :=
      Finset.single_le_sum (f := fun ν => √(C ν)) (fun _ _ => Real.sqrt_nonneg _) (mB μ hμ)
    refine t1.trans (le_of_mul_le_mul_right ?_ (pow_pos (one_pos.trans_le s1) (j * (n - 1))))
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left (t3.trans (mul_le_mul_of_nonneg_right t4 (by positivity)))
      (pow_pos (residueCard_pos₃ v) _).le).trans ?_
    rw [s2, mul_left_comm, mul_assoc, mul_assoc, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ s1 ?_) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    nlinarith [Nat.mul_le_mul_right m j2]
  · rw [nsmul_eq_mul, mul_assoc (B.card : ℝ)]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_card_of_injOn (fun μ => Function.update μ 0 0)
      (fun μ hμ => Fintype.mem_piFinset.2 fun a => Finset.mem_range.2 ?_) fun μ hμ μ' hμ' e => ?_))
      (mul_nonneg (mul_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (by positivity)) (by positivity))
    · by_cases e : a = 0
      · subst e; simp; omega
      · simp only [Function.update_of_ne e]; have := (Finset.mem_filter.1 hμ).2 a e; omega
    · have k : ∀ a, a ≠ 0 → μ a = μ' a := fun a h => by simpa [h] using congrFun e a
      have : (Finset.univ.erase 0).sum μ = (Finset.univ.erase 0).sum μ' := Finset.sum_congr rfl fun a (ha : a ∈ Finset.univ.erase (0 : Fin n)) => k a (Finset.ne_of_mem_erase ha)
      have a1 := sp μ hμ
      have a2 := sp μ' hμ'
      funext a
      by_cases h : a = 0
      · subst h; omega
      · exact k a h
theorem loc_bd {ψ : AddChar (Fv F v) Circle} (h1 : ψ ≠ 1) (𝔣 : Fam n v) (hu : 𝔣.Unr) {z : 𝔣.Z} {W} (hW : W ∈ 𝔣.FamilyWhittakerModel ψ z)
    (hs : IsNormalizedSphericalGL W) (hG : ∀ du h, ∃ C, ∀ m : ℕ, ‖W (tw du (tμ n v (cst (e0 n (m * n))) * h))‖ ^ 2 *
      qv v ^ (m * n * (n - 1)) ≤ C * qv v ^ (m * n)) (i) : |(z i).re| ≤ 1 / 2 := by
  obtain ⟨x, x1, x2⟩ := ind_val 𝔣 hu z
  obtain ⟨y, hy⟩ : ∃ y, ψ y ≠ 1 := by by_contra! e; exact h1 (AddChar.ext _ _ e)
  have w := Fam.isWhittakerFunctionGL_of_mem_WM hW
  have q0 := residueCard_pos₃ v
  have ch : ∀ z : Circle, Circle.coeHom z = (z : ℂ) := fun _ => rfl
  have k : ∀ (du : Bool) (a : Fin n), ‖(qv v : ℂ) ^ (n - 1 - a) * if du then (x a.rev)⁻¹ else x a‖ ≤ √(qv v) ^ n :=
    fun du => by
    let χ : AddChar (Fv F v) ℂ := (Circle.coeHom.compAddChar ψ).mulShift (if du then -1 else 1)
    refine norm_le_of_completeHomogeneous_bound (by positivity) n _ ?_
    simp only [← hecke 𝔣 x2 du _ hW hs]
    refine sum_bd' (ψ := χ) (W := fun g => W (tw du g)) (fun x => Circle.norm_coe _) (y := if du then -y else y)
      (fun e => hy (Circle.ext (by cases du <;> simpa [χ, ch] using e))) (fun u hu g => ?_) (fun g κ hκ => ?_) (hG du)
    · cases du
      · simpa [tw, χ, ch] using w u hu g
      · simpa [tw, χ, ch, starGL_mul, superdiagonalSum_starGL hu] using w _ hu.star (starGL g)
    · cases du
      · exact congrFun (hs.2 κ hκ) g
      · simpa [tw, starGL_mul] using congrFun (hs.2 _ (starGL_mem_integralGLSubgroup.2 hκ)) (starGL g)
  obtain ⟨a, rfl⟩ := 𝔣.β.surj i
  have e : √(qv v) ^ n = qv v ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast q0.le]; congr 1; ring
  have c : ∀ a : Fin n, ((n - 1 - a : ℕ) : ℝ) = n - 1 - a := fun a => by
    rw [Nat.sub_sub, Nat.cast_sub (by have := a.2; omega)]; push_cast; ring
  have k1 := k false a
  have k2 := k true a.rev
  simp only [Bool.false_eq_true, if_false, if_true, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg q0.le,
    norm_inv, Fin.rev_rev, x1, e, ← Real.rpow_natCast, ← Real.rpow_neg q0.le, ← Real.rpow_add q0, c,
    Real.rpow_le_rpow_left_iff (one_lt_residueCard₇ v)] at k1 k2
  have r : ((a.rev : ℕ) : ℝ) = n - 1 - a := by rw [Fin.val_rev, ← c, Nat.sub_sub, add_comm]
  rw [r] at k2
  exact abs_le.2 ⟨by linarith, by linarith⟩
end LocalHarmonicAnalysis.Four
end
end
