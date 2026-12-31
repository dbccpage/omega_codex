import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ShortVariables.DisjointSums

open Filter Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems.U
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr FiniteLengthSystem JetTheory Classical
open PeriodBoundJetGap.Gap (WOn)
open FiniteVariables
namespace Sh
theorem bin_le {τ : ℝ} (h : 0 ≤ τ) (h1 : τ ≤ 1) : Real.binEntropy τ ≤ 3 * √τ := by
  obtain ⟨s, s0, rfl⟩ : ∃ s, 0 ≤ s ∧ τ = s ^ 2 := ⟨√τ, Real.sqrt_nonneg _, (Real.sq_sqrt h).symm⟩
  have a : ∀ x : ℝ, 0 ≤ x → x * Real.log x⁻¹ ≤ 1 - x := fun x l => by
    rcases l.eq_or_lt with rfl | l
    · simp
    · simpa [mul_sub, l.ne'] using mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.2 l)) l.le
  rw [Real.sqrt_sq s0, Real.binEntropy, ← inv_pow, Real.log_pow]
  push_cast
  nlinarith [a _ (sub_nonneg.2 h1), mul_le_mul_of_nonneg_left (a s s0) s0]
theorem small {t τ x : ℝ} (t1 : 100 ≤ t) (h : τ ≤ 5 * t⁻¹ ^ 10) (x0 : 0 ≤ x) (hx : x ≤ t ^ 2) : 16 * (2 * √τ + τ * x) ≤ (t⁻¹ ^ 2) ^ 2 := by
  have t0 : 0 < t := by linarith
  have a : √τ ≤ 9 / 4 * t⁻¹ ^ 5 := Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [pow_pos (inv_pos.2 t0) 10]⟩
  have b : τ * x ≤ 5 * t⁻¹ ^ 8 := (mul_le_mul h hx x0 (by positivity)).trans_eq (by field_simp)
  have u : t⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) t1
  have u0 := inv_pos.2 t0
  generalize t⁻¹ = u at *
  have := mul_le_mul_of_nonneg_left u (pow_pos u0 4).le
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0.le u 4) (pow_pos u0 4).le
  nlinarith [pow_pos u0 4]
section
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} (T : OneLevelFiltrationLaws W)
include T
theorem op_sub {ι ι' : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] [Fintype ι'] [Nonempty ι'] [DecidableEq ι'] (e : ι' ≃ ι) {θ : Matrix ι ι K} (h : Bij θ) (z z' : ι → W.M.F) :
    dist (op (θ.submatrix e e) (ds fun a => z (e a))) (ds fun a => z' (e a)) = dist (op θ (ds z)) (ds z') := by
  have b : Bij ((1 : Matrix ι ι K).submatrix e id) := by
    unfold Bij
    convert (e.symm.arrowCongr (.refl K)).bijective using 1
    ext x a; simp [mulVec, dotProduct, one_apply]
  have d : ∀ y : ι → W.M.F, op ((1 : Matrix ι ι K).submatrix e id) (ds y) = ds fun a => y (e a) := fun y =>
    T.operator_directSum _ _ _ b fun a' a n => congrArg y (by_contra fun k => n (one_apply_ne k))
  rw [← d, ← d, ← T.op_mul _ _ (bij_iff.2 ((isUnit_submatrix_equiv e e).2 (bij_iff.1 h))) b, submatrix_mul_equiv, mul_one, ← one_mul θ,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id, T.op_mul _ _ b h, (T.op_iso _ b).1.dist_eq, one_mul]
theorem dist_vandermonde_inv_le_of_line (q : ℕ) [CharP K q] {ν : ℕ} (l : ν < q) (p : ℕ) {z : ℤ → W.M.F} {ε : ℝ} (h : LineIntervalCondition z ν 1 ε) (y : W.M.F) :
    dist (op (intCastMatrix₂ K (vd ν 0))⁻¹ (ds fun s => z (s : ℕ) ⊞₂ y)) (op (intCastMatrix₂ K (vd ν p))⁻¹ (ds fun s => z (p + s : ℕ) ⊞₂ y)) ≤ ε := by
  have e : ∀ s : ℕ, evN ν s (0 : Matrix Unit Unit K) = (intCastMatrix₂ K (vd ν s)).submatrix (Equiv.prodUnique _ _) (Equiv.prodUnique _ _) := fun s => by
    ext a b; simp [evN, cast_vandermonde_consecutive, smul_pow]
  have a := bij_inv (bijective_vandermonde_consecutive (K := K) q l 0)
  have b := bijective_vandermonde_consecutive (K := K) q l p
  have := h Unit 0 p (pow_one _)
  rw [e, show evN ν 0 _ = _ from e 0, inv_submatrix_equiv, submatrix_mul_equiv] at this
  replace := (op_sub T _ (bij_iff.2 ((bij_iff.1 b).mul (bij_iff.1 a.1))) (fun s => z (s : ℕ)) fun s => z (p + s : ℕ)).symm.trans_le (by
    refine le_trans (le_of_eq ?_) this
    simp only [Nat.cast_add]; rfl)
  rw [← (T.op_iso _ (bij_inv b).1).1.dist_eq, ← T.op_mul _ _ (bij_inv b).1 (bij_iff.2 ((bij_iff.1 b).mul (bij_iff.1 a.1))), ← mul_assoc, (bij_inv b).2.1, one_mul] at this
  rw [T.ds_box, T.ds_box, (T.op_iso _ a.1).2.2, (T.op_iso _ (bij_inv b).1).2.2, T.operator_directSum _ (fun _ => y) (fun _ => y) a.1 fun _ _ _ => rfl,
    T.operator_directSum _ (fun _ => y) (fun _ => y) (bij_inv b).1 fun _ _ _ => rfl]
  exact (dist_box _ _ _ _).trans (by rwa [dist_self, add_zero])
end
variable {p w : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {𝒥 : Jets W w (1 / 8) (AbuttingWindows p)} {t a T : ℝ} (L : ZtLaws 𝒥 a T)
include L
theorem hat_le (t1 : 100 * (w + 1) ≤ t) (lp : Real.log p ≤ 2 * t) (j) {E E' : NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif E) (u' : JetTheory.Unif E')
    (h : pr (fun ω => E ω ≠ E' ω) ≤ 5 * t⁻¹ ^ 10) : dist (z1 𝒥 a T j E) (z1 𝒥 a T j E') ≤ t⁻¹ ^ 2 := by
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have l0 := Real.log_natCast_nonneg p
  refine (abs_le_of_sq_le_sq' ((L.hat j E E' _ u u' h).trans (le_trans ?_ (small (x := w * Real.log p) (by linarith) le_rfl (by positivity) (by nlinarith)))) (by positivity)).2
  exact le_of_eq (by ring)
theorem z1_eq {σ : Type} [Fintype σ] {E : σ → NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif fun ω α => E α ω) (α : σ) {d : σ → ℕ} (h : ∀ γ ≠ α, d γ = 0) :
    zt 𝒥 a T d E = z1 𝒥 a T (d α) (E α) :=
  L.sub ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩ d E u fun γ n => ⟨(), by_contra fun k => n (h γ (Ne.symm k))⟩
omit L in
theorem unif1 {Γ : Type} [Fintype Γ] {E : NameSampleSpace → Γ} (u : JetTheory.Unif E) : JetTheory.Unif fun ω (_ : Unit) => E ω := by
  convert unif_equiv u (Equiv.funUnique Unit Γ).symm; rfl
theorem nrm1 (h : 2 * T ≤ p) {j} (l : j ≤ w) {E : NameSampleSpace → ZMod (p ^ w)} (u : JetTheory.Unif E) : nrm (z1 𝒥 a T j E) ^ 2 = j * om a T ∧ (z1 𝒥 a T j E).mean = 0 :=
  ⟨by simpa [coneInner_self, z1] using L.gram (fun _ : Unit => j) (fun _ => j) (fun _ => E) a T (by convert unif1 u) (fun _ => ⟨l, l⟩) h,
    (L.nrm_le (fun _ : Unit => j) (fun _ => E) (by convert unif1 u)).2.1⟩
theorem mass (F : FzLaws W) {β j : ℕ} (l : ℕ) {E} (t1 : 100 * (w + 1) ≤ t) (lp : Real.log p ≤ 2 * t) (tp : t ^ 10 ≤ p) (Tp : 2 * T ≤ p) (jw : j ≤ w) (pβ : 2 * p ^ (w + 1) ≤ β)
    (lβ : Real.log β ≤ t ^ 2) (u : JetTheory.Unif E) (h : pr (fun ω => E ω ≠ JetTheory.rs _ (iv (coord β l)) ω) ≤ (p : ℝ)⁻¹) :
    j * om a T - 1 ≤ ip (FZ W (coord β l)) (z1 𝒥 a T j E) := by
  have p0 := NeZero.pos p
  have w0 : (0 : ℝ) ≤ w := w.cast_nonneg
  have t0 : 0 < t := by linarith
  have m1 : p ^ w ≤ p ^ (w + 1) := Nat.pow_le_pow_right p0 w.le_succ
  have m0 := Nat.pow_pos (n := w) p0
  haveI : NeZero β := ⟨by omega⟩
  have uX := Vars.unif_coord_one (q := β) (by omega) l
  obtain ⟨E₁, Q, u₁, -, k⟩ := exists_split (m := p ^ w) (by omega) uX (Vars.indep_const uX.1)
  obtain ⟨v, -, i⟩ := unif_pair_iff.1 u₁
  have ip : (p : ℝ)⁻¹ ≤ t⁻¹ ^ 10 := by rw [inv_pow]; exact inv_anti₀ (by positivity) tp
  replace k := k.trans (le_trans (by
    rw [div_le_iff₀ (Nat.cast_pos.2 (NeZero.pos β)), le_inv_mul_iff₀ (by positivity)]; exact_mod_cast (show p * p ^ w ≤ β by rw [← pow_succ']; omega)) ip)
  have t10 := pow_pos (inv_pos.2 t0) 10
  have d1 := hat_le L t1 lp j v u ((parts_lemma121 _ (JetTheory.rs _ (iv (coord β l))) _).trans (by
    have := Vars.prob_not_le_of_imp k (A := fun ω => E₁ ω = JetTheory.rs _ (iv (coord β l)) ω) fun ω e => by
      rw [JetTheory.rs, e, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, iv, Int.cast_natCast, ZMod.natCast_zmod_val]
    linarith [prob_congr₂ fun ω => @ne_comm _ (E ω) (JetTheory.rs _ (iv (coord β l)) ω)]))
  have l₁ := loc_iv β l
  have l₂ : Loc fun ω => iv E₁ ω + (p ^ w : ℕ) * ((Q ω : ℕ) : ℤ) := u₁.1.comp fun y => (y.1.val : ℤ) + (p ^ w : ℕ) * ((y.2 : ℕ) : ℤ)
  have r : ∀ {Γ : Type} [Fintype Γ] (Z : NameSampleSpace → Γ) (f : Γ → ℤ), (Set.range fun ω => f (Z ω)).ncard ≤ card Γ := fun Z f =>
    (Set.ncard_le_ncard (Set.range_comp_subset_range Z f) (Set.finite_range f)).trans (by
      rw [← Set.image_univ]; exact (Set.ncard_image_le).trans (by simp [Set.ncard_univ]))
  have c₁ := condEntropy_le_fano l₁ l₂ (N := β) ((r (coord β l) fun x => x.val).trans (ZMod.card β).le)
  have c₂ := condEntropy_le_fano l₂ l₁ (N := β) ((r (pair E₁ Q) fun y => (y.1.val : ℤ) + (p ^ w : ℕ) * ((y.2 : ℕ) : ℤ)).trans (by
    rw [card_prod, ZMod.card, Fintype.card_fin]; exact Nat.mul_div_le _ _))
  have c₃ := H_mono (l₂.pair l₁) (Z' := pair _ _) fun _ _ e => Prod.ext (Prod.ext_iff.1 e).2 (Prod.ext_iff.1 e).1
  rw [prob_congr₂ fun ω => ne_comm] at c₂
  have s := small (x := Real.log β) (by linarith) (k.trans (by linarith)) (Real.log_natCast_nonneg β) lβ
  have b := bin_le (eventProb_nonneg fun ω => iv (coord β l) ω ≠ iv E₁ ω + (p ^ w : ℕ) * ((Q ω : ℕ) : ℤ)) (eventProb_le_one _)
  have s0 := Real.sqrt_nonneg (pr fun ω => iv (coord β l) ω ≠ iv E₁ ω + (p ^ w : ℕ) * ((Q ω : ℕ) : ℤ))
  have s1 := mul_nonneg (eventProb_nonneg fun ω => iv (coord β l) ω ≠ iv E₁ ω + (p ^ w : ℕ) * ((Q ω : ℕ) : ℤ)) (Real.log_natCast_nonneg β)
  have d2 := (F.det _ _ l₁ l₂).trans (add_le_add (Real.sqrt_le_iff (y := t⁻¹ ^ 2).2 ⟨by positivity, by linarith⟩) (Real.sqrt_le_iff (y := t⁻¹ ^ 2).2 ⟨by positivity, by linarith⟩))
  rw [fz_congr (Z := iv (coord β l)) (Z' := coord β l) (fun _ _ e => by simp only [iv, e]) (fun _ _ e => ZMod.val_injective _ (Int.natCast_inj.1 e)),
    fz_congr (Z := fun ω => iv E₁ ω + (p ^ w : ℕ) * ((Q ω : ℕ) : ℤ)) (Z' := pair E₁ Q) (funOf_comp (pair E₁ Q) fun y => (y.1.val : ℤ) + (p ^ w : ℕ) * ((y.2 : ℕ) : ℤ)) fun ω ω' e => by
      have e : (E₁ ω).val + p ^ w * Q ω = (E₁ ω').val + p ^ w * Q ω' := by simp only [iv] at e; exact_mod_cast e
      have q := congrArg (· % p ^ w) e
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at q
      rw [q, add_right_inj, mul_right_inj' m0.ne'] at e
      exact Prod.ext (ZMod.val_injective _ q) (Fin.ext e), dist_comm] at d2
  have n1 : nrm (z1 𝒥 a T j E₁) ≤ t := (abs_le_of_sq_le_sq' ((L.nrm_le (fun _ : Unit => j) (fun _ => E₁) (by convert unif1 v)).1.trans (by
    have : (j : ℝ) ≤ w := by exact_mod_cast jw
    simp only [Finset.univ_unique, Finset.sum_singleton]; nlinarith [Real.log_natCast_nonneg p])) t0.le).2
  have n2 : nrm (FZ W (coord β l)) ≤ t := (abs_le_of_sq_le_sq' (by rwa [(F.nrm _ uX.1).1, uX.H, ZMod.card]) t0.le).2
  have a1 := (product_sub_product_le _ _ _).trans (mul_le_mul n1 d2 dist_nonneg t0.le)
  have a2 := (product_sub_product_le _ _ _).trans (mul_le_mul n2 d1 dist_nonneg t0.le)
  rw [(L.mass j _ _ v i jw Tp).1, coneInner_comm] at a1
  have : t * t⁻¹ ^ 2 ≤ 1 / 3 := by field_simp; linarith
  linarith
end Sh
theorem jetProductMass_of_jetSumLaws (hZ : JetSumStatement) (hF : JetLimitLawsStatement) : JetProductMassStatement := fun p w _ _ W 𝒥 _ a T _ l _ _ => Sh.mass (hZ.2 p w W 𝒥 a T) (hF _ W) l
end JetModuleSystems.U
