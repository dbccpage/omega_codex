import Gln.GaussianModel.Cohomology.GenericFibre.RationalFunctionField.ScalarExtension
import Gln.GaussianModel.Cohomology.Rank.Main

noncomputable section
namespace GaussianCohomology.Extend
open GaussianFoundations.Laurent Function TensorProduct Module RamanujanBound

section
variable {R M : Type} [Ring R] [Norm R] [Neumann R] [AddCommGroup M] [Module R M] {ρ : ℝ}

theorem realModuleDim_eq_add_quotient [FinDim R M] (A : Submodule R M) : rdim R M = rdim R A + rdim R (M ⧸ A) :=
  realDim_add_of_exact (LinearMap.exact_subtype_mkQ A) A.injective_subtype A.mkQ_surjective

theorem realModuleDim_inf_ker_add_map_eq {N : Type} [AddCommGroup N] [Module R N] (W : Submodule R M) [FinDim R W] (f : M →ₗ[R] N) :
    rdim R ↥(W ⊓ f.ker) + rdim R (W.map f) = rdim R W := by
  rw [← realDim_ker_add_lrank (f.domRestrict W), linearMapRealRank, LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    realModuleDim_congr (W.equivSubtypeMap _), Submodule.map_comap_subtype]

theorem finDim_of_le {A B : Submodule R M} [h : FinDim R B] (l : A ≤ B) : FinDim R A := ⟨ne_top_of_le_ne_top h.ne_top (moduleLength_mono l)⟩

theorem realDim_ideal_le {I : Submodule R R} (h : ∀ x ∈ I, ‖x‖ ≤ ρ) : rdim R I ≤ ρ := by
  refine ENNReal.toReal_le_of_le_ofReal (by simpa using h 0 (zero_mem _)) (moduleLength_le_of_fg fun B l f => ?_)
  obtain ⟨p, m, e⟩ := exists_retraction_of_fg f
  refine (moduleLength_mono (B := R ∙ p 1) fun x hx => Submodule.mem_span_singleton.2 ⟨x, by rw [← map_smul, smul_eq_mul, mul_one, e x hx]⟩).trans ?_
  rw [moduleDim_eq_realDim, realDim_span_singleton]
  exact ENNReal.ofReal_le_ofReal (h _ (l (m 1)))

end

variable {k K R R' : Type} [Field k] [Field K] [Algebra k K]

theorem exists_folner {U : Submodule k K} (h : U.FG) {ε : ℝ} (p : 0 < ε) :
    ∃ (V V' : Submodule k K) (_ : Module.Finite k V) (_ : Module.Finite k V'), V * U ≤ V' ∧ finrank k V' < (1 + ε) * finrank k V := by
  obtain ⟨m, u, rfl⟩ := Submodule.fg_iff_exists_fin_generating_family.1 h
  let V (n : ℕ) := Submodule.span k (.range fun e : Fin m → Fin (n + 1) => ∏ a, u a ^ (e a).1)
  have fin n : Module.Finite k (V n) := .span_of_finite k (Set.finite_range _)
  by_contra! c
  have grow (n : ℕ) : (1 + ε) ^ n ≤ finrank k (V n) := by
    induction n with
    | zero =>
      have : V 0 ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨1, Submodule.subset_span ⟨0, by simp⟩, one_ne_zero⟩
      simpa using this
    | succ n ih =>
      refine le_trans (by rw [pow_succ']; gcongr) (c (V n) _ (fin _) (fin _) ?_)
      rw [Submodule.span_mul_span]
      refine Submodule.span_mono (Set.mul_subset_iff.2 ?_)
      rintro _ ⟨e, rfl⟩ _ ⟨b, rfl⟩
      exact ⟨fun a => ⟨e a + if a = b then 1 else 0, by split <;> omega⟩, by simp only [pow_add, Finset.prod_mul_distrib]; simp⟩
  obtain ⟨n, l⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt m (r := 1 + ε) (by linarith)).comp (Filter.tendsto_add_atTop_nat 1)).eventually_lt_const
    (show 0 < (1 + ε)⁻¹ by positivity)).exists
  have b : finrank k (V n) ≤ (n + 1) ^ m := (finrank_range_le_card _).trans (by simp)
  rw [comp_apply, div_lt_iff₀ (by positivity), pow_succ', inv_mul_cancel_left₀ (by positivity)] at l
  exact (l.trans_le (grow n)).not_ge (mod_cast b)

variable [OpField R] [OpField R'] [Algebra k R] [Algebra k R'] [Algebra K R'] [IsScalarTower k K R'] {U V V' : Submodule k K} {p q w : R ⊗[k] K}

@[elab_as_elim] theorem baseChange_induction {C : R ⊗[k] K → Prop} (h : p ∈ V.baseChange R) (tmul : ∀ r, ∀ v ∈ V, C (r ⊗ₜ v))
    (add : ∀ x y, C x → C y → C (x + y)) : C p := by
  obtain ⟨x, rfl⟩ := h
  induction x using TensorProduct.inductionOn with
  | tmul r v => exact tmul r v v.2
  | add x y a b => rw [map_add]; exact add _ _ a b

theorem exists_baseChange (p : R ⊗[k] K) : ∃ U : Submodule k K, U.FG ∧ p ∈ U.baseChange R := by
  induction p using TensorProduct.inductionOn with
  | tmul r v => exact ⟨k ∙ v, Submodule.fg_span_singleton v, Submodule.tmul_mem_baseChange_of_mem r (Submodule.mem_span_singleton_self v)⟩
  | add x y a b =>
    obtain ⟨U, f, a⟩ := a; obtain ⟨V, g, b⟩ := b
    exact ⟨U ⊔ V, f.sup g, add_mem (Submodule.baseChange_mono R le_sup_left a) (Submodule.baseChange_mono R le_sup_right b)⟩

theorem mul_mem_baseChange (l : V * U ≤ V') (a : q ∈ V.baseChange R) (b : p ∈ U.baseChange R) : q * p ∈ V'.baseChange R := by
  refine baseChange_induction a (fun r v a => baseChange_induction b (fun s u b => ?_) (by simp +contextual [mul_add, add_mem])) (by simp +contextual [add_mul, add_mem])
  simpa using Submodule.tmul_mem_baseChange_of_mem (r * s) (l (Submodule.mul_mem_mul a b))

instance instFiniteSubtypeTensorProductMemSubmoduleBaseChange [Module.Finite k V] : Module.Finite R (V.baseChange R) := Module.Finite.range (V.subtype.baseChange R)

theorem realDim_baseChange [Module.Finite k V] : rdim R (V.baseChange R) = finrank k V := by
  refine (realModuleDim_congr ((LinearEquiv.ofInjective (V.subtype.baseChange R) (Flat.lTensor_preserves_injective_linearMap _ V.injective_subtype)).symm.trans
    ((finBasis k V).baseChange R).equivFun)).trans (by simp)

variable (K) in
def ev (i : R →ₒ[k] R') : R ⊗[k] K →ₐ[k] R' := Algebra.TensorProduct.lift i.alg (IsScalarTower.toAlgHom k K R') fun _ _ => (Algebra.commutes ..).symm

variable {i : R →ₒ[k] R'} {ρ : ℝ}

@[simp] theorem ev_tmul (r : R) (v : K) : ev K i (r ⊗ₜ v) = v • i r := (Algebra.commutes v (i r)).symm.trans (Algebra.smul_def ..).symm

variable (i) in
def Lead (p : R ⊗[k] K) (r : R) : Prop := ∃ v : K, ∀ a b z : R, ‖a * r * b + z‖ ≤ ‖i a * ev K i p * i b + v • i z‖

theorem Lead.le {r : R} (h : Lead i p r) : ‖r‖ ≤ ‖ev K i p‖ := h.elim fun _ h => by simpa using h 1 1 0

variable (h : Indep k i.toOpHom (.range (algebraMap K R')))
include h

theorem exists_lead [Module.Finite k V] (z : V ≠ ⊥) : ∃ V' < V, ∃ f : R ⊗[k] K →ₗ[R] R,
    ∀ p ∈ V.baseChange R, Lead i p (f p) ∧ (f p = 0 → p ∈ V'.baseChange R) := by
  let b := finBasis k V
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 z
  obtain ⟨a⟩ := b.index_nonempty
  obtain ⟨c, z, le⟩ := h (fun a => algebraMap K R' (b a)) (fun _ => ⟨_, rfl⟩) (ne_iff.2 ⟨a, by simp [b.ne_zero]⟩)
  obtain ⟨l, hl⟩ := LinearMap.exists_extend (b.constr k c)
  have lb a : l (b a) = c a := (LinearMap.congr_fun hl (b a)).trans (b.constr_basis ..)
  obtain ⟨a, z⟩ := ne_iff.1 z
  obtain ⟨v, m, one⟩ : ∃ v ∈ V, l v = 1 := ⟨(c a)⁻¹ • b a, V.smul_mem _ (b a).2, by simpa [lb] using inv_mul_cancel₀ z⟩
  let f : R ⊗[k] K →ₗ[R] R := (AlgebraTensorModule.rid k R R).toLinearMap ∘ₗ l.baseChange R
  have ft r u : f (r ⊗ₜ u) = l u • r := rfl
  have key p (m : p ∈ V.baseChange R) : ‖f p‖ ≤ ‖ev K i p‖ := by
    obtain ⟨x, rfl⟩ := m
    obtain ⟨r, rfl⟩ := (b.baseChange R).equivFun.symm.surjective x
    simpa [smul_tmul', ft, lb, ← Algebra.smul_def] using le r
  refine ⟨V ⊓ l.ker, inf_lt_left.2 fun q => by simpa [one] using q m, f, fun p hp => ⟨⟨v, fun a b z => ?_⟩, fun e => ?_⟩⟩
  · have : a ⊗ₜ 1 * p * b ⊗ₜ 1 ∈ V.baseChange R ∧ f (a ⊗ₜ 1 * p * b ⊗ₜ 1) = a * f p * b :=
      baseChange_induction hp (fun r u m => by simp [ft, Submodule.tmul_mem_baseChange_of_mem _ m]) (by simp +contextual [mul_add, add_mul, add_mem])
    simpa [this.2, ft, one] using key _ (add_mem this.1 (Submodule.tmul_mem_baseChange_of_mem z m))
  · suffices p - f p ⊗ₜ v ∈ (V ⊓ l.ker).baseChange R by simpa [e]
    refine baseChange_induction hp (fun r u hu => ?_) fun x y a b => by rw [map_add, add_tmul, add_sub_add_comm]; exact add_mem a b
    rw [ft, smul_tmul, ← tmul_sub]
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨sub_mem hu (V.smul_mem _ m), by simp [one]⟩

theorem realDim_le_of_leading_coeff [fin : Module.Finite k V] {W : Submodule R (R ⊗[k] K)} (l : W ≤ V.baseChange R) (b : ∀ p ∈ W, ∀ r, Lead i p r → ‖r‖ ≤ ρ) :
    rdim R W ≤ finrank k V * ρ := by
  induction hn : finrank k V using Nat.strong_induction_on generalizing V W with | _ n ih =>
  subst hn
  have pos : 0 ≤ ρ := by simpa using b 0 (zero_mem _) 0 ⟨1, by simp⟩
  obtain rfl | z := eq_or_ne V ⊥
  · obtain rfl : W = ⊥ := by simpa using l
    simp
  obtain ⟨V', lt, f, hf⟩ := exists_lead h z
  have := finDim_of_le l
  have := Submodule.finiteDimensional_of_le lt.le
  have lt := Submodule.finrank_lt_finrank_of_lt lt
  grw [← realModuleDim_inf_ker_add_map_eq W f, ih _ lt (V := V') (W := W ⊓ f.ker) (fun p m => (hf p (l m.1)).2 m.2) (fun p m => b p m.1) rfl,
    realDim_ideal_le (ρ := ρ) (by rintro _ ⟨p, m, rfl⟩; exact b p m _ (hf p (l m)).1), ← add_one_mul]
  gcongr; exact_mod_cast lt

theorem realDim_le_of_rank [Module.Finite k V] {W : Submodule R (R ⊗[k] K)} (l : W ≤ V.baseChange R) (b : ∀ p ∈ W, ‖ev K i p‖ ≤ ρ) :
    rdim R W ≤ finrank k V * ρ := realDim_le_of_leading_coeff h l fun p m _ r => r.le.trans (b p m)

variable (V) in
abbrev multiples (p : R ⊗[k] K) : Submodule R (R ⊗[k] K) := (V.baseChange R).map (.mulRight R p)

omit h [Algebra k R'] in
theorem multiples_le (l : V * U ≤ V') (m : p ∈ U.baseChange R) : multiples V p ≤ V'.baseChange R := by
  rintro _ ⟨q, a, rfl⟩; exact mul_mem_baseChange l a m

variable (V p) in
theorem le_realDim_multiples [Module.Finite k V] : finrank k V * ‖ev K i p‖ ≤ rdim R (multiples V p) := by
  have a := realModuleDim_inf_ker_add_map_eq (V.baseChange R) (.mulRight R p)
  have b := realDim_le_of_rank h (V := V) (ρ := 1 - ‖ev K i p‖) (W := _ ⊓ (LinearMap.mulRight R p).ker) inf_le_left fun q m => by
    have := rank_sylvester (ev K i q) (ev K i p)
    rw [← map_mul, show q * p = 0 from m.2] at this
    simp at this; linarith
  rw [realDim_baseChange] at a; linarith

theorem realDim_multiples_le [Module.Finite k V'] (l : V * U ≤ V') (m : p ∈ U.baseChange R) : rdim R (multiples V p) ≤ finrank k V' * ‖ev K i p‖ :=
  realDim_le_of_rank h (multiples_le l m) (by rintro _ ⟨q, -, rfl⟩; simpa using rank_mul_le_right ..)

theorem exists_lead_gt (l : ρ < ‖ev K i p‖) : ∃ q r, Lead i (q * p) r ∧ ρ < ‖r‖ := by
  by_contra! c
  have pos : 0 ≤ ρ := by simpa using c 0 0 ⟨1, by simp⟩
  obtain ⟨U, f, m⟩ := exists_baseChange p
  obtain ⟨V, V', _, _, le, lt⟩ := exists_folner f (sub_pos.2 l)
  have := (le_realDim_multiples V p h).trans (realDim_le_of_leading_coeff h (multiples_le le m) (by rintro _ ⟨q, -, rfl⟩; exact c q))
  have v : (0 : ℝ) < finrank k V := by nlinarith [(finrank k V').cast_nonneg (α := ℝ)]
  nlinarith [mul_pos (mul_pos v (sub_pos.2 l)) (sub_pos.2 (l.trans_le (rank_le_one _)))]

theorem rank_ev_le {E : Type} [OpField E] [Algebra k E] [Algebra K E] [IsScalarTower k K E] {j : R →ₒ[k] E}
    (h' : Indep k j.toOpHom (.range (algebraMap K E))) (p : R ⊗[k] K) : ‖ev K i p‖ ≤ ‖ev K j p‖ := by
  by_contra! l
  obtain ⟨U, f, m⟩ := exists_baseChange p
  obtain ⟨V, V', _, _, le, lt⟩ := exists_folner f (sub_pos.2 l)
  have := (le_realDim_multiples V p h).trans (realDim_multiples_le h' le m)
  have v : (0 : ℝ) < finrank k V := by nlinarith [(finrank k V').cast_nonneg (α := ℝ)]
  nlinarith [mul_pos (mul_pos v (sub_pos.2 l)) (sub_pos.2 (l.trans_le (rank_le_one _))), norm_nonneg (ev K j p)]

theorem exists_kill (p : R ⊗[k] K) {ε : ℝ} (pos : 0 < ε) : ∃ q, q * p = 0 ∧ 1 - ‖ev K i p‖ - ε < ‖ev K i q‖ := by
  by_contra! c
  obtain ⟨U, f, m⟩ := exists_baseChange p
  obtain ⟨V, V', _, _, le, lt⟩ := exists_folner f (half_pos pos)
  have a := realModuleDim_inf_ker_add_map_eq (V.baseChange R) (.mulRight R p)
  have b := realDim_le_of_rank h (V := V) (W := _ ⊓ (LinearMap.mulRight R p).ker) inf_le_left fun q m => c q m.2
  have d := realDim_multiples_le h le m
  have v : (0 : ℝ) < finrank k V := by nlinarith [(finrank k V').cast_nonneg (α := ℝ)]
  rw [realDim_baseChange] at a
  nlinarith [mul_nonneg (mul_pos v pos).le (sub_nonneg.2 (rank_le_one (ev K i p))), norm_nonneg (ev K i p), mul_pos v pos]

theorem exists_ore (p q : R ⊗[k] K) (l : ρ < ‖ev K i q‖) : ∃ q' p', q' * p = p' * q ∧ ρ < ‖ev K i q'‖ := by
  by_contra! c
  obtain ⟨U, f, m⟩ := exists_baseChange p
  obtain ⟨U', f', m'⟩ := exists_baseChange q
  obtain ⟨V, V', _, _, le, lt⟩ := exists_folner (f.sup f') (sub_pos.2 l)
  let π := (multiples V q).mkQ
  have a := realModuleDim_inf_ker_add_map_eq (V.baseChange R) (π ∘ₗ .mulRight R p)
  have b := realDim_le_of_rank h (V := V) (W := _ ⊓ (π ∘ₗ .mulRight R p).ker) inf_le_left fun x m =>
    let ⟨y, _, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 m.2; c x y e.symm
  have d := realModuleDim_inf_ker_add_map_eq (V'.baseChange R) π
  have e := realDim_le_of_injective _ (Submodule.inclusion_injective (Submodule.map_mono (f := π) (multiples_le le (Submodule.baseChange_mono R le_sup_left m))))
  rw [Submodule.ker_mkQ, inf_eq_right.2 (multiples_le le (Submodule.baseChange_mono R le_sup_right m')), realDim_baseChange] at d
  rw [realDim_baseChange, Submodule.map_comp] at a
  linarith [le_realDim_multiples V q h]

end GaussianCohomology.Extend
