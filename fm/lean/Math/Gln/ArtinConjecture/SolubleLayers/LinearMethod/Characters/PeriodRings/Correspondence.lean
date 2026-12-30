import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.PeriodRings.AnnulusMaps
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LubinTate.ArtinSchreierBlochKato
noncomputable section
namespace ArtinSoluble.L.CharacterCase.PeriodRingComparison
open PadicHodge.G P.DeRhamPeriods₂
open PadicHodge hiding io
open Blk hiding cp cob H
open PadicHodge.W (dD dD_injective sD_d sD_mul zB bT)
open PadicHodge.Z (ιp ιp_z ιp_i ιp_σ)
open BreuilKisin (iB)
open P (toPadicComplex₂)
open scoped TensorProduct
variable {p : ℕ} [hp : Fact p.Prime] {k : ℕ}

def fontaineMapCircle : Circ p →ₐ[ℂ_[p]] ℂ_[p] := (AnnulusFontaineMap.exists_algHom_eq_fontaineMap p ℂ_[p]).choose
theorem fontaineMapCircle_res (x : Per p ℂ_[p]) : fontaineMapCircle (res₀ x) = fontaineMap x := ((AnnulusFontaineMap.exists_algHom_eq_fontaineMap p ℂ_[p]).choose_spec.2.1 x).symm

def dr : BmaxPlusWithCoefficients p ℤ_[p] →+* BdR p := (dD p).comp ιp
theorem dr_apply_eq_dD (X) : dr X = dD p (ιp X) := rfl
theorem dr_iB_eq_ai (a : Ainf p) : dr (iB _ a) = ai a := congrArg (dD p) (ιp_i a)
theorem dr_tB_pow : dr (tB p ℤ_[p] ^ k) = tt p k := by rw [tt_nat, map_pow]; rfl

theorem exists_num (X : BmaxPlusWithCoefficients p ℤ_[p]) : ∃ (n : ℕ) (z : _), X * (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ n = mB p ℤ_[p] z := by
  simpa only [map_natCast] using IsLocalization.Away.surj (p : AmaxWithCoefficients p ℤ_[p]) X

theorem ld_dr_fontaineMap_ev (X : BmaxPlusWithCoefficients p ℤ_[p]) : HasLeadingTerm₂ 0 (dr X) (fontaineMapCircle (ev X)) := by
  suffices fontaineMapCircle (ev X) = thD p (ιp X) by rw [this]; exact leadingTerm_zero_dD _
  have c : ∀ c, Blk.cp p ℂ_[p] c = c := UniformSpace.Completion.ext' (isHom_scalarMap p ℂ_[p]).cont continuous_id cp_coe_eq_algebraMap
  have i : ∀ a, mB p _ (aM p _ (iR p _ a)) = iB ℤ_[p] a := fun _ => rfl
  have r : ∀ r, fontaineMapCircle (ev (mB p _ (aM p _ r))) = thD p (ιp (mB p _ (aM p _ r))) := (BreuilKisin.BoundedProjections.iR_padicInt_bijective₂ (BreuilKisin.fn p)).2.forall.2 fun a => by
    rw [i, eval_ainfMap, fontaineMapCircle_res, fontaineMap_inf_eq_theta, c, ← thetaBdR_ainfToBdRPlus, ← ιp_i]; rfl
  have x : thD p (ιp (mB p _ (aM p _ (xR p ℤ_[p])))) = 0 := (congrArg (thD p) (ιp_i (xi p))).trans (by rw [thetaBdR_ainfToBdRPlus, θ_xi]; rfl)
  obtain ⟨n, z, e⟩ := exists_num X
  obtain ⟨a, w, f⟩ := M_decP 1 z
  have f1 := congrArg (fun z => fontaineMapCircle (ev (mB p _ z))) f
  have f2 := congrArg (fun z => thD p (ιp (mB p _ z))) f
  simp only [map_mul, map_add, map_pow, map_natCast, ← e, r, x] at f1 f2
  exact mul_left_cancel₀ (pow_ne_zero (n + 1) p_ne) (by linear_combination f1 - f2)

theorem t_dvd_xi (p2 : p ≠ 2) : ev (tB p _) ∣ ev (iB _ (xi p)) := by
  have l : ‖(p : ℂ_[p])‖ < ‖algebraMap _ (Cfl p) (c0 (mu1 p))‖ := by
    obtain ⟨c, e⟩ := (BreuilKisin.CoefficientPeriodRings.associated_mu_one_pow_pFlat (p := p)).dvd
    refine lt_of_pow_lt_pow_left₀ (p - 1) (norm_nonneg _) ((pow_lt_self_of_lt_one₀ (norm_pos_iff.2 p_ne) norm_p (by have := hp.out.two_le; omega)).trans_le ?_)
    rw [← tiltNorm_pFlat₄, e, fl1.mul, ← norm_pow, ← map_pow, ← map_pow, norm_algebraMap_tilt]
    exact mul_le_of_le_one_right (norm_nonneg _) ((mem_padicComplexInt_iff_norm_le_one₃ _).1 (Subtype.prop _))
  have u : IsUnit (ev (iB _ (mu1 p))) := by
    obtain ⟨r, e⟩ := dvd_sub_tm_c0 (mu1 p)
    rw [eval_ainfMap, sub_eq_iff_eq_add'.1 e, map_add, inf_teichmuller₂]
    generalize algebraMap _ (Cfl p) (c0 (mu1 p)) = y at l
    have y0 := (norm_nonneg _).trans_lt l
    have b := norm_mon_le (J := .pure 0) y⁻¹ (-r) (norm_nonneg y⁻¹) (by simp [-NonemptyInterval.pure_zero])
    refine isUnit_of_dvd_unit ⟨res₀ (Per.tch _ y⁻¹), ?_⟩ (isUnit_one_sub_of_norm_lt_one (((norm_smul_le (p : ℂ_[p]) _).trans
      (mul_le_mul_of_nonneg_left b (norm_nonneg _))).trans_lt (by rwa [norm_inv, mul_inv_lt_iff₀ y0, one_mul])))
    have := congrArg (fun y => res₀ (Per.tch ℂ_[p] y)) (mul_inv_cancel₀ (norm_pos_iff.1 y0))
    simp only [Algebra.smul_def, map_mul, map_add, map_neg, map_one, map_natCast, res₀] at this ⊢
    linear_combination -this
  rw [← u.dvd_mul_left, ← map_mul, ← map_mul]
  exact map_dvd ev (t_mu.dvd.trans (map_dvd (iB ℤ_[p]) ((tm_sub_one_mul_xt (ep p)).symm.dvd.trans (mul_dvd_mul_left _ (associated_xt_xi untilt_epsilonRoot_pow_eq_one_and_ne_one.1 untilt_epsilonRoot_pow_eq_one_and_ne_one.2).dvd))))

theorem ev_dvd (p2 : p ≠ 2) {X} (h : dr X ∈ Fil p k) : ev (tB p _) ^ k ∣ ev X := by
  obtain ⟨n, z, e⟩ := exists_num X
  obtain ⟨_, y, h, -⟩ := h
  have d : ιp (iB _ (xi p)) ^ k ∣ ιp (mB p _ z) := (pow_dvd_pow_of_dvd ((ιp_i _).dvd.trans PadicHodge.Z.associated_tBdRPlus_xi.symm.dvd) k).trans
    (dvd_trans ⟨y, dD_injective (by rw [← dr_apply_eq_dD, h, tt_nat, map_mul, map_pow])⟩ (map_dvd ιp ⟨_, e.symm⟩))
  have d := map_dvd PadicHodge.Z.eD d
  simp only [map_pow, ιp, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.apply_symm_apply] at d
  have d := (xiD_pow_dvd_io_mB_iff _ k z).1 ((pow_dvd_pow_of_dvd (Eq.dvd (by symm; first | exact io_r _ _ | exact io_rB_eq_rD _ _ | exact io_rD _ _)) k).trans d)
  refine (pow_dvd_pow_of_dvd (t_dvd_xi p2) k).trans ((map_pow ev _ k).symm.dvd.trans (map_dvd ev ?_))
  rw [← (isUnit_p_bmaxPlusWithCoefficients.pow n).dvd_mul_right, e, show iB _ (xi p) = mB p _ ((p : AmaxWithCoefficients p ℤ_[p]) * TM p ℤ_[p]) by rw [p_mul_TM_eq_aM_xR]; rfl, map_mul, map_natCast, mul_pow,
    (isUnit_p_bmaxPlusWithCoefficients.pow k).mul_left_dvd, ← map_pow]
  exact map_dvd _ d

theorem exists_frobenius_eigen_dr_eq_tt_mul {x} (m : x ∈ be p) (h : x ∈ Fil p (-k)) : ∃ X, (mφ p ℤ_[p]).B X = (p : BmaxPlusWithCoefficients p ℤ_[p]) ^ k * X ∧ dr X = tt p k * x := by
  obtain ⟨X, e⟩ : ∃ X, dr X = tt p k * x := by
    obtain ⟨q, h⟩ := exists_Be_lift_sub_mul_mem_Fil_zero h
    obtain ⟨z, a, b⟩ := h 1
    obtain ⟨c, e⟩ := exists_qq_eq_of_mem_Be_inter_Fil_zero (sub_mem a m) (by rwa [map_one, mul_one] at b)
    have Q : ∀ q : ℚ_[p], dr (PadicHodge.Z.padicToBmaxPlus q) = qq q := fun q => by rw [dr_apply_eq_dD, PadicHodge.Z.ιp_q, ← algClosureToBdRPlus_padic]; rfl
    refine ⟨PadicHodge.Z.padicToBmaxPlus q * mB p _ z - PadicHodge.Z.padicToBmaxPlus c * tB p _ ^ k, ?_⟩
    rw [map_sub, map_mul, map_mul, Q, Q, dr_tB_pow, e, ← dr_apply_eq_dD]
    linear_combination -(qq q * dr (mB p _ z)) * tt_neg (p := p) k
  obtain ⟨κ, -, k1, k2⟩ := C.Rec.Leg.BlochKato.exists_max (p := p)
  obtain ⟨b, f, rfl⟩ := (k2 x).1 m
  have j : Function.Injective (κ ∘ bT p ℤ_[p]) := fun a b h => PadicHodge.Z.ιp_inj (dD_injective (by rwa [← k1, ← k1]))
  have i : Function.Injective κ := (IsLocalization.injective_iff_map_algebraMap_eq (.powers (tB p ℤ_[p])) κ.toRingHom).2
    fun a b => ⟨congrArg _, fun h => congrArg _ (j h)⟩
  have g : bT p _ X = bT p _ (tB p _ ^ k) * b := i (by rw [map_mul, k1, k1, ← dr_apply_eq_dD, ← dr_apply_eq_dD, dr_tB_pow, e])
  have c : ∀ Y, bT p _ ((mφ p ℤ_[p]).B Y) = PadicHodge.Z.φT (bT p _ Y) := fun Y => (PadicHodge.Z.φT_b Y).symm
  refine ⟨X, j.of_comp ?_, e⟩
  rw [c, map_mul, g, map_mul, f, ← c, map_pow, t_phi, mul_pow, map_mul, mul_assoc]

theorem flat {M : Type} [AddCommGroup M] [Module ℤ_[p] M] (f : M →ₗ[ℤ_[p]] BdR p) (N : Submodule ℤ_[p] (BdR p)) {x : Qp p ⊗[ℤ_[p]] M}
    (h : f.lTensor _ x ∈ spn (N : Set (BdR p))) : ∃ (n : ℕ) (a : Fin n → Qp p) (m : Fin n → M), (∀ i, f (m i) ∈ N) ∧ x = ∑ i, a i ⊗ₜ m i := by
  have : Module.Flat ℤ_[p] (Qp p) := have := IsLocalization.flat ℚ_[p] (nonZeroDivisors ℤ_[p]); .trans _ ℚ_[p] _
  obtain ⟨n, a, b, m, e⟩ := mem_spn_iff_exists_sum_tmul.1 h
  obtain ⟨y, rfl⟩ := (Module.Flat.lTensor_exact (Qp p) (N.mkQ ∘ₗ f).exact_subtype_ker_map x).1
    (by rw [LinearMap.lTensor_comp_apply, e]; simp [(Submodule.Quotient.mk_eq_zero N).2 (m _)])
  obtain ⟨n, a, m, rfl⟩ := TensorProduct.exists_sum_tmul_eq y
  exact ⟨n, a, fun i => m i, fun i => (Submodule.Quotient.mk_eq_zero N).1 (m i).2, by simp⟩

variable (p) in
def plus : Submodule ℤ_[p] (BdR p) := { Fil p 0 with smul_mem' := fun a x h => by rw [Algebra.smul_def, ← al_algebraMap_padicInt]; exact fil_smul _ h }

theorem plus_eq : (plus p : Set (BdR p)) = P.Bplus p := Set.ext fun _ => mem_Bplus.symm
theorem of_plus {n x} (h : tt p n * x ∈ plus p) : x ∈ Fil p (-n) := by
  simpa only [← mul_assoc, tt_neg, one_mul, add_zero] using fil_mul (leadingTerm_tt_one (-n)).mem (m := 0) h

inductive Cor : (Γ p → BdR p) → Circ p → Prop
  | pure (a X) : Cor (fun t => al a * σD t (dr X)) (toPadicComplex₂ a • ev X)
  | add {f g x y} : Cor f x → Cor g y → Cor (fun t => f t + g t) (x + y)

namespace Cor
variable {f g : Γ p → BdR p} {x y : Circ p}

theorem congr (h : Cor f x) (e : ∀ t, f t = g t) (e' : x = y) : Cor g y := by rwa [← funext e, ← e']

theorem mul (h : Cor f x) (k : Cor g y) : Cor (fun t => f t * g t) (x * y) := by
  induction h with
  | add _ _ a b => simpa only [add_mul] using a.add b
  | pure a X => induction k with
    | add _ _ a b => simpa only [mul_add] using a.add b
    | pure b Y => exact (pure (a * b) (X * Y)).congr (fun t => by simp only [map_mul]; ring) (by simp only [map_mul, smul_mul_smul_comm])

theorem smul (h : Cor f x) (a) : Cor (fun t => al a * f t) (toPadicComplex₂ a • x) := by
  simpa only [map_one, mul_one, smul_one_mul] using (pure a 1).mul h

theorem ld (h : Cor f x) : HasLeadingTerm₂ 0 (f 1) (fontaineMapCircle x) := by
  induction h with
  | add _ _ a b => rw [map_add]; exact a.add b
  | pure a X => simpa only [σD_one, map_smul, smul_eq_mul] using (ld_dr_fontaineMap_ev X).smul a

theorem mem (h : Cor f x) (N : Submodule ℤ_[p] (BdR p)) (c) (a : ∀ X, c * dr X ∈ N → y ∣ ev X)
    (b : ∀ Z, (∀ t, cp t Z = σD t c * f t) → Z ∈ spn (N : Set (BdR p))) : y ∣ x := by
  let _ := (zB p ℤ_[p]).toAlgebra
  obtain ⟨j, hj⟩ : ∃ j : BmaxPlusWithCoefficients p ℤ_[p] →ₗ[ℤ_[p]] BdR p, ∀ X, j X = c * dr X :=
    ⟨.mulLeft _ c ∘ₗ AlgHom.toLinearMap ⟨dr, fun a => (congrArg (dD p) (ιp_z a)).trans (al_algebraMap_padicInt a)⟩, fun _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Qp p ⊗[ℤ_[p]] BmaxPlusWithCoefficients p ℤ_[p] →+ Circ p, ∀ a X, E (a ⊗ₜ X) = toPadicComplex₂ a • ev X :=
    ⟨TensorProduct.liftAddHom (((smulAddHom ℂ_[p] (Circ p)).comp toPadicComplex₂.toAddMonoidHom).compl₂ ev.toAddMonoidHom) fun r a X => by
      change toPadicComplex₂ (r • a) • ev X = toPadicComplex₂ a • ev (iB _ (algebraMap _ _ r) * X)
      rw [map_mul, eval_ainfMap, res_inf_algebraMap, ← Algebra.smul_def, smul_smul, Algebra.smul_def r, map_mul, mul_comm]; rfl, fun _ _ => rfl⟩
  obtain ⟨X, e, rfl⟩ : ∃ X, (∀ t, cp t (j.lTensor _ X) = σD t c * f t) ∧ E X = x := by
    clear b
    induction h with
    | pure a X => exact ⟨_, fun t => by rw [LinearMap.lTensor_tmul, component_tmul, hj, map_mul, mul_left_comm], hE a X⟩
    | add _ _ a b =>
      obtain ⟨X, a, rfl⟩ := a
      obtain ⟨Y, b, rfl⟩ := b
      exact ⟨X + Y, fun t => by rw [map_add, map_add, a, b, mul_add], map_add ..⟩
  obtain ⟨n, r, m, k, rfl⟩ := flat j N (b _ e)
  simp only [map_sum, hE]
  exact Finset.dvd_sum fun i _ => dvd_smul_of_dvd _ (a _ (hj _ ▸ k i))

theorem eq (h : Cor f x) (k : Cor g y) (e : ∀ t, f t = g t) : x = y := by
  have := (h.add (k.smul (-1))).mem (y := 0) ⊥ 1
    (fun X m => by rw [(map_eq_zero_iff dr (dD_injective.comp PadicHodge.Z.ιp_inj)).1 ((one_mul _).symm.trans m), map_zero])
    fun Z m => mem_of_eq (zero_mem _) (component_ext fun t => by simp [m, e])
  rwa [zero_dvd_iff, map_neg, map_one, neg_one_smul, add_neg_eq_zero] at this

theorem dvd (h : Cor f x) (p2 : p ≠ 2) (m : ∀ t, f t ∈ Fil p k) : ev (tB p _) ^ k ∣ x :=
  h.mem (plus p) (tt p (-k)) (fun X m => ev_dvd p2 (fil_le (of_plus m) (neg_neg _).ge)) fun Z e => by
    rw [plus_eq, mem_plus]; exact fun t => mem_of_eq (fil_le (fil_mul (fil_σ t (leadingTerm_tt_one (-k)).mem) (m t)) (by omega)) (e t)

theorem near (h : Cor f x) (p2 : p ≠ 2) {u v : Qp p} (ne : u ≠ v) (m0 : ∀ t, f t ∈ Fil p 0) (m : ∀ t : Γ p, t u ≠ v → f t ∈ Fil p k) :
    ∃ y, fontaineMapCircle y ≠ 0 ∧ ev (tB p _) ^ k ∣ x * y := by
  obtain ⟨n, l⟩ := (((lim_p (p := p)).mul_const ‖toPadicComplex₂ u‖).eventually_le_const (u := 1) (by simp)).exists
  obtain ⟨r, e⟩ := θ_surj (p := p) ⟨toPadicComplex₂ ((p : Qp p) ^ n * u), (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [map_mul, map_pow, map_natCast, norm_mul, norm_pow])⟩
  obtain ⟨g, y, c, ld⟩ : ∃ g y, Cor g y ∧ ∀ t : Γ p, HasLeadingTerm₂ 0 (g t) (toPadicComplex₂ ((p : Qp p) ^ n * (t u - v))) := by
    refine ⟨_, _, (pure 1 (iB _ r)).add (pure (-((p : Qp p) ^ n * v)) 1), fun t => ?_⟩
    have := ((Ld_zero_ai_theta r).σ t).add (leadingTerm_zero_al (-((p : Qp p) ^ n * v)))
    rw [e, P.galois_toCp_comm, zpow_zero, map_one, one_mul, ← map_add, map_mul t, map_pow, map_natCast, ← sub_eq_add_neg, ← mul_sub, ← dr_iB_eq_ai] at this
    simpa only [map_one, one_mul, mul_one] using this
  have pw : ∀ j : ℕ, Cor (fun t => f t * g t ^ j) (x * y ^ j) := Nat.rec (by simpa using h) fun j a => by simpa only [pow_succ, mul_assoc] using a.mul c
  have fp : ∀ {x n}, x ∈ Fil p n → ∀ j : ℕ, x ^ j ∈ Fil p (n * j) := fun h => Nat.rec (by simpa using (leadingTerm_tt_one (p := p) 0).mem) fun j a => by
    simpa [pow_succ, mul_add] using fil_mul a h
  refine ⟨_, ?_, (pw k).dvd p2 fun t => ?_⟩
  · rw [map_pow, c.ld.unique (ld 1)]; exact pow_ne_zero _ ((map_ne_zero _).2 (by simp [hp.out.ne_zero, sub_eq_zero, ne]))
  by_cases z : t u = v
  · exact fil_le (fil_mul (m0 t) (fp ((fil_succ (n := 0)).2 (by simpa [z] using ld t)) k)) (by omega)
  · exact fil_le (fil_mul (m t z) (fp (ld t).mem k)) (by omega)

end Cor

def nw (w : Weil p) : Qp p := (p : Qp p) ^ deg w * epsL (gal w)

theorem nw_ne_zero (w : Weil p) : nw w ≠ 0 := mul_ne_zero (zpow_ne_zero _ (mod_cast hp.out.ne_zero)) (Units.ne_zero _)

variable (p) in
theorem exists_t : ∃ T : Per p ℂ_[p], res₀ T = ev (tB p _) ∧ ∀ w : Weil p, w • T = toPadicComplex₂ (nw w) • T := by
  obtain ⟨T, h⟩ := exists_global (k := 1) (X := tB p _) (by rw [pow_one, t_phi])
  have e : ∀ w : Weil p, res₀ (w • T) = toPadicComplex₂ (nw w) • ev (tB p _) := fun w => by
    rw [h, PadicHodge.W.σ_t, map_mul, show ev (zB p _ (chi (gal w))) = _ from (eval_ainfMap _).trans (res_inf_algebraMap _), ← Algebra.smul_def, smul_smul, nw, map_mul,
      map_zpow₀, map_natCast, pow_one]; rfl
  have o : res₀ T = ev (tB p _) := by simpa [nw, cyclotomicCharacter_map_one] using e 1
  exact ⟨T, o, fun w => Per.res_injective (.pure 0) (by rw [e, map_smul, o])⟩

theorem transfer {b} (m : b ∈ ee p) (h : ∀ t, cp t b ∈ Fil p (-k)) :
    ∃ x : Per p ℂ_[p], ∀ w : Weil p, Cor (fun t => al (nw w ^ k) * (σD t (tt p k) * cp (t * gal w) b)) (res₀ (w • x)) := by
  obtain ⟨n, a, c, f, rfl⟩ : ∃ (n : ℕ) (a : Fin n → Qp p) (c : Fin n → be p), (∀ i, tt p k * c i ∈ plus p) ∧ b = ∑ i, a i ⊗ₜ (c i).1 := by
    obtain ⟨n, a, c, mc, rfl⟩ := mem_spn_iff_exists_sum_tmul.1 (mem_ee_iff_mem_span_frobeniusInvariants.1 m)
    obtain ⟨n', a', c', f, e⟩ := flat (.mulLeft _ (tt p k) ∘ₗ (be p).val.toLinearMap) (plus p) (x := ∑ i, a i ⊗ₜ ⟨c i, show c i ∈ be p from mc i⟩) (by
      rw [plus_eq, mem_plus]
      refine fun t => mem_of_eq (fil_le (fil_mul (fil_σ t (leadingTerm_tt_one k).mem) (h t)) (by omega)) ?_
      simp [Finset.mul_sum, mul_left_comm])
    exact ⟨n', a', c', f, by simpa using congrArg ((be p).val.toLinearMap.lTensor _) e⟩
  choose X e1 e2 using fun i => exists_frobenius_eigen_dr_eq_tt_mul (c i).2 (of_plus (f i))
  choose x hx using fun i => exists_global (e1 i)
  refine ⟨∑ i, toPadicComplex₂ (a i) • x i, fun w => ?_⟩
  simp only [Finset.smul_sum, map_sum, Finset.mul_sum]
  induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
  | empty => simpa using Cor.pure (p := p) 0 0
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    refine .add ((Cor.pure (a i * ((p : Qp p) ^ deg w) ^ k) ((mσ _ (gal w)).B (X i))).congr (fun t => ?_) ?_) ih
    · rw [dr_apply_eq_dD, ιp_σ, ← sD_d, ← sD_mul, ← dr_apply_eq_dD, e2, component_tmul]
      simp only [map_mul, σ_tt, nw, zpow_natCast, map_pow, cyclotomicCharacter_map_mul, Units.val_mul]; ring
    · rw [smul_comm w, map_smul, hx, smul_smul, map_mul, map_pow, map_zpow₀, map_natCast, ← zpow_natCast, zpow_comm, zpow_natCast]

end ArtinSoluble.L.CharacterCase.PeriodRingComparison
