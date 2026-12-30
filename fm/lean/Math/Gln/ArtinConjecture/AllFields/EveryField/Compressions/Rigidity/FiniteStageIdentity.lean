import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.FaceComparison
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.RestrictionSplitting
import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Rigidity.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Kunneth.FiniteStageFaces
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ZetaOperator
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLiftBoundary
noncomputable section
open scoped Classical TensorProduct
namespace ArtinAllFields.EF.Rat.CompressionRigidity
open Ch _root_.ArtinAllFields.Cx Sh
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} {S : Set (Pl K)}
open Function
open ArtinAllFields.Zeta (inc mass)
open Op.DualOperator (IsCoeffTwist tf ep empty_supp isHom_lin)
variable {A W : Type} [CommRing A] [Algebra ℤ_[p] A] [AddCommGroup W] [Module A W] {π π₀ : Submodule A (GA K n → W)} (φ : R →+* A) {𝒜 𝒜' : Set (Pos K)}

theorem lin_inc (T : Oper n A X S) (a : X.IsSupp S 𝒜) (a' : X.IsSupp S 𝒜') (le : (X.sys (coef S (cong p K n) π) 𝒜).null ≤ (X.sys (coef S (cong p K n) π) 𝒜').null) (x) :
    inc _ _ (T.lin π 𝒜 x) = T.lin π 𝒜' (inc _ _ x) := by
  have c : IsChange .id (X.sys (coef S (cong p K n) π) 𝒜) (X.sys (coef S (cong p K n) π) 𝒜') := ⟨rfl, fun _ _ => rfl, fun _ _ => id, fun s _ z => le s z⟩
  have := PatchedKunneth.Row.lin_change T a a' c x
  rw [PatchedKunneth.Row.push_self, ← PatchedKunneth.Row.map_eq_change c] at this
  exact this.symm

variable (π) in
def onLow : Oper n R X S →+* Module.End A (Face.low X S π).Ch :=
  (Pi.evalRingHom _ (⟨W, π, ∅, empty_supp⟩ : X.Coef n A S)).comp (Oper.ch.toRingHom.comp (Oper.pushHom φ le_rfl))

theorem onLow_eq (T : Oper n R X S) : (T.push φ S).lin π ∅ = onLow π φ T := Op.DualOperator.lin_eq _ empty_supp

theorem onLow_smul (r : R) (T : Oper n R X S) : onLow π φ (r • T) = φ r • onLow π φ T := by
  rw [Algebra.smul_def, RingHom.map_mul, ← onLow_eq, Oper.push_algebraMap φ le_rfl, Op.DualOperator.lin_eq _ empty_supp, AlgHom.commutes]; rfl

theorem Conv.push {ι : Type} {𝔉 : Filter ι} {P} {G : Oper n R X S} (h : Conv 𝔉 P G) : Conv 𝔉 (fun t => (P t).push φ S) (G.push φ S) := fun C' => by
  obtain ⟨C, w, r⟩ := ExactFreeChains.exists_res φ le_rfl C'
  exact r.bijective.2.forall.2 fun x => (h C x).mono fun t e => by rw [Oper.ov_ch_push_ch φ le_rfl _ C C' w r.isChange, Oper.ov_ch_push_ch φ le_rfl _ C C' w r.isChange, e]

open ArtinAllFields.Zeta.RankOneChains in
theorem IsSc.push (lev : IsLev p S) (nil : IsNilpotent (p : R)) {T : Oper 1 R X S} {r} (h : IsSc T r) : IsSc (T.push φ S) (φ r) := by
  have o : Ok p S (1 : (Af K)ˣ →* Rˣ) := ⟨lev, nil, fun _ => .const (1 : Rˣ)⟩
  have o' : Ok p S (1 : (Af K)ˣ →* Aˣ) := ⟨lev, by simpa using nil.map φ, fun _ => .const (1 : Aˣ)⟩
  have g := chg_gen (χ' := 1) (φ := φ) X o fun _ => φ.map_one
  have m : ∀ y, mass A X S (chg X S 1 φ 1 y) = φ (mass R X S y) := gen_ind X o (fun a c s => by
    rw [LinearMap.map_smulₛₗ (chg X S 1 φ 1), g, LinearMap.map_smul, LinearMap.map_smul, mass_gen X o, mass_gen X o']
    split_ifs <;> simp) fun x y a b => by simp only [map_add, a, b]
  have e := PatchedKunneth.Row.lin_change T (𝒜 := .univ) (𝒜' := .univ) (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (π := unit R X S R) (π' := unit A X S A)
    (Face.isChange_sys φ.toSemilinearMap (fun f k => mem_unit.2 fun t a => congrArg φ (mem_unit.1 k t a)) _)
  refine gen_ind X o' (fun a c s => ?_) fun x y a b => by rw [LinearMap.map_add, LinearMap.map_add, LinearMap.map_add, a, b, mul_add]
  rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul, ← g, e, m, m, h, φ.map_mul, mul_smul_comm]

section
variable [NeZero n] {c : Ker n n K A} {la la' : (Af K)ˣ → A} (z : X.IsStdZ S c la) {χ : (Af K)ˣ →* Aˣ} (k : IsClassFn S χ)
include z

theorem lin_zeta (a : X.IsSupp S 𝒜) : (Oper.zeta X S S c la).lin π 𝒜 = X.zeta S c la _ := by rw [Op.DualOperator.lin_eq _ a, Oper.chainMap_zeta_of_isStd z le_rfl]

include k
theorem twistBy_zeta (e : ∀ a, la' a = la a * χ a) : Oper.twistBy χ (Oper.zeta X S S c la') = Oper.zeta X S S c la :=
  Oper.twistBy_eq fun C => ⟨_, Op.DualOperator.tw_tsub X C.π k, fun x => by
    have k' : IsClassFn S ((Units.coeHom A).comp χ) := ⟨k.1.comp Units.val, fun _ _ => congrArg Units.val (k.2 _ _), fun _ _ m => congrArg Units.val (k.3 _ _ m)⟩
    obtain rfl : la' = la * (Units.coeHom A).comp χ := funext e
    rw [Oper.chainMap_zeta_of_isStd z le_rfl, Oper.chainMap_zeta_of_isStd (Side.isStdZ z.lev z.nil z.ker ⟨z.cls.1.mul k'.1, fun _ _ => congrArg₂ (· * ·) (z.cls.2 _ _) (k'.2 _ _),
      fun _ _ m => congrArg₂ (· * ·) (z.cls.3 _ _ m) (k'.3 _ _ m)⟩) le_rfl]
    exact (LinearMap.congr_fun (Side.zeta_twist z (ExactFreeChains.isOrd le_rfl z.lev (Op.DualOperator.tc χ C)) (ExactFreeChains.isOrd le_rfl z.lev C) k' ((Op.DualOperator.tw_tsub X C.π k).sys _)) x).symm⟩
end

variable (X S) in
def zetaEpsPow [NeZero n] (c : Ker n n K R) (k : ℕ) : Oper n R X S := Oper.zeta X S S c fun a => (eps p .univ R a).val ^ k

theorem std_eps [NeZero n] {c : Ker n n K R} (lev : IsLev p S) (nil : IsNilpotent (p : R)) (h : X.IsKernel c) (j : ℕ) : X.IsStdZ S c fun a => (eps p .univ R a).val ^ j := by
  have k := Op.DualOperator.isClassFn_epsPow X lev nil j
  have : IsClassFn S fun a => (ep p K R j a).val := ⟨k.1.comp Units.val, fun _ _ => congrArg Units.val (k.2 _ _), fun _ _ m => congrArg Units.val (k.3 _ _ m)⟩
  exact Side.isStdZ lev nil h (by simpa [Op.DualOperator.ep_apply_eq_eps_pow] using this)

variable (X S π) in
abbrev into (b) := X.endIn S b π 1 ⟨∅, ∅⟩ (X.high S π 1 ⟨∅, ∅⟩ .univ)

variable (X S π π₀) in
def untwistChains : (hyp X S π).low.Ch →ₗ[A] (Face.low X S π₀).Ch := (Face.low X S π).map _ id (tf X (ep p K A 1)) ∘ₗ inc _ _

theorem inc_ctr_tensor_map_eq_smul (f : (Face.low X S π).Ch →ₗ[A] (Face.low X S π₀).Ch) {g : Module.End A (Face.low X S (unit A X S A)).Ch} {r}
    (e : ∀ y, mass A X S (inc _ _ (g y)) = r * mass A X S (inc _ _ y)) (z) :
    inc _ (Face.low X S π₀) (ctr X S π₀ (TensorProduct.map f g z)) = r • f (inc _ _ (ctr X S π z)) := by
  induction z with
  | zero => simp only [LinearMap.map_zero, smul_zero]
  | add _ _ a b => simp only [LinearMap.map_add, smul_add, a, b]
  | tmul x y => simp only [TensorProduct.map_tmul, ctr_tmul_eq_mass_smul, e, LinearMap.map_smul, mul_smul, inc_inc (low_eq X S π), inc_inc (low_eq X S π₀)]

section
variable (h : (hyp X S π).Ok 1) (t : IsCoeffTwist X S (ep p K A 1) π π₀)

include t in
theorem isHom_untw : IsHom 0 (untwistChains X S π π₀) := ((t.sys ∅).isHom X.valid_sys X.valid_sys).comp (hom_inc (low_eq X S π).symm X.valid_sys)

include h
theorem res_into (b) : inc _ ((hyp X S π).high 1 {b}) ∘ₗ into X S π b = inc _ _ :=
  (h.map_endIn End.isMap_high End.isMap_high (isMap_res _)).trans <| by
    rw [← h.map_endIn (End.isMap_ends (E := {b})) End.isMap_high ⟨fun _ _ => rfl, fun _ _ => ⟨fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ _ _ _ => rfl,
      fun _ _ _ => And.left, fun _ _ _ _ z => by rwa [List.map_id]⟩, h.endIn_self]; rfl

theorem exists_onEnd (T : Oper (n + 1) A X S) (b) : ∃ F : Module.End A ((hyp X S π).edge 1 b).Ch, IsHom 0 F ∧
    (∀ x, into X S π b (F x) = T.lin _ _ (into X S π b x)) ∧ inc _ ((hyp X S π).high 1 {b}) ∘ₗ F = T.lin _ _ ∘ₗ inc _ _ := by
  obtain ⟨hj, inj, ex⟩ := h.exact_end b
  have e (E) := lin_inc (π := X.ind S π 1) (𝒜 := X.allow S (step n ⟨∅, ∅⟩ .univ)) (𝒜' := X.allow S (step n ⟨∅, ∅⟩ E)) T (X.isSupp_allow h.lev) (X.isSupp_allow h.lev)
    fun _ _ z a m => z a (End.support_step_mono (Set.subset_univ E) m)
  obtain ⟨F, hF, k⟩ := exists_factor (g := 0) X.valid_rel.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ hj inj (u := T.lin _ _ ∘ₗ into X S π b) ((isHom_lin T (X.isSupp_allow h.lev)).comp hj)
    fun x => (ex _).1 ((e _ _).trans ((congrArg _ (ex.apply_apply_eq_zero x)).trans (LinearMap.map_zero _)))
  refine ⟨F, hF, k, LinearMap.ext fun x => ?_⟩
  simp only [← res_into h, LinearMap.comp_apply]
  exact (congrArg _ (k x)).trans (e _ _)

include t
set_option maxHeartbeats 600000 in
theorem Lifts.mem (nil : IsNilpotent (p : R)) {ω} {G : Bool → Oper n R X S} (l : Lifts ω G) (cen : HasCen X S π₀ (Prod.map id φ '' centralCharacterGraph p ω)) :
    (fun b => onLow π₀ φ (G b)) ∈ pairs (deg K * n : ℕ) (into X S π) (untwistChains X S π π₀ ∘ₗ (hyp X S π).aug ·) := by
  obtain ⟨T, l⟩ := l
  refine ⟨(T.push φ S).lin _ _, isHom_lin _ (X.isSupp_allow h.lev), fun b => ?_⟩
  obtain ⟨F, hF, e, k⟩ := exists_onEnd h (T.push φ S) b
  obtain ⟨s, r, bd, sc, cv⟩ := l b
  have hG : IsHom 0 (onLow π₀ φ (G b)) := by rw [← onLow_eq]; exact isHom_lin _ empty_supp
  refine ⟨F, hF, hG, e, same (ends_eq h b) (high_eq h {b}) (lin_inc (T.push φ S) (X.isSupp_allow h.lev) (X.isSupp_allow h.lev) (congrArg Sys.null (high_eq h {b})).le) hF k
    fun F hF k => (aug_of_face h (isHom_untw t) hF hG rfl ?_).cast (by rw [mul_one])⟩
  obtain ⟨B, H, ev⟩ := bd A W W A φ _ _ _ π₀ π _ (tf X (ep p K A 1)) (isStep h) (Face.isProd_left π h.toIsChar) (.left π h.toIsChar) (Op.DualOperator.tf_ep_natCast_eq 1)
    (Equiv.bijOn ⟨_, _, Op.DualOperator.twistFun_inv_twistFun, Op.DualOperator.tf_tf_inv_cancel⟩ t.2) cen (by rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩ f m a; simpa using mem_unit.1 m _ a) F k
  have key (z) : inc _ (Face.low X S π₀) (ctr X S π₀ (B z)) = onLow π₀ φ (G b) (inc _ _ (ctr X S π₀ z)) := by
    obtain ⟨M, x, y : onLow π₀ φ _ _ = onLow π₀ φ _ _⟩ :=
      ((Filter.eventually_map.1 (ev z)).and (cv.push φ ⟨W, π₀, ∅, empty_supp⟩ (inc _ (Face.low X S π₀) (ctr X S π₀ z)))).exists
    rw [← x, ← y, LinearMap.sum_apply, map_sum, map_sum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a m => ?_
    rw [onLow_smul, ← onLow_eq, LinearMap.smul_apply]
    exact inc_ctr_tensor_map_eq_smul _ (fun y => (congrArg _ (lin_inc (𝒜' := .univ) _ empty_supp (fun _ _ _ _ => trivial) (congrArg Sys.null (one_eq A X S)).le y)).trans
      ((sc M a (Finset.mem_range.1 m)).push φ h.lev nil _)) z
  have h₀ : (hyp X S π₀).Ok 1 := ⟨h.1, h.pos, h.proper, .inr rfl⟩
  have H₁ := H.left (g := ctr X S π₀) (isHom_ctr h₀)
  have H₂ := H₁.left (hom_inc (low_eq X S π₀).symm X.valid_sys)
  rw [add_zero, add_zero] at H₂
  refine H₂.congr fun x => ?_
  simp only [comp_apply, LinearMap.comp_apply, key, LinearMap.rTensor, untwistChains, inc_ctr_tensor_map_eq_smul (g := .id) (r := 1) ((Face.low X S π).map (Face.low X S π₀) id _) fun _ => (one_mul _).symm, one_smul]

theorem untw_comp_zeta_comm [NeZero n] (κ : X.KroneckerData A) (b : Bool) : (zetaEpsPow X S (Zeta.kernel κ n n) b.toNat).lin π₀ ∅ ∘ₗ untwistChains X S π π₀ =
    untwistChains X S π π₀ ∘ₗ X.zeta S (Zeta.kernel κ n n) (fun x => if b then 1 else (eps p .univ A x⁻¹ : A)) (hyp X S π).low := LinearMap.ext fun x => by
  have z := Side.isStdZ h.lev h.nil (Zeta.isKernel κ n n) (Zeta.Edge.isClassFn_end h b)
  simp only [untwistChains, LinearMap.comp_apply]
  rw [← Op.DualOperator.lin_twist _ empty_supp t, zetaEpsPow, twistBy_zeta z t.cls fun a => by cases b <;> simp [Op.DualOperator.ep_apply_eq_eps_pow],
    ← lin_inc _ (X.isSupp_allow h.lev) empty_supp (congrArg Sys.null (low_eq X S π)).ge, lin_zeta z (X.isSupp_allow h.lev)]
end

set_option maxHeartbeats 600000 in
theorem factors [NeZero n] (lev : IsLev p S) (nil : IsNilpotent (p : R)) (κ₀ : X.KroneckerData R) {c : ℕ}
    (eis : ∀ (A : Type) [CommRing A] [Algebra ℤ_[p] A], (R →+* A) → ∀ (κ : X.KroneckerData A) (H : Zeta.Hyp n A X S), H.Ok 1 → H.𝓘.all = ∅ → ∃ e : H.low.Ch →ₗ[A] (H.edge 1 false).Ch,
      IsHom (deg K * n : ℕ) e ∧ Htpy A (deg K * n : ℕ) (inc _ (H.high 1 {false}) ∘ₗ e) 0 ∧ Htpy A 0 (H.aug false ∘ₗ e) ⇑((p : A) ^ c • X.zeta S (Zeta.kernel κ n n) 1 H.low))
    (𝒢 : Set (Bool → Oper n R X S)) (ω) (l : ∀ G ∈ 𝒢, Lifts ω G) : let Z := zetaEpsPow X S (Zeta.kernel κ₀ n n)
    Factors ω fun P Q => ∃ G ∈ Submonoid.closure 𝒢, P = p ^ c • (Z 0 * G false * Z 1) ∧ Q = Z 1 * G true := fun A W _ _ _ _ φ π₀ cen => by
  have nil' : IsNilpotent (p : A) := by simpa using nil.map φ
  obtain ⟨π, t⟩ : ∃ π, IsCoeffTwist X S (ep p K A 1) π π₀ := ⟨_, by simpa only [Op.DualOperator.ep_inv_eq_ep_neg, neg_neg] using (Op.DualOperator.tw_tsub X π₀ (Op.DualOperator.isClassFn_epsPow X lev nil' (-1))).symm⟩
  have h : (hyp X S π).Ok 1 := ⟨⟨lev, nil', fun _ => .const (1 : Aˣ)⟩, NeZero.ne n, ⟨id, id⟩, .inr rfl⟩
  obtain ⟨κ, eq⟩ := Zeta.exists_kernel_eq_map κ₀ ⟨φ, EndMap.map_padic nil' φ⟩
  have pu (k) : onLow π₀ φ (zetaEpsPow X S (Zeta.kernel κ₀ n n) k) = (zetaEpsPow X S (Zeta.kernel κ n n) k).lin π₀ ∅ := by
    rw [← onLow_eq, zetaEpsPow, Oper.zeta_push (std_eps lev nil (Zeta.isKernel κ₀ n n) k) le_rfl φ le_rfl]
    exact congrArg (Oper.lin · π₀ ∅) (congrArg₂ (Oper.zeta X S S) (funext₂ (eq n n)).symm (funext fun a => (φ.map_pow ..).trans (congrArg (· ^ k) (EndMap.map_padic nil' φ _))))
  obtain ⟨f, hf, H⟩ := exists_factors (into X S π) X.valid_rel.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ X.valid_sys.isDifferentialGraded₂ (h.exact_end true) ((isMap_res _).isHom X.valid_sys X.valid_sys)
    (exists_split h rfl _) (h.exact_end false).1 (a := (hyp X S π).aug) (Zeta.FrameConstruction.hom_aug h true) (Zeta.isHom_theta h (Zeta.isKernel κ _ _)).2 (Zeta.theta_edge κ h)
    (res_into h false) (eis A φ κ _ h rfl) (τ' := inc _ _ ∘ₗ (Face.low X S π₀).map (Face.low X S π) id (tf X (ep p K A 1)⁻¹)) (isHom_untw t)
    ((hom_inc (low_eq X S π) X.valid_sys).comp ((t.symm.sys ∅).isHom X.valid_sys X.valid_sys))
    (fun x => by simp only [untwistChains, LinearMap.comp_apply, inc_inc (low_eq X S π)]; exact Op.DualOperator.map_twistFun_inv_map_twistFun (χ := _⁻¹) X.valid_sys (t.symm.sys ∅) (t.sys ∅) x)
    (fun b => (zetaEpsPow X S (Zeta.kernel κ n n) b.toNat).lin π₀ ∅) (fun _ => isHom_lin _ empty_supp) (untw_comp_zeta_comm h t κ)
  refine ⟨f, hf, ?_⟩
  rintro _ _ ⟨G, m, rfl, rfl⟩
  rw [onLow_eq, onLow_eq, map_nsmul, ← Nat.cast_smul_eq_nsmul A, Nat.cast_pow]
  simp only [RingHom.map_mul, pu]
  exact H (fun b => onLow π₀ φ (G b)) (Submonoid.closure_le (S := .comap ((onLow π₀ φ).toMonoidHom.compLeft Bool) (pairs _ _ _)) |>.2 (fun G m => (l G m).mem φ h t nil cen) m)

end ArtinAllFields.EF.Rat.CompressionRigidity
