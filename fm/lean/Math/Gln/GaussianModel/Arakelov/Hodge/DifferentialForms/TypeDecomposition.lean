import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.PullbackAndConjugation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
namespace Arakelov.Hodge
open ComplexConjugate Filter Topology GaussianVarieties Finset Form
open Ext (ι pair)
open scoped ContDiff
variable {S : Blocks} {f : AmbientAffineSpace S → ℂ} {x : AmbientAffineSpace S} {a : Form S} {m n : ℤ}

theorem isOpen_opens : IsOpen (opens S) := by
  simpa only [opens, Set.ofPred_forall, Set.ofPred_exists] using isOpen_iInter_of_finite fun i => isOpen_iUnion fun j =>
    isOpen_ne_fun (continuous_apply (⟨i, j⟩ : S.Var)) (continuous_const (y := (0 : ℂ)))

def square (x : AmbientAffineSpace S) (i : S.ι) : ℂ := ∑ j, x ⟨i, j⟩ * conj (x ⟨i, j⟩)

theorem square_eq (i) : square x i = (∑ j, ‖x ⟨i, j⟩‖ ^ 2 : ℝ) := by simp [square, Complex.mul_conj']

theorem square_ne (h : x ∈ opens S) (i) : square x i ≠ 0 := by
  rw [square_eq, Complex.ofReal_ne_zero]; exact (sum_pos' (by simp) (by simpa [sq_pos_iff] using h i)).ne'

@[fun_prop] theorem contDiff_conj {n} : ContDiff ℝ n (conj : ℂ → ℂ) := Complex.conjCLE.contDiff

def entry (i : S.ι) (a b : (S.factor i).Var) (x : AmbientAffineSpace S) : ℂ := x ⟨i, a⟩ * conj (x ⟨i, b⟩) * (square x i)⁻¹

theorem smoothAt_entry (h : x ∈ opens S) (i a b) : ContDiffAt ℝ ∞ (entry i a b) x := .mul (by fun_prop) (.inv (by unfold square; fun_prop) (square_ne h i))

theorem smooth_entry (i : S.ι) (a b) : Smooth (entry i a b) := ⟨fun x m => (isOpen_opens.eventually_mem m.1).mono fun _ h => smoothAt_entry h i a b, fun {t} n x => by
  simp only [entry, square, torus_apply, map_mul, mul_mul_mul_comm (t i), ← mul_sum, ← div_eq_mul_inv]; exact mul_div_mul_left _ _ (by simp [n])⟩

variable (S) in
structure Frame where
  {κ : Type}
  [fintype : Fintype κ]
  g : κ → AmbientAffineSpace S → ℝ
  ξ : κ → AmbientAffineSpace S →L[ℂ] AmbientAffineSpace S
  smooth (k) : Smooth fun x => (g k x : ℂ)
  diff (k) : ∀ x ∈ opens S, DifferentiableAt ℝ (g k) x
  comm (k t x) : ξ k (torus t x) = torus t (ξ k x)
  self : ∀ x ∈ opens S, ∑ k, g k x • ξ k x = x
  line (x v) : ∃ c, ∑ k, g k x • ξ k v = torus c x

attribute [instance] Frame.fintype

variable (S) in
@[irreducible] def frame : Frame S :=
  let g (k : Σ i, (S.factor i).Var × (S.factor i).Var × Bool) (x) := (if k.2.2.2 then Complex.reCLM else Complex.imCLM) (entry k.1 k.2.1 k.2.2.1 x)
  let ξ (k : Σ i, (S.factor i).Var × (S.factor i).Var × Bool) : AmbientAffineSpace S →L[ℂ] AmbientAffineSpace S := .smulRight (.proj (φ := fun _ => ℂ) ⟨k.1, k.2.2.1⟩) (Pi.single ⟨k.1, k.2.1⟩ (if k.2.2.2 then 1 else .I))
  have key (x v) : ∑ k, g k x • ξ k v = torus (fun i => (∑ j, v ⟨i, j⟩ * conj (x ⟨i, j⟩)) / square x i) x := by
    ext ⟨i, a⟩
    rw [Finset.sum_apply, Fintype.sum_sigma, Fintype.sum_eq_single i fun _ n => by simp [ξ, n], Fintype.sum_prod_type, Fintype.sum_eq_single a fun _ n => by simp [ξ, n],
      Fintype.sum_prod_type, torus_apply, sum_div, sum_mul]
    refine sum_congr rfl fun b _ => ?_
    simp [g, ξ]
    linear_combination v ⟨i, b⟩ * (Complex.re_add_im (entry i a b x)).trans (entry.eq_1 ..)
  { g, ξ
    smooth k := (smooth_entry ..).comp (Complex.ofRealCLM.comp _)
    diff k x h := (ContinuousLinearMap.differentiableAt _).comp x (smoothAt_entry h _ _ _).diff
    comm k t x := by ext s; by_cases e : s = ⟨k.1, k.2.1⟩ <;> simp [ξ, e, mul_assoc]
    self x h := (key x x).trans (funext fun s => (congrArg (· * _) (div_self (square_ne h s.1))).trans (one_mul _))
    line x v := ⟨_, key x v⟩ }

theorem Frame.exists_vertical (F : Frame S) (h : x ∈ opens S) (v) : ∃ c, ∑ k, fderiv ℝ (F.g k) x v • F.ξ k x + torus c x = v := (F.line x v).imp fun c e => by
  have := (HasFDerivAt.fun_sum (u := univ) fun k _ => (F.diff k x h).hasFDerivAt.smul ((F.ξ k).hasFDerivAt.restrictScalars ℝ)).unique
    ((hasFDerivAt_id x).congr_of_eventuallyEq ((isOpen_opens.eventually_mem h).mono F.self))
  simpa [sum_add_distrib, e, add_comm] using congr($this v)

theorem Frame.fderiv_eq (F : Frame S) (h : x ∈ opens S) (k v) : fderiv ℝ (fun x => (F.g k x : ℂ)) x v = fderiv ℝ (F.g k) x v :=
  DFunLike.congr_fun (Complex.ofRealCLM.hasFDerivAt.comp x (F.diff k x h).hasFDerivAt).fderiv v

theorem Frame.expand (F : Frame S) (h : x ∈ opens S) (w : AmbientAffineSpace S →L[ℝ] ℂ) (z : ∀ c, w (torus c x) = 0) : ι w = ∑ k, w (F.ξ k x) • ι (fderiv ℝ (fun x => (F.g k x : ℂ)) x) := by
  simp only [← map_smul ι, ← map_sum ι]; congr 1; ext v
  obtain ⟨c, e⟩ := F.exists_vertical h v
  simpa [z, F.fderiv_eq h, mul_comm] using congr(w $e).symm

theorem bijective_torus {t : S.ι → ℂ} (n : ∀ i, t i ≠ 0) : (torus t).toLinearMap.restrictScalars ℝ |> (Function.Bijective ·) :=
  Function.bijective_iff_has_inverse.2 ⟨torus t⁻¹, fun _ => by ext; simp [n], fun _ => by ext; simp [n]⟩

def torusEquiv {t : S.ι → ℂ} (n : ∀ i, t i ≠ 0) : AmbientAffineSpace S ≃L[ℝ] AmbientAffineSpace S := (LinearEquiv.ofBijective _ (bijective_torus n)).toContinuousLinearEquiv

namespace Smooth
variable (h : Smooth f)
include h

theorem fderiv_torus {t} (n : ∀ i, t i ≠ 0) (x v) : fderiv ℝ f (torus t x) (torus t v) = fderiv ℝ f x v :=
  DFunLike.congr_fun ((torusEquiv n).comp_right_fderiv.symm.trans (congrArg (fderiv ℝ · x) (funext (h.2 n)))) v

theorem vertical (c) : fderiv ℝ f x (torus c x) = 0 := by
  by_cases d : DifferentiableAt ℝ f x
  swap; simp [fderiv_zero_of_not_differentiableAt d]
  have : HasDerivAt (fun t : ℝ => torus (fun i => Complex.exp (t • c i)) x) (torus c x) 0 :=
    hasDerivAt_pi.2 fun s => by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (c s.1)).cexp.mul_const (x s)
  exact (d.hasFDerivAt.comp_hasDerivAt_of_eq _ this (by ext; simp)).unique ((hasDerivAt_const _ (f x)).congr_of_eventuallyEq (.of_forall fun _ => h.2 (by simp) x))

theorem along (k) (z : ℂ) : Smooth fun x => fderiv ℝ f x (z • (frame S).ξ k x) :=
  ⟨fun x m => (h.1 x m).mono fun _ s => s.along ((((frame S).ξ k).contDiff.restrict_scalars ℝ).contDiffAt.const_smul z),
    fun n x => by rw [Frame.comm, ← map_smul, h.fderiv_torus n]⟩

theorem exists_del (u) : ∃ β, Basic β ∧ ∀ x ∈ opens S, del u f x = β x := by
  refine ⟨_, .sum (s := univ) fun k => (Basic.fn ((h.along k 1).add ((const u).mul (h.along k .I)))).mul (.df ((frame S).smooth k)), fun x m => ?_⟩
  rw [del, (frame S).expand m]
  · simp [fn_apply, -map_add, -map_mul]
  intro c
  rw [part_apply, show Complex.I • torus c x = torus (Complex.I • c) x by ext; simp [mul_assoc]]; simp [h.vertical]

theorem del_mem (u) : res (del u f) ∈ basic S := (h.exists_del u).imp fun _ => .imp_right fun e => res_congr fun x m => (e x m.1).symm

theorem d_del_mem (u) : res (d (del u f)) ∈ exact S :=
  (h.exists_del u).imp fun _ => .imp_right fun e => res_congr fun _ m => (d_congr ((isOpen_opens.eventually_mem m.1).mono e)).symm

end Smooth

theorem scale_part {E : Type} [Plane E] {u : ℂ} (sq : u * u = -1) (z : ℂ) (w : E →L[ℝ] ℂ) : Ext.scale z (ι (part u w)) = (z.re - u * z.im) • ι (part u w) := by
  have e (z : ℂ) (v) : w (z • v) = z.re * w v + z.im * w (Complex.I • v) := by conv_lhs => rw [← z.re_add_im, add_smul, mul_smul]; simp
  rw [Ext.scale, Ext.map_ι, ← map_smul]; congr 1; ext v
  simp [smul_smul, e z, e (_ * z)]
  linear_combination z.im * w (Complex.I • v) * sq

theorem del_type (f : AmbientAffineSpace S → ℂ) : res (del (-.I) f) ∈ type S 1 0 ∧ res (del .I f) ∈ type S 0 1 := by
  constructor <;> refine mem_type.2 fun z => .trans (congrArg res (funext fun x => (scale_part (by simp) z _).trans ?_)) (map_smul ..) <;>
    exact congrArg (· • _) (by simp [Complex.ext_iff])

theorem basic_le : (basic S).toSubmodule ≤ ⨆ t : ℕ × ℕ, (basic S).toSubmodule ⊓ type S t.1 t.2 := by
  rintro _ ⟨α, h : Basic α, rfl⟩
  change res α ∈ _
  induction h with
  | fn h => exact Submodule.mem_iSup_of_mem 0 ⟨⟨_, Basic.fn h, rfl⟩, by simp [mem_type]⟩
  | @df f h =>
    rw [show (fun x => ι (fderiv ℝ f x)) = (2⁻¹ : ℂ) • (del (-.I) f + del .I f) from funext fun x => by
      simp only [Pi.smul_apply, Pi.add_apply, del, ← map_add, ← map_smul]; congr 1; ext; simp; ring, map_smul, map_add]
    exact Submodule.smul_mem _ _ (add_mem (Submodule.mem_iSup_of_mem (1, 0) ⟨h.del_mem _, (del_type f).1⟩) (Submodule.mem_iSup_of_mem (0, 1) ⟨h.del_mem _, (del_type f).2⟩))
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ a b =>
    refine map_mul res .. ▸ (Submodule.mul_le.1 ?_ _ a _ b)
    simp only [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, Submodule.mul_le]
    exact fun t s _ a _ b => Submodule.mem_iSup_of_mem (s + t) ⟨(basic S).mul_mem a.1 b.1, type_mul a.2 b.2⟩

theorem eq_of_zpow (h : ∀ z : ℂ, ‖z‖ = 1 → z ^ m = z ^ n) : m = n := by
  have r := Complex.isPrimitiveRoot_exp ((m - n).natAbs + 1) (by simp)
  have z := r.ne_zero (by simp)
  refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((r.zpow_eq_one_iff_dvd _).1 ?_) (by simp))
  rw [zpow_sub₀ z, h _ (r.norm'_eq_one (by simp)), div_self (zpow_ne_zero _ z)]

theorem charge_unique (h : a ∈ charge S m) (k : a ∈ charge S n) (z : a ≠ 0) : m = n :=
  eq_of_zpow fun _ e => smul_left_injective ℂ z ((mem_charge.1 h _ e).symm.trans (mem_charge.1 k _ e))

theorem closed_le : (closed S).toSubmodule ⊓ charge S m ≤ ⨆ (t : ℕ × ℕ) (_ : t.1 - t.2 = m), (closed S).toSubmodule ⊓ type S t.1 t.2 := by
  rintro _ ⟨⟨α, h, rfl⟩, k : res α ∈ charge S m⟩
  have all (z : ℂˣ) : scale z (res α) ∈ (closed S).toSubmodule ⊓ charge S m := by
    refine ⟨?_, mem_charge.2 fun w e => by rw [scale_scale, mul_comm, ← scale_scale, mem_charge.1 k w e, map_smul]⟩
    rw [← z.1.norm_mul_exp_arg_mul_I, mul_comm, ← scale_scale, mem_charge.1 k _ (by simp), map_smul]
    refine Submodule.smul_mem _ _ ⟨_, ⟨h.1.scale ‖z.1‖, (smul_eq_zero_iff_right (r := (‖z.1‖ : ℂ)) (by simp)).1 ?_⟩, rfl⟩
    rw [← map_smul, ← map_zero (scale ‖z.1‖), ← h.2, scale_res]; exact res_congr fun x m => (scale_d (h.1.smooth m).diff _).symm
  obtain ⟨c, mem, e⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (res α)).1 (basic_le ⟨α, h.1, rfl⟩)
  let χ (t : ℕ × ℕ) : ℂˣ →* ℂ := Units.coeHom ℂ ^ t.1 * (conj : ℂ →+* ℂ).toMonoidHom.comp (Units.coeHom ℂ) ^ t.2
  have inj : χ.Injective := fun s t e => by
    replace e (z : ℂ) (n) : z ^ s.1 * conj z ^ s.2 = z ^ t.1 * conj z ^ t.2 := congr($e (.mk0 z n))
    have a : s.1 + s.2 = t.1 + t.2 := Nat.pow_right_injective le_rfl (Nat.cast_injective (R := ℂ) (by simpa [pow_add, map_ofNat] using e 2))
    have b : (s.1 - s.2 : ℤ) = t.1 - t.2 := eq_of_zpow fun z one => by
      have n : z ≠ 0 := by rintro rfl; simp at one
      simpa [zpow_sub₀ n, ← Complex.inv_eq_conj one, div_eq_mul_inv] using e z n
    ext <;> omega
  refine Set.mem_of_eq_of_mem e.symm (Submodule.sum_mem _ fun t s => ?_)
  have : c t ∈ (closed S).toSubmodule ⊓ charge S m := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun φ z =>
    linearIndependent_iff'.1 ((linearIndependent_monoidHom ℂˣ ℂ).comp χ inj) c.support (φ ∘ c) (funext fun w => by
      simpa [← e, Finsupp.sum, mem_type.1 (mem _).2, χ, mul_comm] using (Submodule.mem_dualAnnihilator _).1 z _ (all w)) t s
  exact Submodule.mem_iSup_of_mem t (Submodule.mem_iSup_of_mem (charge_unique (type_le_charge (mem t).2) this.2 (by simpa using s)) ⟨this.1, (mem t).2⟩)

variable (S) in
theorem exists_charges : ∃ M : Finset ℤ, (basic S).toSubmodule ≤ ⨆ m ∈ M, (basic S).toSubmodule ⊓ charge S m ∧ ∀ p q : ℕ, (p - q : ℤ) ∉ M → ∀ a ∈ type S p q, a = 0 := by
  suffices ∃ M : Finset ℤ, ∀ p q : ℕ, ∀ a ∈ type S p q, a ≠ 0 → (p - q : ℤ) ∈ M from this.imp fun M h => ⟨basic_le.trans (iSup_le fun t a k => (eq_or_ne a 0).elim (· ▸ zero_mem _)
    fun n => Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem (h _ _ a k.2 n) ⟨k.1, type_le_charge k.2⟩)), fun p q n a k => not_not.1 (mt (h p q a k) n)⟩
  obtain ⟨P, monic, z⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) (Ext.scale (E := AmbientAffineSpace S) 2).toLinearMap
  obtain ⟨N, le⟩ := ((P.finite_setOfPred_isRoot monic.ne_zero).preimage (f := fun n : ℕ => 2 ^ n) fun _ _ _ _ e => Nat.pow_right_injective le_rfl (by beta_reduce at e; exact_mod_cast e)).bddAbove
  refine ⟨Icc (-N) N, fun p q a h n => ?_⟩
  have kill : P.aeval (scale 2).toLinearMap a = 0 := by
    induction a with | res α => ?_
    have (P : Polynomial ℂ) : P.aeval (scale 2).toLinearMap (res α) = res fun x => P.aeval (Ext.scale 2).toLinearMap (α x) := by
      induction P using Polynomial.induction_on with
      | C c => simp only [Polynomial.aeval_C]; exact (map_smul res c α).symm
      | add _ _ a b => simpa [a, b] using! (map_add res _ _).symm
      | monomial k c ih => rw [pow_succ', mul_left_comm]; simp only [map_mul _ Polynomial.X, Module.End.mul_apply, ih, Polynomial.aeval_X]; rfl
    rw [this, Polynomial.aeval_def, z]; exact map_zero res
  rw [Module.End.aeval_apply_of_mem_apply_eq_smul (mem_type.1 h 2), smul_eq_zero_iff_left n, map_ofNat, ← pow_add] at kill
  have := le kill
  simp; omega

end Arakelov.Hodge
