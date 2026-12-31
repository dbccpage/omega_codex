import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.HessianPolynomial
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.ThomForm.CompactSupportLimits
import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.ClassAtPoint
import Gln.GaussianModel.FormsAsCovers.NearClass.NormBound.EdgeBound

noncomputable section

namespace FormsAsCovers.Infinity.Thom

open Newton Finset Filter Topology
open Norm (Size jet Fn cx)
open Capelli (Mat)
open MvPolynomial (X)
open scoped MatrixGroups

variable {n : ℕ} {x : Point n}

theorem right_oneForm {B : FormOperator n} {k} (b : B ∈ good n k) (γ) : right γ (B oneForm) = B oneForm :=
  (LinearMap.congr_fun (sym_right b.1 γ) _).trans (congrArg B (Forms.ext fun x hx => by simp [right_apply, oneForm_apply, hx, rightF]))

theorem polyForm_regular (f) : Regular f (2 * (n - 1)) (polyForm (n := n)) :=
  polyAt_stable.regular (fun M => good_leaf (polyAt_good M) _) fun M γ _ => right_oneForm (polyAt_good M) γ

theorem Theta_regular (f) : Regular f (2 * (n - 1)) (Theta (n := n)) :=
  ((isFlat_toForm _).stable le_rfl).regular (fun M => good_leaf (thomAt_good M) _) fun M γ _ => right_oneForm (thomAt_good M) γ

theorem polyForm_near [NeZero n] (k) (M₀ R : ℝ) : ∃ C, ∀ S (x : Point n) Q δ, Scene S x Q δ → size x ≤ M₀ → rho x ≤ R →
    Size S (2 * (n - 1) + partDeg k) (part k (jet (polyForm - Theta) x)) (C * loss n (2 * (n - 1) + partDeg k) Q * rho x) := by
  obtain ⟨T, p, r⟩ := exists_ge_ge 0 R
  have g (M) := sub_mem (polyAt_good (n := n) M) (thomAt_good M)
  have D := isDifferentialOfDegree_partOp (n := n) k
  have b := D.keeps (P := fun U => Bdd (dom n) scale fun M => dil (scale M) (U M)) (fun U h => by
    have d (e) := h.op (ops_le (del_mem e))
    have t (e) := ((h.op (ops_le (theta_mem e))).scale scale).index (w' := scale) id 1 fun M => by
      rw [abs_mul, id]; exact mul_le_mul_of_nonneg_right (abs_le_abs_of_nonneg (scale_pos _).le (scale_mem _).2) (abs_nonneg _)
    refine ⟨((d false).add (t true)).congr fun M x _ => ?_, ((d true).sub (t false)).congr fun M x _ => ?_⟩ <;>
      simp only [d₁, d₂, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, dil_level (del_level _) (scale_ne M),
        theta_homog _ _ (scale_ne M) _, Forms.add_apply, Forms.sub_apply, Forms.smul_apply] <;> simp) polyAt_sub
  obtain ⟨U, u⟩ : ∃ U : ℕ → Forms n, ∀ M, partOp k (polyAt n M oneForm - thomAt M oneForm) = U M := ⟨_, fun _ => rfl⟩
  simp only [u] at b
  have fix (M γ) : right γ (mul (cut (2 * (T + 1))) (dil (scale M) (U M))) = mul (cut (2 * (T + 1))) (dil (scale M) (U M)) := by
    have c {B : FormOperator n} (b : B ∈ sym n) (V) : right γ (B V) = B (right γ V) := LinearMap.congr_fun (sym_right b γ) V
    rw [← u, c cut_good.1, c (dil_good (scale_ne M)).1, c (ops_sym D.mem), ← LinearMap.sub_apply, right_oneForm (g M)]
  have t := isModerate_one.tame (W := fun M => ((scale M)⁻¹ : ℂ) • mul (cut (2 * (T + 1))) (dil (scale M) (U M)))
    (fun _ => Submodule.smul_mem _ _ (cut_within (by linarith) _))
    ((((b.op (mul_mem_diffOps (cut (2 * (T + 1))))).scale fun M => (scale M)⁻¹).index Prod.fst 1 (by simp)).congr fun a x _ => by
      simp only [map_smul, fix, Forms.smul_apply, ← Complex.coe_smul]; simp)
  obtain ⟨C, C0, c⟩ := ((eventually_ge_atTop 0).and ((enough_coeffs (one_mem (ops n)) 0).filter_mono
    (show pure (ops n : Set (FormOperator n)) ≤ _ by simp [enough]) (wt := fun _ _ => 1) (by simp) t (M₀ + n * (2 * (T + 1))))).exists
  refine ⟨C * (2 * (T + 1)) ^ (8 * n + (2 * (n - 1) + partDeg k)), fun S y Q δ s l a => ?_⟩
  obtain ⟨M, a⟩ := exists_annulus p s.pos (by linarith)
  have q := scale_pos M; have Q1 := s.one
  have far : 1 * scale M < rho y := by nlinarith [a.1]
  rw [part_jet (U := polyAt n M oneForm - thomAt M oneForm) s.mem
    ((polyAt_stable.near s.mem far).sub (((isFlat_toForm _).stable le_rfl).near s.mem far)), u]
  have f := s.mono (T := Q * (2 * (T + 1))) (by nlinarith)
  refine (IsHorizontalForm.size (c := C * scale M) (u M ▸ D.hor (good_leaf (g M) _)) s.mem f q.le ?_ (fun d j => ?_) le_rfl).of_le ?_
  · grw [s.α, min_le_right, a.2]; linarith
  · obtain ⟨x, rfl⟩ : ∃ x, zoom (scale M) x = y := ⟨zoom (scale M)⁻¹ y, by ext <;> simp⟩
    rw [rho_zoom q.le] at a
    have v : rho x ≤ 2 * (T + 1) := by nlinarith [a.2]
    have := (c M x s.mem (by
      have := (yAt_le x).trans (mul_le_mul_of_nonneg_left v n.cast_nonneg)
      simp only [Newton.size, zoom_p, detAt_zoom] at l ⊢; linarith [norm_nonneg (yAt (zoom (scale M) x))])).1 d j
    rw [coeffAt_zoom, ← dil_apply, ← inv_mul_le_iff₀' q]
    simpa [cut_one v, abs_of_pos q] using this
  · have := f.loss_pos (2 * (n - 1) + partDeg k)
    grw [show scale M ≤ rho y by linarith]; exact le_of_eq (by simp only [loss, mul_pow]; ring)

def slots {R : Type*} [Add R] (v : Slot n → R) (a : Slot n) : R := if a = .inl false then v a + v (.inl true) else v a

theorem graded_nat {R S : Type*} [Ring R] [Ring S] {H : ℕ → R → S → Prop} (zero : ∀ d, H d 0 0) (one : H 0 1 1)
    (sub : ∀ {d a b c e}, H d a b → H d c e → H d (a - c) (b - e)) (mul : ∀ {d e a b c f}, H d a b → H e c f → H (d + e) (a * c) (b * f)) :
    Graded fun k a b => a = 0 ∧ b = 0 ∨ ∃ d : ℕ, k = d ∧ H d a b := by
  refine ⟨by simp, .inr ⟨0, rfl, one⟩, ?_, ?_⟩
  · rintro k a b c e (⟨rfl, rfl⟩ | ⟨d, rfl, p⟩) (⟨rfl, rfl⟩ | ⟨d', i, q⟩)
    exacts [by simp, .inr ⟨_, i, sub (zero _) q⟩, .inr ⟨_, rfl, sub p (zero _)⟩, .inr ⟨_, rfl, sub p (Nat.cast_injective i ▸ q)⟩]
  · rintro j k a b c e (⟨rfl, rfl⟩ | ⟨d, rfl, p⟩) (⟨rfl, rfl⟩ | ⟨d', rfl, q⟩)
    exacts [by simp, by simp, by simp, .inr ⟨_, rfl, mul p q⟩]

def hessOp (h : Point n → ℂ) (x : Point n) : Module.End ℂ (ExteriorFockSpace (Idx n)) :=
  ∑ a, ∑ b, (2⁻¹ * Norm.hessianMatrix h x a b) • ((wedge a).toLinearMap * (wedge b).toLinearMap)

theorem hessOp_apply (h w) : hessOp h x w = Norm.by₂ (Norm.hessianMatrix h x) w := by simp [hessOp, Norm.by₂, -Fintype.sum_sum_type]

theorem hessOp_wedge (h a w) : hessOp h x (wedge a w) = wedge a (hessOp h x w) := by
  have this (b c) : wedge b (wedge c (wedge a w)) = wedge a (wedge b (wedge c w)) := by rw [ExteriorFockSpace.wedge_wedge c, map_neg, ExteriorFockSpace.wedge_wedge b, neg_neg]
  simp only [hessOp_apply, Norm.by₂, map_sum, map_smul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [this]

open Tests (Poly)

variable {P : Type} {Y : Tests.Space P}

theorem hasForm_thomPoly {F : Norm.Setup Y} (A : Norm.Atlas n F.toFibre) (hx : x ∈ dom n) (p : 0 < rho x) (t : ℂ) (u : Slot n → F.Tame)
    (k : Slot n → Fn n) (r : ∀ a, A.Reads x (u a) (k a)) (h : ∀ a, slots (fun a => hessian (cx (k a)) x) a = t • hessian (slotFunction a) x) :
    Near.Arch.HasForm A x (n - 1) (thomPoly (slots fun a => X (u a).1)) (t ^ (n - 1) • polyForm x) := by
  have neg {j Θ w} (h : Near.Arch.HasForm A x j Θ w) : Near.Arch.HasForm A x j (-Θ) (-w) := by
    induction h with
    | zero => simpa using .zero
    | term c u k r => simpa using Near.Arch.HasForm.term (-c) u k r
    | add _ _ a b => simpa only [neg_add] using a.add b
  let H (d : ℕ) (Θ : Poly P) (B : FormOperator n) := ∀ j Θ' (W : Forms n), Near.Arch.HasForm A x j Θ' (W x) → Near.Arch.HasForm A x (j + d) (Θ * Θ') (t ^ d • B W x)
  have g := graded_nat (H := H) (fun _ _ _ _ _ => by simpa using .zero) (by simp [H])
    (fun a b j _ W w => by simpa [sub_eq_add_neg, add_mul] using (a j _ W w).add (neg (b j _ W w)))
    fun {d e _ _ _ B} a b j _ W w => by simpa [add_assoc, add_comm d, mul_assoc, pow_add, mul_smul, smul_comm (t ^ d)] using a _ _ (t ^ e • B W) (b j _ W w)
  have l : 1 * scale (sInf {M | 1 * scale M < rho x}) < rho x := Nat.sInf_mem (s := {M | 1 * scale M < rho x}) (exists_scale 1 p)
  have one (a j Θ w) (h : Near.Arch.HasForm A x j Θ w) : Near.Arch.HasForm A x (j + 1) (X (u a).1 * Θ) (hessOp (cx (k a)) x w) := by
    induction h with
    | zero => simpa using .zero
    | term c v l s =>
      simpa [Fin.prod_univ_succ, Norm.hessProd_succ, ← hessOp_apply] using
        Near.Arch.HasForm.term c (Fin.cons (u a) v) (Fin.cons (k a) l) (Fin.cases (r a) s)
    | add _ _ a b => simpa only [mul_add, map_add] using a.add b
  have := g.thomPoly (u := slots fun a => X (u a).1) (v := fun a => hat (mul (shrink (sInf {M | 1 * scale M < rho x}) (smoothSlotCoef a))))
    fun a => .inr ⟨1, rfl, fun j Θ W w => by
      have e := ((isForm_hat (shrink (sInf {M | 1 * scale M < rho x}) (smoothSlotCoef a))).times (algebraMap ℂ _ t)).apply hx (slots (fun a => hessOp (cx (k a)) x) a)
        (fun b w => by unfold slots; split_ifs <;> simp [hessOp_wedge]) (by
          rw [Module.End.mul_apply, mul_apply, hat_slot hx ((one_mul _).ge.trans_lt l), Coef.algebraMap_apply, ← h]
          unfold slots; split_ifs <;> simp [hessOp_apply, Norm.hessian_eq (Norm.smooth _)]) W
      rw [Module.End.mul_apply, mul_apply, Coef.algebraMap_apply] at e
      rw [pow_one, e]; unfold slots; split_ifs
      exacts [add_mul _ _ Θ ▸ (one _ j Θ _ w).add (one _ j Θ _ w), one a j Θ _ w]⟩
  obtain ⟨a, b⟩ | ⟨d, e, q⟩ := this
  · simpa only [a, polyForm, stable, polyAt, b, LinearMap.zero_apply, Forms.zero_apply, smul_zero] using .zero
  obtain rfl := Nat.cast_injective e
  simpa only [zero_add, mul_one, polyForm, stable, polyAt] using q 0 1 oneForm
    (by simpa [oneForm_apply hx, Norm.hessProd_zero] using Near.Arch.HasForm.term (A := A) (x := x) 1 Fin.elim0 Fin.elim0 (·.elim0))

theorem isThom_thomPoly [NeZero n] {z : P → ℝ} (u : Slot n → Y.Div) (h : ∀ a, ∃ c, ∀ p, |(u (.inr a)).1 p| ≤ c * z p) :
    Near.IsThom Y n z (u (.inl false)) (u (.inl true)) (thomPoly (slots fun a => X (u a).1)) := by
  let v (a) : MvPolynomial Y.Div ℝ := X (u a)
  let γ := ∑ a, v (.inr (false, a)) * v (.inr (true, a))
  have g := graded_nat (H := fun d (a _ : MvPolynomial Y.Div ℝ) => a.IsHomogeneous d) (MvPolynomial.isHomogeneous_zero _ _)
    (MvPolynomial.isHomogeneous_one _ _) .sub .mul
  have o (a) : (v a).IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ..
  refine ⟨γ * rest (v (.inl false) + v (.inl true)) (v (.inl true)) γ (n - 1),
    Ideal.mul_mem_right _ _ (sum_mem fun a _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, h _, rfl⟩)), ?_, ?_⟩
  · have c : _ ∨ ∃ d : ℕ, (2 : ℤ) = d ∧ γ.IsHomogeneous d := .inr (a := γ = 0 ∧ γ = 0) ⟨2, rfl, .sum _ _ _ fun _ _ => (o _).mul (o _)⟩
    obtain ⟨e, -⟩ | ⟨d, e, k⟩ := g.mul c (g.rest (z' := 0) (h' := 0) (.inr ⟨1, rfl, (o (.inl false)).add (o (.inl true))⟩) (.inr ⟨1, rfl, o (.inl true)⟩) c (n - 1))
    exacts [e ▸ MvPolynomial.isHomogeneous_zero .., (by omega : d = n - 1) ▸ k]
  have e : thomPoly (slots v) = Tests.geom n (v (.inl false)) (-v (.inl true)) + γ * rest (v (.inl false) + v (.inl true)) (v (.inl true)) γ (n - 1) := by
    rw [thomPoly, chern_eq, ← quot_spec, Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, Nat.sub_one_add_one (NeZero.ne n)]
    simp [slots, Tests.geom, γ]
  rw [← (graded_hom (MvPolynomial.rename (R := ℝ) Subtype.val).toRingHom).thomPoly (u := slots v) fun a => by unfold slots; split_ifs <;> simp [v], e]
  simp [Near.theta, Tests.geom, v]

end FormsAsCovers.Infinity.Thom
