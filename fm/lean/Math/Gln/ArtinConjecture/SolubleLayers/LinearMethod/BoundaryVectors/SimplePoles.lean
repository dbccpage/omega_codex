import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.Properties
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LocalModel.FractionsProduct
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.Vec.TwoAux
open C.Rec Loc
section
variable {X Y R S k : Type} [Field k]

theorem exists_bilin [AddCommGroup R] [Module k R] (b : (X → k) →ₗ[k] (Y → k) →ₗ[k] R) :
    ∃ L : (X × Y → k) →ₗ[k] R, ∀ f g, L (fun z => f z.1 * g z.2) = b f g := by
  classical
  let m := TensorProduct.lift ((LinearMap.mul k (X × Y → k)).compl₁₂ (.funLeft k k Prod.fst) (.funLeft k k Prod.snd))
  obtain ⟨r, hr⟩ := m.exists_leftInverse_of_injective <| LinearMap.ker_eq_bot'.2 fun z hz => by
    have B := Module.Free.chooseBasis k (Y → k)
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right B z
    refine Finset.sum_eq_zero fun i hi => ?_
    have : c i = 0 := funext fun x => linearIndependent_iff'.1 B.linearIndependent c.support (c · x)
      (funext fun y => by simpa [m, Finsupp.sum] using congrFun hz (x, y)) i hi
    simp [this]
  exact ⟨TensorProduct.lift b ∘ₗ r, fun f g => congrArg (TensorProduct.lift b) (LinearMap.congr_fun hr (f ⊗ₜ g))⟩

variable [TopologicalSpace X] [TopologicalSpace Y]

theorem cc_map [Zero R] [Zero S] {Φ : X → R} (h : IsCc Φ) (f : R → S) (e : f 0 = 0) : IsCc fun x => f (Φ x) :=
  ⟨h.1.comp f, h.2.comp_left e⟩

theorem cc_mul {Φ Ψ : X → k} (h : IsCc Φ) (l : IsLocallyConstant Ψ) : IsCc fun x => Φ x * Ψ x := ⟨h.1.mul l, h.2.mul_right⟩

variable (X R k) in
def cc [AddCommGroup R] [Module k R] : Submodule k (X → R) where
  carrier := {Φ | IsCc Φ}
  zero_mem' := ⟨.const _, .zero⟩
  add_mem' a b := ⟨a.1.add b.1, a.2.add b.2⟩
  smul_mem' c _ h := cc_map h (c • ·) (smul_zero c)

theorem finite_image {Φ : X → R} (h : IsLocallyConstant Φ) {C : Set X} (c : IsCompact C) : (Φ '' C).Finite :=
  let _ : TopologicalSpace R := ⊥; have := discreteTopology_bot R; (c.image h.continuous).finite_of_discrete

variable (k) in
theorem exists_sum [AddCommGroup R] [Module k R] {Φ : X → R} (h : IsCc Φ) : ∃ (T : Finset R) (A : R → X → k),
    (∀ r ∈ T, IsCc (A r)) ∧ (∀ r ∈ T, r ∈ Set.range Φ) ∧ Φ = fun x => ∑ r ∈ T, A r x • r := by
  classical
  have fin := (finite_image h.1 h.2).subset (Set.image_mono (subset_tsupport Φ))
  refine ⟨fin.toFinset, fun r x => if Φ x = r then 1 else 0, fun r hr => ?_,
    fun r hr => Set.image_subset_range _ _ (fin.mem_toFinset.1 hr), funext fun x => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := fin.mem_toFinset.1 hr
    exact cc_map h (fun a => if a = Φ x then 1 else 0) (if_neg (Ne.symm hx))
  simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq]
  split_ifs with n
  exacts [rfl, by_contra fun z => n (fin.mem_toFinset.2 ⟨x, z, rfl⟩)]

variable [T2Space X] [T2Space Y]

theorem cc_prod {A : X → k} {B : Y → k} (a : IsCc A) (b : IsCc B) : IsCc fun z : X × Y => A z.1 * B z.2 :=
  ⟨(a.1.comp_continuous continuous_fst).mul (b.1.comp_continuous continuous_snd), .of_support_subset_isCompact
    (IsCompact.prod a.2 b.2) fun _ h => ⟨subset_tsupport A (left_ne_zero_of_mul h), subset_tsupport B (right_ne_zero_of_mul h)⟩⟩

@[elab_as_elim] theorem prod_ind {P : (X × Y → k) → Prop} (Ψ) (h : IsCc Ψ)
    (mul : ∀ (A : X → k) (B : Y → k), IsCc A → IsCc B → P fun z => A z.1 * B z.2) (add : ∀ a b, P a → P b → P (a + b)) : P Ψ := by
  have c := IsCompact.image h.2 continuous_snd
  have z (x y) (n : y ∉ Prod.snd '' tsupport Ψ) : Ψ (x, y) = 0 := by_contra fun e => n ⟨_, subset_tsupport Ψ e, rfl⟩
  have : IsCc (curry Ψ) := by
    refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_, .intro (IsCompact.image h.2 continuous_fst) fun x n =>
      funext fun y => by_contra fun e => n ⟨(x, y), subset_tsupport Ψ e, rfl⟩⟩
    filter_upwards [c.eventually_forall_of_forall_eventually (x₀ := x) (P := fun a y => Ψ (a, y) = Ψ (x, y)) fun y _ =>
      ((h.1.eventually_eq (x, y)).and ((h.1.comp_continuous (f := fun z : X × Y => (x, z.2)) (by fun_prop)).eventually_eq (x, y))).mono
        fun _ e => e.1.trans e.2.symm] with a ha
    exact funext fun y => (em _).elim (ha y) fun n => (z a y n).trans (z x y n).symm
  obtain ⟨T, A, hA, hT, e⟩ := exists_sum k this
  rw [show Ψ = ∑ r ∈ T, fun z => A r z.1 * r z.2 from funext fun z => by simpa using congrFun₂ e z.1 z.2]
  refine Finset.sum_induction _ P add (by simpa [Pi.zero_def] using mul 0 0 (cc X k k).zero_mem (cc Y k k).zero_mem) fun r hr => mul _ _ (hA r hr) ?_
  obtain ⟨x, rfl⟩ := hT r hr
  exact ⟨h.1.comp_continuous (f := Prod.mk x) (by fun_prop), .intro c (z x)⟩
end

open FExp Disc
variable {p : ℕ} [Fact p.Prime] {ι X V : Type} [Fintype ι] [DecidableEq ι] [TopologicalSpace V] {D : Disc p ι X}
  {g W l : X → ℂ_[p]} {f : ι → X → ℂ_[p]} {v : V → X} {Ψ : V → ℂ_[p]}

variable (D f) in
def denominatorIdeal₂ : Submodule ℂ_[p] (X → ℂ_[p]) := .span _ {l | ∃ i, ∃ c ∈ D.hol, l = f i * c}

theorem kill (h : D.IsRationalFractionData f v Ψ g) (hl : l ∈ denominatorIdeal₂ D f) : l ∈ D.hol ∧ (∀ a, l (v a) = 0) ∧ D.dfrac f v Ψ (l * g) 1 = 0 := by
  induction hl using Submodule.span_induction with
  | mem l m =>
    obtain ⟨i, c, hc, rfl⟩ := m
    exact ⟨mul_mem (h.zeros.mem i) hc, by simp [h.zeros.zero], by simp [mul_assoc, (isRationalFractionData_hol_mul h hc).dfrac_pderiv]⟩
  | zero => exact ⟨zero_mem _, by simp, by simpa using LinearMap.congr_fun (h.smul_right 0) 1⟩
  | add _ _ _ _ a b => exact ⟨add_mem a.1 b.1, by simp [a, b], by simp [add_mul, (isRationalFractionData_hol_mul h a.1).add_right (isRationalFractionData_hol_mul h b.1), a, b]⟩
  | smul c _ _ a => exact ⟨by simpa using sum_hol {()} (fun _ => c) fun _ => a.1, by simp [a], by simp [(isRationalFractionData_hol_mul h a.1).smul_right, a]⟩

theorem simple (h : D.IsRationalFractionData f v Ψ g) (hW : W ∈ D.hol) (lt : ∀ x, ‖W x - 1‖ < 1) (hl : (fun x => P.padicLogarithm (W x)) ∈ denominatorIdeal₂ D f) :
    IsLocallyConstant (W ∘ v) ∧ D.dfrac f v Ψ (W * g) 1 = D.dfrac f v (W ∘ v * Ψ) g 1 := by
  classical
  have lc : IsLocallyConstant (W ∘ v) := locConst (continuous_iff_continuousAt.2 fun a =>
    tendsto_of_T hW fun i b => (h.zeros.cont i b).tendsto a) (fun _ => lt _) (kill h hl).2.1
  have one {Ψ} (h : D.IsRationalFractionData f v Ψ g) {w} (hw : ‖w - 1‖ < 1) (e : ∀ a, Ψ a ≠ 0 → W (v a) = w) (z : P.padicLogarithm w = 0) :
      D.dfrac f v Ψ (W * g) 1 = D.dfrac f v (W ∘ v * Ψ) g 1 := by
    have w0 := (near_div hw hw).1
    obtain ⟨U, hU, -, -, U1, lg, -⟩ := exp_log (D := D) (t := w⁻¹ • W - 1)
      (sub_mem (by simpa using sum_hol {()} (fun _ => w⁻¹) fun _ => hW) (one_mem _))
      (fun x => by simpa [div_eq_inv_mul] using (near_div (lt x) hw).2.1) 0
    have U0 (a) (ha : Ψ a ≠ 0) : U (v a) ≠ 0 := by rw [U1 _ (by simp [e a ha, w0])]; exact one_ne_zero
    have k := isRationalFractionData_mul_of_mem_ratOn h (g' := U⁻¹) ⟨U * U, mul_mem hU hU, by rintro _ ⟨a, ha, rfl⟩; simpa using U0 a ha,
      by convert hU using 1; ext x; simp [← mul_assoc]⟩
    have k' := isRationalFractionData_hol_mul k (kill k hl).1
    have k'' : D.IsRationalFractionData f v Ψ _ := ⟨h.1, h.2, h.3, add_mem h.4 k'.4⟩
    rw [show W * g = w • ((w⁻¹ • W) * g) by simp [w0],
      (isRationalFractionData_hol_mul h (g' := w⁻¹ • W) (by simpa using sum_hol {()} (fun _ => w⁻¹) fun _ => hW)).smul_right,
      k''.congr_right hU U0, h.add_right k', show W ∘ v * Ψ = w • Ψ from funext fun a => by
        by_cases n : Ψ a = 0 <;> simp [n, e], h.smul_left]
    · simp [(kill k hl).2.2]
    intro x hx
    have := lg x
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, add_sub_cancel, smul_eq_mul, ← div_eq_inv_mul,
      (near_div (lt x) hw).2.2, z, sub_zero] at this
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, Pi.inv_apply, smul_eq_mul, this]; field_simp; ring
  refine ⟨lc, ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset ℂ_[p], ∀ a, Ψ a ≠ 0 → W (v a) ∈ T :=
    ⟨(finite_image lc h.compact).toFinset, fun a ha => (Set.Finite.mem_toFinset _).2 ⟨a, subset_tsupport Ψ ha, rfl⟩⟩
  replace one {Ψ} (h : D.IsRationalFractionData f v Ψ g) (w) (e : ∀ a, Ψ a ≠ 0 → W (v a) = w) : D.dfrac f v Ψ (W * g) 1 = D.dfrac f v (W ∘ v * Ψ) g 1 := by
    by_cases! n : ∃ a, Ψ a ≠ 0
    · obtain ⟨a, ha⟩ := n
      obtain rfl := e a ha
      exact one h (lt _) e ((kill h hl).2.1 a)
    · exact one h (w := 1) (by simp) (by simp [n]) (by simpa using (near_div (p := p) (u := 1) (w := 1) (by simp) (by simp)).2.2)
  induction T using Finset.induction generalizing Ψ with
  | empty => exact one h 1 fun a ha => by simpa using hT a ha
  | insert w T _ ih =>
    have a := isRationalFractionData_locallyConstant_mul h (lc.comp fun u => if u = w then 1 else 0)
    have b := isRationalFractionData_locallyConstant_mul h (lc.comp fun u => if u = w then 0 else 1)
    have e := congrArg₂ (· + ·) (one a w (by simp +contextual)) (ih b fun x => by have := hT x; simp at this ⊢; tauto)
    simp only [← LinearMap.add_apply] at e
    rw [← (isRationalFractionData_hol_mul a hW).add_left (isRationalFractionData_hol_mul b hW), ← (isRationalFractionData_locallyConstant_mul a lc).add_left (isRationalFractionData_locallyConstant_mul b lc), ← mul_add] at e
    rwa [show _ * Ψ + _ * Ψ = Ψ from ?_] at e
    ext x; by_cases n : W (v x) = w <;> simp [n]

end ArtinSoluble.L.Vec.TwoAux
