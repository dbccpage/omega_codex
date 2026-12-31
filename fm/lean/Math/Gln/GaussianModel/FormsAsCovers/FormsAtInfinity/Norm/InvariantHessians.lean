import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Norm.FibreAtInfinity

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Finset Matrix
open Newton hiding mul
open scoped ContDiff ComplexConjugate

variable {n m : ℕ}

theorem exists_subst (M : Idx n → Idx n → ℂ) :
    ∃ S : Module.End ℂ (ExteriorFockSpace (Idx n)), S exteriorUnit = exteriorUnit ∧ ∀ a w, S (wedge a w) = by₁ (M a) (S w) := by
  obtain ⟨J, vac, step⟩ := exists_exterior (Idx n)
  let F := ExteriorAlgebra.lift ℂ (A := Module.End ℂ (ExteriorFockSpace (Idx n)))
    ⟨by₁ ∘ₗ Fintype.linearCombination ℂ M, fun _ => LinearMap.ext (by₁_twice _)⟩
  refine ⟨F.toLinearMap.flip exteriorUnit ∘ₗ J, by simp [vac], fun a w => ?_⟩
  rw [show wedge a w = by₁ (Pi.single a 1) w by simp [by₁]]
  simp [step, F]

def subst (M : Idx n → Idx n → ℂ) : Module.End ℂ (ExteriorFockSpace (Idx n)) := (exists_subst M).choose

@[simp] theorem subst_exteriorUnit (M : Idx n → _) : subst M exteriorUnit = exteriorUnit := (exists_subst M).choose_spec.1

theorem subst_wedge (M : Idx n → _) (a w) : subst M (wedge a w) = by₁ (M a) (subst M w) := (exists_subst M).choose_spec.2 a w

theorem subst_by₁ (M : Idx n → _) (v w) : subst M (by₁ v w) = by₁ (fun a => ∑ b, M b a * v b) (subst M w) := by
  simp only [by₁_apply, map_sum, map_smul, subst_wedge, smul_sum, smul_smul, sum_smul, mul_comm (v _)]; exact sum_comm

theorem subst_by₂ (M : Idx n → _) (H w) : subst M (by₂ H w) = by₂ (fun a b => ∑ c, ∑ d, M c a * M d b * H c d) (subst M w) := by
  simp only [by₂, map_sum, map_smul, subst_wedge, by₁_apply (M _) (by₁ _ _)]
  simp only [by₁_apply, map_sum, map_smul, smul_sum, smul_smul, mul_sum, sum_smul]
  rw [sum_comm_cycle]
  refine sum_congr rfl fun a _ => sum_comm_cycle.trans (sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_)
  congr 1; ring

theorem subst_diag (f : Idx n → ℂ) (w : ExteriorFockSpace (Idx n)) : subst (fun a => Pi.single a (f a)) w = fun s => (∏ a ∈ s, f a) * w s := by
  refine ExteriorFockSpace.induction (P := fun w => subst _ w = fun s => (∏ a ∈ s, f a) * w s) w ?_ (fun v w p q => ?_) (fun c w p => ?_) fun a w p => ?_ <;> ext s
  · by_cases h : s = ∅ <;> simp [exteriorUnit, h]
  · simp [p, q, mul_add]
  · simp [p, mul_left_comm]
  · by_cases h : a ∈ s <;> simp [subst_wedge, p, by₁, ExteriorFockSpace.wedge_apply, h]
    rw [← mul_prod_erase s f h]; ring

def block (γ : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ) : Period n → Period n → ℂ
  | .inl i, .inl j => if i = j then c else 0
  | .inr k, .inr j => d * γ j k
  | _, _ => 0

def translateRescaleMatrix (γ : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ) : Idx n → Idx n → ℂ
  | .inl b, .inl a => block γ c d b a
  | .inr b, .inr a => conj (block γ c d b a)
  | _, _ => 0

def FixedBy (γ : Matrix (Fin n) (Fin n) ℂ) (w : Point n → ExteriorFockSpace (Idx n)) : Prop := ∀ x, subst (translateRescaleMatrix γ 1 1) (w (translate γ x)) = w x

def translateRescaleCLM (γ : Matrix (Fin n) (Fin n) ℂ) (c d : ℂ) : Point n →L[ℂ] Point n := LinearMap.toContinuousLinearMap
  { toFun x := rescale c d (translate γ x)
    map_add' _ _ := by ext <;> simp [rescale, translate, add_vecMul]
    map_smul' _ _ := by ext <;> simp [rescale, translate, smul_vecMul, mul_left_comm] }

theorem translateRescaleCLM_apply (γ c d) (x : Point n) : translateRescaleCLM γ c d x = rescale c d (translate γ x) := rfl

@[simp] theorem translate_one (x : Point n) : translate 1 x = x := by simp [translate]
@[simp] theorem rescale_one (x : Point n) : rescale 1 1 x = x := by simp [rescale]

variable {γ : Matrix (Fin n) (Fin n) ℂ} {c d ε : ℂ} {h : Point n → ℂ}

theorem der_move (one : c * d = 1) (unit : ‖ε‖ = 1) (f : ContDiff ℝ ∞ h) (s a) :
    der s a (fun x => h (translateRescaleCLM γ (ε * c) (ε * d) x)) = fun x => ∑ b, tw s ε * translateRescaleMatrix γ c d b a * der s b h (translateRescaleCLM γ (ε * c) (ε * d) x) := by
  ext x
  obtain ⟨e, a, rfl⟩ : ∃ e b, a = idx e b := by rcases a with a | a; exacts [⟨false, a, rfl⟩, ⟨true, a, rfl⟩]
  have k : conj ε * ε = 1 := by simp [Complex.conj_mul', unit]
  trans ∑ b, tw e (tw (e != s) ε * block γ c d b a) * der s (idx e b) h (translateRescaleCLM γ (ε * c) (ε * d) x)
  · rw [sum_tw_mul_der_eq_wirtinger, der, show (idx e a).isRight = e by cases e <;> rfl]
    refine wirtinger_eq_of_eq_on_line (diff (f.comp ((translateRescaleCLM ..).restrictScalars ℝ).contDiff)) (diff f) (fun t => ?_) e
    show h (translateRescaleCLM γ _ _ _) = _
    rw [map_add, map_smul]
    congr 3
    rcases s <;> rcases e <;> rcases a with a | a <;> ext <;>
      simp [translateRescaleCLM_apply, rescale, translate, vec, idx, dir, slide, du, block, sign, vecMul, dotProduct, Pi.single_apply, ← mul_sum] <;> grind
  · rw [Fintype.sum_sum_type (α₁ := Period n)]
    rcases s <;> rcases e <;> simp [idx, translateRescaleMatrix, -Fintype.sum_sum_type]

theorem hessianMatrix_translateRescale (one : c * d = 1) (unit : ‖ε‖ = 1) (f : ContDiff ℝ ∞ h) (x) : hessianMatrix (fun x => h (translateRescaleCLM γ (ε * c) (ε * d) x)) x =
    fun a b => ∑ p, ∑ q, translateRescaleMatrix γ c d p a * translateRescaleMatrix γ c d q b * hessianMatrix h (translateRescaleCLM γ (ε * c) (ε * d) x) p q := by
  have k : conj ε * ε = 1 := by simp [Complex.conj_mul', unit]
  have r (a b) : der false a (der true b fun x => h (translateRescaleCLM γ (ε * c) (ε * d) x)) x =
      ∑ q, ∑ p, translateRescaleMatrix γ c d p a * translateRescaleMatrix γ c d q b * der false p (der true q h) (translateRescaleCLM γ (ε * c) (ε * d) x) := by
    have s (q) : ContDiff ℝ ∞ fun x => der true q h (translateRescaleCLM γ (ε * c) (ε * d) x) := (contDiff_der f true q).comp ((translateRescaleCLM ..).restrictScalars ℝ).contDiff
    rw [der_move one unit f, der, wirtingerDeriv_sum fun q _ => diff (contDiff_const.mul (s q))]
    refine sum_congr rfl fun q _ => (congrFun (der_const_mul (s q) _ false a) x).trans ?_
    rw [der_move one unit (contDiff_der f true q), mul_sum]
    refine sum_congr rfl fun p _ => ?_
    simp only [tw_true, tw_false]; grind
  ext a b
  simp only [hessianMatrix, curl, r, mul_sub, sum_sub_distrib, mul_comm (translateRescaleMatrix γ c d _ b)]
  rw [sum_comm]

def hessProd (k : Fin m → Fn n) (x : Point n) : ExteriorFockSpace (Idx n) := (List.ofFn k).foldr (fun h => by₂ (hessianMatrix (cx h) x)) exteriorUnit

theorem hessProd_zero (k : Fin 0 → Fn n) (x) : hessProd k x = exteriorUnit := rfl

theorem hessProd_succ (k : Fin (m + 1) → Fn n) (x) : hessProd k x = by₂ (hessianMatrix (cx (k 0)) x) (hessProd (fun i => k i.succ) x) := by
  rw [hessProd, List.ofFn_succ]; rfl

theorem closed_hessProd (k : Fin m → Fn n) : IsSmoothClosedForm (hessProd k) := by
  unfold hessProd
  induction List.ofFn k with
  | nil => exact closed_const₂ _
  | cons h _ ih => exact ih.hess (smooth h)

def monomial (h : Fn n) (k : Fin m → Fn n) (x : Point n) : ExteriorFockSpace (Idx n) := cx h x • hessProd k x

abbrev Jet (n : ℕ) := ExteriorFockSpace (Idx n) × ExteriorFockSpace (Idx n) × ExteriorFockSpace (Idx n) × ExteriorFockSpace (Idx n)

def jet (w : Point n → ExteriorFockSpace (Idx n)) (x : Point n) : Jet n := (w x, D₁ w x, D₂ w x, D₁ (D₂ w) x)

theorem monomial_move (one : c * d = 1) (unit : ‖ε‖ = 1) {h : Fn n} {k : Fin m → Fn n} (p : ∀ x, h.1 (translateRescaleCLM γ (ε * c) (ε * d) x) = h.1 x)
    (q : ∀ i x, (k i).1 (translateRescaleCLM γ (ε * c) (ε * d) x) = (k i).1 x) (x) :
    subst (translateRescaleMatrix γ c d) (monomial h k (translateRescaleCLM γ (ε * c) (ε * d) x)) = monomial h k x := by
  rw [monomial, map_smul, cx, p]
  refine congrArg (cx h x • ·) ?_
  induction m with
  | zero => exact subst_exteriorUnit _
  | succ m ih =>
    rw [hessProd_succ, hessProd_succ, subst_by₂, ih fun i => q i.succ, ← hessianMatrix_translateRescale one unit (smooth _)]
    simp only [cx, q]; rfl

theorem fixedBy_monomial {h : Fn n} {k : Fin m → Fn n} (p : ∀ x, h.1 (translate γ x) = h.1 x)
    (q : ∀ i x, (k i).1 (translate γ x) = (k i).1 x) : FixedBy γ (monomial h k) := fun x => by
  simpa [translateRescaleCLM_apply] using monomial_move (γ := γ) (h := h) (k := k) (mul_one 1) norm_one (by simpa only [translateRescaleCLM_apply, mul_one, rescale_one])
    (by simpa only [translateRescaleCLM_apply, mul_one, rescale_one]) x

theorem exists_root (e : ‖c * d‖ = 1) : ∃ ε : ℂ, ‖ε‖ = 1 ∧ c * d = ε ^ 2 := by
  obtain ⟨t, e⟩ := (Complex.norm_eq_one_iff _).1 e
  exact ⟨_, Complex.norm_exp_ofReal_mul_I (t / 2), by rw [← e, ← Complex.exp_nat_mul]; push_cast; ring_nf⟩

def radial (x : Point n) (e : Bool) : Module.End ℂ (ExteriorFockSpace (Idx n)) := ∑ a, tw e (euler x a) • (contract (idx e a)).toLinearMap

theorem radial_apply (x : Point n) (e w) : radial x e w = ∑ a, tw e (euler x a) • contract (idx e a) w := by simp [radial]

theorem radial_wedge (x : Point n) (e b w) :
    radial x e (wedge b w) = (∑ a, if idx e a = b then tw e (euler x a) else 0) • w - wedge b (radial x e w) := by
  simp only [radial_apply, eq_sub_of_add_eq (ExteriorFockSpace.contract_wedge _ b w), smul_sub, sum_sub_distrib, map_sum, map_smul, sum_smul, ite_smul,
    smul_ite, smul_zero, zero_smul]

theorem radial_hessProd (k : Fin m → Fn n) (x e) : radial x e (hessProd k x) = 0 := by
  induction m with
  | zero => simp [hessProd_zero, radial_apply]
  | succ m ih =>
    have p (a) : ∑ b, 2⁻¹ * hessianMatrix (cx (k 0)) x a b * ∑ c, (if idx e c = b then tw e (euler x c) else 0) = 0 := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, mul_assoc, ← mul_sum, mul_comm _ (tw e _)]
      simp only [mul_left_comm (tw e _), ← mul_sum, mem_horizontal.1 (hessianMatrix_mem_horizontal (smooth (k 0)) (phase_invariant _) a) e, mul_zero]
    have skew (a b) : hessianMatrix (cx (k 0)) x a b = -hessianMatrix (cx (k 0)) x b a := (neg_sub ..).symm
    simp only [hessProd_succ, by₂, map_sum, map_smul, radial_wedge, ih, map_zero, sub_zero, smul_sub, sum_sub_distrib, smul_smul]
    rw [sum_comm]
    simp only [← sum_smul, p, zero_smul, sum_const_zero, sub_zero]
    refine sum_eq_zero fun b _ => smul_eq_zero_of_left ?_ _
    rw [← neg_eq_zero, ← sum_neg_distrib]
    exact (sum_congr rfl fun a _ => by rw [skew a b]; ring).trans (p b)

theorem translateRescaleMatrix_one : translateRescaleMatrix (n := n) 1 (c / ε) (d / ε) = fun a => Pi.single a (factorOf c d ε a) := by
  ext ((a | a) | (a | a)) ((b | b) | (b | b)) <;> by_cases h : a = b <;> simp [translateRescaleMatrix, block, factorOf, h, one_apply, eq_comm (a := b)]

theorem isLeafForm_monomial (h : Fn n) (k : Fin m → Fn n) : IsLeafForm (monomial h k) := by
  have r (e x) : radial x e (monomial h k x) = 0 := by rw [monomial, map_smul, radial_hessProd, smul_zero]
  simp only [radial_apply] at r
  refine ⟨fun c d ε unit e x s => ?_, r false, r true⟩
  have ne : ε ≠ 0 := by rintro rfl; simp at unit
  have l (x : Point n) : translateRescaleCLM 1 (ε * (c / ε)) (ε * (d / ε)) x = rescale c d x := by simp [translateRescaleCLM_apply, mul_div_cancel₀ _ ne]
  have inv (h : Fn n) (x) := l x ▸ h.2.2 c d (by simp [e, unit]) x
  rw [← monomial_move (γ := 1) (c := c / ε) (d := d / ε) (by grind) unit (inv h) (fun i => inv (k i)) x, l, translateRescaleMatrix_one, subst_diag]

end FormsAsCovers.Infinity.Norm
