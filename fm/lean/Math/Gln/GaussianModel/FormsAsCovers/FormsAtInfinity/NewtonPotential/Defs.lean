import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.NewtonPotential.SmoothForms
import Mathlib.LinearAlgebra.Matrix.SchurComplement

noncomputable section

namespace FormsAsCovers.Infinity.Newton

open Finset Matrix
open scoped ContDiff ComplexConjugate

variable {n : ℕ}

def gC (i k : Fin n) : Coef n := .of (fun x => x.1 i k) fun _ _ => by fun_prop
def pC (i : Fin n) : Coef n := .of (fun x => x.2.1 i) fun _ _ => by fun_prop
def αC (k : Fin n) : Coef n := .of (fun x => x.2.2 k) fun _ _ => by fun_prop
def detCoef : Coef n := .of detAt fun _ _ => contDiff_detAt.contDiffAt

def invEntryCoef (k i : Fin n) : Coef n := .of (fun x => (Matrix.of x.1)⁻¹ k i) fun x hx => by
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, adjugate_apply]
  refine (contDiff_detAt.contDiffAt.inv hx.2).mul (ContDiff.contDiffAt ?_)
  simp only [Matrix.det_apply', updateRow_apply, Matrix.of_apply]
  exact ContDiff.sum fun _ _ => contDiff_const.mul (contDiff_prod fun _ _ => by
    split_ifs <;> fun_prop)

def βC (i : Fin n) : Coef n := ∑ k, αC k * invEntryCoef k i
def yC : Coef n := ∑ i, βC i * pC i

def len (p : Fin n → ℂ) : ℝ := √(∑ i, ‖p i‖ ^ 2)

lemma len_pos {p : Fin n → ℂ} (h : p ≠ 0) : 0 < len p := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  exact Real.sqrt_pos.2 (sum_pos' (fun _ _ => by positivity) ⟨i, mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩)

lemma len_sq (p : Fin n → ℂ) : (len p : ℂ) ^ 2 = ∑ i, conj (p i) * p i := by
  rw [← Complex.ofReal_pow, len, Real.sq_sqrt (by positivity)]
  simp [Complex.conj_mul']

lemma contDiffAt_len_inv {p : Fin n → ℂ} (h : p ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : Fin n → ℂ => (len p : ℂ)⁻¹) p := by
  have s : ContDiffAt ℝ ∞ (len (n := n)) p :=
    (ContDiffAt.sum fun i _ => (contDiffAt_apply ℝ ℂ i p).norm_sq ℝ).sqrt (Real.sqrt_pos.1 (len_pos h)).ne'
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp p s).inv (by simpa using (len_pos h).ne')

def ell (p : Fin n → ℂ) (a j : Fin n) : ℂ :=
  (len p : ℂ)⁻¹ * ((if a = j then 1 else 0) - (len p : ℂ)⁻¹ ^ 2 * p a * conj (p j))

lemma contDiffAt_ell {p : Fin n → ℂ} (h : p ≠ 0) (a j : Fin n) :
    ContDiffAt ℝ ∞ (fun p => ell p a j) p :=
  (contDiffAt_len_inv h).mul (contDiffAt_const.sub ((((contDiffAt_len_inv h).pow 2).mul
    (contDiffAt_apply ℝ ℂ a p)).mul ((contDiff_tw true).contDiffAt.comp p (contDiffAt_apply ℝ ℂ j p))))

def ellCoef (a j : Fin n) : Coef n := .of (fun x => ell x.2.1 a j) fun x hx =>
  ContDiffAt.comp (g := fun p => ell p a j) x (contDiffAt_ell hx.1 a j) contDiffAt_snd.fst

def reciprocalLengthCoef : Coef n := .of (fun x => (len x.2.1 : ℂ)⁻¹) fun x hx =>
  ContDiffAt.comp (g := fun p => (len p : ℂ)⁻¹) x (contDiffAt_len_inv hx.1) contDiffAt_snd.fst

section
variable (x : Point n) (i k : Fin n)
@[simp] lemma gC_apply : gC i k x = x.1 i k := rfl
@[simp] lemma pCoord_apply : pC i x = x.2.1 i := rfl
@[simp] lemma αC_apply : αC k x = x.2.2 k := rfl
@[simp] lemma detCoef_apply : detCoef x = detAt x := rfl
@[simp] lemma invEntryCoef_apply : invEntryCoef k i x = (Matrix.of x.1)⁻¹ k i := rfl
@[simp] lemma ellCoef_apply : ellCoef i k x = ell x.2.1 i k := rfl
@[simp] lemma reciprocalLengthCoef_apply : reciprocalLengthCoef x = (len x.2.1 : ℂ)⁻¹ := rfl
lemma βC_apply : βC i x = (x.2.2 ᵥ* (Matrix.of x.1)⁻¹) i := by simp [βC, vecMul, dotProduct]
@[simp] lemma yC_apply_eq_yAt : yC x = yAt x := by
  have : yC x = (x.2.2 ᵥ* (Matrix.of x.1)⁻¹) ⬝ᵥ x.2.1 := by simp [yC, βC_apply, dotProduct]
  rw [this, ← dotProduct_mulVec, Matrix.inv_def, smul_mulVec, dotProduct_smul]
  simp [yAt, detAt, div_eq_inv_mul]
end

def baseOf (x : Point n) : (Fin n → ℂ) × ℂ × ℂ := (x.2.1, detAt x, yAt x)

def IsBase (h : Coef n) : Prop := ∃ H : (Fin n → ℂ) × ℂ × ℂ → ℂ,
  (∀ z, z.1 ≠ 0 → z.2.1 ≠ 0 → ContDiffAt ℝ ∞ H z) ∧ ∀ x ∈ dom n, h x = H (baseOf x)

def frameAt (x ξ : Point n) : Point n :=
  (fun i k => ∑ j, ξ.1 i j * x.1 j k, ξ.2.1, fun k => ∑ j, ξ.2.2 j * x.1 j k)

lemma contDiff_frameAt : ContDiff ℝ ∞ fun z : Point n × Point n => frameAt z.1 z.2 := by
  unfold frameAt; fun_prop

def SmoothVectorField.frame (ξ : SmoothVectorField n) : SmoothVectorField n := ⟨fun x => frameAt x (ξ x), fun x hx =>
  ContDiffAt.comp (g := fun z : Point n × Point n => frameAt z.1 z.2) x contDiff_frameAt.contDiffAt
    (contDiffAt_id.prodMk (ξ.smooth x hx))⟩

def constV (ξ : Point n) : SmoothVectorField n := ⟨fun _ => ξ, fun _ _ => contDiffAt_const⟩

def frameV (ξ : Point n) : SmoothVectorField n := (constV ξ).frame

def slideVectorField (a : Period n) : SmoothVectorField n := ⟨fun x => slide x a, fun _ _ => by
  cases a <;> simp only [slide] <;> fun_prop⟩

@[simp] lemma constV_apply (ξ x : Point n) : constV ξ x = ξ := rfl
@[simp] lemma frameV_apply (ξ x : Point n) : frameV ξ x = frameAt x ξ := rfl
@[simp] lemma slideVectorField_apply (a) (x : Point n) : slideVectorField a x = slide x a := rfl

abbrev Flat (n : ℕ) := Period n → ℂ

def proj (p w : Fin n → ℂ) (j : Fin n) : ℂ := ∑ a, w a * ell p a j

def gen (v : Flat n) (p : Fin n → ℂ) : Point n :=
  (fun i j => p i * proj p (fun a => v (.inl a)) j, 0, proj p fun a => v (.inr a))

lemma contDiffAt_gen {z : Flat n × (Fin n → ℂ)} (h : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun z : Flat n × (Fin n → ℂ) => gen z.1 z.2) z := by
  have l (a j : Fin n) : ContDiffAt ℝ ∞ (fun z : Flat n × (Fin n → ℂ) => ell z.2 a j) z :=
    ContDiffAt.comp (g := fun p => ell p a j) z (contDiffAt_ell h a j) contDiffAt_snd
  have s (f : Fin n → Period n) (j) :
      ContDiffAt ℝ ∞ (fun z : Flat n × (Fin n → ℂ) => proj z.2 (fun a => z.1 (f a)) j) z :=
    ContDiffAt.sum fun a _ => ContDiffAt.mul (by fun_prop) (l a j)
  exact (contDiffAt_pi.2 fun i => contDiffAt_pi.2 fun j => ContDiffAt.mul (by fun_prop) (s .inl j)).prodMk
    (contDiffAt_const.prodMk (contDiffAt_pi.2 (s .inr)))

def flatVectorField (v : Flat n) : SmoothVectorField n := SmoothVectorField.frame ⟨fun x => gen v x.2.1, fun x hx =>
  ContDiffAt.comp (g := fun z : Flat n × (Fin n → ℂ) => gen z.1 z.2) (f := fun x : Point n => (v, x.2.1)) x
    (contDiffAt_gen hx.1) (by fun_prop)⟩

lemma flatVectorField_apply (v) (x : Point n) : flatVectorField v x = frameAt x (gen v x.2.1) := rfl

def shift (v : Flat n) (x : Point n) : Point n := x + frameAt x (gen v x.2.1)

def flatDeriv (e : Bool) (v : Flat n) : FormOperator n := wd e (flatVectorField v)

def wedgeOp (e : Bool) (h : Period n → Coef n) : FormOperator n :=
  ∑ a, mul ((h a).bar e) * cliff (wedge (idx e a))

def contractOp (e : Bool) (h : Period n → Coef n) : FormOperator n :=
  ∑ a, mul ((h a).bar e) * cliff (contract (idx e a))

def coframe : Period n → Period n → Coef n
  | .inl i => Sum.elim (Pi.single i 1) 0
  | .inr i => Sum.elim 0 fun k => invEntryCoef k i

def dualFrame : Period n → Period n → Coef n
  | .inl i => Sum.elim (Pi.single i 1) 0
  | .inr i => Sum.elim 0 (gC i)

def del (e : Bool) : FormOperator n := ∑ a, cliff (wedge (idx e a)) * wd e (constV (dir a))

def theta (e : Bool) : FormOperator n := ∑ a, cliff (wedge (idx e a)) * wd e (slideVectorField a)

def d₁ : FormOperator n := del false + theta true

def d₂ : FormOperator n := del true - theta false

lemma d₁_apply (W : Forms n) {x} (hx : x ∈ dom n) : d₁ W x = D₁ W x := by
  simp [d₁, del, theta, D₁, wd_apply hx, wirtinger_false_eq_dHol, wirtinger_true_eq_dAnti, idx, sum_add_distrib, -Fintype.sum_sum_type]

lemma d₂_apply (W : Forms n) {x} (hx : x ∈ dom n) : d₂ W x = D₂ W x := by
  simp [d₂, del, theta, D₂, wd_apply hx, wirtinger_false_eq_dHol, wirtinger_true_eq_dAnti, idx, -Fintype.sum_sum_type]

def hat (K : FormOperator n) : FormOperator n := d₁ * d₂ * K - d₁ * K * d₂ + d₂ * K * d₁ - K * d₂ * d₁

inductive IsGen : FormOperator n → Prop
  | base {h : Coef n} : IsBase h → IsGen (mul h)
  | beta (e : Bool) (i : Fin n) : IsGen (mul ((βC i).bar e))
  | der (e : Bool) (ξ : Point n) : IsGen (wd e (frameV ξ))
  | wedge (e : Bool) (a : Period n) : IsGen (wedgeOp e (coframe a))
  | contract (e : Bool) (a : Period n) : IsGen (contractOp e (dualFrame a))

def ops (n : ℕ) : Subalgebra ℂ (FormOperator n) := Algebra.adjoin ℂ {B | IsGen B}

lemma IsGen.mem {B : FormOperator n} (h : IsGen B) : B ∈ ops n := Algebra.subset_adjoin h

def size (x : Point n) : ℝ := ‖x.2.1‖ + ‖x.2.1‖⁻¹ + ‖detAt x‖ + ‖detAt x‖⁻¹ + ‖yAt x‖

structure IsWeight (N : ℕ) (wt : Point n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ wt x
  shift : ∀ M : ℝ, ∃ C : ℝ, ∀ v, ∀ x ∈ dom n, size x ≤ M → wt (shift v x) ≤ C * (1 + ‖v‖) ^ N * wt x

def tame (wt : Point n → ℝ) (ι : Type*) : Submodule ℂ (ι → Forms n) where
  carrier := {W | ∀ B ∈ ops n, ∀ M : ℝ, ∃ C : ℝ, ∀ i, ∀ x ∈ dom n, size x ≤ M → ‖B (W i) x ∅‖ ≤ C * wt x}
  zero_mem' B _ M := ⟨0, by simp⟩
  add_mem' {W V} w v B b M := by
    obtain ⟨C, c⟩ := w B b M; obtain ⟨D, d⟩ := v B b M
    refine ⟨C + D, fun i x hx s => ?_⟩
    simpa [add_mul] using norm_add_le_of_le (c i x hx s) (d i x hx s)
  smul_mem' a W w B b M := by
    obtain ⟨C, c⟩ := w B b M
    refine ⟨‖a‖ * C, fun i x hx s => ?_⟩
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (c i x hx s) (norm_nonneg a)

def each (ι : Type*) (B : FormOperator n) : (ι → Forms n) →ₗ[ℂ] ι → Forms n := B.compLeft ι

@[simp] lemma each_apply {ι} (B : FormOperator n) (W : ι → Forms n) (i) : each ι B W i = B (W i) := rfl

lemma tame_op {wt : Point n → ℝ} {ι} {W : ι → Forms n} (w : W ∈ tame wt ι) {B : FormOperator n} (b : B ∈ ops n) :
    each ι B W ∈ tame wt ι := fun A a => w (A * B) (mul_mem a b)

def higher {ι : Type*} (M : Submodule ℂ (ι → Forms n)) : ℕ → Submodule ℂ (ι → Forms n)
  | 0 => M
  | k + 1 => ⨆ (e : Bool) (v : Flat n), (higher M k).map (each ι (flatDeriv e v))

def dyWedgeOperator (e : Bool) : FormOperator n :=
  wedgeOp e fun a => detCoef * Sum.elim βC (fun k => ∑ i, invEntryCoef k i * pC i) a

inductive IsEqn (b c : ℂ) : FormOperator n → Prop
  | det (e : Bool) : IsEqn b c (mul ((detCoef - algebraMap ℂ (Coef n) b).bar e))
  | y (e : Bool) : IsEqn b c (mul ((detCoef * yC - algebraMap ℂ (Coef n) c).bar e))
  | dy (e : Bool) : IsEqn b c (dyWedgeOperator e)

def ideal (n : ℕ) (b c : ℂ) : Submodule ℂ (Forms n) :=
  .span ℂ {W | ∃ B V, IsEqn b c B ∧ W = B V}

end FormsAsCovers.Infinity.Newton
