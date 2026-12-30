import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.PseudoMeasures
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.ArrangementDefs
noncomputable section
namespace ArtinAllFields.SphereSpectrum.PerfectRings
open Topology Function Filter
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
open Meas
variable {p : ℕ} [hp : Fact p.Prime] {E 𝔞 𝔟 k J : Type} [Field E] [CharZero E] [Field k] [CharP k p] [TopologicalSpace k] [DiscreteTopology k]
  [AddCommGroup 𝔞] [Module E 𝔞] [TopologicalSpace 𝔞] [Tate 𝔞] [ContinuousConstSMul E 𝔞]
  [AddCommGroup 𝔟] [Module E 𝔟] [TopologicalSpace 𝔟] [Tate 𝔟] [ContinuousConstSMul E 𝔟] [Fintype J] [DecidableEq J]

variable (𝔟) in
def line (v : J → E) : 𝔟 →ₜ+ (J → 𝔟) := ⟨.mk' (fun y i => v i • y) fun _ _ => funext fun _ => smul_add .., continuous_pi fun _ => continuous_const_smul _⟩

variable (𝔟) in
def form (v : J → E) : (J → 𝔟) →ₜ+ 𝔟 := ⟨.mk' (fun y => ∑ i, v i • y i) (by simp [Finset.sum_add_distrib]), (by fun_prop : Continuous fun y : J → 𝔟 => ∑ i, v i • y i)⟩

variable (𝔟) in
def mat (A : Matrix J J E) : (J → 𝔟) →ₜ+ (J → 𝔟) :=
  ⟨.mk' (fun y i => form 𝔟 (A i) y) fun _ _ => funext fun _ => map_add .., continuous_pi fun i => (form 𝔟 (A i)).continuous⟩

variable {v w : J → E}

theorem line_apply (y : 𝔟) (i) : line 𝔟 v y i = v i • y := rfl
theorem form_apply (y : J → 𝔟) : form 𝔟 v y = ∑ i, v i • y i := rfl
theorem mat_apply (A : Matrix J J E) (y : J → 𝔟) (i) : mat 𝔟 A y i = form 𝔟 (A i) y := rfl
@[simp] theorem form_line (y : 𝔟) : form 𝔟 v (line 𝔟 w y) = (v ⬝ᵥ w) • y := by simp [form_apply, line_apply, dotProduct, Finset.sum_smul, mul_smul]
@[simp] theorem form_single (y : J → 𝔟) (i) : form 𝔟 (Pi.single i (1 : E)) y = y i := by simp [form_apply, Pi.single_apply]
@[simp] theorem line_single (y : 𝔟) (i : J) : line 𝔟 (Pi.single i (1 : E)) y = Pi.single i y := by ext; simp [line_apply, Pi.single_apply]
theorem mat_line (A : Matrix J J E) (y : 𝔟) : mat 𝔟 A (line 𝔟 v y) = line 𝔟 (A.mulVec v) y := funext fun _ => form_line y

theorem form_mat (A : Matrix J J E) (y : J → 𝔟) : form 𝔟 v (mat 𝔟 A y) = form 𝔟 (Matrix.vecMul v A) y := by
  simp only [form_apply, mat_apply, Matrix.vecMul, dotProduct, Finset.sum_smul, Finset.smul_sum, mul_smul]; exact Finset.sum_comm

theorem mat_mat (A B : Matrix J J E) (y : J → 𝔟) : mat 𝔟 A (mat 𝔟 B y) = mat 𝔟 (A * B) y := funext fun _ => form_mat B y
@[simp] theorem mat_one (y : J → 𝔟) : mat 𝔟 (1 : Matrix J J E) y = y := by ext; simp [mat_apply, form_apply, Matrix.one_apply]

theorem exists_dot (h : v ≠ 0) : ∃ ξ, ξ ⬝ᵥ v = 1 :=
  let ⟨i, (n : v i ≠ 0)⟩ := ne_iff.1 h
  ⟨Pi.single i (v i)⁻¹, by simp [n]⟩

theorem split_line (h : v ≠ 0) : Split (line 𝔟 v) := let ⟨ξ, e⟩ := exists_dot h; ⟨form 𝔟 ξ, by simp [e]⟩
theorem split_mat (γ : GL J E) : Split (mat 𝔟 γ.val) := ⟨mat 𝔟 γ⁻¹.val, fun _ => by rw [mat_mat, γ.inv_mul, mat_one]⟩

def onLine (h : v ≠ 0) : PseudoMeasure 𝔟 k →ₐ[k] PseudoMeasure (J → 𝔟) k := PseudoMeasure.map (split_line h)

def glPs (γ : GL J E) : PseudoMeasure (J → 𝔟) k →ₐ[k] PseudoMeasure (J → 𝔟) k := PseudoMeasure.map (split_mat γ)

def conj {X Y A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (σ : A →ₐ[k] B) (q : Y → X) : (X → A) →ₐ[k] Y → B :=
  Pi.algHom k _ fun y => σ.comp (Pi.evalAlgHom k _ (q y))

@[simp] theorem conj_apply {X Y A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (σ : A →ₐ[k] B) (q : Y → X) (f y) : conj σ q f y = σ (f (q y)) := rfl

variable (𝔞 𝔟 k J) in
abbrev PseudoMeasureFunctions : Type := (J → 𝔞) → PseudoMeasure (J → 𝔟) k

def pull (h : v ≠ 0) : (𝔞 → PseudoMeasure 𝔟 k) →ₐ[k] PseudoMeasureFunctions 𝔞 𝔟 k J := conj (onLine h) (form 𝔞 v)

def glAmbientAction (γ : GL J E) : PseudoMeasureFunctions 𝔞 𝔟 k J →ₐ[k] PseudoMeasureFunctions 𝔞 𝔟 k J := conj (glPs γ) (mat 𝔞 γ.val.transpose)

variable (𝔟 k) in
def Lam (S : Set (J → E)) : Subalgebra k (PseudoMeasure (J → 𝔟) k) := reg _ k ⊔ Algebra.adjoin k {f | ∃ v ∈ S, ∃ h : v ≠ 0, ∃ g ∈ pole 𝔟 k, onLine h g = f}

variable (𝔞 𝔟 k) in
def DirectionConstantSubalgebra (ξ : J → E) : Subalgebra k (PseudoMeasureFunctions 𝔞 𝔟 k J) :=
  Reg _ _ k ⊓ (⨅ t, (conj (.id k _) (· + line 𝔞 ξ t)).equalizer (.id k _)) ⊓ ⨅ x, ((onGrp k (form 𝔟 ξ).toAddMonoidHom.ker).map ps).comap (Pi.evalAlgHom k _ x)

namespace Kernel
variable [One 𝔞] [One 𝔟] (D : Kernel p E 𝔞 𝔟 k)

def pol (φ : 𝔟 → k) : PseudoMeasure 𝔟 k := Classical.epsilon fun g => ∀ a : E, Periodic φ (a • 1) → ps (.of fun ψ => D.β a fun l => φ l * ψ l) = τ k (a • 1) * g

def katz (φ : 𝔞 × 𝔟 → k) : Meas 𝔟 k := .of fun ψ => D.μ fun y => φ y * ψ y.2

def kr (φ : 𝔞 × 𝔟 → k) (x : 𝔞) : PseudoMeasure 𝔟 k := ps (D.katz fun y => φ (y + (x, 0))) + D.pol fun l => φ (x, l)

def fn (b : E) (φ : 𝔞 × 𝔟 → k) (x : 𝔞) : PseudoMeasure 𝔟 k := D.kr (dif (b • 1, 0) φ) x + algebraMap k _ (D.α b fun y => φ (y + x, 0))

def curve : Subalgebra k (𝔞 → PseudoMeasure 𝔟 k) := Algebra.adjoin k (D.fn 1 '' {φ | IsSch φ})

variable (J) in
def arr : Arr E (J → E) k (PseudoMeasureFunctions 𝔞 𝔟 k J) := ⟨fun v => ⨆ h : v ≠ 0, D.curve.map (pull h), Reg _ _ k, fun ξ => DirectionConstantSubalgebra 𝔞 𝔟 k fun i => ξ (Pi.single i 1)⟩

end Kernel

variable (E) in
abbrev std (i : J) : J → E := Pi.single i 1

variable (E) in
theorem std_ne (i : J) : std E i ≠ 0 := by simp

variable (E) in
structure IsRes [One 𝔟] (ρ : ((J → 𝔟) → k) → PseudoMeasure (J → 𝔟) k) : Prop where
  mem : ∀ φ, IsSch φ → ρ φ ∈ Lam 𝔟 k (.range (std E))
  lin : ∀ (c : k) φ ψ, IsSch φ → IsSch ψ → ρ (c • φ + ψ) - (c • ρ φ + ρ ψ) ∈ lower (Lam 𝔟 k) (std E)
  move : ∀ (a : J → E) φ, IsSch φ → ρ (fun l => φ (l - line 𝔟 a 1)) - ps (δ k (line 𝔟 a 1)) * ρ φ ∈ lower (Lam 𝔟 k) (std E)
  scal : ∀ a : Eˣ, ∃ c : k, ∀ φ, IsSch φ → ρ (fun l => φ ((a : E)⁻¹ • l)) - c • glPs (Matrix.GeneralLinearGroup.scalar J a) (ρ φ) ∈ lower (Lam 𝔟 k) (std E)
  ne : ∃ φ, IsSch φ ∧ ρ φ ∉ lower (Lam 𝔟 k) (std E)

end ArtinAllFields.SphereSpectrum.PerfectRings
