import Gln.GaussianModel.Arakelov.MatrixModules.AdmissibleBundleProduct

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov
open Filter Function RamanujanBound RamanujanBound.Variety Arakelov.Graded Graded.Mod
open Maass (Scale)
open GaussianFoundations (Site)
open QuaternionForms (Gauge)
open Fintype (card)
open scoped ENNReal
variable {τ : Scale} {O O' K ι κ ν : Type} [Ring O] [Ring O'] [Ring K] [Fintype ι] [Fintype κ]

variable (O K) in
structure Value where
  carrier : Type
  [group : AddCommGroup carrier]
  [module : Module K carrier]
  op : Oᵐᵒᵖ →+* Module.End K carrier

attribute [instance] Value.group Value.module
instance : CoeSort (Value O K) Type := ⟨Value.carrier⟩

namespace Value
variable (Q : Value O K) {Q' : Value O K} (μ : Gauge K)

@[simps] def rules {M : Type} [AddCommGroup M] [Module K M] (f : Oᵐᵒᵖ → M →ₗ[K] M) (one : ∀ m, f 1 m = m) (add : ∀ x y m, f (x + y) m = f x m + f y m)
    (mul : ∀ x y m, f (x * y) m = f x (f y m)) : Oᵐᵒᵖ →+* Module.End K M where
  toFun := f
  map_one' := LinearMap.ext one
  map_add' x y := LinearMap.ext (add x y)
  map_mul' x y := LinearMap.ext (mul x y)
  map_zero' := LinearMap.ext (by simpa using add 0 0)

abbrev comap (θ : O' →+* O) : Value O' K := ⟨Q, Q.op.comp θ.op⟩
abbrev pi (Q : ν → Value O K) : Value O K := ⟨∀ j, Q j, rules (fun x => .pi fun j => (Q j).op x ∘ₗ .proj j) (by simp [funext_iff]) (by simp [funext_iff]) (by simp [funext_iff])⟩
def Stable (X : Submodule K Q) : Prop := ∀ x, ∀ m ∈ X, Q.op x m ∈ X
abbrev sub {X} (h : Q.Stable X) : Value O K := ⟨X, rules (fun x => (Q.op x).restrict (h x)) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff]) (by simp [Subtype.ext_iff])⟩
abbrev quot {X} (h : Q.Stable X) : Value O K := have s := Submodule.Quotient.mk_surjective X
  ⟨Q ⧸ X, rules (fun x => X.mapQ X (Q.op x) (h x)) (s.forall.2 (by simp)) (fun _ _ => s.forall.2 (by simp)) fun _ _ => s.forall.2 (by simp)⟩
variable (O) in
abbrev self : Value O O := ⟨O, (RingEquiv.moduleEndSelf O).toRingHom⟩

def Linear (Q' : Value O K) (φ : Q →ₗ[K] Q') : Prop := ∀ x m, φ (Q.op x m) = Q'.op x (φ m)

def mat : Matrix ι ν O →+ (ι → Q) →ₗ[K] ν → Q :=
  .mk' (fun f => .pi fun k => ∑ j, Q.op (.op (f j k)) ∘ₗ .proj j) fun _ _ => LinearMap.ext fun _ => funext (by simp [Finset.sum_add_distrib])

variable {f : Matrix ι κ O} {g : Matrix κ ν O}
theorem mat_apply (m k) : Q.mat g m k = ∑ j, Q.op (.op (g j k)) (m j) := by simp [mat]
@[simp] theorem mat_one [DecidableEq ι] (m) : Q.mat (1 : Matrix ι ι O) m = m := funext fun k => by rw [mat_apply, Fintype.sum_eq_single k] <;> simp +contextual
theorem mat_mat (m) : Q.mat g (Q.mat f m) = Q.mat (f * g) m := funext fun _ => by simpa [mat_apply, Matrix.mul_apply] using Finset.sum_comm
theorem mat_comap (θ : O' →+* O) (f : Matrix ι ν O') : (Q.comap θ).mat f = Q.mat (f.map θ) := rfl
@[simp] theorem self_mat : (self O).mat g = g.vecMulLinear := LinearMap.ext fun _ => funext fun _ => mat_apply ..

variable {Q} in
theorem Linear.mat {φ} (h : Q.Linear Q' φ) (m) : φ ∘ Q.mat g m = Q'.mat g (φ ∘ m) := funext (by simp [mat_apply, h _ _])
variable {Q} in
theorem Linear.ker {φ} (h : Q.Linear Q' φ) : Q.Stable φ.ker := by simp +contextual [Stable, h _ _]
variable {Q} in
theorem Linear.range {φ} (h : Q.Linear Q' φ) : Q'.Stable φ.range := fun _ _ ⟨_, e⟩ => ⟨_, e ▸ h ..⟩

abbrev length : ℝ≥0∞ := μ (⊤ : Submodule K Q) ⊥
def rank (f : Matrix ι ν O) : ℝ≥0∞ := μ (Q.mat f).range ⊥

theorem _root_.QuaternionForms.Gauge.top_pi (M : Type) [AddCommGroup M] [Module K M] : μ (⊤ : Submodule K (ι → M)) ⊥ = card ι * μ (⊤ : Submodule K M) ⊥ := by
  simpa [-QuaternionForms.Gauge.pi] using μ.pi (M := fun _ : ι => M) (fun _ => ⊤) fun _ => ⊥

theorem le_length (X Y : Submodule K (ι → Q)) : μ X Y ≤ card ι * Q.length μ := (μ.mono le_top bot_le).trans (μ.top_pi Q).le

end Value

theorem exists_contraction {A : Type} [CommRing A] {P : (τ → A) → Prop} [RingClosed P] {V : τ → Type} [∀ i, Fintype (V i)] (poly : τ.Poly (card <| V ·))
    (w : ∀ i, V i → ℕ) {n} (lt : ∀ i v, w i v < n) {D e : ∀ i, Matrix (V i) (V i) A} (hD : Entries P D) (he : Entries P e) (up : ∀ i u v, w i v ≤ w i u → D i u v = 0)
    (rel : ∀ᶠ i in τ.𝒰, D i * D i = 0 ∧ e i * D i = D i ∧ D i * e i = D i ∧ e i * e i = e i)
    (solve : ∀ E : ∀ i, Matrix (V i) (V i) A, Entries P E → (∀ᶠ i in τ.𝒰, E i * D i = 0) → ∃ b, Entries P b ∧ ∀ᶠ i in τ.𝒰, b i * D i = E i * e i) :
    ∃ h : ∀ i, Matrix (V i) (V i) A, Entries P h ∧ ∀ᶠ i in τ.𝒰, D i * h i + h i * D i = e i := by
  classical
  have mul {f g : ∀ i, Matrix (V i) (V i) A} (a : Entries P f) (b : Entries P g) : Entries P fun i => f i * g i := a.mul b poly RingClosed.mul
  suffices ∀ k ≤ n, ∃ h : ∀ i, Matrix (V i) (V i) A, Entries P h ∧ ∀ᶠ i in τ.𝒰, h i * e i = h i ∧ ∀ u v, k ≤ w i u → (e i - (D i * h i + h i * D i)) u v = 0 from
    (this 0 n.zero_le).imp fun _ => .imp_right (·.mono fun _ h => (sub_eq_zero.1 (Matrix.ext (h.2 · · (Nat.zero_le _)))).symm)
  intro k l
  induction l using Nat.decreasingInduction with
  | self => exact ⟨_, .zero, .of_forall fun i => ⟨zero_mul _, fun u _ l => ((lt i u).not_ge l).elim⟩⟩
  | of_succ k _ H =>
    obtain ⟨h, m, H⟩ := H
    let π (i : τ) : Matrix (V i) (V i) A := .diagonal fun u => if w i u = k then 1 else 0
    have p : Entries P π := .const RingClosed.one fun _ _ _ => by simp only [π, Matrix.diagonal_apply]; split_ifs <;> simp
    obtain ⟨b, m', eq⟩ := solve _ (mul p (he.sub ((mul hD m).add (mul m hD)))) <| by
      filter_upwards [rel, H] with i ⟨dd, l, r, _⟩ H
      rw [mul_assoc, show (e i - (D i * h i + h i * D i)) * D i = D i * (e i - (D i * h i + h i * D i)) by
        simp only [sub_mul, add_mul, mul_sub, mul_add, mul_assoc, dd, l, r]; simp [← mul_assoc, dd]]
      ext u v
      simp only [π, Matrix.diagonal_mul, boole_mul, Matrix.zero_apply, ite_eq_right_iff]
      exact fun z => Finset.sum_eq_zero fun t _ => (le_or_gt (w i t) (w i u)).elim (fun l => mul_eq_zero_of_left (up i u t l) _) (fun l => mul_eq_zero_of_right _ (H.2 t v (by omega)))
    refine ⟨_, m.add (mul p (mul m' he)), ?_⟩
    filter_upwards [rel, H, eq] with i ⟨dd, l, r, ee⟩ H eq
    refine ⟨by simp only [add_mul, mul_assoc, ee, H.1], fun u v le => ?_⟩
    have z (t : V i) : (D i * π i) u t = 0 := by simpa [π] using fun e => up i u t (e.trans_le le)
    rw [show e i - (D i * (h i + π i * (b i * e i)) + (h i + π i * (b i * e i)) * D i) =
      (e i - (D i * h i + h i * D i)) - π i * (π i * (e i - (D i * h i + h i * D i))) - D i * π i * (b i * e i) by
        simp only [add_mul, mul_assoc, l, eq, sub_mul, ee, H.1, r, mul_add]; abel, Matrix.sub_apply, Matrix.mul_apply, Matrix.sub_apply]
    simp only [z]; simp only [π, Matrix.diagonal_mul]
    split_ifs; exacts [by simp, by rw [H.2 u v (by omega)]; simp]

end Arakelov
