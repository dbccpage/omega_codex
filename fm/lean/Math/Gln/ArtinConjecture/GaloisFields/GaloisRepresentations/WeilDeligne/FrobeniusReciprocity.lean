import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
open scoped Classical
namespace ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity
open Matrix

def MatrixIntertwiners {A : Type} [Monoid A] {a b : ℕ} (r : A →* Matrix (Fin a) (Fin a) ℂ) (t : A →* Matrix (Fin b) (Fin b) ℂ) :
    Submodule ℂ (Matrix (Fin a) (Fin b) ℂ) where
  carrier := {M | ∀ w, r w * M = M * t w}
  zero_mem' := by intro w; simp
  add_mem' := by intro x y hx hy w; rw [Matrix.mul_add, Matrix.add_mul, hx w, hy w]
  smul_mem' := by intro c x hx w; rw [Matrix.mul_smul, Matrix.smul_mul, hx w]

section
variable {κ : Type} [Fintype κ] {G : Type} [Group G] {L : κ → Type} [∀ i, Group (L i)]
  (ι : ∀ i, L i →* G) [∀ i, Fintype (G ⧸ (ι i).range)] {n m : ℕ}
  (ρ : G →* Matrix (Fin n) (Fin n) ℂ) (σ : ∀ i, L i →* Matrix (Fin m) (Fin m) ℂ)
  (j : κ → Matrix (Fin n) (Fin m) ℂ)

theorem rep (i : κ) (g : G) : ∃ l : L i, g = (QuotientGroup.mk g : G ⧸ (ι i).range).out * ι i l := by
  obtain ⟨⟨h, l, rfl⟩, hh⟩ := QuotientGroup.mk_out_eq_mul (ι i).range g
  refine ⟨l⁻¹, ?_⟩
  rw [hh, map_inv]
  simp

def lr (i : κ) (g : G) : L i := (rep ι i g).choose
theorem lr_spec (i : κ) (g : G) : g = (QuotientGroup.mk g : G ⧸ (ι i).range).out * ι i (lr ι i g) :=
  (rep ι i g).choose_spec

def spread : (∀ i, (G ⧸ (ι i).range) → Fin m → ℂ) →ₗ[ℂ] (Fin n → ℂ) where
  toFun u := ∑ i, ∑ c, (ρ c.out * j i) *ᵥ u i c
  map_add' u v := by simp [Matrix.mulVec_add, Finset.sum_add_distrib]
  map_smul' a u := by simp [Matrix.mulVec_smul, Finset.smul_sum]

theorem spread_apply (u : ∀ i, (G ⧸ (ι i).range) → Fin m → ℂ) :
    spread ι ρ j u = ∑ i, ∑ c, (ρ c.out * j i) *ᵥ u i c := rfl

variable {ι ρ σ j}
variable (hj : ∀ i l, ρ (ι i l) * j i = j i * σ i l)
include hj

theorem mul_rep (i : κ) (g : G) :
    ρ g * j i = ρ (QuotientGroup.mk g : G ⧸ (ι i).range).out * j i * σ i (lr ι i g) := by
  conv_lhs => rw [lr_spec ι i g]
  rw [map_mul, Matrix.mul_assoc, hj, Matrix.mul_assoc]

theorem spread_top (hs : ⨆ i, ⨆ w, LinearMap.range (ρ w * j i).mulVecLin = ⊤) :
    LinearMap.range (spread ι ρ j) = ⊤ := by
  rw [eq_top_iff, ← hs]
  refine iSup_le fun i => iSup_le fun w => ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨Pi.single i (Pi.single (QuotientGroup.mk w : G ⧸ (ι i).range) (σ i (lr ι i w) *ᵥ a)), ?_⟩
  rw [spread_apply, Finset.sum_eq_single i, Finset.sum_eq_single (QuotientGroup.mk w : G ⧸ (ι i).range)]
  · simp [mul_rep hj i w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  · intro c _ hc; simp [hc]
  · simp
  · intro i' _ hi'; simp [hi']
  · simp

theorem finrank_dom :
    Module.finrank ℂ (∀ i, (G ⧸ (ι i).range) → Fin m → ℂ) = ∑ i, Fintype.card (G ⧸ (ι i).range) * m := by
  simp [Module.finrank_pi_fintype, Module.finrank_fin_fun]

theorem spread_inj (hs : ⨆ i, ⨆ w, LinearMap.range (ρ w * j i).mulVecLin = ⊤)
    (hn : n = ∑ i, Fintype.card (G ⧸ (ι i).range) * m) : Function.Injective (spread ι ρ j) := by
  have H : Module.finrank ℂ (∀ i, (G ⧸ (ι i).range) → Fin m → ℂ) = Module.finrank ℂ (Fin n → ℂ) := by
    rw [finrank_dom hj, Module.finrank_fin_fun, hn]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank H).2
    (LinearMap.range_eq_top.1 (spread_top hj hs))
end

section frob
variable {κ : Type} [Fintype κ] {G : Type} [Group G] {L : κ → Type} [∀ i, Group (L i)]
  {ι : ∀ i, L i →* G} [∀ i, Fintype (G ⧸ (ι i).range)] {n m p : ℕ}
  {ρ : G →* Matrix (Fin n) (Fin n) ℂ} {σ : ∀ i, L i →* Matrix (Fin m) (Fin m) ℂ}
  {j : κ → Matrix (Fin n) (Fin m) ℂ} (χ : G →* Matrix (Fin p) (Fin p) ℂ)

theorem hom_inv_mul (g : G) : χ g⁻¹ * χ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
theorem hom_mul_inv (g : G) : χ g * χ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

def avg (i : κ) (ψ : Matrix (Fin m) (Fin p) ℂ) (g : G) : Matrix (Fin n) (Fin p) ℂ := ρ g * j i * ψ * χ g⁻¹

def averagedIntertwiner (ψ : κ → Matrix (Fin m) (Fin p) ℂ) : Matrix (Fin n) (Fin p) ℂ :=
  ∑ i, ∑ c : G ⧸ (ι i).range, avg (ρ := ρ) (j := j) χ i (ψ i) c.out

theorem reciprocity_map_def (ψ : κ → Matrix (Fin m) (Fin p) ℂ) : averagedIntertwiner (ι := ι) (ρ := ρ) (j := j) χ ψ =
  ∑ i, ∑ c : G ⧸ (ι i).range, avg (ρ := ρ) (j := j) χ i (ψ i) c.out := rfl

variable (hj : ∀ i l, ρ (ι i l) * j i = j i * σ i l)
include hj

theorem avg_mul {i : κ} {ψ : Matrix (Fin m) (Fin p) ℂ} (hψ : ψ ∈ MatrixIntertwiners (σ i) (χ.comp (ι i))) (g : G) (l : L i) :
    avg (ρ := ρ) (j := j) χ i ψ (g * ι i l) = avg (ρ := ρ) (j := j) χ i ψ g := by
  have hψ' : σ i l * ψ = ψ * χ (ι i l) := hψ l
  have e : χ (g * ι i l)⁻¹ = χ (ι i l⁻¹) * χ g⁻¹ := by rw [mul_inv_rev, map_inv (ι i), map_mul]
  unfold avg
  rw [e, map_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ρ (ι i l)) (j i), hj, Matrix.mul_assoc, ← Matrix.mul_assoc (σ i l) ψ, hψ',
    Matrix.mul_assoc, ← Matrix.mul_assoc (χ (ι i l)), ← map_mul χ, ← map_mul (ι i), mul_inv_cancel, map_one,
    map_one, Matrix.one_mul]

theorem avg_mk {i : κ} {ψ : Matrix (Fin m) (Fin p) ℂ} (hψ : ψ ∈ MatrixIntertwiners (σ i) (χ.comp (ι i))) {a b : G}
    (h : (QuotientGroup.mk a : G ⧸ (ι i).range) = QuotientGroup.mk b) :
    avg (ρ := ρ) (j := j) χ i ψ a = avg (ρ := ρ) (j := j) χ i ψ b := by
  obtain ⟨l, hl⟩ := (QuotientGroup.eq.1 h)
  have : b = a * ι i l := by rw [hl, mul_inv_cancel_left]
  rw [this, avg_mul χ hj hψ]

theorem reciprocity_map_mem (ψ : κ → Matrix (Fin m) (Fin p) ℂ) (hψ : ∀ i, ψ i ∈ MatrixIntertwiners (σ i) (χ.comp (ι i))) :
    averagedIntertwiner (ι := ι) (ρ := ρ) (j := j) χ ψ ∈ MatrixIntertwiners ρ χ := by
  intro w
  rw [reciprocity_map_def, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have e1 : ∀ c : G ⧸ (ι i).range, ρ w * avg (ρ := ρ) (j := j) χ i (ψ i) c.out =
      avg (ρ := ρ) (j := j) χ i (ψ i) (w • c).out * χ w := by
    intro c
    have : avg (ρ := ρ) (j := j) χ i (ψ i) (w * c.out) = avg (ρ := ρ) (j := j) χ i (ψ i) (w • c).out := by
      refine avg_mk χ hj (hψ i) ?_
      rw [QuotientGroup.out_eq', ← smul_eq_mul, ← MulAction.Quotient.smul_mk, QuotientGroup.out_eq']
    rw [← this]
    unfold avg
    rw [mul_inv_rev, map_mul χ, map_mul ρ]
    simp only [Matrix.mul_assoc]
    rw [hom_inv_mul χ w, Matrix.mul_one]
  simp only [e1]
  exact Equiv.sum_comp (MulAction.toPerm w : Equiv.Perm (G ⧸ (ι i).range))
    (fun c => avg (ρ := ρ) (j := j) χ i (ψ i) c.out * χ w)

end frob

section frob2
variable {κ : Type} [Fintype κ] {G : Type} [Group G] {L : κ → Type} [∀ i, Group (L i)]
  {ι : ∀ i, L i →* G} [∀ i, Fintype (G ⧸ (ι i).range)] {n m p : ℕ}
  {ρ : G →* Matrix (Fin n) (Fin n) ℂ} {σ : ∀ i, L i →* Matrix (Fin m) (Fin m) ℂ}
  {j : κ → Matrix (Fin n) (Fin m) ℂ} (χ : G →* Matrix (Fin p) (Fin p) ℂ)

theorem sum_mulVec' {β : Type} {a b : ℕ} (s : Finset β) (M : β → Matrix (Fin a) (Fin b) ℂ) (x : Fin b → ℂ) :
    (∑ c ∈ s, M c) *ᵥ x = ∑ c ∈ s, M c *ᵥ x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem eq_zero_of_mulVec {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℂ) (h : ∀ y, M *ᵥ y = 0) : M = 0 :=
  Matrix.toLin'.injective (LinearMap.ext fun y => by simp [Matrix.toLin'_apply, h y])

theorem reciprocity_map_mulVec (ψ : κ → Matrix (Fin m) (Fin p) ℂ) (x : Fin p → ℂ) :
    averagedIntertwiner (ι := ι) (ρ := ρ) (j := j) χ ψ *ᵥ x =
      spread ι ρ j (fun i c => (ψ i * χ c.out⁻¹) *ᵥ x) := by
  rw [reciprocity_map_def, spread_apply, sum_mulVec']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_mulVec']
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [avg, Matrix.mulVec_mulVec]
  simp only [Matrix.mul_assoc]

variable (hj : ∀ i l, ρ (ι i l) * j i = j i * σ i l)
  (hs : ⨆ i, ⨆ w, LinearMap.range (ρ w * j i).mulVecLin = ⊤)
include hj hs

theorem reciprocity_map_inj (hn : n = ∑ i, Fintype.card (G ⧸ (ι i).range) * m) (ψ : κ → Matrix (Fin m) (Fin p) ℂ)
    (h : averagedIntertwiner (ι := ι) (ρ := ρ) (j := j) χ ψ = 0) : ψ = 0 := by
  have hu : ∀ x i (c : G ⧸ (ι i).range), (ψ i * χ (Quotient.out c : G)⁻¹) *ᵥ x = 0 := by
    intro x
    have e : spread ι ρ j (fun i (c : G ⧸ (ι i).range) => (ψ i * χ c.out⁻¹) *ᵥ x) = spread ι ρ j 0 := by
      rw [← reciprocity_map_mulVec, h, map_zero, Matrix.zero_mulVec]
    have := spread_inj hj hs hn e
    intro i c
    exact congrFun (congrFun this i) c
  funext i
  refine eq_zero_of_mulVec _ fun y => ?_
  let c : G ⧸ (ι i).range := QuotientGroup.mk 1
  have := hu (χ c.out *ᵥ y) i c
  rwa [Matrix.mulVec_mulVec, Matrix.mul_assoc, hom_inv_mul, Matrix.mul_one] at this

def bLin : (∀ i, MatrixIntertwiners (σ i) (χ.comp (ι i))) →ₗ[ℂ] MatrixIntertwiners ρ χ where
  toFun ψ := ⟨averagedIntertwiner (ι := ι) (ρ := ρ) (j := j) χ (fun i => (ψ i).1), reciprocity_map_mem χ hj _ fun i => (ψ i).2⟩
  map_add' a b := by
    apply Subtype.ext
    simp [reciprocity_map_def, avg, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' a b := by
    apply Subtype.ext
    simp [reciprocity_map_def, avg, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

theorem frob_le (hn : n = ∑ i, Fintype.card (G ⧸ (ι i).range) * m) :
    ∑ i, Module.finrank ℂ (MatrixIntertwiners (σ i) (χ.comp (ι i))) ≤ Module.finrank ℂ (MatrixIntertwiners ρ χ) := by
  rw [← Module.finrank_pi_fintype]
  refine LinearMap.finrank_le_finrank_of_injective (f := bLin χ hj) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro ψ hψ
  have e : averagedIntertwiner (ι := ι) (ρ := ρ) (j := j) χ (fun i => (ψ i).1) = 0 := congrArg Subtype.val hψ
  have := reciprocity_map_inj χ hj hs hn _ e
  funext i
  exact Subtype.ext (congrFun this i)

def cLin : MatrixIntertwiners χ ρ →ₗ[ℂ] (∀ i, MatrixIntertwiners (χ.comp (ι i)) (σ i)) where
  toFun M i := ⟨M.1 * j i, fun l => by
    show χ (ι i l) * (M.1 * j i) = M.1 * j i * σ i l
    rw [← Matrix.mul_assoc, M.2 (ι i l), Matrix.mul_assoc, hj, Matrix.mul_assoc]⟩
  map_add' a b := by funext i; apply Subtype.ext; simp [Matrix.add_mul]
  map_smul' a b := by funext i; apply Subtype.ext; simp [Matrix.smul_mul]

theorem frob_ge :
    Module.finrank ℂ (MatrixIntertwiners χ ρ) ≤ ∑ i, Module.finrank ℂ (MatrixIntertwiners (χ.comp (ι i)) (σ i)) := by
  rw [← Module.finrank_pi_fintype]
  refine LinearMap.finrank_le_finrank_of_injective (f := cLin χ hj) ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro M hM
  have hM' : ∀ i, M.1 * j i = 0 := fun i => congrArg Subtype.val (congrFun hM i)
  have hk : ⨆ i, ⨆ w, LinearMap.range (ρ w * j i).mulVecLin ≤ LinearMap.ker M.1.mulVecLin := by
    refine iSup_le fun i => iSup_le fun w => ?_
    rintro _ ⟨a, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec,
      ← Matrix.mul_assoc, ← M.2 w, Matrix.mul_assoc, hM' i, Matrix.mul_zero, Matrix.zero_mulVec]
  rw [hs] at hk
  apply Subtype.ext
  refine eq_zero_of_mulVec _ fun y => ?_
  exact hk Submodule.mem_top
end frob2
end ArtinGaloisProofs.WeilDeligneFrobeniusReciprocity
