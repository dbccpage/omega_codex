import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Construction.MultivectorDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitFieldLemmas
noncomputable section
namespace ArtinSoluble.L.Purity₂.Mod
open Blk (Weil weil gal recip H Conj ofChar)

section
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (σ : Representation k G V) (U : Subgroup G) (χ : G → kˣ)

def eig : Submodule k V where
  carrier := {v | ∀ u ∈ U, (χ u : k) • σ u v = v}
  zero_mem' := by simp
  add_mem' a b u h := by simp [a u h, b u h]
  smul_mem' c v a u h := by rw [map_smul, smul_comm, a u h]

def aug : Submodule k V := .span k {w | ∃ u ∈ U, ∃ v, w = (χ u : k) • σ u v - v}
end

variable {p : ℕ} {N : ℕ}

variable (p N) in
@[ext] structure Row where
  g : 𝔾 p
  i : Fin N

instance : SMul (𝔾 p) (Row p N) := ⟨fun a r => ⟨r.g * a⁻¹, r.i⟩⟩
@[simp] theorem Row.smul_def (a : 𝔾 p) (r : Row p N) : a • r = ⟨r.g * a⁻¹, r.i⟩ := rfl
instance : MulAction (𝔾 p) (Row p N) where
  one_smul r := by simp
  mul_smul a b r := by simp [mul_assoc]

variable (p N) in
@[ext] structure Site where
  v : Place p
  mem : v ∈ pPlaces p
  i : Fin N

instance : SMul (𝔾 p) (Site p N) := ⟨fun a s => ⟨a • s.v, (Place.Aux.char_smul _ _).trans s.mem, s.i⟩⟩
@[simp] theorem Site.smul_v (a : 𝔾 p) (s : Site p N) : (a • s).v = a • s.v := rfl
@[simp] theorem Site.smul_i (a : 𝔾 p) (s : Site p N) : (a • s).i = s.i := rfl
instance : MulAction (𝔾 p) (Site p N) where
  one_smul s := by ext <;> simp
  mul_smul a b s := by ext <;> simp [mul_smul]

variable [Fact p.Prime] {B : Base p} {K L : LimitField p} {C : Type} [NormedField C]

variable (B K N C) in
structure Cocycle where
  c : Weil p → 𝔾 p → Fin N → Cˣ
  mul : ∀ s t g i, c (s * t) g i = c s (B.dec₀ (gal t) * g) i * c t g i
  inv : ∀ s g i, ∀ k ∈ K, c s (g * k) i = c s g i

variable (B L N C) in
abbrev BlockCharacters : Type := Multivectors.Blocks N C fun v : B.PrimesAboveP L => v.K

namespace Cocycle
variable (c : Cocycle N B K C)

structure Fits (g : 𝔾 p) (i : Fin N) {F : PField p} (δ : Fˣ →ₜ* Cˣ) (χ : PadicAbsoluteGaloisGroup₂ p → Cˣ) : Prop where
  fin : FiniteDimensional ℚ_[p] F
  le : ∀ u ∈ F.fixingSubgroup, B.dec g u ∈ K
  isChar : IsChar F.fixingSubgroup χ
  cont : ContinuousOn χ F.fixingSubgroup
  eq : ∀ w : weil F, δ (recip w) = c.c w g i * χ (gal w.1)

structure IsBlk (χ : 𝔾 p → Cˣ) (δ : BlockCharacters N B L C) : Prop where
  le : L ≤ K
  isChar : IsChar L.toSubgroup χ
  cont : ContinuousOn χ L.toSubgroup
  eq : ∀ (v : B.PrimesAboveP L) i (w : weil v.K), δ v i (recip w) = c.c w v.emb i * χ (B.dec v.emb (gal w.1))

end Cocycle

def rep (F : PField p) [FiniteDimensional ℚ_[p] F] (j : Fin (Multivectors.half F)) : Weil p :=
  Classical.epsilon fun w => ∀ x : F, gal w x = Multivectors.enum F true j x

def row (a : Multivectors.Slot N fun v : B.PrimesAboveP L => v.K) : Row p N := ⟨B.dec₀ (gal (rep _ a.2.2)) * a.1.emb, a.2.1⟩

variable [NormedAlgebra (PadicAlgCl p) C] [IsUltrametricDist C] [CompleteSpace C]

structure Space (c : Cocycle N B K C) where
  V : Type
  [add : AddCommGroup V]
  [mod : Module C V]
  σ : Representation C (PadicAbsoluteGaloisGroup₂ p) V
  inc : 𝔾 p → Fin N → ∀ {F : PField p} (δ : Fˣ →ₜ* Cˣ), H δ →ₗ[C] V
  proj : 𝔾 p → Fin N → ∀ {F : PField p} (δ : Fˣ →ₜ* Cˣ), V →ₗ[C] H δ
  span : Submodule.span C {v | ∃ (g i F δ χ x : _), c.Fits g i (F := F) δ χ ∧ inc g i δ x = v} = ⊤
  compl : ∀ U χ, U.FiniteIndex → IsChar U χ → IsCompl (eig σ U χ) (aug σ U χ)
  bound : ∀ U : Subgroup (PadicAbsoluteGaloisGroup₂ p), U.FiniteIndex → ∃ n : ℕ, ∀ χ, Module.rank C (eig σ U χ) ≤ n
  inc_mem : ∀ {g i F δ χ}, c.Fits g i (F := F) δ χ → ∀ x, inc g i δ x ∈ eig σ F.fixingSubgroup χ
  proj_σ : ∀ {g i F δ χ}, c.Fits g i (F := F) δ χ → ∀ u ∈ F.fixingSubgroup, ∀ v, (χ u : C) • proj g i δ (σ u v) = proj g i δ v
  proj_inc : ∀ {g i F δ χ}, c.Fits g i (F := F) δ χ → ∀ x, proj g i δ (inc g i δ x) = x
  inc_pull : ∀ {g g' i F F' δ δ' χ χ' s}, c.Fits g i (F := F) δ χ → c.Fits g' i (F := F') δ' χ' → ∀ h : Conj s (ofChar δ) (ofChar δ'),
    g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K → ∀ x, σ (gal s) (inc g i δ x) = (c.c s g i : C) • inc g' i δ' (h.pull x)
  proj_eq_zero : ∀ {g g' i F F' δ δ' χ χ' s}, c.Fits g i (F := F) δ χ → c.Fits g' i (F := F') δ' χ' → Conj s (ofChar δ) (ofChar δ') →
    g'⁻¹ * (B.dec₀ (gal s) * g) ∈ K → ∀ v, proj g' i δ' (σ (gal s) v) = 0 → proj g i δ v = 0

attribute [instance] Space.add Space.mod

namespace Space
variable {c : Cocycle N B K C} (E : Space c)

def cols : Submodule C (Row p N → E.V) where
  carrier := {e | ∀ d g i, e ⟨B.dec₀ d * g, i⟩ = E.σ d (e ⟨g, i⟩)}
  zero_mem' := by simp
  add_mem' a b d g i := by simp [a d g i, b d g i]
  smul_mem' t _ a d g i := by simp [a d g i]

@[reducible] def pre : PreBlocks C (𝔾 p) where
  X := Row p N
  S := Site p N
  V := E.V
  slot r := ⟨B.place r.g, B.place_mem _, r.i⟩
  slot_smul a r := by ext <;> simp [B.place_mul]
  slot_surj s := let ⟨g, _, h⟩ := B.exists_place s.mem; ⟨⟨g, s.i⟩, Site.ext h rfl⟩
  finite := .of_surjective (fun i : Fin N => Quotient.mk _ (⟨1, i⟩ : Row p N)) <| by
    rintro ⟨r⟩; exact ⟨r.i, Quotient.sound ⟨r.g, by simp⟩⟩
  cols := E.cols
  cols_tr a e h d g i := by simpa [tr, mul_assoc] using h d (g * a) i
  cols_mul f e h d g i := by
    have : B.place (B.dec₀ d * g) = B.place g := B.place_eq_iff.2 ⟨d, rfl⟩
    simp [h d g i, this]
  junk _ := ⊥
  commonKernel_smul _ _ := rfl

def pos (δ : BlockCharacters N B L C) : (Row p N → E.V) →ₗ[C] Multivectors.Position δ :=
  .pi fun a => E.proj a.1.emb a.2.1 _ ∘ₗ E.σ (gal (rep _ a.2.2))⁻¹ ∘ₗ .proj (row a)

theorem pos_apply (δ : BlockCharacters N B L C) (x a) : E.pos δ x a = E.proj a.1.emb a.2.1 _ (E.σ (gal (rep _ a.2.2))⁻¹ (x (row a))) := rfl

end Space
end ArtinSoluble.L.Purity₂.Mod
