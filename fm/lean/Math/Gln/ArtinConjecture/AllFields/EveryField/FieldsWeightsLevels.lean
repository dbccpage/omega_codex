import Gln.ArtinConjecture.AllFields.Monodromy.Basic
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
noncomputable section
namespace ArtinAllFields.EF
open ArtinSoluble ArtinSoluble.L
variable {p : ℕ} [Fact p.Prime]

variable (p) in
structure Const where
  B : ArtinSoluble.L.Base p
  E : ImagQuad p
  E_eq : E.E = B.LimitFieldOfE
  v_eq : E.v = B.place 1
  b : ℕ
  two_le : 2 ≤ b
  prime : (2 * b + 1).Prime
  κ : ℕ
  κ_pos : 0 < κ
  dvd_κ : 2 * (p ^ 2 - 1) ∣ κ
  sgn : 𝔾 p →* (Fin 3 → ℤˣ)
  sgn_onto : Function.Surjective sgn
  sgn_dec : ∀ g s, sgn (B.dec g s) = 1
  a : ℕ
  a_pos : 0 < a

namespace Const
variable (C : Const p)

abbrev N : ℕ := 2 * C.b + 1
def h (i : Fin C.N) : ℤ := C.κ * (C.b - i.val)
def wildPlacesOfSign (s : Fin 3 → ℤˣ) : Set (Place p) := C.B.place '' {g | C.sgn g = s}
def V : Set (Place p) := C.wildPlacesOfSign 1
def half : Set (Place p) := C.B.place '' {g | C.sgn g 0 = -1}
def Moves (g : 𝔾 p) : Prop := C.sgn g = 1 ∧ (g ∈ C.B.LimitFieldOfE ↔ g ∉ C.B.E₀)
end Const

variable (p) in
structure Setting extends Const p where
  F : LimitField p
  L₀ : LimitField p
  K : Fld E
  real : ∀ g, g * complexConjugation p * g⁻¹ ∈ F
  sgn_F : ∀ g ∈ F, sgn g = 1
  k_le_E₀ : F ⊓ E.E ≤ B.E₀
  fixed : IsFixedField L₀.toSubgroup
  galois : IsGaloisExt F.toSubgroup L₀
  L₀_le_E : L₀ ≤ E.E
  coprime : ¬ p ∣ L₀.toSubgroup.relIndex F
  eps_onto : ∀ u, ∃ g ∈ L₀, eps p g = u
  K_le_F : K.K ≤ F
  K_mu : ∀ g ∈ K.K, (p : ℤ_[p]) ^ a ∣ eps p g - 1
  mem_K : ∀ g ∈ L₀, (p : ℤ_[p]) ^ a ∣ eps p g - 1 → g ∈ K.K
  dec_mem : ∀ g s, B.dec g s ∈ F → B.dec g s ∈ L₀
  eps_loc : ∀ g (u : ℤ_[p]ˣ), (p : ℤ_[p]) ^ a ∣ u - 1 ↔ ∃ s, B.dec g s ∈ F ∧ eps p (B.dec g s) = u
  deg_ge : ∀ g, 100 * (3 * (2 * b + 1)) ^ 4 ≤ Module.finrank ℚ_[p] (B.fld F g)

namespace Setting
variable (D : Setting p)

def k : LimitField p := D.F ⊓ D.E.E
def L : LimitField p := D.L₀ ⊓ D.K.K
def Γ : Subgroup (𝔾 p) := D.L₀.toSubgroup ⊓ epsKer p

theorem K_le_k : D.K.K ≤ D.k := le_inf D.K_le_F D.K.le
instance : D.B.Over D.k.toSubgroup := ⟨fun _ h => D.E_eq ▸ h.2, D.k_le_E₀⟩
instance : D.B.Over D.K.G := .mono (L := D.k.toSubgroup) inferInstance D.K_le_k

abbrev 𝒦 (g : 𝔾 p) : PField p := D.B.fld D.F g

theorem mem_𝒦 {g s} : s ∈ (D.𝒦 g).fixingSubgroup ↔ D.B.dec g s ∈ D.F := SetLike.ext_iff.1 (D.B.fixingSubgroup_fld D.F g) s
theorem dec_mem_K (g : 𝔾 p) {s} (h : D.B.dec g s ∈ D.F) : D.B.dec g s ∈ D.K.K :=
  D.mem_K _ (D.dec_mem g s h) ((D.eps_loc g _).2 ⟨s, h, rfl⟩)

def loc (g : 𝔾 p) : (D.𝒦 g).fixingSubgroup →ₜ* D.K.G where
  toFun s := ⟨D.B.dec g s, D.dec_mem_K g (D.mem_𝒦.1 s.2)⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul (D.B.dec g) a.1 b.1)
  continuous_toFun := ((D.B.dec g).continuous.comp continuous_subtype_val).subtype_mk _

structure IsExt (F' : LimitField p) : Prop where
  le : F' ≤ D.F
  fixed : IsFixedField F'.toSubgroup
  real : ∀ g, g * complexConjugation p * g⁻¹ ∈ F'
  split : ∀ g s, D.B.dec g s ∈ D.F → D.B.dec g s ∈ F'
  disjoint : ∀ g ∈ D.F, ∃ x ∈ F', x⁻¹ * g ∈ D.Γ

structure Cls where
  set : Set (Place p)
  stable : IsStable D.F set
  moving : ∀ w ∈ set, w.IsMoving
  split : ∀ w ∈ set, w.D ≤ D.Γ
  dense : ∀ g ∈ D.Γ, ∀ (M : LimitField p) (X : Set _), X.Finite → ∃ w ∈ set, w.char ∉ X ∧ w.I ≤ M ∧ ∃ φ, w.IsFrobQ φ ∧ g⁻¹ * φ ∈ M

structure IsLevel (A : Set (Place p)) (S : D.K.Lev) : Prop where
  stable : IsStable D.F S.set
  mem : ∀ w ∈ S, w ∈ pPlaces p ∨ w ∈ A

variable {D} in
abbrev Cls.Level (A : D.Cls) : Type := {S // D.IsLevel A.set S}

instance (A : D.Cls) : SemilatticeSup A.Level := Subtype.semilatticeSup fun _ _ a b =>
  ⟨fun g h w m => Or.imp (a.1 g h w) (b.1 g h w) m, fun w m => Or.elim m (a.2 w) (b.2 w)⟩

end Setting
end ArtinAllFields.EF
