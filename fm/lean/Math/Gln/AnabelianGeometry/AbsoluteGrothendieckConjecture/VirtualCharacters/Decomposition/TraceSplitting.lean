import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VirtualCharacters.CharacterDefs

namespace AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
noncomputable section

open Module

theorem trace_split {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p q : Submodule ℂ V) (h : IsCompl p q) (f : V →ₗ[ℂ] V)
    (hp : ∀ v ∈ p, f v ∈ p) (hq : ∀ v ∈ q, f v ∈ q) :
    LinearMap.trace ℂ V f =
      LinearMap.trace ℂ p (f.restrict hp) + LinearMap.trace ℂ q (f.restrict hq) := by
  let e := Submodule.prodEquivOfIsCompl p q h
  have key : e.conj ((f.restrict hp).prodMap (f.restrict hq)) = f := by
    apply LinearMap.ext
    intro v
    obtain ⟨x, rfl⟩ := e.surjective v
    simp [LinearEquiv.conj_apply, e, Submodule.coe_prodEquivOfIsCompl']
  have t := LinearMap.trace_conj' ((f.restrict hp).prodMap (f.restrict hq)) e
  rw [key, LinearMap.trace_prodMap'] at t
  exact t

theorem isCompl_toSubmodule {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {W W' : Subrepresentation ρ} (h : IsCompl W W') :
    IsCompl W.toSubmodule W'.toSubmodule := by
  constructor
  · rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, h.inf_eq_bot]
    rfl
  · rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, h.sup_eq_top]
    rfl

theorem char_split {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (W W' : Subrepresentation ρ)
    (h : IsCompl W.toSubmodule W'.toSubmodule) :
    ρ.character = W.toRepresentation.character + W'.toRepresentation.character := by
  funext g
  exact trace_split _ _ h (ρ g) (fun v hv => W.apply_mem_toSubmodule g hv)
    (fun v hv => W'.apply_mem_toSubmodule g hv)

def lin {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) :
    Representation ℂ G (Fin d → ℂ) where
  toFun g := Matrix.toLin' (ρ g)
  map_one' := by rw [map_one, Matrix.toLin'_one]; rfl
  map_mul' x y := by rw [map_mul, Matrix.toLin'_mul]; rfl

@[simp] theorem lin_apply {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ)
    (g : G) : lin ρ g = Matrix.toLin' (ρ g) := rfl

theorem lin_char {G : Type} [Group G] {d : ℕ} (ρ : G →* Matrix (Fin d) (Fin d) ℂ) (g : G) :
    (lin ρ).character g = (ρ g).trace :=
  Matrix.trace_toLin'_eq _

def mat {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) : G →* Matrix (Fin (finrank ℂ V)) (Fin (finrank ℂ V)) ℂ where
  toFun g := LinearMap.toMatrixAlgEquiv (Module.finBasis ℂ V) (ρ g)
  map_one' := by simp
  map_mul' x y := by simp

theorem mat_trace {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) : (mat ρ g).trace = ρ.character g := by
  rw [Representation.character, LinearMap.trace_eq_matrix_trace ℂ (Module.finBasis ℂ V)]
  rfl

end
end AbsoluteGrothendieck.VirtualCharacterLemmas.IrreducibleDecomposition₃
