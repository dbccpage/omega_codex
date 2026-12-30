import Gln.GaussianModel.Ramanujan.Laminations.Defs

noncomputable section
namespace ArthurParameters.Cut.Orbifold₂
open RamanujanBound Variety Covering TensorProduct
variable {k : Type} [Field k] {X : Variety k} {Γ V U Ω : Type} [Group Γ] [AddCommGroup V] [Module k V] [AddCommGroup U] [Module k U]
  [MeasurableSpace Ω] {𝒞 : Colours Ω} [MulAction Γ Ω] [𝒞.Invariant Γ] {p : ℕ} {F : Fld p} (C : X.Covering Γ) (γ : X.Point → Γ)

abbrev relabelledCovering : X.Covering Γ := ⟨C.I, fun x y => (γ x)⁻¹ * C.move x y * γ y, fun z a b => by simp [← C.move_mul z a b, mul_assoc]⟩

def gauge : (relabelledCovering C γ).Germs (X.A ⊗[k] V) →ₗ[k] C.Germs (X.A ⊗[k] V) := ⟨⟨fun φ x n δ => φ x n (δ * γ x), fun _ _ => rfl⟩, fun _ _ => rfl⟩

variable {C γ} {φ ψ : (relabelledCovering C γ).Germs (X.A ⊗[k] V)}

theorem gauge_mem {g} (h : φ ∈ (relabelledCovering C γ).formal (X.const V) g) : gauge C γ φ ∈ C.formal (X.const V) g := fun y n δ =>
  let ⟨s, hs, m, hm, a⟩ := h y n (δ * γ y)
  ⟨s, hs, m, hm, fun x z l i hi ε e => a x z l i hi (ε * γ x) (by simp [← e, mul_assoc])⟩

theorem shift_gauge (δ) : C.shift δ (gauge C γ φ) = gauge C γ ((relabelledCovering C γ).shift δ φ) := by funext x n ε; exact congrArg (φ x n) (mul_assoc ..)

theorem gauge_toGerms (m : X.A ⊗[k] V) : gauge C γ ((relabelledCovering C γ).toGerms m) = C.toGerms m := rfl

theorem gauge_mapGerms (l : X.A ⊗[k] V →ₗ[X.A] X.A ⊗[k] U) : gauge C γ ((relabelledCovering C γ).mapGerms l φ) = C.mapGerms l (gauge C γ φ) := rfl

theorem gauge_mul {R : Type} [Ring R] [Algebra k R] (φ ψ : (relabelledCovering C γ).Germs (X.A ⊗[k] R)) : gauge C γ (φ * ψ) = gauge C γ φ * gauge C γ ψ := rfl

theorem bind_gauge (σ : V →ₗ[k] (relabelledCovering C γ).Germs (X.A ⊗[k] U)) :
    C.bind ((gauge C γ ∘ₗ σ).liftBaseChange X.A) (gauge C γ φ) = gauge C γ ((relabelledCovering C γ).bind (σ.liftBaseChange X.A) φ) := by
  funext x n δ
  have : C.germ x n δ ∘ₗ (gauge C γ ∘ₗ σ).liftBaseChange X.A = (relabelledCovering C γ).germ x n (δ * γ x) ∘ₗ σ.liftBaseChange X.A :=
    AlgebraTensorModule.ext fun _ _ => rfl
  rw [bind_apply, this]; rfl

abbrev gaugeCoordinates (E : (relabelledCovering C γ).Coordinates 𝒞) : C.Coordinates 𝒞 :=
  ⟨E.U, E.deg, fun B => gauge C γ (E.e B), fun B => gauge_mem (E.e_mem B), fun d => by rw [E.e_sup d, map_add], fun δ B => by rw [shift_gauge, E.e_shift]⟩

variable {K : Type} [Field K] {ι : k →+* K} {D : LenCat K} {c : X.Form}

def gaugeSymbols {E : (relabelledCovering C γ).Coordinates 𝒞} (S : E.Symbols c ι D F) : (gaugeCoordinates E).Symbols c ι D F :=
  ⟨S.toRandomOps, gauge C γ ∘ₗ S.σ, fun u => gauge_mem (S.σ_mem u), fun δ u => by rw [LinearMap.comp_apply, shift_gauge, S.σ_shift, gauge_mapGerms],
    fun B => (bind_gauge S.σ).trans (by rw [S.σ_e, gauge_toGerms])⟩

def gaugeLabel (M : (relabelledCovering C γ).Label 𝒞 c ι D F) : C.Label 𝒞 c ι D F :=
  { M with
    frame := gauge C γ M.frame
    coord := gauge C γ M.coord
    frame_mem := gauge_mem M.frame_mem
    coord_mem := gauge_mem M.coord_mem
    frame_shift δ := by rw [shift_gauge, M.frame_shift, gauge_mul, gauge_toGerms]
    coord_shift δ := by rw [shift_gauge, M.coord_shift, gauge_mul, gauge_toGerms]
    frame_coord := by rw [← gauge_mul, M.frame_coord, gauge_toGerms]
    coord_frame := by rw [← gauge_mul, M.coord_frame, gauge_toGerms] }

theorem of_relabelledCovering (L : (relabelledCovering C γ).Lamination 𝒞 F) : Nonempty (C.Lamination 𝒞 F) :=
  ⟨gaugeCoordinates L.toCoordinates, L.c, L.c', L.frameDeg, L.c_ne, L.c'_ne, fun ι D o => (L.symbols ι D o).map gaugeSymbols,
    fun ι D o => (L.label ι D o).elim fun M e => ⟨gaugeLabel M, e⟩⟩

end ArthurParameters.Cut.Orbifold₂
