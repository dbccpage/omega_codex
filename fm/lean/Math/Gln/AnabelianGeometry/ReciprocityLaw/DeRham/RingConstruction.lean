import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingLattice
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingFields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open TensorProduct

variable {p : ℕ} [Fact p.Prime]

def toAlgAut {R : Type} [CommRing R] [Algebra ℚ_[p] R] (σ : LocalGroup p → R →+* R)
    (one : ∀ x, σ 1 x = x) (mul : ∀ g h x, σ (g * h) x = σ g (σ h x))
    (const : ∀ g (c : ℚ_[p]), σ g (algebraMap _ _ c) = algebraMap _ _ c) :
    LocalGroup p →* (R ≃ₐ[ℚ_[p]] R) where
  toFun g :=
    { σ g with
      invFun := σ g⁻¹
      left_inv x := by simp [← mul, one]
      right_inv x := by simp [← mul, one]
      commutes' := const g }
  map_one' := AlgEquiv.ext one
  map_mul' g h := AlgEquiv.ext (mul g h)

theorem IsLattice.exists_deRhamRing {B F₀ F : Type} [CommRing B] [IsDomain B] [Algebra ℚ_[p] B]
    [CommRing F₀] [Algebra B F₀] [CommRing F] [Algebra ℚ_[p] F]
    {gal : LocalGroup p →* (B ≃ₐ[ℚ_[p]] B)} {θ : B →ₐ[ℚ_[p]] ℂ_[p]} {t : B} {A : Subring B}
    (h : IsLattice gal θ t A) (complete : IsAdicComplete (Ideal.span {t}) B)
    (frac : IsFractionRing B F₀) (away : IsLocalization.Away t F₀) (σ₀ : LocalGroup p → F₀ →+* F₀)
    (hσ₀ : ∀ g b, σ₀ g (algebraMap B F₀ b) = algebraMap B F₀ (gal g b)) (f : F₀ ≃+* F)
    (hf : ∀ c : ℤ_[p], f (algebraMap B F₀ (algebraMap ℚ_[p] B c)) = algebraMap ℚ_[p] F c)
    (Lift : LocalGroup p → (F →+* F) → Prop) (lift : ∀ g φ, Lift g φ ↔ ∀ x, φ (f x) = f (σ₀ g x)) :
    ∃ P : DeRhamRing p, ∀ (L : Type) [Field L] (n : ℕ)
      (r : GaloisGroup L → Matrix (Fin n) (Fin n) (PadicAlgCl p)), IsDeRhamEverywhere P r ↔
      ∀ e : AlgebraicClosure L →+* PadicAlgCl p,
        Submodule.span F {d : F ⊗[ℚ_[p]] (Fin n → PadicAlgCl p) |
          ∀ (g : LocalGroup p) (σ : GaloisGroup L) (φ : F →ₐ[ℚ_[p]] F), (∀ x, e (σ x) = g (e x)) →
            Lift g φ.toRingHom →
            TensorProduct.map φ.toLinearMap ((r σ).mulVecLin.restrictScalars ℚ_[p]) d = d} = ⊤ := by
  have hF : IsField F :=
    f.symm.toMulEquiv.isField (letI := IsFractionRing.toField B (K := F₀); Field.toIsField F₀)
  have const (c : ℚ_[p]) : f (algebraMap B F₀ (algebraMap ℚ_[p] B c)) = algebraMap ℚ_[p] F c :=
    RingHom.congr_fun (IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[p])
      (j := (f.toRingHom.comp (algebraMap B F₀)).comp (algebraMap ℚ_[p] B)) (RingHom.ext hf)) c
  have one : σ₀ 1 = .id _ :=
    IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b => by simp [hσ₀])
  have mul (g g') : σ₀ (g * g') = (σ₀ g).comp (σ₀ g') :=
    IsLocalization.ringHom_ext (nonZeroDivisors B) (RingHom.ext fun b => by simp [hσ₀])
  obtain ⟨γ, hγ⟩ : ∃ γ : LocalGroup p →* (F ≃ₐ[ℚ_[p]] F), ∀ g x, γ g (f x) = f (σ₀ g x) :=
    ⟨toAlgAut (fun g => (f.toRingHom.comp (σ₀ g)).comp f.symm.toRingHom) (by simp [one])
      (by simp [mul]) (fun g c => by simp [← const, hσ₀]),
      fun g x => congrArg (fun y => f (σ₀ g y)) (f.symm_apply_apply x)⟩
  have key (g) (φ : F →ₐ[ℚ_[p]] F) : Lift g φ.toRingHom ↔ φ = (γ g).toAlgHom := by
    rw [lift, AlgHom.ext_iff, f.surjective.forall]
    simp [hγ]
  choose ν h₁ h₂ h₃ h₄ h₅ using h.exists_seminorm
  let i : B →ₐ[ℚ_[p]] F := ⟨f.toRingHom.comp (algebraMap B F₀), const⟩
  have hi (x : F) : ∃ (n : ℕ) (b : B), f (algebraMap B F₀ t) ^ n * x = f (algebraMap B F₀ b) := by
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj t (f.symm x)
    exact ⟨n, b, by simp [← hb, mul_comm]⟩
  suffices H : ∃ P : DeRhamRing p, ∀ (L : Type) [Field L] (n : ℕ)
      (r : GaloisGroup L → Matrix (Fin n) (Fin n) (PadicAlgCl p)), IsDeRhamEverywhere P r ↔
      ∀ e : AlgebraicClosure L →+* PadicAlgCl p,
        Submodule.span F {d : F ⊗[ℚ_[p]] (Fin n → PadicAlgCl p) |
          ∀ (g : LocalGroup p) (σ : GaloisGroup L), (∀ x, e (σ x) = g (e x)) →
            TensorProduct.map (γ g).toLinearMap ((r σ).mulVecLin.restrictScalars ℚ_[p]) d = d} = ⊤ by
    obtain ⟨P, hP⟩ := H
    refine ⟨P, fun L _ n r => (hP L n r).trans ?_⟩
    simp only [key, imp.swap (b := _ = AlgEquiv.toAlgHom _), forall_eq, AlgEquiv.toAlgHom_toLinearMap]
  let _ : Field F := hF.toField
  exact ⟨{
    B, F, gal, θ, t, complete
    galField := γ
    incl := i
    incl_injective := f.injective.comp (IsFractionRing.injective B F₀)
    incl_gal := fun g b => ((hγ g _).trans (congrArg f (hσ₀ g b))).symm
    exists_incl := hi
    θ_gal := h.θ_gal, θ_eq_zero := h.θ_eq_zero, gal_t := h.gal_t, norm := ν
    norm_gal := h₁, tendsto_gal := h₂, θ_bounded := h₃, exists_lift := h₄, norm_graded := h₅ },
    fun _ _ _ _ => Iff.rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
