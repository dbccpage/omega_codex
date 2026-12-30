import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace SemidirectIntRepresentation

variable (Q : Type) [Group Q] (a : Q ≃* Q)

def sAct : Multiplicative ℤ →* MulAut Q := zpowersHom (MulAut Q) a

abbrev SG := Q ⋊[sAct Q a] Multiplicative ℤ

def sGam : Subgroup (SG Q a) := (SemidirectProduct.inl : Q →* SG Q a).range

def sSig : SG Q a := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ℤ))

lemma sGam_normal : (sGam Q a).Normal := by
  unfold sGam; rw [SemidirectProduct.range_inl_eq_ker_rightHom]; infer_instance

variable {Q a} {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

lemma sAct_apply (n : Multiplicative ℤ) (q : Q) : sAct Q a n q = (a ^ (Multiplicative.toAdd n)) q := rfl

def mkU (τ : Representation R Q V) : Q →* (V →ₗ[R] V)ˣ := τ.asGroupHom

def unitOf (s : V ≃ₗ[R] V) : (V →ₗ[R] V)ˣ := (LinearMap.GeneralLinearGroup.generalLinearEquiv R V).symm s

lemma conj_pow (τ : Representation R Q V) (s : V ≃ₗ[R] V)
    (h : ∀ q, (s : V →ₗ[R] V) ∘ₗ τ q = τ (a q) ∘ₗ (s : V →ₗ[R] V)) (n : ℤ) (q : Q) :
    mkU τ ((a ^ n) q) = unitOf s ^ n * mkU τ q * (unitOf s ^ n)⁻¹ := by
  have h1 : ∀ q, mkU τ (a q) = unitOf s * mkU τ q * (unitOf s)⁻¹ := by
    intro q
    rw [eq_mul_inv_iff_mul_eq]
    apply Units.ext
    simp only [Units.val_mul, mkU, Representation.asGroupHom_apply, unitOf]
    have := h q
    ext v
    simp [LinearMap.GeneralLinearGroup.generalLinearEquiv]
    exact (LinearMap.congr_fun this v).symm
  have h2 : ∀ q, mkU τ (a.symm q) = (unitOf s)⁻¹ * mkU τ q * unitOf s := by
    intro q
    have := h1 (a.symm q)
    rw [MulEquiv.apply_symm_apply] at this
    rw [this]; group
  induction n using Int.induction_on generalizing q with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, MulAut.mul_apply, ih, h1]; group
  | pred n ih =>
    rw [zpow_sub_one, MulAut.mul_apply, ih, MulAut.inv_apply, h2]; group

def Semi (a : Q ≃* Q) (τ : Representation R Q V) (s : V ≃ₗ[R] V) : Prop :=
  ∀ q, (s : V →ₗ[R] V) ∘ₗ τ q = τ (a q) ∘ₗ (s : V →ₗ[R] V)

def mkRep (a : Q ≃* Q) (τ : Representation R Q V) (s : V ≃ₗ[R] V) (h : Semi a τ s) :
    Representation R (SG Q a) V :=
  (Units.coeHom _).comp (SemidirectProduct.lift (mkU τ) (zpowersHom _ (unitOf s)) (by
    intro g; ext q : 1
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, zpowersHom_apply]
    exact conj_pow τ s h _ q))

lemma unitOf_val (s : V ≃ₗ[R] V) : ((unitOf s : (V →ₗ[R] V)ˣ) : V →ₗ[R] V) = s := rfl

lemma mkRep_inl (τ : Representation R Q V) (s : V ≃ₗ[R] V) (h : Semi a τ s) (q : Q) :
    mkRep a τ s h (SemidirectProduct.inl q) = τ q := by
  simp [mkRep, mkU]; rfl

lemma mkRep_inr (τ : Representation R Q V) (s : V ≃ₗ[R] V) (h : Semi a τ s) (n : ℤ) :
    mkRep a τ s h (SemidirectProduct.inr (Multiplicative.ofAdd n)) =
      (((unitOf s) ^ n : (V →ₗ[R] V)ˣ) : V →ₗ[R] V) := by
  simp [mkRep]

lemma mkRep_one (τ : Representation R Q V) (s : V ≃ₗ[R] V) (h : Semi a τ s) :
    mkRep a τ s h (SemidirectProduct.inr (Multiplicative.ofAdd 1)) = (s : V →ₗ[R] V) := by
  rw [mkRep_inr, zpow_one]; rfl

end SemidirectIntRepresentation
end G
end PadicSections
