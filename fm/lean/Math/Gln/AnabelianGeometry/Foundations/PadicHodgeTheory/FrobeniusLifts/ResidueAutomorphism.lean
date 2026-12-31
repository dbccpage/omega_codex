import Mathlib
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.FrobeniusLifts.ExistenceStatement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.TiltedCover.ResidueZero
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_residueField_ringEquiv {F Fb : Type} [Field F] [Field Fb] (V : ValuationSubring F) (R : V →+* Fb) (hR : IsLocalHom R)
    (hs : Function.Surjective R) (φ : F ≃+* F) (hφ : ∀ a, φ a ∈ V ↔ a ∈ V) :
    ∃ e : Fb ≃+* Fb, ∀ a (h : a ∈ V), e (R ⟨a, h⟩) = R ⟨φ a, (hφ a).2 h⟩ := by
  have hinv : ∀ x ∈ V, φ.symm x ∈ V := fun x hx => by
    have := (hφ (φ.symm x)).1; rw [φ.apply_symm_apply] at this; exact this hx
  let φV : V ≃+* V :=
    { toFun := fun x => ⟨φ x, (hφ x).2 x.2⟩
      invFun := fun x => ⟨φ.symm x, hinv x x.2⟩
      left_inv := fun x => Subtype.ext (φ.symm_apply_apply (x : F))
      right_inv := fun x => Subtype.ext (φ.apply_symm_apply (x : F))
      map_mul' := fun x y => Subtype.ext (map_mul φ (x : F) y)
      map_add' := fun x y => Subtype.ext (map_add φ (x : F) y) }
  have hker : ∀ x : V, R x = 0 ↔ ¬ IsUnit x := by
    intro x
    constructor
    · intro h hu
      have := hu.map R
      rw [h] at this
      exact not_isUnit_zero this
    · intro h
      by_contra h'
      exact h (isUnit_of_map_unit R x (Ne.isUnit h'))
  let R' : V →+* Fb := R.comp φV.toRingHom
  have hs' : Function.Surjective R' := hs.comp φV.surjective
  have hk : RingHom.ker R = RingHom.ker R' := by
    ext x
    simp only [RingHom.mem_ker, R', RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    rw [hker, hker, isUnit_map_iff φV x]
  let eR := RingHom.quotientKerEquivOfSurjective hs
  let eR' := RingHom.quotientKerEquivOfSurjective hs'
  refine ⟨eR.symm.trans ((Ideal.quotEquivOfEq hk).trans eR'), fun a h => ?_⟩
  have h1 : eR.symm (R ⟨a, h⟩) = Ideal.Quotient.mk _ ⟨a, h⟩ := eR.symm_apply_eq.2 rfl
  simp only [RingEquiv.trans_apply, h1, Ideal.quotEquivOfEq_mk]
  rfl

theorem fixingGroup_one {l : ℕ} [Fact l.Prime] (k : FinitePadicSubfield l) : IsIsometryFixingField k 1 := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem fixingGroup_mul {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by rw [RingAut.mul_apply, h.1, h'.1], fun a ha => by rw [RingAut.mul_apply, h'.2 a ha, h.2 a ha]⟩

theorem fixingGroup_pow {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ : Au l} (h : IsIsometryFixingField k σ) : ∀ n : ℕ, IsIsometryFixingField k (σ ^ n) := by
  intro n
  induction n with
  | zero => rw [pow_zero]; exact fixingGroup_one k
  | succ n ih => rw [pow_succ]; exact fixingGroup_mul ih h

theorem action_map_pow {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {j : Ω →+* ℂ_[l]}
    {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hA : ArtinSchreierPicard.Ac j k τ) {σ : Au l} (h : IsIsometryFixingField k σ) :
    ∀ n : ℕ, (τ (σ ^ n)).σ = (τ σ).σ ^ n := by
  have h1 : (τ 1).σ = 1 := by
    have := hA.mul 1 1 (fixingGroup_one k) (fixingGroup_one k)
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  intro n
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact h1
  | succ n ih => rw [pow_succ, pow_succ, hA.mul _ _ (fixingGroup_pow h n) h, ih]
end PadicSections.G.LocalCurveModels
