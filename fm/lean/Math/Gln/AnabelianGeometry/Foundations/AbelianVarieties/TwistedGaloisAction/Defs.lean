import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TwistedGaloisAction.Multiplier

namespace PadicSections.G.QuotientAction₃

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Multiplier₂

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

noncomputable def act {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω)
    (g : T.M → Ω) : T.M → Ω :=
  fun Y => ((qs hT σ (σ⁻¹ • Y) : Ωˣ) : Ω) ^ ν * σ (g (σ⁻¹ • Y))

theorem act_at {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω)
    (g : T.M → Ω) (X : T.M) : act hT ν σ g (σ • X) = ((qs hT σ X : Ωˣ) : Ω) ^ ν * σ (g X) := by
  simp only [act, inv_smul_smul]

theorem act_one {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (g : T.M → Ω) :
    act hT ν 1 g = g := by
  funext Y
  simp [act, thetaGaloisMultiplier_one hp hT]

theorem act_mul {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ)
    (σ τ : Ω ≃ₐ[K] Ω) (g : T.M → Ω) : act hT ν (σ * τ) g = act hT ν σ (act hT ν τ g) := by
  funext Y
  simp only [act, thetaGaloisMultiplier_mul hp hT, mul_inv_rev, mul_smul, smul_inv_smul, Units.val_mul, Units.coe_map,
    MonoidHom.coe_coe, map_mul, map_pow, AlgEquiv.mul_apply]
  ring

theorem act_sim {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω)
    {g g' : T.M → Ω} (hs : Sim g g') : Sim (act hT ν σ g) (act hT ν σ g') := by
  obtain ⟨a, η, hη⟩ := hs
  refine ⟨Units.map (MonoidHomClass.toMonoidHom σ) a,
    (MonoidHom.toAdditive (Units.map (MonoidHomClass.toMonoidHom σ))).comp
      (η.comp (DistribSMul.toAddMonoidHom T.M σ⁻¹)), fun Y => ?_⟩
  simp only [act, hη, map_mul, AddMonoidHom.coe_comp, Function.comp_apply,
    DistribSMul.toAddMonoidHom_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map,
    MonoidHom.coe_coe]
  ring

def sset (T : ThetaVarietyData K Ω) : Setoid (T.M → Ω) :=
  ⟨fun f g => Sim f g, ⟨PadicSections.G.Lemmas₅.sim_refl, PadicSections.G.Lemmas₅.sim_symm, PadicSections.G.Lemmas₅.sim_trans⟩⟩

noncomputable def twistedClassSMul {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω) :
    Quotient (sset T) → Quotient (sset T) :=
  Quotient.map (act hT ν σ) fun _ _ hs => act_sim hT ν σ hs

theorem qact_quotient_mk {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω) (g : T.M → Ω) :
    twistedClassSMul hT ν σ (Quotient.mk (sset T) g) = Quotient.mk (sset T) (act hT ν σ g) := rfl

noncomputable def twistedClassMulAction {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) :
    MulAction (Ω ≃ₐ[K] Ω) (Quotient (sset T)) where
  smul := twistedClassSMul hT ν
  one_smul x := Quotient.inductionOn x fun g => by
    show twistedClassSMul hT ν 1 _ = _
    rw [qact_quotient_mk, act_one hp hT]
  mul_smul σ τ x := Quotient.inductionOn x fun g => by
    show twistedClassSMul hT ν (σ * τ) _ = twistedClassSMul hT ν σ (twistedClassSMul hT ν τ _)
    rw [qact_quotient_mk, qact_quotient_mk, qact_quotient_mk, act_mul hp hT]

end PadicSections.G.QuotientAction₃
