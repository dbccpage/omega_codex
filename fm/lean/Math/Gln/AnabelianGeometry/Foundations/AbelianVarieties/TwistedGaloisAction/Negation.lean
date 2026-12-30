import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TwistedGaloisAction.Defs
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GaloisActionOnSections.SecondDifference

namespace PadicSections.G.EigenvectorActionTransitive

open PadicSections.G.ThetaVarieties PadicSections.G.ZarhinThetaJacobians PadicSections.G.Multiplier₂ PadicSections.G.QuotientAction₃

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem chix_eq_coe_toMul_chi_of_mem {T : ThetaVarietyData K Ω} {y : T.M} (hy : y ∈ T.Λ) (X : T.M) :
    T.χx y X = ((Additive.toMul (T.χ ⟨y, hy⟩ X) : Ωˣ) : Ω) := by
  simp [ThetaVarietyData.χx, ThetaVarietyData.χv, hy]

theorem sim_of_eig {T : ThetaVarietyData K Ω} {n : ℕ} {w : T.M} {f : T.M → Ω} {a : Ω} (hf : f ≠ 0)
    (hw : n • w ∈ T.Λ) (he : T.Tr n w f = a • f) : Sim f (fun X => f (X + w)) := by
  have ha := PadicSections.G.Lemmas₅.eig_ne hf he
  refine ⟨Units.mk0 a ha, T.χ ⟨n • w, hw⟩, fun X => ?_⟩
  have e := congrFun he X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul] at e
  have hc := PadicSections.G.Lemmas₅.chix_ne_zero₂ (T := T) (n • w) X
  rw [div_eq_iff hc, chix_eq_coe_toMul_chi_of_mem hw] at e
  show f (X + w) = _
  rw [e, Units.val_mk0]; ring

theorem eig_of_sim (hS1 : S1) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ}
    {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} (hL : IsAlgClosedFiniteTrdeg L) {n : ℕ} {A : T.M}
    {f : T.M → Ω} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield L A) (hf : f ∈ T.Sec L n A) (hf0 : f ≠ 0) {w : T.M}
    (hs : Sim f (fun X => f (X + w))) : ∃ a : Ω, T.Tr n w f = a • f := by
  obtain ⟨a, η, hη⟩ := hs
  obtain ⟨hw, hχ⟩ := hS1 p K k Ω hp hU h T hT L hL n A f hn hA hf hf0 w η a hη
  refine ⟨a, funext fun X => ?_⟩
  have hc := PadicSections.G.Lemmas₅.chix_ne_zero₂ (T := T) (n • w) X
  simp only [ThetaVarietyData.Tr, Pi.smul_apply, smul_eq_mul]
  have e := hη X
  simp only at e
  rw [div_eq_iff hc, e, hχ X]; ring

theorem act_trans {p h : ℕ} {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω)
    {g : T.M → Ω} {u : T.M} (hs : Sim g (fun X => g (X + u))) :
    Sim (act hT ν σ g) (fun Y => act hT ν σ g (Y + σ • u)) := by
  obtain ⟨a, η, hη⟩ := hs
  have hq := Qd_qs hT σ
  refine ⟨(qs hT σ u * (qs hT σ 0)⁻¹) ^ ν * Units.map (MonoidHomClass.toMonoidHom σ) a,
    ν • ((PadicSections.G.SecondDifference.secondDifferenceLeftHom hq u).comp (DistribSMul.toAddMonoidHom T.M σ⁻¹)) +
      (MonoidHom.toAdditive (Units.map (MonoidHomClass.toMonoidHom σ))).comp
        (η.comp (DistribSMul.toAddMonoidHom T.M σ⁻¹)), fun Y => ?_⟩
  have hb := PadicSections.G.SecondDifference.secondDifference_mul_eq (qs hT σ) (σ⁻¹ • Y) u
  have n0 := (qs hT σ 0).ne_zero
  have hx : ((qs hT σ (σ⁻¹ • Y + u) : Ωˣ) : Ω) =
      (PadicSections.G.SecondDifference.bt (qs hT σ) (σ⁻¹ • Y) u : Ω) * qs hT σ (σ⁻¹ • Y) * qs hT σ u * (qs hT σ 0 : Ω)⁻¹ := by
    field_simp; linear_combination -hb
  have hn : ∀ (F : T.M →+ Additive Ωˣ) Z, ((Additive.toMul ((ν • F) Z) : Ωˣ) : Ω) =
      ((Additive.toMul (F Z) : Ωˣ) : Ω) ^ ν := fun F Z => by
    rw [show (ν • F) Z = ν • F Z from rfl, toMul_nsmul, Units.val_pow_eq_pow_val]
  have hη' : ∀ X, g (X + u) = a * ((Additive.toMul (η X) : Ωˣ) : Ω) * g X := hη
  simp only [act, smul_add, inv_smul_smul, hη', map_mul, AddMonoidHom.add_apply, toMul_add,
    DistribSMul.toAddMonoidHom_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map,
    MonoidHom.coe_coe, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, hx]
  have hm : ∀ x : Additive Ωˣ, ((Additive.toMul ((MonoidHom.toAdditive
      (Units.map (MonoidHomClass.toMonoidHom σ))) x) : Ωˣ) : Ω) = σ ((Additive.toMul x : Ωˣ) : Ω) :=
    fun x => rfl
  rw [hn]
  simp only [hm, PadicSections.G.SecondDifference.secondDifferenceLeftHom, AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.mk'_apply,
    DistribSMul.toAddMonoidHom_apply, toMul_ofMul]
  ring

theorem act_neg {p h : ℕ} (hp : p.Prime) {T : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (ν : ℕ) (σ : Ω ≃ₐ[K] Ω)
    {g : T.M → Ω} (hs : Sim g (fun X => g (-X))) :
    Sim (act hT ν σ g) (fun Y => act hT ν σ g (-Y)) := by
  obtain ⟨a, η, hη⟩ := hs
  have he := PadicSections.G.GaloisMultiplierEven.q_even hp hT σ (Qd_qs hT σ) (theta_smul_eq_qs_mul hT σ)
  refine ⟨Units.map (MonoidHomClass.toMonoidHom σ) a,
    (MonoidHom.toAdditive (Units.map (MonoidHomClass.toMonoidHom σ))).comp
        (η.comp (DistribSMul.toAddMonoidHom T.M σ⁻¹)), fun Y => ?_⟩
  have hη' : ∀ X, g (-X) = a * ((Additive.toMul (η X) : Ωˣ) : Ω) * g X := hη
  simp only [act, smul_neg, he, hη', map_mul, AddMonoidHom.coe_comp, Function.comp_apply,
    DistribSMul.toAddMonoidHom_apply, MonoidHom.toAdditive_apply_apply, toMul_ofMul, Units.coe_map,
    MonoidHom.coe_coe]
  ring

end PadicSections.G.EigenvectorActionTransitive
