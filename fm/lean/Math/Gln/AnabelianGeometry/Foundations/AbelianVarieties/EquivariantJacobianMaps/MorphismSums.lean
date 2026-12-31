import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.Part01
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.GenericPointData

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section S

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem hasThetaPullbackDatum_zero_map (hKtf : Ktf) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) (a : T.M) : HasThetaPullbackDatum C T (fun _ => 0) a 0 :=
  hKtf p k k Ω hp hU C hC h T hT _ (morphism_zero hT C) a (Or.inr ⟨0, fun _ => rfl⟩)

theorem pullbackClass_zsmul (hKtf : Ktf) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω} (hC : C.IsCurveModel)
    {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {ψ : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hψ : Mor k C T ψ) {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T ψ a D) (m : ℤ) : HasThetaPullbackDatum C T (fun V => m • ψ V) a (m • D) := by
  rcases m with (_ | n) | n
  · have e : (fun V => ((Int.ofNat 0 : ℤ)) • ψ V) = fun _ => 0 := funext fun V => by simp
    rw [e]; simpa using hasThetaPullbackDatum_zero_map hKtf hp hU hC hT a
  · have := hasThetaPullbackDatum_nsmul₂ hp hU hC hT hψ hK (n + 1) (by omega)
    have e : (fun V => ((Int.ofNat (n + 1) : ℤ)) • ψ V) = fun V => (n + 1) • ψ V :=
      funext fun V => by
        simp only [Int.ofNat_eq_natCast]
        rw [natCast_zsmul]
    rw [e]; convert this using 1; skip
  · have := hasThetaPullbackDatum_neg_nsmul hp hU hC hT hψ hK (n + 1) (by omega)
    have e : (fun V => (Int.negSucc n) • ψ V) = fun V => (-((n + 1 : ℕ) : ℤ)) • ψ V :=
      funext fun V => by rw [Int.negSucc_eq]; push_cast; ring_nf
    rw [e]; convert this using 1
    rw [Int.negSucc_eq, neg_smul, ← natCast_zsmul]; push_cast; ring_nf

theorem mor_sum_and_hasThetaPullbackDatum_sum (hKtf : Ktf) (hKtd : Ktd) {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C : Cv k Ω}
    (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData k Ω} (hT : T.IsThetaVariety p k h) {ι : Type} (s : Finset ι)
    (ψ : ι → C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (hψ : ∀ g, Mor k C T (ψ g)) (a : T.M) (D : ι → C.Dv)
    (hK : ∀ g, HasThetaPullbackDatum C T (ψ g) a (D g)) :
    Mor k C T (fun V => ∑ g ∈ s, ψ g V) ∧ HasThetaPullbackDatum C T (fun V => ∑ g ∈ s, ψ g V) a (∑ g ∈ s, D g) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨morphism_zero hT C, hasThetaPullbackDatum_zero_map hKtf hp hU hC hT a⟩
  | insert g s hg ih =>
    obtain ⟨hM, hKs⟩ := ih
    have e : (fun V => ∑ x ∈ insert g s, ψ x V) = ψ g + fun V => ∑ x ∈ s, ψ x V := by
      funext V; simp [Finset.sum_insert hg]
    rw [e, Finset.sum_insert hg]
    refine ⟨MorphismAddition.mor_add hT (hψ g) hM, ?_⟩
    obtain ⟨e₁, c₁, h₁⟩ := hK g
    obtain ⟨e₂, c₂, h₂⟩ := hKs
    obtain ⟨e₃, c₃, h₃, -⟩ := hKtd p k k Ω hp hU C hC h T hT (ψ g) (hψ g) _ hM a _ _ e₁ e₂ c₁ c₂ h₁ h₂
    exact ⟨e₃, c₃, h₃⟩

end S

end PadicSections.G.Mv
