import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.ActionOnCover
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.SpanEquivariant
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.AutomorphismMatrix
noncomputable section
open Classical Filter Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

def GaloisMulMemWeilNeg : Prop := ∀ (l : ℕ) [Fact l.Prime] (k₀ k : FinitePadicSubfield l), FieldPairCondition k₀ k → ∀ σ : Au l, IsIsometryFixingField k₀ σ → ∃ (h : Au l) (m : ℕ), IsIsometryFixingField k h ∧ IsInverseFrobeniusPowerLift k (σ * h) m
def CommutatorNotUnipotent : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C) (k₀ : FinitePadicSubfield l) (T : PicardTorsionBasis l Ω F) φ θ ζ ζ' g, GoodChartCondition M k₀ k τ a → IsSourceData T M k₀ k τ φ θ ζ ζ' → IsActionFamily T k₀ τ φ θ g →
  ∀ (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l])), (∀ v, v ∈ V0 ↔ v ∈ Vp T φ θ ∧ ∀ n : ℕ, T.b (((l : ℚ_[l]) ^ n)⁻¹ • v) ∈ M.SameDiscClasses) →
  ∀ (io0 : V0 →ₗ[ℚ_[l]] S.Z) (g0 : Option (Au l) → Module.End ℚ_[l] V0), CoverInclusionCondition X T io0 →
  (∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v) →
  ∀ (Pp : Polynomial ℤ) (p : ℕ) (σ σ' : Au l) (J : Finset F), Pp.Monic → Pp.map (Int.castRingHom ℚ_[l]) = minpoly ℚ_[l] θ → p.Prime → p ≠ l →
  IsIsometryFixingField k₀ σ → IsIsometryFixingField k₀ σ' → (∀ c : ℕ, ∃ (x : Pic Ω F) (N : ℕ), p ^ N • x = 0 ∧ Polynomial.aeval (φ.toIntLinearMap : Module.End ℤ _) Pp x = 0 ∧
    p ^ c • ((((Pic.push (τ (σ * σ' * σ⁻¹ * σ'⁻¹))).toIntLinearMap : Module.End ℤ _) - 1) ^ 2 : Module.End ℤ (Pic Ω F)) x ∉ ArtinSchreierPicard.FrobeniusEigenRelationSubgroup b.j J) →
  ∀ (h h' : Au l) (m₂ m₃ : ℕ) (w₂ w₃ : (Module.End ℚ_[l] E.toSv.Z)ˣ) (u₂ u₃ : (Module.End ℚ_[l] V0)ˣ), IsIsometryFixingField k h → IsIsometryFixingField k h' →
  IsInverseFrobeniusPowerLift k (σ * h) m₂ → IsInverseFrobeniusPowerLift k (σ' * h') m₃ → E.C.LiftsCoefficientMap E.C (fun c => (σ * h) c ^ l ^ m₂) ρ w₂.1.toAddMonoidHom →
  E.C.LiftsCoefficientMap E.C (fun c => (σ' * h') c ^ l ^ m₃) ρ w₃.1.toAddMonoidHom → (∀ q, Commute w₂.1 (Y.I q) ∧ Commute w₃.1 (Y.I q)) →
  u₂.1 = g0 (some (σ * h)) → u₃.1 = g0 (some (σ' * h')) →
  ∃ j ∈ MapSubgroupAlongEmbedding X E io0, (w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1
    - 2 • ((w₂⁻¹ * w₃⁻¹ * w₂ * w₃).1 ∘ₗ j ∘ₗ (u₃⁻¹ * u₂⁻¹ * u₃ * u₂).1) + j ≠ 0

theorem Gk_mul₂ {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {σ σ' : Au l} (h : IsIsometryFixingField k σ) (h' : IsIsometryFixingField k σ') : IsIsometryFixingField k (σ * σ') :=
  ⟨fun z => by show ‖σ (σ' z)‖ = ‖z‖; rw [h.1, h'.1], fun c hc => by show σ (σ' c) = c; rw [h'.2 c hc, h.2 c hc]⟩

theorem Gk_of_le {l : ℕ} [Fact l.Prime] {k₀ k : FinitePadicSubfield l} {σ : Au l} (hle : k₀.1 ≤ k.1) (h : IsIsometryFixingField k σ) : IsIsometryFixingField k₀ σ :=
  ⟨h.1, fun c hc => h.2 c (hle hc)⟩

theorem exists_unit_eq_g0_commute {l : ℕ} [Fact l.Prime] {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (T : PicardTorsionBasis l Ω F) (k₀ : FinitePadicSubfield l)
    (τ : Au l → ConstantPreservingAut₃ Ω F) (φ : Pic Ω F →+ Pic Ω F) (V0 : Submodule ℚ_[l] (Fin T.w → ℚ_[l]))
    (g0 : Option (Au l) → Module.End ℚ_[l] V0)
    (hg0 : ∀ v, (g0 none v).1 = mq T φ v ∧ ∀ σ, IsIsometryFixingField k₀ σ → (g0 (some σ) v).1 = mq T (Pic.push (τ σ)) v)
    (hcm : ∀ σ, IsIsometryFixingField k₀ σ → T.m (τ σ) * T.mt φ = T.mt φ * T.m (τ σ)) (σ : Au l) (hσ : IsIsometryFixingField k₀ σ) :
    ∃ u : (Module.End ℚ_[l] V0)ˣ, u.1 = g0 (some σ) ∧ Commute u.1 (g0 none) := by
  have hinj : Function.Injective (g0 (some σ)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    apply Subtype.ext
    have hv1 : mq T (Pic.push (τ σ)) v.1 = 0 := by rw [← (hg0 v).2 σ hσ, hv]; rfl
    refine eq_zero_of_torsion_points_eq_zero T v.1 fun i => pic_push_injective_of_torsion_basis PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds T (τ σ) ?_
    rw [map_zero, map_torsion_basis_eq_matrix_apply PadicSections.G.ArtinSchreierPicard.picardTorsion_automorphismMatrix_holds, map_smul, hv1, smul_zero, map_zero]
  have hbij : Function.Bijective (g0 (some σ)) := ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hu := (Module.End.isUnit_iff _).2 hbij
  refine ⟨hu.unit, hu.unit_spec, ?_⟩
  rw [hu.unit_spec]
  have hc := commute_matrix_map_of_mul_comm T (Pic.push (τ σ)) φ (hcm σ hσ)
  refine LinearMap.ext fun v => Subtype.ext ?_
  show (g0 (some σ) (g0 none v)).1 = (g0 none (g0 (some σ) v)).1
  rw [(hg0 _).2 σ hσ, (hg0 v).1, (hg0 _).1, (hg0 v).2 σ hσ]
  simpa [Module.End.mul_apply] using LinearMap.congr_fun hc.eq v

theorem weilCommutatorData_of_commutatorNotUnipotent (hFr : GaloisMulMemWeilNeg) (hNu : CommutatorNotUnipotent) (hG4 : G4) : WeilCommutatorNotUnipotent := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0
  have hLo : ArtinSchreierPicard.Lo b.j k₀ τ T φ θ := hSc.1
  obtain ⟨Pp, hPm, hPmap, hIr0⟩ := hLo.ir
  obtain ⟨p, σ, σ', J, hp, hpl, hσ, hσ', hIr⟩ := hIr0
  have hNl : FieldPairCondition k₀ k := hGc.2.1
  have hFr2 := hFr l k₀ k hNl σ hσ
  obtain ⟨h, hx⟩ := hFr2
  obtain ⟨m₂, hh, hW₂⟩ := hx
  have hFr3 := hFr l k₀ k hNl σ' hσ'
  obtain ⟨h', hx'⟩ := hFr3
  obtain ⟨m₃, hh', hW₃⟩ := hx'
  have hG₂ : IsIsometryFixingField k₀ (σ * h) := Gk_mul₂ hσ (Gk_of_le hNl.1 hh)
  have hG₃ : IsIsometryFixingField k₀ (σ' * h') := Gk_mul₂ hσ' (Gk_of_le hNl.1 hh')
  have hG4' := (hG4 l f r k ρ R Ω κ F B P b a ε E Y).2.2.2.2
  have hw₂ := hG4' (σ * h) m₂ hW₂
  obtain ⟨w₂, hL₂, hc₂⟩ := hw₂
  have hw₃ := hG4' (σ' * h') m₃ hW₃
  obtain ⟨w₃, hL₃, hc₃⟩ := hw₃
  have hu₂0 := exists_unit_eq_g0_commute T k₀ τ φ V0 g0 hg0 hLo.cm (σ * h) hG₂
  obtain ⟨u₂, hu₂, hcm₂⟩ := hu₂0
  have hu₃0 := exists_unit_eq_g0_commute T k₀ τ φ V0 g0 hg0 hLo.cm (σ' * h') hG₃
  obtain ⟨u₃, hu₃, hcm₃⟩ := hu₃0
  have hfin := hNu l f r k ρ R Ω κ F B P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc hSc hRs V0 hV0 io0 g0 hIc hg0 Pp p σ σ' J
    hPm hPmap hp hpl hσ hσ' hIr h h' m₂ m₃ w₂ w₃ u₂ u₃ hh hh' hW₂ hW₃ hL₂ hL₃ (fun q => ⟨hc₂ q, hc₃ q⟩) hu₂ hu₃
  refine ⟨σ * h, σ' * h', m₂, m₃, w₂, w₃, u₂, u₃, ?_⟩
  exact ⟨hG₂, hG₃, hW₂, hW₃, hL₂, hL₃, fun q => ⟨hc₂ q, hc₃ q⟩, hu₂, hu₃, hcm₂, hcm₃, hfin⟩

end PadicSections.G.LocalCurveModels
