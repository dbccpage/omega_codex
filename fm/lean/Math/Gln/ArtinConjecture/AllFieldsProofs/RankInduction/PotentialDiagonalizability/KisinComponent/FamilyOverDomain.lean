import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.KisinComponent.DomainDefs
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.KisinRingDomain.GeometricComponent
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
open ArtinSoluble ArtinSoluble.L ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem dom_a (k : CharactersWithLocalConditions.Fld) (P : Ideal CharactersWithLocalConditions.Zb) (hA : ArtinGalois.Loc.IsPadicPlace p k P) (σ σ' : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p))
    (hC : ArtinGalois.Loc.Connect k P σ σ') : DomConn k P σ σ' := by
  obtain ⟨-, h, Ec, R, ρ, I, cr, hS₁, -, x₁, x₂, hx₁, hx₂, hc⟩ := hC
  refine ⟨h, hS₁, fun E₀ fd₀ => ?_⟩
  have : FiniteDimensional ℚ_[p] Ec := cr.fd
  have : FiniteDimensional ℚ_[p] (E₀ ⊔ Ec : PField p) := inferInstance
  have := R.complete
  obtain ⟨B, φ, hφ, hk, hlin, b₁, b₂, e₁, e₂⟩ := ArtinAllFieldsProofs.KisinRingComponentDomain.exists_dom R I x₁ x₂ hc (E₀ ⊔ Ec) le_sup_right
  have hCNL : CA.IsCNL R.R := ⟨⟩
  have hL := ArtinAllFieldsProofs.KisinRingComponentDomain.isLift_of R.lam cr.univ.1
  refine ⟨E₀ ⊔ Ec, le_sup_left, B, fun g => (ρ g : Matrix (Fin (n + 1)) (Fin (n + 1)) R.R).map φ,
    hL.map φ hφ, fun b => ?_, ?_⟩
  · let θ : R.R →+* AutomorphyLiftingStatement.Ol p := (b.f.comp φ).codRestrict (AutomorphyLiftingStatement.Ol p) fun y => AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 (b.le _)
    let σb : AutomorphyLiftingStatement.Rep (n + 1) (AutomorphyLiftingStatement.Ol p) := fun g => Matrix.GeneralLinearGroup.map θ (ρ g)
    let xb : R.R →ₐ[LocalLiftingRing.OE Ec] AutomorphyLiftingStatement.Ql p := { b.f.comp φ with commutes' := fun o => hlin b o }
    have hpt : LocalLiftingRing.IsPt (AutomorphyLiftingStatement.loc k P) ρ xb σb := fun g _ => Units.ext (Matrix.ext fun i j => rfl)
    refine ⟨σb, (cr.quot.pts xb σb hpt).1 fun y hy => ?_, fun g _ => Matrix.ext fun i j => rfl⟩
    show b.f (φ y) = 0
    rw [hk y hy, map_zero]
  · intro s hs
    rcases hs with rfl | rfl
    · refine ⟨b₁, fun g hg => Matrix.ext fun i j => ?_⟩
      have e := congrArg (fun u : GL (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p) => (u : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p)) i j) (hx₁ g hg)
      exact (e₁ _).trans e
    · refine ⟨b₂, fun g hg => Matrix.ext fun i j => ?_⟩
      have e := congrArg (fun u : GL (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p) => (u : Matrix (Fin (n + 1)) (Fin (n + 1)) (AutomorphyLiftingStatement.Ql p)) i j) (hx₂ g hg)
      exact (e₂ _).trans e

end ArtinAllFieldsProofs.PotentialDiagonalisability.KisinComponentConnection
