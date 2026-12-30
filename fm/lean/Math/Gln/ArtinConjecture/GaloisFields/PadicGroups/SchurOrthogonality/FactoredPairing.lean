import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.Part01
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.InnerIntegrals
import Gln.ArtinConjecture.GaloisFields.PadicGroups.SchurOrthogonality.UnitaryCentralCharacter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerInversion.SplitPlace
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerModels.Uniqueness
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SplitSchurOrthogonality
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.G1 WhittakerFunctionals LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.SupercuspidalFixedPlace
set_option linter.unusedSectionVars false
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} {Q : QS G}
  {m : ℕ} {σ₁ σ₂ : LocalCorrespondence.Irr Q.x (m + 1)}

def KirillovIntegral (W u : Q.x.G (m + 1) → ℂ) : ℂ := AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (dG h) * conj (u (dG h))

open scoped Classical in
def J₂ (W u : Q.x.G (m + 1) → ℂ) : ℂ := LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell g then conj (u g) * W g else 0)

open scoped Classical in
def J₁ (W u : Q.x.G (m + 1) → ℂ) : ℂ := LocalCorrespondence.iwasawaIntegral₂ Q.D (fun g => if InCentralPeriodShell g⁻¹ then conj (u g) * W g else 0)

theorem eqs (hN : IsCompactMeasureNormalized Q.D) (hNy : IsCompactMeasureNormalized Q.Dy) (hsc : σ₁.SC) (hD : Q.Dist σ₁ σ₂) {ω₁ ω₂ : Q.x.Kˣ →* ℂˣ}
    (hω₁ : σ₁.IsCentralCharacter ω₁) (hn₁ : ∀ a, ‖(ω₁ a : ℂ)‖ = 1) (hω₂ : σ₂.IsCentralCharacter ω₂) (hn₂ : ∀ a, ‖(ω₂ a : ℂ)‖ = 1)
    {C ρ κ ci : ℂ} (C0 : C ≠ 0) (hC : ∀ F : Q.x.G (m + 1) → ℂ, Continuous F → HasCompactSupport F →
      Z Q.D F = C * ∫ g, F g ∂hG Q.x (m + 1)) (ρ0 : ρ ≠ 0)
    (hρ : ∀ f : (ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) → Q.x.K) → ℂ,
      ∫ b, f b ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.splitQuotientMeasure) =
        ρ * ∫ b, f b ∂(Measure.pi fun _ : ArtinGalois.EllipticWhittakerLocal.QL.Tri (m + 1) => Q.D.dx))
    (hκ : ∀ W W' : Q.x.G (m + 1) → ℂ, Q.per W W' = κ * AutomorphicRepresentationsGL.intN (v := Q.x.v) fun h : Q.x.G m => W (dG h) * W' (dG h))
    (hi : ∀ F : Q.x.G (m + 1) → ℂ, ∫ g, F g⁻¹ ∂hG Q.x (m + 1) = ci * ∫ g, F g ∂hG Q.x (m + 1))
    {W₁ W₂ u₁ u₂ : Q.x.G (m + 1) → ℂ} (h1 : W₁ ∈ σ₁.Wh Q.D.ψ) (h2 : W₂ ∈ σ₂.Wh Q.D.ψ⁻¹)
    (hu1 : u₁ ∈ σ₁.Wh Q.D.ψ) (hu2 : u₂ ∈ σ₂.Wh Q.D.ψ⁻¹) :
    Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = conj κ * ρ⁻¹ * J₂ W₂ u₂ * KirillovIntegral W₁ u₁ ∧
      Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) = ci * conj κ * ρ⁻¹ * J₁ W₁ u₁ * KirillovIntegral W₂ u₂ := by
  have hS := ArtinGalois.EllipticWhittakerLocal.supercuspidalWhittakerMirabolicSupport_holds
  have hA := ArtinGalois.EllipticWhittakerLocal.splitWhittakerProductOfUnique_holds (F := F) (k := k) ArtinGalois.EllipticWhittakerLocal.whittakerFunctionalUnique_holds hS
  have hW := hA G Q m hN hNy σ₁ σ₂ hsc hD W₁ h1 W₂ h2
  have hl : IsLocallyConstant fun g : Q.x.G (m + 1) => Q.SplitTestFunctionOfWhittaker W₁ W₂ g.val := phi_lc hD h1 h2
  obtain ⟨C', hC'c, hC'u, hC's⟩ := test_cpt hS Q.D.cont Q.D.ne hsc hD h1 h2
  have hH : HasCompactSupport (cut (Q.SplitTestFunctionOfWhittaker W₁ W₂)) := cut_cs m.succ_pos hC'c hC'u fun g h => (hC's _ h).2
  have hZ : Q.haarIntegralModCenter (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) =
      C * ∫ g, cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) ∂hG Q.x (m + 1) := by
    have e : cut (fun s => Q.SplitTestFunctionOfWhittaker W₁ W₂ s * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ s)) =
        fun g : Q.x.G (m + 1) => cut (Q.SplitTestFunctionOfWhittaker W₁ W₂) g * conj (Q.SplitTestFunctionOfWhittaker u₁ u₂ g.val) := funext fun g => by
      simp only [cut]; split_ifs <;> simp
    rw [haarModCentre_eq_cut, e]
    exact hC _ ((cut_lc hl).continuous.mul (Complex.continuous_conj.comp (phi_lc hD hu1 hu2).continuous)) hH.mul_right
  have sh₁ := shift₁ Q.D m.succ_pos (fun g => conj (u₂ g) * W₂ g) (cc_F hω₂ hn₂ hu2 h2 Q.D)
  have sh₂ := shift₂ Q.D m.succ_pos (fun g => conj (u₁ g) * W₁ g) (cc_F hω₁ hn₁ hu1 h1 Q.D)
  have a₁ := inner₁' C0 hC hl hH (fun g₁ g₂ => (wp hρ hl hW ρ0 g₁ g₂).2) hu2 sh₁
  have a₂ := inner₂' C0 hC hl hH (fun g₁ g₂ => (wp hρ hl hW ρ0 g₁ g₂).1) hu1 sh₂
  have s₁ := split₁ hS hsc hκ (cut_lc hl) hH hu1 hu2 a₁
  have s₂ := split₂ hS hsc hD hκ hi (cut_lc hl) hH hu1 hu2 a₂
  refine ⟨?_, ?_⟩
  · rw [hZ, s₁, J₂, KirillovIntegral]
    field_simp
  · rw [hZ, s₂, J₁, KirillovIntegral]
    field_simp

end ArtinGaloisProofs.SplitSchurOrthogonality
