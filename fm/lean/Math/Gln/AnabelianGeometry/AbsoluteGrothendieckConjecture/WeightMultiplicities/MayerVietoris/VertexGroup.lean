import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.MayerVietoris.AdditiveMapInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.InertiaProjectivity.SectionConsequences.Independence
namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.InertiaProjectiveLifting AbsoluteGrothendieck.ProPTreeDecomposition Topology Filter
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  (ρ : H0 →* MulAut F)

theorem mv_vert (D : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (f : H1 → F)
    (ρ1 : H1 →* MulAut D) (hT : TwistOn p ρ D H1 h f ρ1) (hW : OnlyWeightsZeroOne p ρ1)
    (V : Subgroup F) (hV : IsOpen (V : Set F)) (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ) (hk0 : k ≠ 0)
    (hk1 : k ≠ 1) (φ : V → ℂ_[p]) (hE : isCyclotomicEigenHom p ρ V H k φ) (g : F)
    (H' : Subgroup (padicInertiaSubgroup p)) (hH'o : IsOpen (H' : Set (padicInertiaSubgroup p))) (hH'1 : H' ≤ H1)
    (hH'H : H' ≤ H) (hH' : ∀ σ : H1, (σ : padicInertiaSubgroup p) ∈ H' → g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹ ∈ V)
    (d : V) (hd : g⁻¹ * (d : F) * g ∈ D) : φ d = 0 := by
  have hUo : IsOpen (((conjComapSubgroup₂ V g).subgroupOf D : Subgroup D) : Set D) :=
    (isOpen_conjComapSubgroup V hV g).preimage continuous_subtype_val
  have hmem : ∀ u : (conjComapSubgroup₂ V g).subgroupOf D, g * ((u : D) : F) * g⁻¹ ∈ V := fun u => u.2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (conjComapSubgroup₂ V g).subgroupOf D → ℂ_[p],
      ∀ u, ψ u = φ ⟨g * ((u : D) : F) * g⁻¹, hmem u⟩ := ⟨_, fun _ => rfl⟩
  have hEig : isCyclotomicEigenHom p ρ1 ((conjComapSubgroup₂ V g).subgroupOf D) H' k ψ := by
    refine ⟨⟨?_, fun u v => ?_⟩, fun σ hσ u hu => ?_⟩
    · have e : ψ = fun u : (conjComapSubgroup₂ V g).subgroupOf D => φ ⟨g * ((u : D) : F) * g⁻¹, hmem u⟩ := funext hψ
      rw [e]
      exact hE.1.1.comp (((continuous_const.mul
        (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const).subtype_mk _)
    · rw [hψ, hψ, hψ, ← hE.1.2]
      congr 1
      apply Subtype.ext
      show g * (((u : D) : F) * ((v : D) : F)) * g⁻¹ = g * ((u : D) : F) * g⁻¹ * (g * ((v : D) : F) * g⁻¹)
      group
    · have hc := hH' σ hσ
      have e1 : g * ((ρ1 σ (u : D) : D) : F) * g⁻¹ = (g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹) *
          ρ ⟨σ, h σ.2⟩ (g * ((u : D) : F) * g⁻¹) * (g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹)⁻¹ := by
        rw [hT.2.2 σ (u : D)]
        simp only [map_mul, map_inv]
        group
      have hu' : g * ((ρ1 σ (u : D) : D) : F) * g⁻¹ ∈ V := hu
      have hX : ρ ⟨σ, h σ.2⟩ (g * ((u : D) : F) * g⁻¹) ∈ V := by
        have e2 : ρ ⟨σ, h σ.2⟩ (g * ((u : D) : F) * g⁻¹) = (g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹)⁻¹ *
            (g * ((ρ1 σ (u : D) : D) : F) * g⁻¹) * (g * f σ * (ρ ⟨σ, h σ.2⟩ g)⁻¹) := by
          rw [e1]; group
        rw [e2]
        exact V.mul_mem (V.mul_mem (V.inv_mem hc) hu') hc
      have e3 : (⟨g * ((ρ1 σ (u : D) : D) : F) * g⁻¹, hu'⟩ : V) =
          ⟨_, hc⟩ * ⟨_, hX⟩ * (⟨_, hc⟩ : V)⁻¹ := Subtype.ext e1
      rw [hψ, hψ]
      have e4 := hE.2 ⟨σ, h σ.2⟩ (hH'H hσ) ⟨g * ((u : D) : F) * g⁻¹, hmem u⟩ hX
      have e5 : φ ⟨g * ((ρ1 σ (u : D) : D) : F) * g⁻¹, hu'⟩ =
          φ ⟨ρ ⟨σ, h σ.2⟩ (g * ((u : D) : F) * g⁻¹), hX⟩ := by
        rw [e3, AbsoluteGrothendieck.InertiaProjectiveLifting.SectionConsequences.additive_padicComplex_conj_eq p V φ hE.1.2]
      exact e5.trans e4
  have hψ0 : ψ = 0 := by
    by_contra hne
    rcases hW _ H' k ψ hUo hH'o hH'1 hne hEig with h0 | h0
    · exact hk0 h0
    · exact hk1 h0
  have hdm : g * (g⁻¹ * (d : F) * g) * g⁻¹ ∈ V := by
    have e : g * (g⁻¹ * (d : F) * g) * g⁻¹ = d := by group
    rw [e]; exact d.2
  have h1 := hψ ⟨⟨g⁻¹ * (d : F) * g, hd⟩, hdm⟩
  rw [hψ0] at h1
  have e : (⟨g * (g⁻¹ * (d : F) * g) * g⁻¹, hdm⟩ : V) = d := Subtype.ext (by
    show g * (g⁻¹ * (d : F) * g) * g⁻¹ = d
    group)
  have h2 : φ ⟨g * (g⁻¹ * (d : F) * g) * g⁻¹, hdm⟩ = 0 := h1.symm
  rwa [e] at h2
end
end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.MayerVietoris₂
