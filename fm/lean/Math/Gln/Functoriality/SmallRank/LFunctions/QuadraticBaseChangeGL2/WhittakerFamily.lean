import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.BohrMean
import Gln.Functoriality.SmallRank.LFunctions.GL2ConverseTheorem.WhittakerBounds
import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
open NumberField Filter
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicTensorProduct
open BaseChangeAndInduction BaseChangeAndInduction.Cp BaseChangeAndInduction.LocalWhittakerBounds₃
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
variable {k : Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {v : AutomorphicTensorProduct.Pl k}

theorem exists_spherical_whittaker_one {ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin 2) v)} {ψ : AddChar (AdelicSymplecticBasics.Fv k v) Circle} (g : ρ.Good) (w : AutomorphicRepresentationsGL.Generic ρ ψ)
    (s : ρ.Sph) (hc : Continuous ψ) (h1 : ψ ≠ 1) (hψ : SymplecticTransfer.Unram v ψ) :
    ∃ W, UnitaryConverseTheorem.IsSphericalGenerator (Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)) W ∧ W 1 = 1 := by
  obtain ⟨Λ, Sw⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic hc h1 g w
  obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex g s
  obtain ⟨y, hy, cs⟩ := RankinSelbergTheory.sph_vec Sw hα hψ
  have one := RankinSelbergTheory.cs_one cs
  have mem : ∀ y', LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y' ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ) := fun y' =>
    Submodule.subset_span (Sw.wh.2 ⟨y', rfl⟩)
  have y0 : y ≠ 0 := fun e => by
    rw [e] at one
    simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] at one
  refine ⟨LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y, ⟨mem y, fun e => ?_, fun k₀ hk => RankinSelbergTheory.isCasselmanShalika_rightTranslate cs hk, fun W' hW' hK => ?_, ?_⟩, one⟩
  · rw [e] at one
    simp at one
  · obtain ⟨y', rfl⟩ := wf_of_mem Sw hW'
    have hK' : ∀ k₀ ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin 2), ρ.π k₀ y' = y' := fun k₀ hk => sub_eq_zero.1 (RankinSelbergTheory.eq_zero_of_whittakerFunctional_eq_zero Sw fun h => by
      have := congrFun (hK k₀ hk) h
      simp only [SymplecticTransfer.rightTranslate_apply₂, LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, map_mul, Module.End.mul_apply] at this
      rw [map_sub, map_sub, this, sub_self])
    refine ⟨Λ y', funext fun h => ?_⟩
    simpa [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf] using RankinSelbergTheory.hecke_cs Sw.s hα hψ Sw.w hK' cs h
  · refine le_antisymm (Submodule.span_le.2 ?_) fun W' hW' => ?_
    · rintro _ ⟨h, rfl⟩
      show SymplecticTransfer.rt h (LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y) ∈ Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ ψ)
      rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply]
      exact mem _
    obtain ⟨y', rfl⟩ := wf_of_mem Sw hW'
    let A : Submodule ℂ ρ.Y := Submodule.span ℂ (Set.range fun h => ρ.π h y)
    have inv : ∀ h, ∀ ξ ∈ A, ρ.π h ξ ∈ A := fun h ξ hξ => by
      induction hξ using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, rfl⟩ := hx
        exact Submodule.subset_span ⟨h * a, by simp [map_mul]⟩
      | zero => simp
      | add x y _ _ a b => rw [map_add]; exact add_mem a b
      | smul c x _ a => rw [map_smul]; exact Submodule.smul_mem _ c a
    have top : A = ⊤ := (Sw.i.2 A inv).resolve_left fun e => y0 ((Submodule.eq_bot_iff _).1 e y
      (Submodule.subset_span ⟨1, by simp⟩))
    have : y' ∈ A := top ▸ Submodule.mem_top
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Submodule.subset_span ⟨a, LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply _ _⟩
    | zero => 
      rw [show LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ 0 = 0 from funext fun g => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]]
      exact zero_mem _
    | add x y _ _ a b =>
      rw [show LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ (x + y) = LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ x + LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ y from funext fun g => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]]
      exact add_mem (a (mem _)) (b (mem _))
    | smul c x _ a =>
      rw [show LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ (c • x) = c • LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf ρ.π Λ x from funext fun g => by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf]]
      exact Submodule.smul_mem _ c (a (mem _))

theorem whittaker_local_family_holds : BaseChangeAndInduction.Cp.WhittakerSpanIsLocalFamily := fun k _ D => by
  have WS : ∀ v : SymplecticTransfer.Pf k D.S, ∃ Λ, LocalHarmonicAnalysis.MirabolicRankinSelberg.WhittakerFunctionalData (rho D.φ v.1).π (ψv v.1) Λ := fun v =>
    LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_whittakerFunctionalData_of_generic (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 (rho_spec D.φ v.2).1 (rho_spec D.φ v.2).2.1
  refine ⟨fun v => whittakerSpan_rightInvariant D.φ v, fun v W hW => ?_, fun v => ?_, ?_⟩
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, rfl⟩ := wf_of_mem Sw hW
    exact SymplecticTransfer.smooth_of_eventually_rightTranslate_eq ((LocalHarmonicAnalysis.Jac.smooth_iff.1 Sw.s y).mono fun j e => by rw [LocalHarmonicAnalysis.MirabolicRankinSelberg.rt_Wf_eq_Wf_apply, e])
  · obtain ⟨Λ, Sw⟩ := WS v
    obtain ⟨y, hy⟩ := Sw.one
    exact ⟨_, Submodule.subset_span (Sw.wh.2 ⟨y, rfl⟩), by simp [LocalHarmonicAnalysis.MirabolicRankinSelberg.Wf, hy]⟩
  · obtain ⟨b, hb⟩ := D.φ.unr
    have hu : ∀ᶠ v : SymplecticTransfer.Pf k D.S in cofinite, SymplecticTransfer.Unram v.1 (ψv v.1) ∧
        ∀ a ∈ D.φ.D v.1, ∃ z : ℂ, |z.re| ≤ b ∧ a = ch (nu _ z) :=
      Subtype.val_injective.tendsto_cofinite.eventually ((RankinSelbergTheory.psi_unr k).and hb)
    filter_upwards [hu] with v ⟨un, hv⟩
    obtain ⟨g, w, sp⟩ := rho_spec D.φ v.2
    have e : (D.φ.D v.1).bind supp = D.φ.D v.1 := bind_self _ fun a ha => by
      obtain ⟨z, -, rfl⟩ := hv a ha
      exact (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont z)).supp
    have s : (rho D.φ v.1).Sph := sph_of_irr (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1) (D.φ.gen v.1 v.2).1 (D.loc v.1 v.2).1
      (fun a ha => let ⟨z, _, h⟩ := hv a ha; ⟨z, h⟩) g (by rw [sp, e])
    exact exists_spherical_whittaker_one g w s (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).1 (BaseChangeAndInduction.CuspFormLocalComponents₂.psi_good v.1).2 un
end AutomorphicTensorProduct
