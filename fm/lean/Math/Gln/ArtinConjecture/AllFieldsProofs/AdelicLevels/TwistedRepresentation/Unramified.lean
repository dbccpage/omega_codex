import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.AutomorphicCount.Statement
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.LocalComponents.CentralCharacterUnits
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.TowerOfLevels

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open ArtinSoluble ArtinSoluble.L NumberField

namespace ArtinAllFieldsProofs.TwistedDualRep.UnramifiedAwayFromP

variable {p : ℕ} [Fact p.Prime] {k : DworkFamily.St.Fld} [NumberField k] {ι : PadicAlgCl p ≃+* ℂ}

theorem core {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p f.n} (h : ArtinGalois.Aut.Belongs ι f ρ)
    {v : QPlace} {w : RamanujanSelberg.Pl k} (W : Z.Weil k v w) (np : (p : 𝓞 k) ∉ w.asIdeal) (hu : ArtinGalois.Aut.Unr w f.φ)
    {g : DworkFamily.St.AbsGaloisRat} (hg : g ∈ v.I ⊓ k.fixingSubgroup) : ρ g = 1 := by
  obtain ⟨ar, ε, r, hL⟩ := RegularReciprocity.LocalGlobal₂.locSan.1.2.2.1
  obtain ⟨⟨V, par⟩, -, sat⟩ := (ArtinSoluble.X.Fr.TowLev.smo k f.n f.φ f.pos ⟨f.cusp, h.1⟩).1 ar ε r hL w
  obtain ⟨-, ψ, hψ, ne, a, ha⟩ := hu
  have unr := ((sat V a par).1 ⟨ψ, hψ, ne, ha⟩).1
  obtain ⟨σ, loc, X, hXN, hXρ⟩ := par
  obtain ⟨u, du, rfl⟩ := W.inertia g hg
  obtain ⟨Φ, t, U, Y, hΦ, -, -, -, -, -, -, e⟩ := (h.2.2.2 ar ε r hL w σ W.i loc W.isOver).1 np
  have e1 := e 0 u (W.θ u) du (by simpa using W.img u)
  have n0 : (r (LocalCorrespondence.lf w) f.n σ).N = 0 := by
    refine X.mul_right_inj.1 ?_
    rw [← hXN, unr.1, zero_mul, mul_zero]
  have r1 : (r (LocalCorrespondence.lf w) f.n σ).ρ u = 1 := by
    refine X.mul_right_inj.1 ?_
    rw [← hXρ, ArtinSoluble.X.D9.CentralCharacterUnits.unr unr du, one_mul, mul_one]
  simp [r1, n0, LocalCorrespondence.LF.nrm] at e1
  refine Units.ext (Matrix.map_injective ι.injective ?_)
  exact (Y.mul_left_inj.1 (e1.trans (one_mul _).symm)).trans (Matrix.map_one _ (map_zero ι) (map_one ι)).symm

theorem belongs {f : RamanujanSelberg.Form k} {ρ : DworkFamily.St.Rep p f.n} (h : ArtinGalois.Aut.Belongs ι f ρ)
    (hu : ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ v.asIdeal → ArtinGalois.Aut.Unr v f.φ)
    (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) (np : (p : DworkFamily.St.Zb) ∉ P) : RegularReciprocity.St.UnrAt k P ρ := by
  intro g hg
  obtain ⟨W⟩ := Z.Weil.nonempty k ⟨P, hP⟩
  have np' : (p : 𝓞 k) ∉ (WeilDeligneTheory.ptP k inferInstance P hP).v.asIdeal := fun m => np (by simpa using Ideal.mem_comap.1 m)
  exact core h W np' (hu _ np') hg

theorem linked {N : ℕ} {f : RamanujanSelberg.Form k} (hn : f.n = N) {r : DworkFamily.St.Rep p N}
    (h : ArtinGalois.Aut.Belongs ι f (ArtinGalois.BMid.castRepDimension hn r))
    (hu : ∀ v : RamanujanSelberg.Pl k, (p : 𝓞 k) ∉ v.asIdeal → ArtinGalois.Aut.Unr v f.φ)
    (P : Ideal DworkFamily.St.Zb) (hP : P.IsMaximal) (np : (p : DworkFamily.St.Zb) ∉ P) : RegularReciprocity.St.UnrAt k P r := by
  subst hn
  exact belongs h hu P hP np

end ArtinAllFieldsProofs.TwistedDualRep.UnramifiedAwayFromP
