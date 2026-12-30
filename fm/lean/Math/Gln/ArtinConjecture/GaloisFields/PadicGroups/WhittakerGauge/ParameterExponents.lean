import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.JacquetExponentBound
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.UnlinkedSegments
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.UnitaryTwist
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.InductionAndRestriction
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.FiniteExtensions
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.WeilDeligneTwists
set_option autoImplicit false
open NumberField Matrix Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.WhittakerGaugeRecursion
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem par_bd (σ : LocalCorrespondence.Irr x n) (hE : ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σ) (M : LocalCorrespondence.LocalFieldModel x) :
    ∀ p ∈ AutomorphicRepresentationsGL.rec' M.pt _ (AutomorphicRepresentationsGL.Ld.pull M.c σ.rp), -(1 / 2 : ℝ) ≤ p.2 := by
  obtain ⟨a, ε, r, hL⟩ := (LocalCorrespondence.local_langlands_of_supercuspidal_correspondence LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2.1
  obtain ⟨k, d, V, t, hV, ht, hs⟩ := hE a ε r hL
  have hmod := (LocalCorrespondence.MOD_of_supercuspidalCorrespondenceExists LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal a ε r hL x M).2.2 n σ
  have e1 := (WeilDeligneDictionary.Fin1.pSum x M (Fin k) d (fun i => tw (t i).im (V i)) (fun i => (t i).re) n (r x n σ)).1 (sum_re hs)
  have e2 : ∀ i, ∃ b, M.par (tw (t i).im (V i)) = {(b, 0)} := fun i =>
    ((WeilDeligneDictionary.Fin1.pSp x M).2.2 _ _ 0).1 (ess_zero_twist _ (hV i))
  choose b hb using e2
  intro p hp
  rw [← hmod, e1] at hp
  simp only [hb, SymmetricPowerDeduction.Loc.shift, Multiset.map_singleton] at hp
  obtain ⟨i, hi⟩ := AutomorphicComparison.mem_sum_sing.1 hp
  rw [hi]
  have := (abs_lt.1 (ht i)).1
  simp only [zero_add]
  linarith

theorem hasJacquetExponentBound_of_generic (σ : LocalCorrespondence.Irr x n) (hg : σ.Generic) (hE : ArtinGalois.EllipticWhittakerLocal.HasExponentsBelowHalf σ) : HasJacquetExponentBound σ := by
  let M : LocalCorrespondence.LocalFieldModel x := (LocalCorrespondence.Fin0.modelNonempty_holds x).some
  obtain ⟨ψ, G⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ex_psi M.pt LocalCoefficients.wlf
  let ρ := AutomorphicRepresentationsGL.Ld.pull M.c σ.rp
  have g : ρ.Good := AutomorphicRepresentationsGL.Ld.IsNormPreservingLocalIso.good M.tp (GenericIrreducibleCharacters.good σ)
  have w : AutomorphicRepresentationsGL.Generic ρ ψ := (LocalGenericityComparison.generic_iff_generic_pull M σ ψ G).1 hg
  have hp := par_bd σ hE M
  let ϖ' : x.Kˣ := Units.map M.c.toRingHom.toMonoidHom (SymplecticTransfer.unif M.pt.v)
  refine ⟨ϖ', ?_, fun i hi => ?_⟩
  · show ‖M.c (SymplecticTransfer.unif M.pt.v).val‖ = (SymplecticTransfer.qv x.v)⁻¹
    rw [M.tp.nrm, show (SymplecticTransfer.unif M.pt.v).val = (SymplecticTransfer.unif M.pt.v ^ (1 : ℤ)).val by rw [zpow_one], SymplecticTransfer.norm_unif_zpow,
      M.tp.q, _root_.zpow_neg, zpow_one]
  · let μ := wI n i
    obtain ⟨Q0, hQ0m, hQ0⟩ := LocalHarmonicAnalysis.MirabolicRankinSelberg.exists_monic_annihilating_jacquet (π := ρ.π) g.1 g.2 μ
    obtain ⟨A, hA1, hA2⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.ex_poly hQ0m.ne_zero hQ0
    have hom : μ = SymplecticTransfer.om n (i + 1) := funext fun l => by simp only [μ, wI, SymplecticTransfer.om]; split_ifs <;> omega
    refine ⟨A, fun a ha => ?_, fun y => ?_⟩
    · have hx : LocalHarmonicAnalysis.WhittakerTypeLFactors.Xp ρ.π (SymplecticTransfer.om n (i + 1)) a := hom ▸ (hA1 a).1 ha
      have := norm_jacquet_exponent_le_rpow_half ρ ψ (by omega) g G w hp hi hx
      rw [M.tp.q] at this
      have e2 : ((i : ℝ) + 1) / 2 = (((i + 1 : ℕ) : ℝ)) / 2 := by push_cast; ring
      rw [e2]; exact this
    · have e : AutomorphicRepresentationsGL.Ld.gm M.c (SymplecticTransfer.tμ n M.pt.v μ) = SymplecticTransfer.dg fun l => ϖ' ^ μ l :=
        Units.ext (Matrix.ext fun a b => by
          simp [SymplecticTransfer.tμ, SymplecticTransfer.dg, diagonal_apply, apply_ite M.c, ϖ'])
      have h1 : aeval (σ.π (AutomorphicRepresentationsGL.Ld.gm M.c (SymplecticTransfer.tμ n M.pt.v μ))) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr A) y ∈
          SymplecticTransfer.LB.cv (σ.π.comp (AutomorphicRepresentationsGL.Ld.gm M.c)) (SymplecticTransfer.unipotentRadicalGL μ M.pt.K) := hA2 y
      have h3 : aeval (σ.π (AutomorphicRepresentationsGL.Ld.gm M.c (SymplecticTransfer.tμ n M.pt.v μ))) (LocalHarmonicAnalysis.WhittakerTypeLFactors.pr A) y ∈ SymplecticTransfer.LB.cv σ.π (SymplecticTransfer.unipotentRadicalGL μ x.K) :=
        SymplecticTransfer.LB.coinvariantsKer_le₂ (π := σ.π.comp (AutomorphicRepresentationsGL.Ld.gm M.c)) (S := SymplecticTransfer.LB.cv σ.π (SymplecticTransfer.unipotentRadicalGL μ x.K)) (fun u hu ξ =>
          Submodule.subset_span (show σ.π (AutomorphicRepresentationsGL.Ld.gm M.c u) ξ - ξ ∈ {z | ∃ a ∈ SymplecticTransfer.unipotentRadicalGL μ x.K, ∃ ξ', z = σ.π a ξ' - ξ'} from
            ⟨_, (LocalGenericityComparison.rad_gm M.c μ u).2 hu, ξ, rfl⟩)) h1
      rwa [e] at h3

theorem genericJacquetExponentBound_holds : GenericJacquetExponentBound := fun _ _ σ hg hE => hasJacquetExponentBound_of_generic σ hg hE

end ArtinGaloisProofs.WhittakerGaugeRecursion
