import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Levels
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.CommonExtension
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.EquivariantCorrespondence.Automorphism
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Part01
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.Lemmas
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.CorrespondenceLevels.IntertwinerSums
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Ac PicardTorsionBasis)

theorem LtL_pack {l : ℕ} [Fact l.Prime] {Ω κ F F' : Type} [Field Ω] [Field κ] [Field F] [Field F']
    [Algebra Ω F] [Algebra Ω F'] {b : ConstantFieldWithResidueMap l Ω κ} {e : κ} {ε : ℤˣ} {M : GaussModel b F} {M' : GaussModel b F'} {k : FinitePadicSubfield l}
    {τ : Au l → ConstantPreservingAut₃ Ω F} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {T : PicardTorsionBasis l Ω F} {T' : PicardTorsionBasis l Ω F'} {a : Pic Ω F →+ Pic Ω F}
    {a' : Pic Ω F' →+ Pic Ω F'} {θ : ℂ_[l]} {N : ℕ} {ζ ζ' : ConstantPreservingAut₃ Ω F}
    (g : Option (Au l) → Module.End ℚ_[l] (Vp T a θ)) (g' : Option (Au l) → Module.End ℚ_[l] (Vp T' a' (N * θ)))
    (ks k1 : FinitePadicSubfield l) (rh : ℝ) (f : ℕ) (R : Type) [nR : NormedCommRing R] (P : HeightTwoPeriodRing k1 rh f R) (E : El P b e ε)
    (BB : Type) [nB : NormedField BB] [aB : Algebra κ BB] (Y : TiltedEllipticCover E BB) (r r' : ℕ) (S : Sv P r) (S' : Sv P r')
    (Xd : ModelInDiscsAtInfinity M τ S.C) (X' : ModelInDiscsAtInfinity M' τ' S'.C) (io : Vp T a θ →ₗ[ℚ_[l]] S.Z) (io' : Vp T' a' (N * θ) →ₗ[ℚ_[l]] S'.Z)
    (ok : GoodChartCondition M k k1 τ e ∧ GoodChartCondition M' k k1 τ' e ∧ IsSourceData T M k k1 τ a θ ζ ζ' ∧ CoverInclusionCondition Xd T io ∧ CoverInclusionCondition X' T' io' ∧
      ∀ v, S'.V.π (io' v) = ((ε : ℤ) * l) ^ f • io' v)
    (hks : ks.1 ≤ k1.1) (hFu : ActionFamilyCondition k g (minpoly ℚ_[l] θ).natDegree)
    (hrange : Vp T a θ = LinearMap.range (mq T (Pic.push ζ') - 1))
    (hrank : Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding Xd E io : Set (Vp T a θ →ₗ[ℚ_[l]] E.toSv.Z))) =
      4 * (minpoly ℚ_[l] θ).natDegree)
    (hdet : ∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g (some σ))) = chi σ ^ (minpoly ℚ_[l] θ).natDegree)
    (ps : Vp T a θ →ₗ[ℚ_[l]] Vp T' a' (N * θ)) (h0 : ps ≠ 0) (h1 : N • (ps ∘ₗ g none) = g' none ∘ₗ ps)
    (h2 : ∀ σ, IsIsometryFixingField k σ → ps ∘ₗ g (some σ) = g' (some σ) ∘ₗ ps)
    (h3 : ∀ jj ∈ InducedHomLattice X' E, IsInSaturation (MapSubgroupAlongEmbedding Xd E io) (jj ∘ₗ io' ∘ₗ ps)) :
    ∃ L : CorrespondenceLevel b e ε M M' k τ τ' T T' a a' θ N ζ ζ', ks.1 ≤ L.k1.1 ∧ ActionFamilyCondition k g (minpoly ℚ_[l] θ).natDegree ∧
      Vp T a θ = LinearMap.range (mq T (Pic.push ζ') - 1) ∧
      Module.finrank ℚ_[l] (Submodule.span ℚ_[l] (MapSubgroupAlongEmbedding L.X L.E L.io : Set (Vp T a θ →ₗ[ℚ_[l]] L.E.toSv.Z))) =
        4 * (minpoly ℚ_[l] θ).natDegree ∧
      (∀ σ, IsIsometryFixingField k σ → algebraMap _ ℂ_[l] (LinearMap.det (g (some σ))) = chi σ ^ (minpoly ℚ_[l] θ).natDegree) ∧
      ∃ ps : Vp T a θ →ₗ[ℚ_[l]] Vp T' a' (N * θ), ps ≠ 0 ∧ N • (ps ∘ₗ g none) = g' none ∘ₗ ps ∧
        (∀ σ, IsIsometryFixingField k σ → ps ∘ₗ g (some σ) = g' (some σ) ∘ₗ ps) ∧
        ∀ jj ∈ InducedHomLattice L.X' L.E, IsInSaturation (MapSubgroupAlongEmbedding L.X L.E L.io) (jj ∘ₗ L.io' ∘ₗ ps) :=
  ⟨⟨k1, rh, f, R, nR, P, E, BB, nB, aB, Y, r, r', S, S', Xd, X', io, io', ok⟩, hks, hFu, hrange, hrank, hdet,
    ps, h0, h1, h2, h3⟩

set_option maxHeartbeats 400000 in
theorem existsLevelAbove_holds (hD1 : D1) (hP4 : P4) (hG3 : G3) (hC1 : C1) (hCN : EquivariantMapCountStatement₂) (hLA : LA) : ExistsLevelAbove := by
  intro l _ Ω F X _ _ _ _ _ j k τ τ' T T' a a' θ N d A B ρ hl hLo hMc hA hAc' hCor hN hSp hB0 hρ hA0
    κ _ b hbj ζ ζ' k₁ hSc e ε hSs M M' hCh hPx g g' hRs hRs' ks
  obtain ⟨hτM, hζM, hGd, k₀C, hChk⟩ := hCh
  obtain ⟨hτM', k₀P, -, hPxk⟩ := hPx
  have hAc : Ac b.j k τ := by rw [hbj]; exact hLo.ac
  have hAc2 : Ac b.j k τ' := by rw [hbj]; exact hAc'
  have tD := hD1 l Ω κ F b M k τ hAc hGd
  obtain ⟨k₀D, hD⟩ := tD
  have tG := hG3 l Ω κ b e ε hl hSs
  obtain ⟨k₀G, hG⟩ := tG
  have tN := exists_common_extension_field k ![ks, k₁, k₀C, k₀P, k₀D, k₀G]
  obtain ⟨k1, hNl, hk1⟩ := tN
  have tU := exists_Uf_even_power k1
  obtain ⟨ϖ, f, hU⟩ := tU
  have tP := hP4 l f k1 ϖ hU
  obtain ⟨R, hR, ⟨P⟩⟩ := tP
  letI := hR
  have tE := (hG k1 _ f R P).1 (hk1 5)
  obtain ⟨E⟩ := tE
  have tB := (hG k1 _ f R P).2 E
  obtain ⟨BB, hBB, hBa, ⟨Y⟩⟩ := tB
  letI := hBB
  letI := hBa
  have tR := hD k1 (hk1 4)
  obtain ⟨r, D, hDt⟩ := tR
  have tC := hC1 l f r k1 _ R P D
  obtain ⟨K, hK, C, hmd, ⟨V⟩⟩ := tC
  letI := hK
  letI := hmd
  let S : Sv P r := { D := D, K := K, nk := hK, C := C, md := hmd, V := V }
  have tX := hDt K C V.md.1
  obtain ⟨Xd⟩ := tX
  have tQ := hPxk k1 _ f R P E (hk1 3)
  obtain ⟨hSrM', hBlM', r', S', X', hLaX'⟩ := tQ
  have tM := hChk k1 (hk1 2)
  obtain ⟨hSrM, hBlM⟩ := tM
  have hGc : GoodChartCondition M k k1 τ e := ⟨hAc, hNl, hτM, hSrM, hBlM⟩
  have hGc' : GoodChartCondition M' k k1 τ' e := ⟨hAc2, hNl, hτM', hSrM', hBlM'⟩
  have hSc1 : IsSourceData T M k k1 τ a θ ζ ζ' := hSc M k1 hζM (hk1 1)
  have tCN :=
    hCN l f r k1 _ R Ω κ F BB P b e ε E Y M τ S Xd k T a θ ζ ζ' g hGc hSc1 hRs
  obtain ⟨io, hIc, hFu, hrange, hrank, hCN2⟩ := tCN
  have hθi : IsIntegral ℚ_[l] θ := by
    obtain ⟨P0, hP0m, hP0, -⟩ := hLo.ir
    rw [← minpoly.ne_zero_iff, ← hP0]
    exact (hP0m.map _).ne_zero
  have tLA := hLA l Ω F X k τ τ' T T' a a' θ N d A B ρ g g' hθi hN hA0 hA hSp
    (fun σ hσ => ⟨(hρ σ hσ).1, (hρ σ hσ).2.1, hLo.cm σ hσ, (hρ σ hσ).2.2.2⟩) hRs hRs' hFu
  obtain ⟨hdet, ⟨nψ, ψ, hψsup, hψ⟩, -⟩ := tLA
  have hθN : IsIntegral ℚ_[l] ((N : ℂ_[l]) * θ) := by
    refine IsIntegral.mul ?_ hθi
    simpa using isIntegral_algebraMap (R := ℚ_[l]) (A := ℂ_[l]) (x := (N : ℚ_[l]))
  have hVne : Vp T' a' (N * θ) ≠ ⊥ := by
    obtain ⟨i, hi⟩ : ∃ i, B i ≠ 0 := by
      by_contra h; push Not at h; exact hB0 (funext h)
    exact thetaPart_ne_bot_of_eigenvector T' a' _ (B i) (hSp.1 i) hi
  have hDis := disjoint_Vp_range_aeval_minpoly T' a' _ B hθN hSp
  have hCom : ∀ σ, IsIsometryFixingField k σ → Commute (mq T' (Pic.push (τ' σ))) (mq T' a') := fun σ hσ =>
    mq_comm_of_mt_comm T' _ _ (hρ σ hσ).2.2.1
  have tC2 :=
    hCN2 X M' τ' r' S' X' T' a' N nψ g' ψ hGc' hN hRs' hVne hDis hCom hψsup hψ hLaX'
  obtain ⟨io', cc, hIc', hpi, hps0, hSa⟩ := tC2
  exact LtL_pack g g' ks k1 _ f R P E BB Y r r' S S' Xd X' io io' ⟨hGc, hGc', hSc1, hIc, hIc', hpi⟩
    (hk1 0) hFu hrange hrank hdet _ hps0 (smul_sum_aeval_intertwines (g none) (g' none) N ψ cc (fun i => (hψ i).1))
    (fun σ hσ => sum_aeval_intertwines_of_commute (g none) (g (some σ)) (g' (some σ)) ψ cc
      (LtL_Cm_g T k τ a θ g hRs σ hσ (hLo.cm σ hσ)) (fun i => (hψ i).2 σ hσ)) hSa

end PadicSections.G.LocalCurveModels
