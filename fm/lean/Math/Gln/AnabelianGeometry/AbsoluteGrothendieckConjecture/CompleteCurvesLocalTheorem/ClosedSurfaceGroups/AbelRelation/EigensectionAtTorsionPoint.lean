import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.FunctionsAndSplittings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.EigensectionIsomorphism.HolomorphicClosure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.FlatConnection.TorsionPointValues

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne AbsoluteGrothendieck.TransportRankOne.S0 AbsoluteGrothendieck.TransportRankOne.Fl Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem senMatrix_mulVec_torsion_value_eq {g h R : ℕ} (G : GaussField₂ p g) (β : (Fin h → ℤ_[p]) → G.CC)
    (hlin : ∀ a, β a = ∑ i, G.io (GaussFieldAbelConverse.zc p (a i)) * β (Pi.single i 1)) (hinj : ∀ a, β a = 0 → a = 0)
    (J : padicComplexPowerSeries p h →+* PowerSeries G.CC) (hJ : ∀ f, J f = onS G.io β f)
    (T : Matrix (Fin R) (Fin R) (padicComplexPowerSeries p h)) (hT : ∀ i j, ConvergesOnOpenPolydisc₂ p (T i j)) (m : Fin R → padicIntMvPowerSeries p h) (x : G.CC)
    (hm : ∀ i, ThetaConnection (T.map (onS G.io β)) (fun r => onZ G.io β (m r)) i =
      (1 + PowerSeries.C x * PowerSeries.X) * onZ G.io β (m i))
    {ζ : Fin h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) :
    T.map (evZ p ζ) *ᵥ (fun r => evZ p ζ (iA p (m r))) = fun r => evZ p ζ (iA p (m r)) := by
  have hS := torsionTranslationRingHom_main p
  obtain ⟨hA, hV, -, -, -, -, -, -, -, hH⟩ := W71.discFunctionProperties_holds₃ p G.CC G.io _ β G.io_norm hlin
  have hε := isCompatibleRootsOfUnity_eps₂ (p := p)
  obtain ⟨n, hn⟩ := id hζ
  haveI : NeZero (p ^ n) := ⟨(pow_pos (Fact.out : p.Prime).pos _).ne'⟩
  have h4 : ∀ i, ∃ l : ℕ, eps p n ^ l = ζ i := fun i => by
    obtain ⟨l, -, hl⟩ := (isCompatibleRootsOfUnity_isPrimitiveRoot hε n).eq_pow_of_pow_eq_one (hn i)
    exact ⟨l, hl⟩
  choose l hl using h4
  have he : G.io (eps p n) ^ p ^ n = 1 := by rw [← map_pow, isCompatibleRootsOfUnity_pow_eq_one hε n, map_one]
  have hψ : Tors β (sz_chr (p := p) n _ he l) := ⟨⟨n, fun a => by
    rw [sz_chr_apply, ← pow_mul, mul_comm, pow_mul, he, one_pow]⟩, fun a ha => by
    rw [hinj a ha, AddChar.map_zero_eq_one]⟩
  have hv : ∀ f, ConvergesOnOpenPolydisc₂ p f → val β (sz_chr (p := p) n _ he l) (onS G.io β f) = G.io (evZ p ζ f) := fun f hf => by
    rw [(hH f hf).2 _ ζ hψ fun i => by rw [sz_chr_single, ← map_pow, hl], (((hS _).2.2.2.2.2 ζ hζ).1 f hf).2]
  generalize sz_chr (p := p) n _ he l = ψ at hψ hv
  obtain ⟨-, -, h3, -, h4, -⟩ := hV ψ hψ
  have hz : ∀ f, onZ G.io β f = onS G.io β (iA p f) := fun f => by rw [onZ, iA, W71.Ch.rankOneBaseCp_iota_eq_zc]
  have hi : ∀ f : padicIntMvPowerSeries p h, iA p f ∈ polydiscFunctionSubring p h := (hS _).1
  funext i
  have hF : ∀ j, T i j * iA p (m j) ∈ polydiscFunctionSubring p h := fun j => mul_mem (hT i j) (hi _)
  have hw := (hH _ (hi (m i))).1
  have hk : Hol β (PowerSeries.C x * onS G.io β (iA p (m i)) -
      PowerSeries.derivative (R := G.CC) (onS G.io β (iA p (m i)))) :=
    W72.Iso.hol_sub_of_closed hA hlin (W72.Iso.hol_mul_of_closed hA (W72.Iso.hol_C_of_lin hlin x) hw) fun r hr =>
      (hA r hr _ _ (hw r hr) (hw r hr)).2.2.1
  have h5 : onS G.io β (∑ j, T i j * iA p (m j)) = onS G.io β (iA p (m i)) + PowerSeries.X *
      (PowerSeries.C x * onS G.io β (iA p (m i)) - PowerSeries.derivative (R := G.CC) (onS G.io β (iA p (m i)))) := by
    have := hm i
    simp only [ThetaConnection, Matrix.mulVec, dotProduct, Matrix.map_apply, hz] at this
    rw [← hJ, map_sum]
    simp only [map_mul]
    simp only [hJ]
    linear_combination this
  have h6 := congrArg (val β ψ) h5
  rw [(h3 _ _ hw (W72.Iso.hol_mul_of_closed hA (W72.Iso.holomorphicClosure_hol_X hlin) hk)).1, (h3 _ _ (W72.Iso.holomorphicClosure_hol_X hlin) hk).2, h4, zero_mul,
    add_zero, hv _ (sum_mem fun j _ => hF j : _ ∈ polydiscFunctionSubring p h), hv _ (hi _), evZ_sum hS hζ _ hF] at h6
  rw [← G.io.injective h6]
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun j _ => (evZ_mul hS hζ (hT i j) (hi (m j))).symm

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.AbelRelation₃
