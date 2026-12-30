import Gln.Functoriality.SmallRank.PadicGroups.IwahoriSegments.IrreducibleProducts
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace UnitaryConverseTheorem
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv)
def UnlinkedSegmentExponentBound : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : AutomorphicTensorProduct.Pl k) (β : SymplecticTransfer.Blocks n)
  (π' : ∀ i, Rp (GLv (β.B i) (ptV k v).v)) (Δ : Fin β.r → Sg (ptV k v).v) (t : Fin β.r → ℝ), 0 < n → π.Unitary →
  (π.loc v).Good → IsSegmentQuotientFamily β π' Δ → (∀ i j, ¬ (Δ i).Linked (Δ j)) → IsIsomorphicRep (parabolicProduct β π') (π.loc v) →
  (∀ i, HasCentralExponent₄ (Δ i).σ (t i)) → ∀ i, |t i| < 1 / 2
theorem unlinkedSegmentExponentBound_of_segments (G : AutomorphicTensorProduct.UnitaryCuspSmallCentres) : UnlinkedSegmentExponentBound := fun k _ n π v β π' Δ t hn u g q ul iso ht i => by
  obtain ⟨M, s, sm⟩ := G k (AutomorphicTensorProduct.cf π hn) v u
  have s' : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (AutomorphicTensorProduct.localComponentClass π v) _ := ⟨n, π.loc v, β, π', Δ, g, rfl, q, ul, iso, rfl⟩
  obtain ⟨-, t', e, l⟩ := sm _ (s.uniq s' ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
  have g' := (Δ i).sc.2.1
  have a := (e (SymplecticTransfer.unif _)).symm.trans (ht i _ (BaseChangeAndInduction.cc_spec g') _)
  rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g', Fintype.card_fin, SymplecticTransfer.norm_unif,
    Real.rpow_right_inj (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ _)).ne,
    mul_right_inj' (Nat.cast_ne_zero.2 (Δ i).sc.1.ne')] at a
  rwa [← a]
open UnitaryLift UnitaryLift.LPolynomialDegreeBound in
theorem tFam (hE : UnlinkedSegmentExponentBound) (hS : RankinSelbergTheory.Sha) : UnitaryLift.UnitaryCuspFamilyBoundExists := by
  intro k _ N π w hN u
  obtain ⟨g, gen⟩ := hS k N π w (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w)
  obtain ⟨β, π', Δ, hq, hu, iso⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ (WeilDeligneTheory.ptV k w) N (π.loc w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN g
    ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w⟩ gen
  have ht : ∀ i, ∃ t : ℝ, HasCentralExponent₄ (Δ i).σ t ∧ InD (π' i) t := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)
    exact seg_data (hq i)
  choose t ht using ht
  have bd := hE k N π w β π' Δ t hN u g hq hu iso fun i => (ht i).1
  obtain ⟨𝔣, s, sa, hs, s0, I⟩ := fam_of g hq hu iso (fun i => (ht i).2) (centralExponent_loc_zero_of_unitary π w u)
  obtain ⟨θ, h1, h2, h3⟩ := common_bd s fun j => let ⟨i, e⟩ := hs j; e ▸ bd i
  exact ⟨θ, h1, h2, 𝔣, s, sa, h3, s0, I⟩
end UnitaryConverseTheorem
