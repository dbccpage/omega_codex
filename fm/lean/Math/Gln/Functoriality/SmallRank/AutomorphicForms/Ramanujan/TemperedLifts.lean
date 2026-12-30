import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.ThreeCircles
import Gln.Functoriality.SmallRank.PadicGroups.Segments.ExponentBound
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.SplitExponents
open NumberField Filter Matrix
open scoped Classical Topology
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open TotallyRealFunctoriality (IsTotallyRealOrCM₂ ofUnitaryCusp)
open AutomorphicComparison (Rp GLv)
namespace JacquetIntegralLines
theorem cong_of {M : Multiset ℂ} (c : ℝ) (h : ∀ x ∈ M, ∃ m : ℤ, x.re = c + m) : Cong 1 (M.map (·.re)) := fun a ha b hb => by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hb
  obtain ⟨m, hm⟩ := h x hx
  obtain ⟨l, hl⟩ := h y hy
  exact ⟨m - l, by rw [hm, hl]; push_cast; ring⟩
open UnitaryLift UnitaryLift.LPolynomialDegreeBound in
theorem famBd0 (hS : RankinSelbergTheory.Sha) (k : Fld) [NumberField k] (N : ℕ) (π : AutomorphicRepresentationsGL.Cusp k (Fin N)) (w : AutomorphicTensorProduct.Pl k) (hN : 0 < N)
    (u : π.Unitary) (T : TensorProductLocalParameters.TpF (AutomorphicTensorProduct.cf π hN) w) : UnitaryLift.FamBd (π.loc w) 0 := by
  obtain ⟨g, gen⟩ := hS k N π w (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w)
  obtain ⟨β, π', Δ, hq, hu, iso⟩ := LocalHarmonicAnalysis.LinkedSegments.genericEqUnlinkedSegmentProduct_of_unlinkedIrreducible LocalHarmonicAnalysis.unlinkedSegmentsIrreducible₂ (WeilDeligneTheory.ptV k w) N (π.loc w) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi w) hN g
    ⟨LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont w, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne w⟩ gen
  have ht : ∀ i, ∃ t : ℝ, HasCentralExponent₄ (Δ i).σ t ∧ InD (π' i) t := fun i => by
    have : Nonempty (β.B i) := Fintype.card_pos_iff.1 (LocalHarmonicAnalysis.WhittakerTypeLFactors.card_B i)
    exact seg_data (hq i)
  choose t ht using ht
  obtain ⟨M, s, sm⟩ := T
  have s' : AutomorphicTensorProduct.IsUnlinkedSegmentProduct (AutomorphicTensorProduct.localComponentClass π w) _ := ⟨N, π.loc w, β, π', Δ, g, rfl, hq, hu, iso, rfl⟩
  have z : ∀ i, t i = 0 := fun i => by
    have e := sm _ (s.uniq s' ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    have g' := (Δ i).sc.2.1
    have a := (e (SymplecticTransfer.unif _)).symm.trans ((ht i).1 _ (BaseChangeAndInduction.cc_spec g') _)
    rw [LocalHarmonicAnalysis.LinkedSegments.dm_class_eq_card g', Fintype.card_fin, SymplecticTransfer.norm_unif,
      Real.rpow_right_inj (inv_pos.2 (SymplecticTransfer.residueCard_pos₃ _)) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ _)).ne,
      mul_right_inj' (Nat.cast_ne_zero.2 (Δ i).sc.1.ne')] at a
    exact a.symm
  obtain ⟨𝔣, s, sa, hs, s0, I⟩ := fam_of g hq hu iso (fun i => (ht i).2) (centralExponent_loc_zero_of_unitary π w u)
  exact ⟨𝔣, s, sa, fun j => by obtain ⟨i, e⟩ := hs j; rw [e, z]; simp, s0, I⟩
theorem twist_tempered_of_infinite_place (p : TemperedOfCongruentAtInfinity) : TwistsTempered := by
  intro k _ _ n T l τ u hl ⟨z, _, _, hW, _⟩
  obtain ⟨φ⟩ : Nonempty (k →+* ℂ) := inferInstance
  refine p k (.inr inferInstance) _ ⟨φ, ?_⟩
  show Cong 1 ((τ.inf φ).map (·.re))
  rw [(hW φ).2]
  refine cong_of 0 fun x hx => ?_
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  have e : rhoB (2 * n + 1) i = (((n : ℤ) - (i : ℕ) : ℤ) : ℂ) := by
    simp only [rhoB]; push_cast; ring
  refine ⟨-(l.a n φ i + ((n : ℤ) - (i : ℕ))), ?_⟩
  rw [e, ← Int.cast_add, ← Int.cast_neg, Complex.intCast_re, zero_add]
theorem tLift3' (p : TemperedOfCongruentAtInfinity) (S : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (sf : TotallyRealFunctoriality.SmallExponentRigidity) (hS : RankinSelbergTheory.Sha) (hE : UnitaryLift.ExponentBoundOfFamilyBound) : TLift3 := by
  intro k _ _ n κ ψ m σ0 a st τ ℒ hn hU hψ hL σ 𝒲 z hT v
  obtain ⟨l1, -⟩ := hL σ 𝒲 z hT
  obtain ⟨w⟩ : Nonempty (InfinitePlace k) := inferInstance
  have wc : w.IsComplex := IsTotallyComplex.isComplex w
  have tp : TotallyRealAndCMFunctoriality.Tempered ⟨⟨2 * n + 1, τ σ⟩, Nat.succ_pos _, l1.unit⟩ :=
    p k (.inr inferInstance) _ ⟨(⟨w, wc⟩ : AutomorphicRepresentationsGL.CP k).1.embedding, by
      show Cong 1 (((τ σ).inf _).map (·.re))
      rw [(l1.inf ⟨w, wc⟩).1]
      refine cong_of 0 fun x hx => ?_
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      refine ⟨a ⟨w, wc⟩ + st ⟨w, wc⟩ * (i : ℕ), ?_⟩
      have e : UnitaryLift.apL n (a ⟨w, wc⟩) (st ⟨w, wc⟩) i = ((a ⟨w, wc⟩ + st ⟨w, wc⟩ * (i : ℕ) : ℤ) : ℂ) := by
        simp only [UnitaryLift.apL]; push_cast; ring
      rw [e, Complex.intCast_re, zero_add]⟩
  have hb : ∀ w : UnitaryLift.Ov v, UnitaryLift.FamBd ((τ σ).loc w.1) 0 := fun w =>
    famBd0 hS k _ (τ σ) w.1 (Nat.succ_pos _) l1.unit (((sf S).2 k _ w.1 l1.unit).2.1.2 (tp.1 w.1))
  by_cases h : UnitaryLift.Split v
  · exact UnitaryLift.oddUnitaryExponentBound_of_iso h (𝒲 v) (fun w => (τ σ).loc w.1) 0 fun w => ⟨l1.split v h w, hE _ _ _ _ _ (by omega) (hb w)⟩
  · exact l1.exp v h 0 le_rfl (hE _ _ _ _ _ (by omega) (hb (UnitaryLift.chosenPlaceAbove₂ v)))
end JacquetIntegralLines
end CyclicBaseChange
