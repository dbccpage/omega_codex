import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeData.WeakTransfers
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.LFunctions.InducedDatumComparison.NormCharacters
import Gln.Functoriality.SmallRank.RepresentationTheory.WeylIntegration.Alternants
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.InducedDatumPositivePairing
open ArtinGalois.Aut ArtinGalois.Pair

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K]

theorem ind_ne [Algebra k K] (B : RamanujanSelberg.Form K) (hB : Sph B.φ) : ¬ EqAtAlmostAllPlaces (ind k (cuspFormDatum B)) 0 := by
  intro h
  have : Infinite (RamanujanSelberg.Pl k) := SchurFunctorLifts.SatakeDensityComparison.infinite_places₃
  obtain ⟨v, hv, hg⟩ := (h.and (ArtinGaloisProofs.WeakTransferDataEquality.good_ae (F := k) B hB)).exists
  set s := (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset
  have hs : ∀ w ∈ s, ∃ a, RamanujanSelberg.Sat w B.φ a := fun w hw => (hg w (ArtinGaloisProofs.WeakTransferDataEquality.under_eq hw)).2
  have h0 : (0 : ℂ) ∉ ArtinGaloisProofs.WeakTransferDataEquality.inducedSatakeParameter (F := k) (sat B.φ) v :=
    ArtinGaloisProofs.WeakTransferDataEquality.zero_sum _ _ fun w hw =>
      ArtinGaloisProofs.WeakTransferDataEquality.zero_bind (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w) (ArtinGaloisProofs.WeakTransferDataEquality.sat_zero B.cusp.ne (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hs w hw)))
  have he := ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps h0 (Multiset.notMem_zero 0) fun m hm => by
    rw [← ArtinGaloisProofs.WeakTransferDataEquality.ind_eq, hv m hm]; simp [ps]
  have hc := congrArg Multiset.card he
  rw [ArtinGaloisProofs.WeakTransferDataEquality.inducedSatakeParameter, Multiset.card_sum, Multiset.card_zero, Finset.sum_eq_zero_iff] at hc
  have hne : s.Nonempty := by
    by_contra hn
    have := ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := k) (K := K) v
    rw [show (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset = ∅ from Finset.not_nonempty_iff_eq_empty.1 hn,
      Finset.sum_empty] at this
    exact (Module.finrank_pos (R := k) (M := K)).ne this
  obtain ⟨w, hw⟩ := hne
  have := hc w hw
  rw [ArtinGaloisProofs.WeakTransferDataEquality.card_bind (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos w), (ArtinGaloisProofs.WeakTransferDataEquality.sat_spec (hs w hw)).1, Nat.mul_eq_zero] at this
  rcases this with h1 | h1
  · exact (ArtinGaloisProofs.WeakTransferDataEquality.deg_pos (F := k) w).ne' h1
  · exact B.pos.ne' h1

theorem self_nonneg {F : Type} [Field F] [NumberField F] {a : Dat F} {n : ℤ} (h : Pair a a (n : ℂ)) : 0 ≤ n := by
  have ht : Tendsto (fun x : ℝ => (Z a a x / (Real.log (1 / x) : ℂ)).re) (𝓝[>] 0) (𝓝 ((n : ℂ).re)) :=
    (Complex.continuous_re.tendsto _).comp h.2.2
  have : (0 : ℝ) ≤ (n : ℂ).re := ge_of_tendsto ht <| by
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
    rw [Complex.div_ofReal_re]
    refine div_nonneg ?_ (Real.log_nonneg ?_)
    · rw [ArtinGaloisProofs.e_adj.Z_self]; exact tsum_nonneg fun p => ArtinGaloisProofs.e_adj.wt_nn a x p
    · rw [le_div_iff₀ hx.1, one_mul]; exact hx.2
  simpa using this

variable [Algebra k K]

theorem core (hA : ExistsUnramifiedTwistCharacter k) (horth : Orth) (hO : ArtinGalois.InducedDatumApproximation.Orders) (B : RamanujanSelberg.Form K) (hB : Sph B.φ)
    (h2 : ArtinGalois.InducedDatumApproximation.InducedPairContinuation k B) (h1 : ArtinGalois.InducedDatumApproximation.InducedEqOfPairZero k B) : ArtinGalois.InducedDatumApproximation.IntegralPairings k B ∧ ArtinGalois.InducedDatumApproximation.ExistsPositivePairConstituent k B := by
  obtain ⟨⟨G₀, hG₀⟩, hπ, hland⟩ := h2
  have hcB : Conv (cuspFormDatum B) := (horth K B B hB hB).2.1
  have hcφ : Conv (ind k (cuspFormDatum B)) := ((adj_holds k K).2.1 (cuspFormDatum B) 1 hcB one_pos).1
  have hcf : ∀ π : RamanujanSelberg.Form k, Sph π.φ → Conv (cuspFormDatum π) := fun π h => (horth k π π h h).2.1
  obtain ⟨n, hn, hP⟩ := hO k _ _ G₀ hcφ hcφ hG₀
  have hints : ArtinGalois.InducedDatumApproximation.IntegralPairings k B := ⟨⟨n, hP⟩, fun π h => by
    obtain ⟨G, hG⟩ := hπ π h
    obtain ⟨m, -, hm⟩ := hO k _ _ G hcφ (hcf π h) hG
    exact ⟨m, hm⟩⟩
  refine ⟨hints, ?_⟩
  have hn0 : n ≠ 0 := by
    intro h0
    let S : RamanujanSelberg.RealIsobaricSum k := ⟨0, Fin.elim0, Fin.elim0⟩
    have hS : isobaricSumDatum S = 0 := by
      funext v m
      simp [isobaricSumDatum, S]
    have := h1 S ⟨fun i => i.elim0, fun i => i.elim0⟩ (by simpa [hS, h0] using hP)
    rw [hS] at this
    exact ind_ne B hB this
  have hneg : meromorphicOrderAt G₀ 0 < 0 := by
    rw [hn]
    have := self_nonneg hP
    exact_mod_cast (show (-n : ℤ) < 0 by omega)
  obtain ⟨π, G, t, hπs, hG, hlt⟩ : ∃ (π : RamanujanSelberg.Form k) (G : ℂ → ℂ) (t : ℝ), Sph π.φ ∧
      Cont (ind k (cuspFormDatum B)) (cuspFormDatum π) G ∧ meromorphicOrderAt G (t * I) < 0 := by
    by_contra hc
    push Not at hc
    exact (hland (fun π G t a b => hc π G t a b) G₀ hG₀).not_gt hneg
  obtain ⟨g, hgs, hgd⟩ := twist_datum hA π hπs t
  have hG' : Cont (ind k (cuspFormDatum B)) (cuspFormDatum g) (fun z => G (z + t * I)) := by
    rw [hgd]; exact cont_shift t hG
  obtain ⟨m, hm, hPm⟩ := hO k _ _ _ hcφ (hcf g hgs) hG'
  refine ⟨g, m, hgs, ?_, hPm⟩
  have hs : meromorphicOrderAt (fun z : ℂ => G (z + t * I)) 0 = meromorphicOrderAt G (t * I) := by
    have := meromorphicOrderAt_comp_add_const_eq_meromorphicOrderAt (f := G) (c := (t : ℂ) * I) (x := 0)
    simpa [Function.comp_def] using this
  rw [hs] at hm
  rw [hm] at hlt
  have : (-m : ℤ) < 0 := by exact_mod_cast hlt
  omega

end ArtinGaloisProofs.InducedDatumPositivePairing

theorem ArtinGalois.EN.positiveConstituentReduction_holds : ArtinGalois.EN.PositiveConstituentReduction := by
  intro hM _ hO h102 h111 k k' L K _ _ _ hS hb hH B hB
  let _ := ArtinGalois.alg (hS.le1.trans hS.le2)
  exact ArtinGaloisProofs.InducedDatumPositivePairing.core ArtinGaloisProofs.InducedDatumPositivePairing.at_holds hM.orth hO B hB (h102 k k' L K hS hb hH B hB) (h111 k k' L K hS hb hH B hB)
