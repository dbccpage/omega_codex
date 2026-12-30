import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.Polygons
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.PluckerVector
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.SiegelSets
import Gln.Functoriality.SmallRank.Lattices.AdelicLatticeDegree.BoundedEntries
open NumberField Matrix Module Set
open scoped Pointwise
open AdelicSymplecticBasics (Pl Fv toV)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula.C
namespace Ch
variable {K : Type} [Field K] [NumberField K] {N : ℕ}
theorem deg_le_p (h : DegreeSupermodularNorthcott) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (W : Submodule K (Fin N → K)) :
    deg x W ≤ (adelicDegreeFunction h x).p (finrank K W) := by
  have hb : BddAbove (deg x '' {W' : Submodule K (Fin N → K) | finrank K W' = finrank K W}) := by
    obtain ⟨b, hb⟩ := (((h K N x).2.2 (finrank K W) (deg x W)).image (deg x)).bddAbove
    refine ⟨max b (deg x W), ?_⟩
    rintro _ ⟨W', hW', rfl⟩
    rcases le_total (deg x W) (deg x W') with h' | h'
    · exact (hb ⟨W', ⟨hW', h'⟩, rfl⟩).trans (le_max_left _ _)
    · exact h'.trans (le_max_right _ _)
  have h1 : deg x W ≤ (adelicDegreeFunction h x).dm (finrank K W) := le_csSup hb ⟨W, rfl, rfl⟩
  exact h1.trans ((hn1 K _ (adelicDegreeFunction h x)).2.2.2.1 _ (Submodule.finrank_le W))
theorem deg_rat (h1 : DegreeInvariance) (x : AutomorphicRepresentationsGL.GA K (Fin N)) (γ : GL (Fin N) K) (V : Submodule K (Fin N → K)) :
    ∃ W : Submodule K (Fin N → K), finrank K W = finrank K V ∧ deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) V = deg x W := by
  have e : (V.map (toLin' (γ⁻¹).val)).map (toLin' γ.val) = V := by
    rw [← Submodule.map_comp, ← toLin'_mul, Units.mul_inv, toLin'_one, Submodule.map_id]
  refine ⟨V.map (toLin' (γ⁻¹).val), le_antisymm (Submodule.finrank_map_le _ _) ?_, ?_⟩
  · calc finrank K V = finrank K ((V.map (toLin' (γ⁻¹).val)).map (toLin' γ.val)) := by rw [e]
      _ ≤ _ := Submodule.finrank_map_le _ _
  · have := (h1 K N x).2.1 γ (V.map (toLin' (γ⁻¹).val)); rwa [e] at this
theorem rk_std (hk : k ≤ N) : finrank K (standardFlagSubspace K N k) = k := by
  rw [← span_range_sb_eq_stdW hk, finrank_span_eq_card (linearIndependent_sb hk), Fintype.card_fin]
end Ch
open LocalHarmonicAnalysis.FlathNumberField Ch in
theorem cpt (h1 : DegreeInvariance) : MahlerCompactness := by
  intro K _ _ N h C hN
  obtain ⟨χ, hχ⟩ := exists_chi (K := K) (ι := Fin N)
  let P : KD (adK χ) (Fin N) := ⟨AdelicMaximalCompact₂ K _, isCompact_adelicMaximalCompact₂ χ, iwasawa_adelicGL, hχ⟩
  obtain ⟨S, c, hS, hred⟩ := exists_compact_siegel_decomposition P
  obtain ⟨B, hB0, hB⟩ := lip_cpt h1 (isClosedEmbedding_jG.isCompact_preimage (hS.union hS.inv))
  set dK : ℝ := Fintype.card (AutomorphicRepresentationsGL.RP K) + 2 * Fintype.card (AutomorphicRepresentationsGL.CP K) with hdK
  have dpos : 0 < dK := by
    have a0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.RP K) := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ Fintype.card (AutomorphicRepresentationsGL.CP K) := Nat.cast_nonneg _
    rcases nonempty_realPlace_or_complexPlace₂ K with hne | hne
    · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.RP K) := by exact_mod_cast Fintype.card_pos_iff.2 hne
      linarith
    · have : (0 : ℝ) < Fintype.card (AutomorphicRepresentationsGL.CP K) := by exact_mod_cast Fintype.card_pos_iff.2 hne
      linarith
  let cF : ℕ → ℝ := fun k => if hk : k ≤ N then
    ∑ᶠ v : Pl K, Real.log (nuF v (1 : GL (Fin N) (Fv K v)) (columnMatrix₄ (sb K hk))) else 0
  let M0 : ℝ := ∑ k ∈ Finset.range (N + 1), |cF k|
  have hM0 : ∀ k, k ≤ N → |cF k| ≤ M0 := fun k hk =>
    Finset.single_le_sum (f := fun k => |cF k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))
  have hdeg : ∀ k (hk : k ≤ N) (t : Fin N → ℝ), deg (tG (aT t : GL (Fin N) (AdeleRingProduct K))) (standardFlagSubspace K N k) =
      dK * ∑ j : Fin k, t (Fin.castLE hk j) - cF k := by
    intro k hk t; rw [deg_aT h1 hk t]; simp only [cF, dif_pos hk, hdK]
  let U : ℝ := (2 * |C| + N * B + M0) / dK
  let L : ℝ := (-(N * B) - M0) / dK
  let R : ℝ := |L| + (N + 1) * (|c| + |U|)
  let Ω0 : Set (GL (Fin N) (ArchimedeanCompletionProduct K × AutomorphicRepresentationsGL.FiniteAdeles₄ K)) :=
    ((aT : (Fin N → ℝ) → GL (Fin N) (ArchimedeanCompletionProduct K × AutomorphicRepresentationsGL.FiniteAdeles₄ K)) '' Set.pi univ fun _ => Icc (-R) R) * S
  refine ⟨jG ⁻¹' Ω0,
    isClosedEmbedding_jG.isCompact_preimage (((isCompact_univ_pi fun _ => isCompact_Icc).image aT_cont).mul hS),
    fun x polarization_condition h0 hC => ?_⟩
  obtain ⟨γ, t, z, hz, hct, e⟩ := hred (jG x)
  have e' : jG (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) = aT t * z := by rw [map_mul, adelicEmbedding_rational_eq_map]; exact e
  set A := tG (aT t : GL (Fin N) (AdeleRingProduct K)) with hA
  have hx' : AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x = A * tG z := isClosedEmbedding_jG.injective (by rw [e', map_mul, jG_tG_eq_self, jG_tG_eq_self])
  have hz1 : tG z ∈ jG ⁻¹' (S ∪ S⁻¹) := Or.inl (by rw [jG_tG_eq_self]; exact hz)
  have hz2 : (tG z)⁻¹ ∈ jG ⁻¹' (S ∪ S⁻¹) := Or.inr (by rw [map_inv, jG_tG_eq_self]; exact Set.inv_mem_inv.2 hz)
  have up : ∀ W, deg A W ≤ deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W + finrank K W * B := fun W => by
    have := hB _ hz1 A W; rw [← hx'] at this; linarith
  have lo : ∀ W, deg (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W - finrank K W * B ≤ deg A W := fun W => by
    have := hB _ hz2 (AutomorphicRepresentationsGL.rationalToAdelicGL₄ K _ γ * x) W; rw [hx']; rwa [hx', mul_inv_cancel_right] at this
  have C0 : 0 ≤ C := h0.trans hC
  have hU : ∀ k (hk : k ≤ N), 1 ≤ k → ∑ j : Fin k, t (Fin.castLE hk j) ≤ U := fun k hk h1k => by
    obtain ⟨W, hW, hdW⟩ := deg_rat h1 x γ (standardFlagSubspace K N k)
    rw [rk_std hk] at hW
    have hxW : deg x W ≤ 2 * |C| := by
      rcases lt_or_eq_of_le hk with hk' | rfl
      · have p1 := deg_le_p h x W
        have p2 := polarization_condition k h1k hk'
        rw [hW] at p1
        simp only [pol] at p2
        have p3 : (k : ℝ) / N * deg x ⊤ ≤ deg x ⊤ :=
          mul_le_of_le_one_left h0 (div_le_one_of_le₀ (by exact_mod_cast hk'.le) (Nat.cast_nonneg _))
        rw [abs_of_nonneg C0]; linarith
      · rw [Submodule.eq_top_of_finrank_eq (hW.trans (finrank_fin_fun K).symm), abs_of_nonneg C0]; linarith
    have a1 := up (standardFlagSubspace K N k)
    rw [hdeg k hk t, rk_std hk, hdW] at a1
    have a2 : (k : ℝ) * B ≤ N * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hB0
    have a3 := le_abs_self (cF k)
    rw [le_div_iff₀ dpos]; linarith [hM0 k hk]
  have hL : L ≤ ∑ j, t j := by
    obtain ⟨W, hW, hdW⟩ := deg_rat h1 x γ (standardFlagSubspace K N N)
    rw [rk_std le_rfl] at hW
    have a1 := lo (standardFlagSubspace K N N)
    rw [hdeg N le_rfl t, rk_std le_rfl, hdW,
      Submodule.eq_top_of_finrank_eq (hW.trans (finrank_fin_fun K).symm)] at a1
    have a3 := neg_abs_le (cF N)
    have e2 : ∑ j : Fin N, t (Fin.castLE le_rfl j) = ∑ j, t j := Finset.sum_congr rfl fun j _ => rfl
    rw [e2] at a1
    rw [div_le_iff₀ dpos]; linarith [hM0 N le_rfl]
  have bd := abs_le_of_almost_antitone_of_partial_sums_le t c U L hct hU hL
  refine ⟨γ, ?_⟩
  rw [mem_preimage, e']
  exact Set.mem_mul.2 ⟨aT t, ⟨t, fun i _ => abs_le.1 (bd i), rfl⟩, z, hz, rfl⟩
end TwistedTraceFormula.C
