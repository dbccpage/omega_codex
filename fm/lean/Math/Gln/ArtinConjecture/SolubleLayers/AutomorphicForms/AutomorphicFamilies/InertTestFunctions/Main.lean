import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.WhittakerValue
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.SymplecticMean
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakePowerSums.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakePowerSums.HeckeExpansion
noncomputable section
namespace ArtinSoluble.X.OutI
open MeasureTheory Matrix ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicHeckeAnalysis.Sx ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace
open scoped Classical
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : ArtinGalois.EllipticWhittakerLocal.Glob F k} (Q : QL G) {N : ℕ}

set_option maxHeartbeats 1000000 in
theorem inert_testFunctions_of_families (hF : Families) : LocalOutsideInertNormalisedClaim := by
  intro _ hS hWe n hn
  obtain ⟨O, hO⟩ := ArtinGalois.AutomorphicHeckeAnalysis.SatM.inertSatakeExpansionOfSplit_holds ArtinGalois.AutomorphicHeckeAnalysis.SatM.kSat_holds hS n
  refine ⟨O + 1, fun F k _ _ _ _ _ G Q _ _ sp hsp m _ _ => ?_⟩
  have hq := one_lt_q Q.x
  obtain ⟨t, c, ht, hσ, hc, hU, hv⟩ := exists_value Q (2 * n)
  obtain ⟨τ, ⟨b1, b2⟩, hτ⟩ : ∃ τ : ℕ, (Bd t.val ((Q.x.q : ℝ) ^ τ) ∧ Bd t⁻¹.val ((Q.x.q : ℝ) ^ τ)) ∧ (ArtinGalois.EllipticWhittakerLocal.Unr G Q → τ = 0) := by
    by_cases h : ArtinGalois.EllipticWhittakerLocal.Unr G Q
    · rw [(hU h).1]; exact ⟨0, ⟨Bd.one.mono (by simp), Bd.one.mono (by simp)⟩, fun _ => rfl⟩
    · exact ((eventually_bd _).and (eventually_bd _)).exists.imp fun _ l => ⟨l, fun l => (h l).elim⟩
  obtain ⟨C, c1, c2, c3, c4, hC⟩ : ∃ C : ℝ, ‖c‖ ≤ C ∧ (Q.x.q : ℝ) ^ (τ + τ) ≤ C ∧ ((Q.x.q : ℝ) ^ τ) ^ (2 * (2 * n + 1)) ≤ C ∧
      ((τ + τ : ℕ) : ℝ) ≤ C ∧ (ArtinGalois.EllipticWhittakerLocal.Unr G Q → C = 1) := by
    by_cases h : ArtinGalois.EllipticWhittakerLocal.Unr G Q
    · exact ⟨1, by simp [hτ h, (hU h).2]⟩
    · have e := Filter.eventually_ge_atTop (α := ℝ)
      exact ((e _).and ((e _).and ((e _).and ((e _).and (.of_forall fun _ l => (h l).elim))))).exists
  have C0 := (norm_nonneg c).trans c1
  have ex : ∀ ν : (Bool × ℕ+) →₀ ℕ, ∃ (J : ℕ) (cc : Fin J → ℂ) (l : Fin J → List (GL (Fin (2 * n + 1)) (Q.w.adicCompletion k))),
      (ν = 0 → ∀ f y, ∑ j, cc j * (l j).foldr (fun h F => hkLoc Q.w h F) f y = f y) ∧ ((∀ p ∈ ν.support, p.1 = false) →
      (∀ a : Fin (2 * n + 1) → ℂ, (∀ b, a b ≠ 0) →
        ∑ j, cc j * ((l j).map fun h => ArtinGalois.AutomorphicAnalyticInputs.sphericalHeckeEigenvalue₂ Q.w a h).prod = symMono sp a a ν) ∧
      ArtinGalois.AutomorphicHeckeAnalysis.SatM.IsBoundedHeckeData Q.w n O ν cc l) := fun ν => by
    by_cases h : (∀ p ∈ ν.support, p.1 = false) → ν = 0
    · refine ⟨1, fun _ => 1, fun _ => [], by simp, fun l => ?_⟩
      simp [h l, symMono, ArtinGalois.AutomorphicHeckeAnalysis.SatM.IsBoundedHeckeData, locLen]
    · obtain ⟨h1, h2⟩ := Classical.not_imp.1 h
      obtain ⟨J, cc, l, H⟩ := hO k Q.w sp hsp ν h1
      exact ⟨J, cc, l, fun l => (h2 l).elim, fun _ => H⟩
  choose J cc l hl0 hl using ex
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : _ → _ → ℂ, ∀ ν s, Φ ν s =
    ∑ j, cc ν j * (l ν j).foldr (fun h F => hkLoc Q.w h F) (fun x => c * b0 Q (Q.act s x.val)) t := ⟨_, fun _ _ => rfl⟩
  have h0 : ∀ s, Φ 0 s = c * b0 Q (Q.act s t.val) := fun s => by rw [hΦ, hl0 0 rfl]
  refine ⟨C, t, c, Φ, ht.1, hσ, hc, fun h => ⟨hC h, hU h⟩, ht.2, fun s hs => ?_, fun ν hν => ?_⟩
  · rw [h0, integralIndicator_eq_ite Q ((mem_symmetricSpace_act_iff Q s t).2 hs)]
  obtain ⟨hsym, hok⟩ := hl ν hν
  obtain ⟨ι, _, a, g, ha, hg, hf⟩ := flat hok
  obtain ⟨e, he⟩ : ∃ e : ℕ, (locLen Q.x.q ν : ℝ) = (Q.x.q : ℝ) ^ e :=
    ⟨_, (congrArg Nat.cast (ArtinGaloisProofs.SatakePowerSumExpansion.locLen_eq _ ν)).trans (Nat.cast_pow _ _)⟩
  have hL : (1 : ℝ) ≤ locLen Q.x.q ν := he ▸ one_le_pow₀ hq.le
  have eΦ : Φ ν = comb Q (fun i => a i * c) fun i => t * g i := funext fun s => by
    rw [hΦ, hf]; simp only [comb, mul_assoc]
  have pb := inertLocalBounds_combination Q (fun i => a i * c) (g := g) b1 b2 fun i => ⟨(hg i).1, (hg i).2.trans he.le⟩
  refine ⟨?_, ⟨_, _, _, eΦ ▸ pb, ?_, ?_, fun _ => ?_⟩, ?_, fun r hr s u hu => ?_, fun s x hx => ?_,
    J ν, cc ν, l ν, hsym, fun s => ?_⟩
  · rw [eΦ]
    obtain ⟨E, hE⟩ := exists_fam Q hF hWe hn hsp m ht hv a g ν (comb_test Q pb) fun e f h1 h2 y => by
      rw [← hf, ← hsym e h1, Finset.sum_mul]
      simp only [fold_eigen h2, mul_assoc]
    exact ⟨1, E, comb_test Q pb, hE⟩
  · simp only [norm_mul, ← Finset.sum_mul]
    rw [mul_comm]
    exact mul_le_mul c1 (ha.trans (pow_le_pow_right₀ hL O.le_succ)) (by positivity) C0
  · rw [add_assoc, pow_add, mul_comm, ← he]
    exact mul_le_mul c2 (le_self_pow₀ hL O.succ_ne_zero) (by positivity) C0
  · rw [he]; exact mul_le_mul_of_nonneg_right c3 (by positivity)
  · rintro h rfl s hs h1
    rw [h0, (hU h).1, (hU h).2, Units.val_one, act_one, integralIndicator_eq_ite Q hs, if_pos h1, one_mul]
  · rw [h0, h0, b0_level Q b1 b2 ?_ s (congruent_one_upperLeftBlockEmbed (by omega) hu)]
    split_ifs with h
    · simp [hτ h]
    · exact_mod_cast c4.trans (Nat.le_ceil C)
  · rw [h0, h0, act_act, inv_mul_cancel_right, ← act_act, b0_act Q _ (entryBound_of_mem_maximalCompact hx) (norm_det_of_mem_maximalCompact₃ hx)]
  · rw [hΦ ν]; simp only [h0, act_act, inv_mul_cancel_right]

end ArtinSoluble.X.OutI
