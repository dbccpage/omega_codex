import Gln.AutomorphicForms.GeneralLinear.SolubleTowers.InductionPoleOrders
import Gln.AutomorphicForms.GeneralLinear.Proofs.WeakTransferTowers.InductionEigenforms

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.SolubleTowerInduction
open GeneralLinearForms.Proofs₂.InductionEigenforms GeneralLinearForms.SolubleTowerLemmas GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.LabelledPrincipalSeries GeneralLinearForms.WeakTransferTowers GeneralLinearForms.Proofs₂.ComplexPlaceFiniteSupport

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_up → WhittakerExponentBound.St_cS → WhittakerRays.St_o0 → WhittakerRays.St_o4 → ComplexPlaces.TwistsSeparatePlaces → UnramifiedCharacterLiftsExist → PlacesOverPrimeDegreesMultiply → TwistedWeakInductionPoleOrder → WeakInductionPoleOrderSum := by
  intro hq1 hup hcS ho0 ho4 hsep hhk hfdm hin F E _ _ _ _ _ _ _ _ _ v e Y o o' hE hW ho ho' z hz
  obtain ⟨p, hp, hpv⟩ := ex_p v
  obtain ⟨M, N, V, T, V', T', fd, fd', hV, hV', -⟩ := hcS F E p ∅ ∅ hp
  have hvV : v ∈ V := (hV.2.1 v).2 hpv
  obtain ⟨κ, hκ, hμ⟩ := hhk F E V fd (fun u hu => (hV.2.2 u hu).1)
  have hκ0 : ∀ u, κ u ≠ 0 := fun u h => by
    have := hκ.1 u
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hEY := eig e Y hW
  choose o1 ho1 using fun w : Pl E => ho0 E w e hE
  choose o2 ho2 using fun (i : Fin Y.r) (u : Pl F) => ho0 F u (Y.f i) (hEY i)
  let O : Pl E → ℂ → ℤ := fun w => if w.under (𝓞 F) = v then o w else o1 w
  let O' : Fin Y.r → Pl F → ℂ → ℤ := fun i u => if u = v then o' i else o2 i u
  have hO : ∀ w, HasRationalZetaIntegral w e (O w) := by
    intro w
    by_cases h : w.under (𝓞 F) = v
    · simp only [O, if_pos h]; exact ho w h
    · simp only [O, if_neg h]; exact ho1 w
  have hO' : ∀ i u, HasRationalZetaIntegral u (Y.f i) (O' i u) := by
    intro i u
    by_cases h : u = v
    · subst h; simp only [O', if_true]; exact ho' i
    · simp only [O', if_neg h]; exact ho2 i u
  have hfd := hfdm F E p V V' fd fd' hV hV'
  have hqc : ∀ (u : Pl F) (x : ℝ), ((q u ^ x : ℝ) : ℂ) ≠ 0 := fun u x => by
    have := (hq1 F).1 u
    exact_mod_cast (Real.rpow_pos_of_pos (by linarith) x).ne'
  let C : Pl F → ℂ → ℤ := fun u y => ∑ i, O' i u (y * (q u ^ Y.x i : ℝ)) - ∑ w ∈ V' with w.under (𝓞 F) = u, O w (y ^ w.asIdeal.inertiaDeg (𝓞 F))
  have h1 : ∀ u ∈ V, 0 < fd u ∧ κ u ≠ 0 ∧ {z | z ≠ 0 ∧ C u z ≠ 0}.Finite := by
    intro u hu
    refine ⟨(hV.2.2 u hu).1, hκ0 u, ?_⟩
    refine HasFiniteSupportOffZero.sub (HasFiniteSupportOffZero.sum _ _ fun i _ => fs_mul (hasFiniteSupportOffZero_of_hasRationalZetaIntegral hq1 ho4 u (Y.f i) _ (hO' i u) (hEY i)) _ (hqc u _)) (HasFiniteSupportOffZero.sum _ _ fun w _ => fs_pow (hasFiniteSupportOffZero_of_hasRationalZetaIntegral hq1 ho4 w e _ (hO w) hE) _ ((hup F E).2.2 w).1)
  have h3 : ∀ k ∈ (Set.univ : Set ℕ), ∀ z : ℂ, z ≠ 0 → ∑ u ∈ V, C u (z ^ fd u / κ u ^ k) = 0 := by
    intro k _ z hz
    obtain ⟨μ, μ', hm, hm'⟩ := hμ k
    have hr : ∀ w : Pl E, characterBaseChange E (fun u => κ u ^ k) w = characterBaseChange E κ w ^ k := fun w => by
      simp only [characterBaseChange]; exact pow_right_comm _ _ _
    have := hin F E p V V' fd fd' (fun u => κ u ^ k) μ μ' e Y O O' hV hV' (fun u => pow_ne_zero _ (hκ0 u)) hm (fun w => by rw [hr]; exact hm' w) hE hW
      (fun w _ => hO w) (fun i u _ => hO' i u) z hz
    simp only [C]
    rw [Finset.sum_sub_distrib, sub_eq_zero, Finset.sum_comm]
    refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_) (this.trans ?_)
    · rw [div_mul_eq_mul_div]
    · rw [← Finset.sum_fiberwise_of_maps_to (s := V') (t := V) (g := fun w : Pl E => w.under (𝓞 F)) fun w hw => (hfd w).1.1 hw]
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w hw => ?_
      rw [Finset.mem_filter] at hw
      rw [(hfd w).2 hw.1, hw.2, div_pow, ← pow_mul]
      simp only [characterBaseChange, hw.2]
  have key := hsep (Pl F) V fd κ C Set.univ Set.infinite_univ h1 hκ.2 h3 v hvV z hz
  simp only [C] at key
  rw [sub_eq_zero] at key
  have hs : {w : Pl E | w.under (𝓞 F) = v} = ↑(V'.filter fun w : Pl E => w.under (𝓞 F) = v) := by
    ext w
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    exact ⟨fun h => ⟨(hfd w).1.2 (h ▸ hvV), h⟩, fun h => h.2⟩
  rw [hs, finsum_mem_coe_finset]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) (key.trans (Finset.sum_congr rfl fun w hw => ?_))
  · simp only [O', if_true]
  · simp only [O, if_pos (Finset.mem_filter.1 hw).2]

end GeneralLinearForms.Proofs₂.SolubleTowerInduction
