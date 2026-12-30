import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open scoped Pointwise Matrix
variable {p : ℕ} [Fact p.Prime]

theorem exists_index_eq_prime_pow_of_isOpen_atEveryPrime (Y : ClosedProPSurfaceGroupAtEveryPrime p) (O : Subgroup Y.Q) (hO : IsOpen (O : Set Y.Q)) (U : OpenSubgroup O) : ∃ e, U.toSubgroup.index = p ^ e := by
  obtain ⟨e, he⟩ := Y.pro ⟨U.toSubgroup.map O.subtype, hO.isOpenMap_subtype_val _ U.isOpen⟩
  have : U.toSubgroup.index ∣ p ^ e := by
    rw [← he]; exact Subgroup.dvd_index_map _ (by simp)
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow Fact.out).1 this
  exact ⟨k, hk⟩

theorem systemsCocyclesSecondHomology_holds_atEveryPrime : SystemsCocyclesSecondHomologyAtEveryPrime := by
  classical
  intro p _ Y O
  have hP : ProP p Y.Q := fun N hN _ => Y.pro ⟨N, hN⟩
  have hG := ProcyclicUniformWeights.UniformWeights₂.exists_surfSys_genus_add_index p hP _ _ (isProPSurfaceGroup_surfaceSystem_top Y.sf) O
  refine ⟨fun hO => ?_, ?_⟩
  · obtain ⟨h, a, b, hS, -⟩ := hG hO
    exact ⟨h, fun i => (Sum.elim a b i : O), hO, Sum.elim a b, fun _ => rfl, (surfSys_iff_sf a b).1 hS⟩
  rintro h x ⟨hO, z, hx, hz⟩
  obtain rfl : x = fun i => (z i : Y.Q) := funext hx
  haveI : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
  have hp := exists_index_eq_prime_pow_of_isOpen_atEveryPrime Y O hO
  have hD := dense_closure_of_isProPSurfaceGroup z hp hz
  refine ⟨?_, fun ζ m hζ w => ⟨fun hs => ?_, ?_⟩, fun ψ c ψ' c' H H' e => ⟨?_, fun e' => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨h', a, b, hS, he⟩ := hG hO
    have := (ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p O hO a b hS).symm.trans (ProcyclicUniformWeights.UniformWeights₂.finrank_hc_eq_two_mul_genus p O hO _ _ ((surfSys_iff_sf _ _).2 hz))
    have hg : 2 ≤ Y.g := Y.sf.1
    have e : O.index * (Y.g - 1) = O.index * Y.g - O.index := Nat.mul_sub_one _ _
    have h3 : O.index ≤ O.index * Y.g := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · have hd : ‖ζ - 1‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => norm_sub_one_lt_one_of_pow_prime_pow (hζ i)
    obtain ⟨-, ψ, c, h1, h2, h3, h4, h5⟩ := cocyclesWithGivenValues_holds p h O ℂ_[p] z _ w hp hz (by simp) norm_p_padicComplex_lt_one hd hs
    have h6 : ψ 1 = 1 := by
      have h0 : ψ 1 ≠ 0 := fun e => by simpa [e] using (h5 1).1.trans_lt hd
      have := ((h5 1).2.2 1).1
      rw [mul_one] at this
      exact (mul_eq_left₀ h0).1 this.symm
    refine ⟨fun a => if ha : a ∈ O then ψ ⟨a, ha⟩ else 0, fun a => if ha : a ∈ O then c ⟨a, ha⟩ else 0,
      zc_of_extends_cocycle ψ c h1 h2 h6 (fun a => (h5 a).2.2) _ _ fun a => ⟨dif_pos a.2, dif_pos a.2⟩, funext fun i => ?_, funext fun i => ?_⟩
    · simpa using congrFun h3 i
    · simpa using congrFun h4 i
  · rintro ⟨ψ, c, H, rfl, rfl⟩
    obtain ⟨F, hF⟩ := exists_affineHom_of_zc H
    refine (rel_c_eq_sy (F ∘ z) _ _ (fun i => by simp [hF]) (fun i => (hF _).2)).symm.trans ?_
    have := map_surface_relator₃ F (z ∘ .inl) (z ∘ .inr)
    rw [hz.2.1, map_one] at this
    exact congrArg kzG.c this.symm
  · exact (eqOn_of_zc_of_eq_on_generators hD (c := 0) (c' := 0) ⟨H.1, continuousOn_const, H.2.2.1, fun a ha b hb => ⟨(H.2.2.2 a ha b hb).1, by simp⟩⟩
      ⟨H'.1, continuousOn_const, H'.2.2.1, fun a ha b hb => ⟨(H'.2.2.2 a ha b hb).1, by simp⟩⟩ fun i => ⟨congrFun e i, rfl⟩).1
  · exact (eqOn_of_zc_of_eq_on_generators hD H H' fun i => ⟨congrFun e i, congrFun e' i⟩).2
  · choose ψ c h1 h2 h3 h4 h5 using fun i => (cocyclesWithGivenValues_holds p h O ℤ_[p] z 0 (Pi.single i 1) hp hz (by simp) ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl)
      (by simp) (by simp [sy])).2
    have h6 : ∀ i a, ψ i a = 1 := fun i a => by simpa [sub_eq_zero] using (h5 i a).1
    refine ⟨fun i => c i ⟨u, hu⟩, fun l H => ?_⟩
    let L : O → ℂ_[p] := fun a => ∑ i, zC p (c i a) * l (z i)
    have H' := zc_of_extends_cocycle 1 L continuous_const (continuous_finset_sum _ fun i _ => (continuous_zC.comp (h2 i)).mul continuous_const) rfl
      (fun a b => ⟨by simp, by simp [L, ((h5 _ a).2.2 b).2, h6, add_mul, Finset.sum_add_distrib, -Fintype.sum_sum_type]⟩) 1
      (fun a => if ha : a ∈ O then L ⟨a, ha⟩ else 0) fun a => ⟨rfl, dif_pos a.2⟩
    refine ((eqOn_of_zc_of_eq_on_generators hD H H' fun j => ⟨rfl, ?_⟩).2 hu).trans (dif_pos hu)
    have : ∀ i, c i (z j) = (Pi.single i 1 : Ix h → ℤ_[p]) j := fun i => congrFun (h4 i) j
    simp [L, this, Pi.single_apply, apply_ite (zC p), -Fintype.sum_sum_type]

end ProPGrothendieck.SurfaceActionWeightCriterion
