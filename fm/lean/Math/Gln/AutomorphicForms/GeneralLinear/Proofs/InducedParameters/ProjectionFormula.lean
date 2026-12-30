import Gln.AutomorphicForms.GeneralLinear.Proofs.InducedParameters.UnramifiedPlaces

open NumberField IsDedekindDomain Complex RamanujanSelberg Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedProjectionFormula
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.WhittakerExponentBound GeneralLinearForms.InducedParameters

theorem main : GeneralLinearForms.NumberFieldPlaces.St_q1 → GeneralLinearForms.NumberFieldPlaces.St_up → GeneralLinearForms.GodementJacquet.St_fib → St_prj := by
  intro hq hup exists_place_above₆ F K _ _ _ _ _ v a
  obtain ⟨T, hT, hsum, hpos, hind⟩ := exists_place_above₆ F K v
  have I : ∀ c : Sys K, ind K c v
      = ∑ w ∈ T, (c w).bind (nthRoots (w.asIdeal.inertiaDeg (𝓞 F))) := fun c => hind c
  obtain ⟨-, hex, hq'⟩ := hup F K
  have hqv : 0 < q v := by linarith [(hq F).1 v]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    rw [I, I]
    refine Eq.trans (Finset.sum_congr rfl fun w hw => ?_) (sum_bind' T _ _).symm
    have : res K β w = (β v).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
      unfold res; rw [(hT w).1 hw]
    rw [this]
    exact bind_nthRoots_tensor_map_pow _ _ _ hβ
  · intro m
    rw [I]
    simp only [I, map_sum']
    rw [bind_sum']
    refine Finset.sum_congr rfl fun w hw => ?_
    have : GeneralLinearForms.IsobaricUniqueness.ev m w = m.bind fun x => (x.2 w).map
        (· * (((q v ^ x.1 : ℝ) : ℂ)) ^ w.asIdeal.inertiaDeg (𝓞 F)) := by
      unfold GeneralLinearForms.IsobaricUniqueness.ev
      refine Multiset.bind_congr fun x _ => ?_
      have e : ((q w ^ x.1 : ℝ) : ℂ) = (((q v ^ x.1 : ℝ) : ℂ)) ^ w.asIdeal.inertiaDeg (𝓞 F) := by
        rw [(hq' w).2, (hT w).1 hw, ← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul hqv.le, ← Real.rpow_mul hqv.le, mul_comm]
      rw [e]
    rw [this]
    exact bind_nthRoots_bind_map_mul_pow _ m (fun x => x.2 w) (fun x => ((q v ^ x.1 : ℝ) : ℂ))
      (fun x => by exact_mod_cast (Real.rpow_pos_of_pos hqv _).ne')
  · rw [I, I, map_sum']
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold cj
    rw [Multiset.map_bind, Multiset.bind_map]
    exact Multiset.bind_congr fun z _ => (roots_conj _ z).symm
  · intro a' h
    rw [I, I]
    exact Finset.sum_congr rfl fun w hw => by rw [h w ((hT w).1 hw)]
  · intro n hn
    have hc : (ind K a v).card = (∑ w ∈ T, w.asIdeal.inertiaDeg (𝓞 F)) * n := by
      rw [I, Multiset.card_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun w hw => by rw [card_bind_nth, hn w ((hT w).1 hw), mul_comm]
    obtain ⟨w0, hw0⟩ := hex v
    have h1 : 1 ≤ ∑ w ∈ T, w.asIdeal.inertiaDeg (𝓞 F) :=
      le_trans (hq' w0).1 (Finset.single_le_sum (f := fun w : Pl K => w.asIdeal.inertiaDeg (𝓞 F))
        (fun _ _ => Nat.zero_le _) ((hT w0).2 hw0))
    have h2 : ∑ w ∈ T, w.asIdeal.inertiaDeg (𝓞 F) ≤ Module.finrank F K := by
      rw [← hsum]
      exact Finset.sum_le_sum fun w hw => Nat.le_mul_of_pos_left _ (hpos w hw)
    rw [hc]
    refine ⟨Nat.le_mul_of_pos_left _ h1, Nat.mul_le_mul_right _ h2, fun hd => ?_⟩
    rw [← hsum]
    congr 1
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [unram' F K w (by rw [(hT w).1 hw]; exact hd), one_mul]

end GeneralLinearForms.Proofs₂.InducedProjectionFormula
