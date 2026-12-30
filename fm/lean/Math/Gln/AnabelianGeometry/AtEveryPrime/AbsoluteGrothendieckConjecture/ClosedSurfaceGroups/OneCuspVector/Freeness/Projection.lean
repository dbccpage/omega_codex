import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Projection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.OneCuspVector.Freeness.Decomposition
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.EigensectionFreeness.Surjectivity


namespace AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
open AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Free
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R : ℕ} (D : PDcAtEveryPrime p h R)

theorem exists_cycles_sum_eq_of_d_eq_zero_atEveryPrime {n N : ℕ} {w : Fin N → Fin R → IteratedPowerSeries D.K} {xs : Fin N → D.K} (hw : ∀ j, w j ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) False)
    (hX : ∀ j j', Eqv D.β (xs j) (xs j') → xs j = xs j') (h0 : ∀ j, ¬ Eqv D.β 0 (xs j) → D.d (w j) = 0) :
    ∃ κ : Fin N → Fin R → IteratedPowerSeries D.K, (∀ j, κ j ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) True) ∧ ∀ (J : Finset (Fin N)) (φ : Fin N → IteratedPowerSeries D.K),
      D.d (∑ j ∈ J, φ j • w j) = 0 → ∑ j ∈ J, φ j • w j = ∑ j ∈ J, φ j • κ j := by
  by_cases hj : ∃ j0, Eqv D.β 0 (xs j0)
  · obtain ⟨j0, hj0⟩ := hj
    obtain ⟨z, -, hz, hdec⟩ := eigensections_eq_cycles_add_smul_atEveryPrime D n (xs j0)
    have : ∀ j, ∃ (f : IteratedPowerSeries D.K) (κ : Fin R → IteratedPowerSeries D.K), κ ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) True ∧ w j = κ + f • z := by
      intro j
      by_cases h1 : Eqv D.β 0 (xs j)
      · have e := hX j j0 (fr_eqv_trans_atEveryPrime D.toPBAtEveryPrime (fr_eqv_symm_atEveryPrime D.toPBAtEveryPrime h1) hj0)
        obtain ⟨f, κ, h2, h3⟩ := hdec (w j) (e ▸ hw j)
        exact ⟨_, κ, e ▸ h2, by rw [h3, TT_smul_eq_C_smul_atEveryPrime]⟩
      · exact ⟨0, w j, ⟨(hw j).1, (hw j).2.1, fun _ => h0 j h1⟩, by simp⟩
    choose f κ hκ hf using this
    refine ⟨κ, hκ, fun J φ hd => ?_⟩
    have e : ∑ j ∈ J, φ j • w j = ∑ j ∈ J, φ j • κ j + (∑ j ∈ J, φ j * f j) • z := by
      simp only [hf, smul_add, Finset.sum_add_distrib, Finset.sum_smul, mul_smul]
    rcases hz with rfl | hz
    · rw [e, smul_zero, add_zero]
    · have e2 : ∀ j, dP D.β D.γ D.δ (κ j) = 0 := fun j => (hκ j).2.2 trivial
      unfold PDcAtEveryPrime.d at hd hz
      rw [e, fr_d_add, fr_d_sum, fr_d_smul] at hd
      simp only [e2, mul_zero, Finset.sum_const_zero, zero_add] at hd
      rw [e, (mul_eq_zero.1 hd).resolve_right hz, zero_smul, add_zero]
  · exact ⟨w, fun j => ⟨(hw j).1, (hw j).2.1, fun _ => h0 j fun h1 => hj ⟨j, h1⟩⟩, fun _ _ _ => rfl⟩

open Classical in
theorem exists_projection_onto_class_atEveryPrime {n N m : ℕ} {w : Fin N → Fin R → IteratedPowerSeries D.K} {xs : Fin N → D.K} (hw : ∀ j, w j ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) False)
    (hX : ∀ j j', Eqv D.β (xs j) (xs j') → xs j = xs j') (hx : ∀ j, Eqv D.β D.x (xs j) → xs j = D.x)
    (h0 : ∀ j, ¬ Eqv D.β 0 (xs j) → D.d (w j) = 0)
    (ho : ∀ j, xs j ≠ D.x → ∀ v ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, ∀ κ ∈ eigensectionSubmoduleAtEveryPrime D n (xs j) True, bP D.Bm v κ = 0)
    {e : Fin m → Fin R → IteratedPowerSeries D.K} (h1 : ∀ i, e i ∈ eigensectionSubmoduleAtEveryPrime D n D.x True)
    (h2 : ∀ w ∈ eigensectionSubmoduleAtEveryPrime D n D.x True, ∃ f : Fin m → TT D.K (D.ρ n), w = ∑ i, f i • e i)
    {φ : Fin N → IteratedPowerSeries D.K} (hφ : ∀ j, φ j ∈ frAAtEveryPrime D.toPBAtEveryPrime n) (hd : D.d (∑ j, φ j • w j) = 0) :
    ∃ μ : Fin m → IteratedPowerSeries D.K, (∀ k, μ k ∈ frAAtEveryPrime D.toPBAtEveryPrime n) ∧
      (∀ i, bP D.Bm (e i) (∑ j, φ j • w j) = bP D.Bm (e i) (∑ k, μ k • e k)) ∧
      ∑ k, μ k • e k = ∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), φ j • w j := by
  obtain ⟨κ, hκ, hJ⟩ := exists_cycles_sum_eq_of_d_eq_zero_atEveryPrime D hw hX h0
  have e0 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => xs j = D.x) (fun j => φ j • w j)
  have hz : ∀ J : Finset (Fin N), (∀ j ∈ J, ¬ Eqv D.β 0 (xs j)) → D.d (∑ j ∈ J, φ j • w j) = 0 := by
    intro J hJ
    unfold PDcAtEveryPrime.d at h0 ⊢
    rw [fr_d_sum]
    exact Finset.sum_eq_zero fun j hj => by rw [h0 j (hJ j hj), mul_zero]
  have e1 : D.d (∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), φ j • w j) +
      D.d (∑ j ∈ Finset.univ.filter (fun j => ¬ xs j = D.x), φ j • w j) = 0 := by
    rw [← hd, ← e0]; exact (fr_d_add _ _).symm
  have e2 : D.d (∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), φ j • w j) = 0 := by
    by_cases h3 : Eqv D.β 0 D.x
    · rwa [hz (Finset.univ.filter fun j => ¬ xs j = D.x) fun j hj h4 => (Finset.mem_filter.1 hj).2
        (hx j (fr_eqv_trans_atEveryPrime D.toPBAtEveryPrime (fr_eqv_symm_atEveryPrime D.toPBAtEveryPrime h3) h4)), add_zero] at e1
    · exact hz _ fun j hj => by rwa [(Finset.mem_filter.1 hj).2]
  rw [e2, zero_add] at e1
  have : ∀ j, ∃ f : Fin m → TT D.K (D.ρ n), xs j = D.x → κ j = ∑ i, f i • e i := by
    intro j
    by_cases h3 : xs j = D.x
    · obtain ⟨f, hf⟩ := h2 (κ j) (h3 ▸ hκ j)
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h4 => absurd h4 h3⟩
  choose f hf using this
  have e3 : ∑ k, (∑ j ∈ Finset.univ.filter (fun j => xs j = D.x),
      φ j * PowerSeries.C (f j k : PowerSeries D.K)) • e k =
      ∑ j ∈ Finset.univ.filter (fun j => xs j = D.x), φ j • w j := by
    rw [hJ _ φ e2]
    simp only [Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hf j (Finset.mem_filter.1 hj).2, Finset.smul_sum]
    simp only [TT_smul_eq_C_smul_atEveryPrime, mul_smul]
  refine ⟨_, fun k => sum_mem fun j _ => mul_mem (hφ j) (fr_C_A_atEveryPrime _ _), fun i => ?_, e3⟩
  rw [e3, ← e0, fr_b_add, hJ _ φ e1, fr_b_right (Finset.univ.filter fun j => ¬ xs j = D.x), Finset.sum_eq_zero
    (s := Finset.univ.filter fun j => ¬ xs j = D.x), add_zero]
  intro j hj
  rw [ho j (Finset.mem_filter.1 hj).2 _ (h1 i) _ (hκ j), mul_zero]

end

end AbsoluteGrothendieck.ClosedSurfaceGroupGalois.Pd
