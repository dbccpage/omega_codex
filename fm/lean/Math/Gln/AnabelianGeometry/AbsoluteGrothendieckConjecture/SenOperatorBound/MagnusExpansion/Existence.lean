import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.PolynomialFunctions
namespace AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
open AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem toZModPow_eq_zero_iff_norm_le₄ (x : ℤ_[p]) (k : ℕ) :
    (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) x = 0 ↔ ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker]

theorem prime_zpow_neg_pos (k : ℕ) : (0 : ℝ) < (p : ℝ) ^ (-(k : ℤ)) :=
  zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _

theorem cont_z (k : ℕ) : Continuous (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rw [ContinuousAt, nhds_discrete (ZMod (p ^ k)), Filter.tendsto_pure]
  filter_upwards [Metric.closedBall_mem_nhds z (prime_zpow_neg_pos p k)] with z' hz'
  have : (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) (z' - z) = 0 :=
    (toZModPow_eq_zero_iff_norm_le₄ p _ k).2 (by rwa [Metric.mem_closedBall, dist_eq_norm] at hz')
  rwa [map_sub, sub_eq_zero] at this

theorem exists_toZModPow_eq_zero_of_lt_length {R : ℕ} (D : List (Fin R) → ℤ_[p]) (hD : Tendsto D cofinite (𝓝 0)) (k : ℕ) :
    ∃ n, ∀ w : List (Fin R), n < w.length → (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) (D w) = 0 := by
  have h0 : ∀ᶠ x in 𝓝 (0 : ℤ_[p]), ‖x‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℤ_[p]) (prime_zpow_neg_pos p k)] with x hx
    simpa using hx
  have h := hD.eventually h0
  rw [Filter.eventually_cofinite] at h
  refine ⟨h.toFinset.sup List.length, fun w hw => (toZModPow_eq_zero_iff_norm_le₄ p _ k).2 ?_⟩
  by_contra hc
  have hm : w ∈ h.toFinset := by simpa using hc
  have := Finset.le_sup (f := List.length) hm
  omega

variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
  [TotallyDisconnectedSpace F] {R : ℕ} {b : Fin R → (⊤ : Subgroup F)} {μ : F → List (Fin R) → ℤ_[p]}

theorem toZModPow_magnus_sum_sub_eq_zero (hF : ProP p F) (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (f : F → ℤ_[p])
    (hf : Continuous f) (k n : ℕ)
    (hn : ∀ w : List (Fin R), n < w.length →
      (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) (dif (bw b w) f) = 0)
    (y : F) (s : Finset (List (Fin R))) (hs : wordsLengthLe R n ⊆ s) :
    (PadicInt.toZModPow k : ℤ_[p] →+* ZMod (p ^ k)) (∑ w ∈ s, μ y w * dif (bw b w) f - f y) = 0 := by
  set φ : ℤ_[p] →+* ZMod (p ^ k) := PadicInt.toZModPow k with hφ
  have hd : ∀ l : List F, dif l (fun z => φ (f z)) = φ (dif l f) := fun l =>
    dif_fun_map (φ : ℤ_[p] →+ ZMod (p ^ k)) l f
  have hP := ((polynomialFunctionsSpan_holds₂ p).2 F R b μ hF hb hμ).2 (ZMod (p ^ k)) φ (cont_z p k) n (fun z => φ (f z))
    ((cont_z p k).comp hf) (fun w hw => by rw [hd]; exact hn w hw) y
  simp only [hd] at hP
  rw [← AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.sum_wordsLengthLe_eq_sum_subtype n (fun w => φ (μ y w) * φ (dif (bw b w) f))] at hP
  rw [map_sub, map_sum]
  simp only [map_mul]
  rw [← Finset.sum_subset hs fun w _ hw => by
    rw [mem_wordsLengthLe] at hw; rw [hn w (by omega), mul_zero], ← hP, sub_self]

theorem hasSum_magnus_mul_dif (hF : ProP p F) (hb : IsFreeProPBasis p ⊤ R b) (hμ : IsMagnusSeries₂ p b μ) (f : F → ℤ_[p])
    (hf : Continuous f) (hD : Tendsto (fun w : List (Fin R) => dif (bw b w) f) cofinite (𝓝 0)) (y : F) :
    HasSum (fun w : List (Fin R) => μ y w * dif (bw b w) f) (f y) := by
  show Tendsto (fun s : Finset (List (Fin R)) => ∑ w ∈ s, μ y w * dif (bw b w) f) atTop (𝓝 (f y))
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  obtain ⟨n, hn⟩ := exists_toZModPow_eq_zero_of_lt_length p _ hD k
  refine ⟨wordsLengthLe R n, fun s hs => ?_⟩
  rw [dist_eq_norm]
  exact lt_of_le_of_lt ((toZModPow_eq_zero_iff_norm_le₄ p _ k).1 (toZModPow_magnus_sum_sub_eq_zero p hF hb hμ f hf k n hn y s hs)) hk

theorem dif_hasSum {G : Type} [Group G] {R : ℕ} (D : List (Fin R) → ℤ_[p]) :
    ∀ (l : List G) (H : List (Fin R) → G → ℤ_[p]) (h : G → ℤ_[p]),
      (∀ y, HasSum (fun w => H w y * D w) (h y)) → HasSum (fun w => dif l (H w) * D w) (dif l h)
  | [], H, h, hH => hH 1
  | v :: l, H, h, hH => by
    simp only [dif]
    refine dif_hasSum D l (fun w z => H w (v * z) - H w z) (fun z => h (v * z) - h z) fun y => ?_
    simpa only [sub_mul] using (hH (v * y)).sub (hH y)

theorem magnusExpansion_holds : MagnusExpansion p := fun _ _ _ _ _ _ _ _ _ μ hF hb hμ f hf hD =>
  ⟨hasSum_magnus_mul_dif p hF hb hμ f hf hD, fun l =>
    dif_hasSum p _ l (fun w y => μ y w) f (hasSum_magnus_mul_dif p hF hb hμ f hf hD)⟩

end
end AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
