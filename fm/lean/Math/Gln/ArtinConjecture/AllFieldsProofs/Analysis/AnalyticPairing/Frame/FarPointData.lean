import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryVectors.ValueFormula
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.AnalyticPairing.Frame
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Vec ArtinSoluble.L.Vec.Val ArtinSoluble.L.Loc Filter Topology
open ArtinSoluble.C.Rec (M Pole)
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] {N : ℕ} (F : Model 𝔈 K)

theorem setting_at (𝔉 : Frame N F) : ∀ᶠ j : ℕ in atTop, ∃ c : (Z2 p)ˣ, ∀ᶠ x in far 𝔈 K, x.η = 1 → IsAlg x.χ →
    ∃ (m : ℕ) (hm : 1 ≤ m), x.n = 2 * (m + j) ∧ ∀ (T : ℂ_[p]) (hT : ‖T‖ = cyc p m) (κ),
    IsWeilKernel 𝔈 𝔉.ω 𝔉.o 𝔉.γ T (𝔉.g j) κ →
    (∀ n, ‖mahlerCoefficient (centre 𝔉.o T) (fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k).det) n‖ ≤
      (‖T‖ ^ (p ^ 3 + 1)) ^ n.degree) →
    ∃ (M : ℕ) (Ψ : Mat K N × Mat K N → ℂ_[p]),
      (∀ k k' : Two N F → ℕ, (∀ i, k i ≡ k' i [MOD p ^ M]) →
        ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k).det = ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k').det) ∧
      (∀ i, ∀ k ∈ ord 𝔉, Res.at' ((setting 𝔉 j hm hT).v k) ((setting 𝔉 j hm hT).W i) ^ p ^ M = 1) ∧
      (setting 𝔉 j hm hT).Ψ (fun ζ => avg (p ^ M) fun k =>
        ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k).det * ∏ i, (ζ i)⁻¹ ^ k i) = Ψ ∧
      IsCc Ψ ∧ (∀ k, Ψ k ≠ 0 → IsUnit k.1 ∧ IsUnit k.2) ∧
      ∀ k : GL (Fin N) K × GL (Fin N) K, Ψ (k.1.1, k.2.1) * (sm x.χ (Matrix.GeneralLinearGroup.det (k.1 * k.2)) : ℂ_[p]) =
        inc c.1 * (jacobian (idx N F) (𝔉.b j)).det * gauss F x ^ N / (p : ℂ_[p]) ^ (x.n / 2 * Fintype.card (Two N F)) *
          (𝔉.U j).indicator 1 k := by
  filter_upwards [phase 𝔉.isThin.seven F (idx N F) 𝔉.linearIndependent, eventually_periodic 𝔉.b₀] with j ⟨c, hc⟩ per
  have ev : ∀ᶠ x in far 𝔈 K, ∃ m, 1 ≤ m ∧ x.n = 2 * (m + j) := eventually_far.2 fun _ => ⟨2 * (j + 1), fun x h k => by
    obtain ⟨r, e⟩ := k.even; exact ⟨r - j, by omega⟩⟩
  refine ⟨c, ?_⟩
  filter_upwards [hc, ev] with x hc ⟨m, hm, hn⟩ hη hA
  refine ⟨m, hm, hn, fun T hT κ hκ hh => ?_⟩
  obtain ⟨M, ph, per, hW⟩ := (hc.and ((per (fun u => (sm x.χ u : ℂ_[p])) (hA.smooth.comp Units.val)).and (setting_pow 𝔉 j hm hT))).exists
  rw [show (fun i => (p : ℚ_[p]) ^ (2 * j) • 𝔉.b₀ i) = 𝔉.b j from rfl] at ph per
  have vΨ := setting_Ψ 𝔉 j hm hT (p ^ M) fun k => ext0 (fun u => (sm x.χ u : ℂ_[p])) (latPt (𝔉.b j) k).det
  generalize eΨ : (setting 𝔉 j hm hT).Ψ _ = Ψ at vΨ
  rw [← hn] at vΨ
  have hΨ : IsCc Ψ := eΨ ▸ ⟨Res.Setting.smooth _ _, (setting 𝔉 j hm hT).ok.compact.mul_left⟩
  have int {k} (h : k ∈ ord 𝔉) (r c) : ‖(k.1 * k.2) r c‖ ≤ 1 := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ =>
    (norm_mul_le_of_le (𝔉.norm_le_one h.1 r i) (𝔉.norm_le_one h.2 i c)).trans_eq (one_mul _)
  refine ⟨M, Ψ, per, hW, eΨ, hΨ, fun k h => ?_, fun k => ?_⟩
  · rw [vΨ] at h
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, ← IsUnit.mul_iff, ← Matrix.det_mul]
    by_contra e
    refine left_ne_zero_of_mul h ?_
    rw [ph _ (int (Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul h))), extendZero_of_not_isUnit _ e, div_zero, ite_self]
  · have n1 : ((x.η : ℤ_[p]) : ℚ_[p]) = 1 := by simp [hη]
    have mem : k ∈ 𝔉.U j ↔ (k.1.1, k.2.1) ∈ ord 𝔉 ∧ k.1.1 * k.2.1 - 1 ∈ lattice (𝔉.b j) := by
      simp only [Frame.U, ord, Set.mem_ofPred_eq, and_assoc]
    rw [vΨ]
    by_cases h : (k.1.1, k.2.1) ∈ ord 𝔉
    · rw [ph _ (int h), Set.indicator_of_mem h, Pi.one_apply, mul_one, n1, inv_one, one_smul]
      split_ifs with l
      · rw [Set.indicator_of_mem (mem.2 ⟨h, l⟩), Pi.one_apply, mul_one, show (k.1.1 * k.2.1).det =
          ((k.1 * k.2).det : Kˣ) from rfl, Val.extendZero_val, div_mul_cancel₀ _ (Units.ne_zero _)]
      · rw [Set.indicator_of_notMem fun k => l (mem.1 k).2, zero_mul, mul_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem fun k => h (mem.1 k).1, mul_zero, zero_mul, mul_zero]

end ArtinAllFieldsProofs.AnalyticPairing.Frame
