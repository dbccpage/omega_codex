import Gln.GaussianModel.FiniteCovers.Shadows.SmallSubspaces.ProbeSequence

namespace FiniteCoverTheory.Shadows
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Sheaf GaussianFoundations.Places MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Ω : SubField L}

theorem Closure.small (h : Closure Ω) (Z : Flow) (n : ℕ) (C γ : ℝ) {ε : ℝ} (pos : 0 < ε) : ∃ δ > 0,
    ∀ (P : Probe L Z) (H : L.Sheaf Unit) (X : Fin n → L.Sub Unit), P.Over Ω → ddeg P.J ≤ C → P.sheaves Ω H → Antitone X →
      (∀ u, Bdl (X u) ∧ ht (X u) ≤ δ) → (∀ Y, Ω Y → ∑ u, (rk (X u ⊓ Y) - rk (X u) * rk Y) ≤ γ) →
        P.μ.real {v | γ + ε < ∑ u, (P.layerCorank 0 1 (H ⊔ sheaf (X u)) v - (1 - rk (X u)) * P.layerCorank 0 1 H v)} ≤ ε := by
  by_contra! no
  choose P H X o deg m anti x flat big using fun i : ℕ => no (1 / (i + 1)) (by positivity)
  let Y (u i : ℕ) := if u ≤ 1 then ⊤ else if l : u - 2 < n then X i ⟨_, l⟩ else ⊥
  have sum (i) (f : L.Sub Unit → ℝ) : ∑ u ∈ .Icc 1 (n + 1), f (Y u i) = ∑ u, f (X i u) + f ⊤ := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel, Finset.sum_range_succ', Finset.sum_range]; simp [Y, add_comm 1]
  have y u i : Bdl (Y u i) ∧ ht (Y u i) ≤ 1 / (i + 1) := by unfold Y; split_ifs <;> first | apply x | simp; positivity
  obtain ⟨i, l⟩ := Probes.exists_le (D := ⟨Filter.hyperfilter ℕ, Nat.hyperfilter_le_atTop, P, C, fun i => (P i).mass.trans_le (deg i)⟩) (X := Y) (N := n + 1) (γ := γ) o h m
    (fun u => ⟨fun i => ⟨trivial, (y u i).1⟩, squeeze_zero (fun i => ht_nonneg (y u i).1) (fun i => (y u i).2)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left Nat.hyperfilter_le_atTop)⟩)
    (fun i => ⟨fun u w l => by simp only [Y]; split_ifs <;> first | omega | exact anti i (Fin.mk_le_mk.2 (by omega)) | simp, rfl, by grind⟩) (fun _ => rfl)
    (fun i W w => by
      have := flat i W w
      rw [score, score, sum i (rk <| · ⊓ W), sum i (rk <| · ⊓ ⊤)]; simp [← Finset.sum_mul] at this ⊢; linarith) pos
  refine (big i).not_ge (le_trans (measureReal_congr ((P i).ae_good.mono fun v g => ?_)).le l)
  have := (P i).layerCorank_sheaf le_rfl one_pos g.pos (Class.top Bdl (ι := Unit))
  change (γ + ε < _) = (γ + ε < _); rw [sum i ((P i).cov (H i) · v)]; simp_all [Probe.cov]

end FiniteCoverTheory.Shadows
