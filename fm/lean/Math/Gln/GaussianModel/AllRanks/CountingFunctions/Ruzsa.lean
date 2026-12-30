import Gln.GaussianModel.AllRanks.CountingFunctions.HullLimits
import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField

noncomputable section
namespace Grand.Count
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Petridis Filter Topology

variable {Ω : Lin} [Tensor Ω] {k : SubField Ω} {S T M N Y : Sys Ω} {ε ρ u v Λ : ℝ}

theorem IsMeter.unit {m} {κ : ℝ} (h : IsMeter k m) (p : 0 < κ) : IsMeter k fun X Λ => m X (Λ * κ) / κ where
  ruzsa {X V u Λ t} x v u0 l t0 := by
    have := h.ruzsa x v u0 l (mul_pos t0 p)
    simpa only [div_div, mul_comm κ (t * _), mul_right_comm t κ] using this

theorem IsMeter.of_tendsto {m : Sys Ω → ℝ → ℝ} {J : Type*} {l : Filter J} [l.NeBot]
    (h : ∀ X V : Sys Ω, X.Over k ⊤ → V.Over k ⊤ → ∃ f : J → Sys Ω → ℝ → ℝ, (∀ᶠ j in l, IsMeter k (f j)) ∧
      ∀ Λ > 0, Tendsto (f · X Λ) l (𝓝 (m X Λ)) ∧ Tendsto (f · V Λ) l (𝓝 (m V Λ))) : IsMeter k m where
  ruzsa {X V _ _ _} x v u0 z t0 :=
    have ⟨_, e, t⟩ := h X V x v
    le_of_tendsto_of_tendsto (((t _ (mul_pos t0 z)).2.div_const _).add_const _) (((t _ (mul_pos t0 u0)).1.div_const _).const_add _)
      (e.mono fun _ h => h.ruzsa x v u0 z t0)

variable [Complete Ω]

theorem isMeter_hull (r : k.Rich) (s : S.Over k ⊤) : IsMeter k fun N => (S * N).hull k where
  ruzsa {X V u Λ t} x v u0 l t0 := by
    have := x.pos
    have := s.pos
    obtain ⟨J, ζ, j, -, e, c, -⟩ := exists_minimiser (x.mul s) (mul_pos t0 u0).le
    obtain ⟨Y, Y', y, -, h, -, le⟩ := exists_tame r x s j (t * S.rank) (t * S.rank)
    obtain ⟨K, σ, i, z, e', c', -⟩ := exists_minimiser (x.mul v) l.le
    obtain ⟨η, q⟩ : ∃ η, Y.rank = (1 - η) * X.rank := ⟨1 - Y.rank / X.rank, by field_simp; ring⟩
    rw [e, Sys.rank_mul, ← mul_assoc] at h
    have a := h.hull_le (η := η) r y x s t0.le (by nlinarith [y.rank_le]) q.ge v i (mul_pos t0 l).le
    rw [e', c', mul_div_cancel_right₀ _ (x.mul v).pos.ne', mul_div_cancel_right₀ _ (x.mul v).pos.ne'] at a
    have b := Sys.hull_le (Sys.source_mem_mul i.source s.source) (mul_pos t0 l).le
    have cost := y.cost_raw_le_size_sub_add_mul_rank u0.le
    rw [x.raw_eq_rank_mul_hull, q] at cost
    rw [c, Sys.rank_mul] at le
    have f : t * X.hull k u + t * u * (η + ζ) ≤ t * u + (X * S).hull k (t * u) :=
      le_of_mul_le_mul_right (by linear_combination t * S.rank * cost + le) (mul_pos x.pos s.pos)
    have := z.1
    simp only [mul_comm S]
    field_simp
    linear_combination u * a + u * σ * b + Λ * f

def Controls (k : SubField Ω) (ε ρ : ℝ) (T S : Sys Ω) : Prop := ∀ ⦃N Y : Sys Ω⦄ ⦃Λ⦄, N.Over k ⊤ → Y.IsSub k (T * N) → 0 ≤ Λ →
  (S * N).hull k Λ ≤ Y.rank / (T * N).rank * (S * Y).hull k Λ + 8 * ε * Λ + (1 + ε) * ρ * (((T * N).size - Y.size) / (T * N).rank)

theorem controls (r : k.Rich) (t : T.Over k ⊤) (s : S.Over k ⊤) (m : M.Over k ⊤) (e0 : 0 < ε) (e1 : ε ≤ 1 / 2) (r0 : 0 < ρ) (u0 : 0 < u) (v0 : 0 < v)
    (full : (1 - ε ^ 2) * u ≤ T.hull k u) (few : (S * T).hull k (2 / ε ^ 4 * (ρ * u)) ≤ (1 + ε ^ 2) * (ρ * u))
    (lo : (1 - ε ^ 2) * (ρ * v) ≤ (S * M).hull k (ρ * v)) (hi : (T * M).hull k (2 * v) ≤ (T * M).hull k v + ε ^ 4 * v) : Controls k ε ρ T S := by
  rw [mul_comm S] at few lo
  obtain ⟨X, ζ, x, z, large, h⟩ := exists_large_tame (P := 1) (L := 2 / ε ^ 4) r t s m e0 e1 r0 u0 v0 le_rfl (le_of_eq (by field_simp)) full few
    (by simpa using lo) (by simpa [← pow_mul] using hi)
  intro N Y Λ n y l
  simp only [mul_comm S]
  linear_combination h.hull_le r x t s (by positivity) (by positivity) large n y l + Λ * z

theorem Controls.hull_le (h : Controls k ε ρ T S) (t : T.Over k ⊤) (s : S.Over k ⊤) (e0 : 0 ≤ ε) (r0 : 0 ≤ ρ) (n : N.Over k ⊤) (l : 0 ≤ Λ) :
    (S * N).hull k (ρ * Λ) ≤ ρ * ((T * N).hull k Λ + 9 * ε * Λ) := by
  obtain ⟨K, σ, i, ⟨z, -⟩, e, c, -⟩ := exists_minimiser (t.mul n) l
  have a := h n i (mul_nonneg r0 l)
  rw [e, c, mul_div_cancel_right₀ _ (t.mul n).pos.ne', mul_div_cancel_right₀ _ (t.mul n).pos.ne'] at a
  linear_combination a + σ * Sys.hull_le (Sys.source_mem_mul s.source i.source) (mul_nonneg r0 l) + ε * ρ * (t.mul n).hull_le l + ε * ρ * Λ * z

end Grand.Count
