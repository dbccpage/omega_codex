import Gln.GaussianModel.FormsAsCovers.FibrePowers.StableMultiplicities.Stable

noncomputable section
namespace FormsAsCovers.Powers
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {I : Type} {φ : Flow k} {𝓣 : Smallness φ} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : I → Sys Ω}

theorem exists_rank_inv (r : k.Rich) (X : Sys Ω) :
    ∃ Y : Sys Ω, (Y.Over k ⊤ ∧ ∃ m : ℕ, Y.rank = (m : ℝ)⁻¹) ∧ (X.Over k ⊤ → Sys.Covers k 0 X Y ∧ Sys.Covers k 0 Y X) := by
  by_cases x : X.Over k ⊤
  · have := x.pos
    obtain ⟨m, big⟩ := exists_nat_ge X.rank⁻¹
    have m0 := (inv_pos.2 x.pos).trans_le big
    obtain ⟨Q, q, -, -, e⟩ := r.exists_between (N' := (⊥ : Ω.Sub Unit)) (t := X.rank⁻¹ / m) k.bot k.top le_top (by rw [rk_bot]; positivity)
      (by simpa using (div_le_one m0).2 big)
    have ne : Q ≠ ⊥ := rk_eq_zero.not.1 (by rw [e]; positivity)
    refine ⟨_, ⟨x.mul (Sys.over_const q ne), m, by rw [Sys.rank_mul, Sys.rank_sys, excess_bot₂, e]; field_simp⟩, fun _ => ⟨?_, ?_⟩⟩ <;> intro M o Λ l <;>
      rw [mul_right_comm, Sys.hull_mul_const r (x.mul o).source (Sys.over_const q ne) l] <;> simp
  · exact ⟨1, ⟨.one, 1, by simp⟩, fun o => (x o).elim⟩

theorem Smallness.IsRuler.nonempty_stable (w : 𝓣.IsRuler 𝒰 W) : Nonempty (𝓣.Stable 𝒰 W) := by
  refine ⟨w.rich, 𝓣.dim 𝒰 W, dim_nonneg, 𝓣.stableHull 𝒰 W, fun {s} c => ?_, w.hull_small, w.hull_along, w.hull_ruler⟩
  have c' := c.union (Set.countable_range (φ.along · W))
  obtain ⟨S, κ, neg, p, reads⟩ := w.exists_reads (c'.union ((Set.countable_range (φ.along · W)).image2 c' (· * ·)))
  choose P inv same using fun n => exists_rank_inv w.rich (S n)
  have o : Systems k 𝒰 P := .of_forall fun n => (inv n).1
  have a : Under k 𝒰 P S := .of_zero (neg.systems.mono fun n x => (same n x).1)
  have b : Under k 𝒰 S P := .of_zero (neg.systems.mono fun n x => (same n x).2)
  replace reads N m x Λ l : hullIn k 𝒰 (P * N) κ Λ = _ := (((a.mul_right x).hullIn_le (o.mul x) (neg.systems.mul x) p l).antisymm
    ((b.mul_right x).hullIn_le (neg.systems.mul x) (o.mul x) p l)).trans (reads N m x Λ l)
  refine ⟨P, κ, inv, neg.under o a, p, fun N m x => w.isBase ⟨neg.under o a, p, fun {t} t0 => ?_, fun {s t} s0 t0 Λ l => ?_⟩ x (reads N (.inl (.inl m)) x)
    fun s s0 => reads _ (.inr ⟨_, ⟨s, rfl⟩, N, .inl m, rfl⟩) (by by_systems)⟩
  · rw [reads (φ.along t W) (.inl (.inr ⟨t, rfl⟩)) (by by_systems) _ (by positivity)]
    simpa [w.hull_ruler] using (w.hull_along w.systems zero_le_one t0).ge
  · rw [reads (φ.along s W * φ.along t W) (.inr ⟨_, ⟨s, rfl⟩, _, .inr ⟨t, rfl⟩, rfl⟩) (by by_systems) Λ l]
    exact w.hull_le (by by_systems) (add_pos s0 t0) (w.add s0 t0) l

end FormsAsCovers.Powers
