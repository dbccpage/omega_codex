import Gln.GaussianModel.FiniteCovers.Probes.Lattice

noncomputable section
namespace FiniteCoverTheory
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Rules GaussianFoundations.Motives MeasureTheory Set Filter Real Probes

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {P : Plane L Z} {M : Marking P} {w : ℕ} {β : Z → ℝ} {s : Nat.Primes →₀ ℝ}
  {y : P.c.Point} {t : ℝ}

theorem Plane.eventually_dom_flag (P : Plane L Z) {x : L.SubspaceFlag} (r : x.In (P.Rat ·)) : ∀ᶠ y : P.c.Point in P.c.generic, ∀ t, y.Dom (x t) :=
  (eventually_countable_forall.2 fun q : ℚ => P.c.eventually_dom (r q)).mono fun y h =>
    in_of_dense x (P := (y.Dom ·)) (y.closed _) (Dense.mono (range_subset_iff.2 h) Rat.denseRange_cast)

namespace Marking

theorem exists_width (M : Marking P) (t : ℝ) : ∃ w : ℕ, mass M.ψ < w ∧ 1 ≤ w + t :=
  (exists_nat_gt (max (mass M.ψ) (1 - t))).imp fun _ h => ⟨(max_lt_iff.1 h).1, by linarith [(max_lt_iff.1 h).2]⟩

namespace Good
variable (g : M.Good y)
include g

theorem rk_avg (m : mass M.ψ < w) (l : 1 ≤ w + t) :
    rk (M.avg y t) = w * rk (M.V w t ⊓ M.poly w) - w * rk (M.V w t ⊓ M.poly w ⊓ P.mult w default 1) := by
  have f := M.free_zero m
  have e {s : ℝ} (z : 0 ≤ s) (k : s ≤ 1) : w * rk (M.V w t ⊓ M.poly w ⊓ P.mult w default s) = g.lat.h0 ⊤ (-t) + (w + t - s) * rk (M.avg y t) := by
    have p : 0 ≤ Finsupp.single (default : Nat.Primes) s := Finsupp.single_nonneg.2 z
    have := g.rk_part_K f p (t := t) (by simpa using k.trans l)
    rw [← g.rk_V f p, P.van_single _ z] at this
    simpa using this
  have a := e le_rfl zero_le_one
  rw [P.mult_of_nonpos w _ le_rfl, inf_top_eq] at a
  linarith [e zero_le_one le_rfl]

theorem law : (M.avg y).law = M.law := by
  have e {y'} (k : M.Good y') : (M.avg y').law = (M.avg y).law := law_eq _ fun t => by
    obtain ⟨w, m, l⟩ := M.exists_width t
    rw [law_Ici, g.rk_avg m l, k.rk_avg m l]
  obtain ⟨y', k, h⟩ := (M.eventually_good.and (Classical.epsilon_spec (p := fun μ => ∀ᶠ y in P.c.generic, (M.avg y).law = μ)
    ⟨_, M.eventually_good.mono @e⟩)).exists
  exact (e k).symm.trans h

theorem V_le (m : mass M.ψ < w) (t) : y (M.V w t) ≤ P.Γ w (M.avg y t) := by
  obtain l | l := le_or_gt t (-mass M.ψ)
  · rw [g.avg_eq_top l, P.Γ_const w (Class.top _) (Class.top _)]; exact le_top
  · exact (g.apply_V m l).trans_le inf_le_right

open Graphs in
theorem sum_excMod {ι : Type*} {s : Finset ι} {U : ι → Set Z} (u : IsPartition M.ψ s U) {X : ι → L.Sub Unit}
    (e : ∀ i ∈ s, ∀ z ∈ U i, M.ψ z ≠ 0 → M.N z = X i) (B : L.Sub Unit) :
    ∑ i ∈ s, excMod (y.graph ((U i).indicator M.ψ)) B (y (X i)) = ∫ v, excessUpToDepth B (y (M.N (y.offset v))) v (y.graph M.ψ v) := by
  classical
  have o (i) := (M.profile.onOpen (u.isOpen i)).profile
  have o' := (M.profile.onOpen (isOpen_biUnion (s := (s : Set ι)) fun i _ => u.isOpen i)).profile
  have a : y.graph ((⋃ i ∈ (s : Set ι), U i).indicator M.ψ) =ᵐ[volume] y.graph M.ψ := by
    refine (integral_eq_iff_of_ae_le (g.regular o').integrable (g.regular M.profile.profile).integrable
      ((g.regular M.profile.profile).nonneg.mono fun v h => ?_)).1 ?_
    · rw [Curve.Point.graph, indicator_apply]; split_ifs
      exacts [le_rfl, (mul_zero _).trans_le h]
    · rw [g.integral o', g.integral M.profile.profile]
      exact integral_congr_ae (u.ae.mono fun z h => indicator_apply_eq_self.2 (not_imp_comm.1 (by simpa using h)))
  simp only [excMod]
  rw [← integral_finsetSum _ fun i _ => integrable_excessUpToDepth _ _ (g.regular (o i)).integrable]
  refine integral_congr_ae (a.mono fun v a => ?_)
  dsimp only; rw [← a]; simp only [Curve.Point.graph]
  by_cases n : M.ψ (y.offset v) = 0
  · simp [indicator_apply, n]
  by_cases k : ∃ i ∈ s, y.offset v ∈ U i
  · obtain ⟨i, m, k⟩ := k
    rw [Finset.sum_eq_single_of_mem i m fun j l d => by simp [disjoint_right.1 (u.disjoint l m d) k], indicator_of_mem k,
      indicator_of_mem (mem_biUnion m k), e i m _ k n]
  · rw [indicator_of_notMem (by simpa using k), Finset.sum_eq_zero fun i m => by simp [show y.offset v ∉ U i from fun h => k ⟨i, m, h⟩]]; simp

end Good

theorem law_Ici_eq (M : Marking P) (m : mass M.ψ < w) (l : 1 ≤ w + t) :
    M.law.real (Ici t) = w * rk (M.V w t ⊓ M.poly w) - w * rk (M.V w t ⊓ M.poly w ⊓ P.mult w default 1) := by
  obtain ⟨y, g⟩ := M.eventually_good.exists
  rw [← g.law, law_Ici, g.rk_avg m l]

namespace Free
variable (f : M.Free w β) (p : 0 ≤ s) (l : s.degree + mass β ≤ w + t)
include f p l

theorem rk_V : w * rk (M.V w t ⊓ M.poly w ⊓ P.van w (P.primeSum s) ⊓ P.K w β) =
    (∫ x, max (x - t) 0 ∂M.law) + (w + t - s.degree - mass β) * M.law.real (Ici t) := by
  obtain ⟨y, g⟩ := M.eventually_good.exists
  rw [g.rk_V f p, g.rk_part_K f p l, g.lat.h0_top, ← g.avg_eq, ← g.law, law_Ici]; rfl

theorem exc_eq_law_mul_jetCorank : exc (M.V w t ⊓ M.poly w ⊓ P.van w (P.primeSum s)) (P.K w β) = M.law.real (Ici t) * cork (P.K w β) := by
  have a := (M.free_zero f.mass_lt).rk_V (t := t) p (by rw [mass_zero]; linarith [mass_nonneg f.profile.profile])
  rw [P.K_zero, inf_top_eq, mass_zero] at a
  rw [excess_eq_rank_sub_rank_inf₂, f.fibred.jetCorank_eq_mass_div₂, ← mul_div_assoc, eq_div_iff f.fibred.pos.ne']
  linarith [f.rk_V p l]

end Free
end Marking
end FiniteCoverTheory
