import Gln.GaussianModel.Cohomology.Lifting.Sections.MatrixChain
import Gln.GaussianModel.Cohomology.Lifting.Sections.Heart
import Gln.GaussianModel.Cohomology.Lifting.Formal.Flat
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Ordinary

namespace GaussianCohomology.Lift

open RamanujanBound Variety ClassSpace Sections Thick Filter

variable {k : Type} [Field k] (X : Variety k) [X.Projective]

theorem exists_coranks : ∃ (n : ℕ → ℕ) (g : ℕ → X.G) (w : Fin (X.width + 1 + 1) → ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (μ : ClassSpace X R →L[ℝ] ℝ),
    ‖μ‖ ≤ 1 → ∃ (W : Wild k R) (d : _) (ν : _), Coranks (n := n) W.pair.symm g d ν ∧ ν 0 = ell (Cut.polar X).deg w + μ := by
  let V := Cut.polar X
  obtain ⟨c, a, b⟩ := ((V.polarises.eventually_regular X.O 0).and (V.polarises.eventually_regular (Mod.ker (X.O.mul ⟨0, 0, zero_mem _⟩)) 0)).exists
  rw [zero_add] at a b
  obtain ⟨m, ⟨T⟩⟩ : ∃ m, Nonempty (Thick c m V.toSystem) := ⟨_, ⟨V.polarises.ample, 0, zero_mem _, .zero, a, b, fun _ => le_rfl⟩⟩
  obtain ⟨w, real⟩ := exists_realised_self X
  refine ⟨count c m w, place (X.width + 1) c V.deg, w, fun R _ _ _ _ μ one => ?_⟩
  let ν : ℕ → ClassSpace X R →L[ℝ] ℝ := Nat.rec (ell V.deg w + μ) fun j ρ => (count c m w j : ℝ) • chi ∘L twist (place (X.width + 1) c V.deg j) - ρ
  have step (j x) : ν (j + 1) x = count c m w j * chi (twist (place (X.width + 1) c V.deg j) x) - ν j x := rfl
  obtain ⟨W, d, z, h⟩ := T.exists_chain (real R μ one) ν rfl fun j E s => by rw [step, chi_twist_cl s]
  refine ⟨W, d, ν, ⟨fun j => (h j).1, z, by simp [step], fun j => ⟨_, place (X.width + 1) c V.deg (j + 1) - (X.width + 1) • V.deg, T.ample, fun E r => ?_⟩⟩, rfl⟩
  have reg : Reg V.deg (place (X.width + 1) c V.deg j) (E.H 0) := (reg_H r).add (X.width + 1 + (c + (X.width + 1))) (by unfold place; module)
  have := reg.space.1
  have e := linearMapRealRank_add_coker (Sections.act W.pair.symm (E.H 0) (place (X.width + 1) c V.deg (j + 1)) (place (X.width + 1) c V.deg j) (d j))
  rw [(h j).2 _ (reg_H r), reg.realDim_up_eq_card_mul_chi, step, chi_twist_cl (reg.fine.isSheaf T.ample), Fintype.card_fin, ← E.like_H.cl] at e
  linarith

theorem exists_wild_class [X.IsSmooth] : ∃ C > (0 : ℝ), ∀ (R : Type) [Ring R] [Algebra k R] [Norm R] [Neumann R] (μ : ClassSpace X R →L[ℝ] ℝ), ‖μ‖ ≤ 1 →
    ∃ (W : Wild k R) (y : ClassSpace X W), ‖y‖ ≤ C ∧ ∀ x, μ x = chi (cap W.pair (.id X) x y) := by
  obtain ⟨n, g, w, h⟩ := exists_coranks X
  obtain ⟨D, naive⟩ := (eventually_cap_cl (.id X)).exists
  obtain ⟨C, small⟩ := exists_norm_le_of_frees X (n <| D + ·) (g <| D + ·)
  choose B _ line using fun a => exists_norm_ord_le (M := X.O.twist a) .of_finite
  refine ⟨max 1 (∑ j ∈ .range D, n j * B (g j) + C + ∑ i, |w i| * B (i.1 • (Cut.polar X).deg)), by positivity, fun R _ _ _ _ μ one => ?_⟩
  obtain ⟨W, d, ν, c, zero⟩ := h R μ one
  have high (j) : (c.pres j).rep.Syzygy j := j.rec (c.isSheaf 0) fun j s => ⟨_, _, c.short j, isFree_frees .., s⟩
  have last : chi ∘L cap W.pair.symm (.id X) (c.pres D).rep.cl = ν D := ext_sheaf fun E s =>
    (congrArg chi (naive _ _ _ _ _ E (high D) s).2).trans (by simpa [-twist_cl] using c.chi_times (.id X) s D 0)
  have sum (l x) : ν 0 x = ∑ j ∈ .range l, (-1) ^ j * (n j * chi (twist (g j) x)) + (-1) ^ l * ν l x := by
    induction l with
    | zero => simp
    | succ l ih => rw [ih, Finset.sum_range_succ, ← c.sum]; ring
  refine ⟨W, ∑ j ∈ .range D, (-1 : ℝ) ^ j • (n j : ℝ) • ord W (X.O.twist (g j)) + (-1 : ℝ) ^ D • (c.pres D).rep.cl - ∑ i, w i • ord W (X.O.twist (i.1 • (Cut.polar X).deg)),
    le_max_of_le_right ?_, fun x => ?_⟩
  · grw [norm_sub_le, norm_add_le, norm_sum_le, norm_sum_le]
    simp only [norm_smul, norm_pow, Real.norm_eq_abs, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
    gcongr
    exacts [line .., small W (fun j => (c.pres (D + j)).rep) fun j => c.short _, line ..]
  · have e := (zero ▸ sum D x : ell _ w x + μ x = _)
    rw [eq_sub_of_add_eq' e, cap_comm, ← last]
    simp [ell, ← twist_ord, twist_cap, one_cap, ← map_twist]

end GaussianCohomology.Lift
