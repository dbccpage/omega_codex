import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTate.OneParameterGroups

open Filter Matrix ComplexConjugate MeasureTheory Topology
open ModelCorollaries.Statement (HasMean)
open SteinbergRankThree.Full.Input (Mean)

noncomputable section
namespace GeneralLinearForms.Link.ST

namespace Lie

section
variable {A : Type} [NormedRing A] [StarRing A] [CStarRing A]

theorem norm_pow_sub {u w : A} (hu : u ∈ unitary A) (hw : w ∈ unitary A) (k : ℕ) : ‖u ^ k - w ^ k‖ ≤ k * ‖u - w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : u ^ (k + 1) - w ^ (k + 1) = u * (u ^ k - w ^ k) + (u - w) * w ^ k := by rw [pow_succ', pow_succ']; noncomm_ring
    rw [this]
    refine (norm_add_le ..).trans ?_
    rw [CStarRing.norm_mem_unitary_mul _ hu, CStarRing.norm_mul_mem_unitary _ (pow_mem hw k)]
    push_cast; linarith

theorem tendsto_pow [NormedAlgebra ℝ A] {c γ : ℝ → A} {X : A} (hc : ∀ t, c t ∈ unitary A) (hγ : ∀ t, γ t ∈ unitary A) (z : c 0 = γ 0)
    (dc : HasDerivAt c X 0) (dγ : HasDerivAt γ X 0) (p : ∀ k : ℕ, γ (1 / (k + 1)) ^ (k + 1) = γ 1) :
    Tendsto (fun k : ℕ => c (1 / (k + 1)) ^ (k + 1)) atTop (𝓝 (γ 1)) := by
  have l := hasDerivAt_iff_tendsto_slope_zero.1 (dc.sub dγ)
  have s : Tendsto (fun k : ℕ => (1 / (k + 1) : ℝ)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun k => by
      show (1 / (k + 1) : ℝ) ≠ 0
      positivity⟩
  have t := (l.comp s).norm
  rw [sub_self, norm_zero] at t
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) t)
  rw [← p k]
  refine (norm_pow_sub (hc _) (hγ _) _).trans_eq ?_
  have : (0 : ℝ) ≤ k + 1 := by positivity
  simp [z, norm_smul, abs_of_nonneg this]
end

variable {J : Type} [Fintype J] {n : J → ℕ}

theorem pow_eq {γ : ℝ → UnitaryGroupProduct₂ n} (h : OnePar γ) (t : ℝ) (k : ℕ) : γ t ^ k = γ (k * t) := by
  induction k with
  | zero => simp [Der.zero_eq h]
  | succ k ih => rw [pow_succ, ih, ← h.2]; congr 1; push_cast; ring

open scoped Matrix.Norms.L2Operator

def algebra (G : Subgroup (UnitaryGroupProduct₂ n)) : Submodule ℝ (MM n) where
  carrier := {X | ∃ c : ℝ → UnitaryGroupProduct₂ n, (∀ t, c t ∈ G) ∧ Tan c X}
  zero_mem' := ⟨fun _ => 1, fun _ => G.one_mem, rfl, fun _ _ _ => hasDerivAt_const ..⟩
  add_mem' := by
    rintro X Y ⟨c, hc, tc⟩ ⟨e, he, te⟩
    obtain ⟨c0, dc⟩ := Der.tan_iff.1 tc
    obtain ⟨e0, de⟩ := Der.tan_iff.1 te
    refine ⟨fun t => c t * e t, fun t => G.mul_mem (hc t) (he t), Der.tan_iff.2 ⟨by simp [c0, e0], fun i => ?_⟩⟩
    have := (dc i).fun_mul (de i)
    simpa [c0, e0] using this
  smul_mem' := by
    rintro r X ⟨c, hc, tc⟩
    obtain ⟨c0, dc⟩ := Der.tan_iff.1 tc
    refine ⟨fun t => c (r * t), fun t => hc _, Der.tan_iff.2 ⟨by simp [c0], fun i => ?_⟩⟩
    have := HasDerivAt.scomp (g₁ := fun t => (c t i).1) (g₁' := X i) (h := fun t => r * t) (h' := r) 0 (by simpa using dc i)
      (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul r)
    exact this

theorem star_eq {c : ℝ → UnitaryGroupProduct₂ n} {X : MM n} (h : Tan c X) : star X = -X := by
  obtain ⟨c0, dc⟩ := Der.tan_iff.1 h
  funext i
  have s : HasDerivAt (fun t => star (c t i).1) (star (X i)) 0 := Der.hasDerivAt_matrix.2 fun a b => (h.2 i b a).star
  have p := (dc i).fun_mul s
  have e : (fun t => (c t i).1 * star (c t i).1) = fun _ => 1 := funext fun t => (c t i).2.2
  rw [e] at p
  have := p.unique (hasDerivAt_const ..)
  simp only [c0, Pi.one_apply, OneMemClass.coe_one, star_one, mul_one, one_mul] at this
  exact eq_neg_of_add_eq_zero_right this

end Lie

open scoped Matrix.Norms.L2Operator in
theorem st_lie {J : Type} [Fintype J] (n : J → ℕ) : St_lie n := by
  intro G cpt
  refine ⟨Lie.algebra G, ?_, fun γ X h t => ⟨fun m => ⟨γ, m, t⟩, ?_⟩⟩
  · rintro X ⟨c, hc, tc⟩
    refine ⟨Lie.star_eq tc, fun g hg => ⟨fun t => g * c t * g⁻¹, fun t => G.mul_mem (G.mul_mem hg (hc t)) (G.inv_mem hg), ?_⟩⟩
    obtain ⟨c0, dc⟩ := Der.tan_iff.1 tc
    exact Der.tan_iff.2 ⟨by simp [c0], fun i => ((dc i).const_mul (g i).1).mul_const (star (g i).1)⟩
  · rintro ⟨c, hc, tc⟩
    obtain ⟨c0, dc⟩ := Der.tan_iff.1 tc
    obtain ⟨g0, dg⟩ := Der.tan_iff.1 t
    have closed : IsClosed (G : Set (UnitaryGroupProduct₂ n)) := (isCompact_iff_compactSpace.2 cpt).isClosed
    have p (k : ℕ) : γ (1 / (k + 1)) ^ (k + 1) = γ 1 := by
      rw [Lie.pow_eq h]; congr 1; push_cast; field_simp
    refine closed.mem_of_tendsto (f := fun k : ℕ => c (1 / (k + 1)) ^ (k + 1)) (b := atTop) ?_ (.of_forall fun k => G.pow_mem (hc _) _)
    refine tendsto_pi_nhds.2 fun i => tendsto_subtype_rng.2 ?_
    exact Lie.tendsto_pow (c := fun t => (c t i).1) (γ := fun t => (γ t i).1) (fun t => (c t i).2) (fun t => (γ t i).2) (by simp [c0, g0]) (dc i) (dg i)
      fun k => by rw [← p k]; rfl

end GeneralLinearForms.Link.ST
