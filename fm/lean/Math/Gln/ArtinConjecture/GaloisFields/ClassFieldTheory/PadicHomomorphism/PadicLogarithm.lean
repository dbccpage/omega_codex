import Gln.ArtinConjecture.SolubleLayers.ClassicalTheorems.ClassFieldTheory.Logarithm
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.PadicHomomorphismExistence
open Filter Topology ClassFieldsTheory.LA

section
variable {F : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] (p : ℕ)

def UnitsNearOne (p0 : (p : F) ≠ 0) (p1 : ‖(p : F)‖ < 1) : Subgroup Fˣ :=
  have n1 : ∀ {u : F}, ‖u - 1‖ < ‖(p : F)‖ → ‖u‖ = 1 := fun {u} h => by
    simpa using norm_of_sub (x := u) (y := 1) (by simpa using h.trans p1)
  { carrier := {u | ‖(u : F) - 1‖ < ‖(p : F)‖}
    one_mem' := by simpa using p0
    mul_mem' := fun {a b} ha hb => by
      show ‖(a * b : F) - 1‖ < _
      rw [show (a * b : F) - 1 = a * (b - 1) + (a - 1) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, n1 ha, one_mul]) ha)
    inv_mem' := fun {a} ha => by
      show ‖((a⁻¹ : Fˣ) : F) - 1‖ < _
      rwa [show ((a⁻¹ : Fˣ) : F) - 1 = (1 - a) / a by simp [sub_div], norm_div, n1 ha, div_one, norm_sub_rev] }

lemma mem_unitsNearOne_iff {p0 : (p : F) ≠ 0} {p1 : ‖(p : F)‖ < 1} {u : Fˣ} : u ∈ UnitsNearOne p p0 p1 ↔ ‖(u : F) - 1‖ < ‖(p : F)‖ := Iff.rfl

def lg (u : F) : F := kg (fun z : F => (1 + z) ^ p - 1) p (u - 1)

theorem exists_continuous_padicLog_hom (p0 : (p : F) ≠ 0) (p1 : ‖(p : F)‖ < 1) : ∃ L : UnitsNearOne p p0 p1 →* Multiplicative F,
    (∀ u, (L u).toAdd = lg p ((u : Fˣ) : F)) ∧ Continuous L ∧
      Dense {y | ∃ (u : UnitsNearOne p p0 p1) (k : ℕ), lg p ((u : Fˣ) : F) = (p : F) ^ k * y} := by
  have K : IsAttractingFixedPoint (fun z : F => (1 + z) ^ p - 1) p := ⟨p0, p1, fun _ h => binom h p⟩
  have pp := norm_pos_iff.2 p0
  have e : ∀ (u : F) n, (fun z : F => (1 + z) ^ p - 1)^[n] (u - 1) = u ^ p ^ n - 1 := fun u n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, pow_succ, pow_mul]; simp
  let l := kg (fun z : F => (1 + z) ^ p - 1) p
  let L : UnitsNearOne p p0 p1 →* Multiplicative F := .mk' (fun u => .ofAdd (l (u.1.1 - 1))) fun u v => by
    refine (K.lin u.2 (b := 1) (w := u.1.1 * v.1.1 - 1) (u * v).2 v.2 fun n => ?_).trans (by rw [one_mul]; rfl)
    have := norm_mul_le_of_le (K.norm_iterate_le_pow_of_isAttractingFixedPoint u.2 n) (K.norm_iterate_le_pow_of_isAttractingFixedPoint v.2 n)
    simp only [e] at this ⊢
    rw [sq]; refine le_of_eq_of_le (congrArg norm ?_) this; ring
  refine ⟨L, fun _ => rfl, continuous_of_continuousAt_one _ ?_, fun y => ?_⟩
  · rw [ContinuousAt, map_one]
    exact squeeze_zero_norm (f := fun u : UnitsNearOne p p0 p1 => l (u.1.1 - 1)) (a := fun u : UnitsNearOne p p0 p1 => ‖u.1.1 - 1‖) (fun u => (K.norm u.2).le)
      (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have t : Tendsto (fun k : ℕ => ‖(p : F) ^ k * y‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one pp.le p1).mul_const ‖y‖
  have ev := t.eventually_lt_const pp
  refine mem_closure_of_tendsto (b := atTop) (f := fun k : ℕ => l (p ^ k * y) / p ^ k) ?_ (ev.mono fun k h => ?_)
  · rw [← tendsto_sub_nhds_zero_iff]
    refine squeeze_zero_norm' (a := fun k : ℕ => ‖(p : F) ^ k * y‖ * (‖y‖ / ‖(p : F)‖)) (ev.mono fun k h => ?_) (by simpa using t.mul_const (‖y‖ / ‖(p : F)‖))
    rw [div_sub' (pow_ne_zero k p0), norm_div, div_le_iff₀ (norm_pos_iff.2 (pow_ne_zero k p0))]
    exact (K.sub h).trans_eq (by rw [norm_mul]; ring)
  · have h' : ‖(p : F) ^ k * y + 1 - 1‖ < ‖(p : F)‖ := by rwa [add_sub_cancel_right]
    have n1 : ‖(p : F) ^ k * y + 1‖ = 1 := by
      simpa using norm_of_sub (x := (p : F) ^ k * y + 1) (y := 1) (by simpa using h'.trans p1)
    refine ⟨⟨.mk0 (p ^ k * y + 1) (norm_ne_zero_iff.1 (by simp [n1])), h'⟩, k, ?_⟩
    rw [mul_div_cancel₀ _ (pow_ne_zero k p0)]; exact congrArg l (add_sub_cancel_right _ _)

end

theorem map_padicLog₂ {F F' : Type} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [NormedField F'] [CompleteSpace F']
    [IsUltrametricDist F'] (p : ℕ) (p0 : (p : F) ≠ 0) (p1 : ‖(p : F)‖ < 1) (p0' : (p : F') ≠ 0) (p1' : ‖(p : F')‖ < 1)
    (g : F →+* F') (hg : Continuous g) {u : F} (hu : ‖u - 1‖ < ‖(p : F)‖) (hu' : ‖g u - 1‖ < ‖(p : F')‖) :
    g (lg p u) = lg p (g u) := by
  have K : IsAttractingFixedPoint (fun z : F => (1 + z) ^ p - 1) p := ⟨p0, p1, fun _ h => binom h p⟩
  have K' : IsAttractingFixedPoint (fun z : F' => (1 + z) ^ p - 1) p := ⟨p0', p1', fun _ h => binom h p⟩
  have sc : Function.Semiconj g (fun z : F => (1 + z) ^ p - 1) (fun z : F' => (1 + z) ^ p - 1) := fun z => by
    simp [map_sub, map_pow, map_add, map_one]
  refine tendsto_nhds_unique ((hg.tendsto _).comp (K.tend hu)) ((K'.tend hu').congr fun n => ?_)
  simp only [Function.comp, map_div₀, map_pow, map_natCast, map_sub, map_one, (sc.iterate_right n) (u - 1)]

end ArtinGaloisProofs.PadicHomomorphismExistence
