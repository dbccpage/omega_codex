import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.Expansion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.Model
open MvPowerSeries MumfordTateTateForms.LG Family

variable {K₀ : IntermediateField ℚ ℂ} {n g p : ℕ} [Fact p.Prime] {J : Type} {Φ : Raw K₀ n g}
  {ι : ℂ →+* ℂ_[p]} {r : Option (Fin g) → Φ.ι → IntegersAwayFrom₂ K₀ Φ.b} {y : Fin n → ℂ} {Z : LevelRing.Lin n g}

section value
variable {σ τ : Type} [Fintype σ] [Fintype τ] {x : σ → ℂ_[p]} {f h : MvPowerSeries σ ℂ_[p]}
  {a b : ℂ_[p]}

structure HasValue (x : σ → ℂ_[p]) (f : MvPowerSeries σ ℂ_[p]) (a : ℂ_[p]) : Prop where
  norm_lt : ‖x‖ < 1
  integral : BoundedBy 1 f
  evalAt_eq : evalAt x f = a

theorem hasValue (hx : ‖x‖ < 1) (hf : BoundedBy 1 f) : HasValue x f (evalAt x f) := ⟨hx, hf, rfl⟩

theorem hasValue_C (hx : ‖x‖ < 1) (ha : ‖a‖ ≤ 1) : HasValue x (C a) a :=
  ⟨hx, hasCoeffsIn_C (R := unitBall _) ha, evalAt_C a⟩

theorem hasValue_X (hx : ‖x‖ < 1) (i : σ) : HasValue x (X i) (x i) :=
  ⟨hx, hasCoeffsIn_X (R := unitBall _) i, evalAt_X i⟩

namespace HasValue

theorem unique (hf : HasValue x f a) (hh : HasValue x h b) (e : f = h) : a = b := by
  rw [← hf.3, e, hh.3]

theorem sub (hf : HasValue x f a) (hh : HasValue x h b) : HasValue x (f - h) (a - b) :=
  ⟨hf.1, hf.2.sub hh.2, by rw [evalAt_sub hf.2.isConvergent hh.2.isConvergent hf.1, hf.3, hh.3]⟩

theorem mul (hf : HasValue x f a) (hh : HasValue x h b) : HasValue x (f * h) (a * b) :=
  ⟨hf.1, by simpa using hf.2.mul hh.2, by
    rw [evalAt_mul hf.2.isConvergent hh.2.isConvergent hf.1, hf.3, hh.3]⟩

theorem sum [Fintype J] (hx : ‖x‖ < 1) {f : J → MvPowerSeries σ ℂ_[p]} {a : J → ℂ_[p]}
    (hf : ∀ j, HasValue x (f j) (a j)) : HasValue x (∑ j, f j) (∑ j, a j) :=
  ⟨hx, (coeffsIn σ (unitBall _)).sum_mem fun j _ => (hf j).2, by
    rw [evalAt_sum _ (fun j => (hf j).2.isConvergent) hx]
    exact Finset.sum_congr rfl fun j _ => (hf j).3⟩

protected theorem subst (hf : HasValue x f a) {w : τ → ℂ_[p]} (hw : ‖w‖ < 1)
    {F : σ → MvPowerSeries τ ℂ_[p]} (h0 : ∀ i, constantCoeff (F i) = 0)
    (hF : ∀ i, HasValue w (F i) (x i)) : HasValue w (subst F f) a :=
  ⟨hw, hf.2.subst h0 fun i => (hF i).2, by
    rw [evalAt_subst hf.2.isConvergent h0 (fun i => (hF i).2) hw, funext fun i => (hF i).3, hf.3]⟩

theorem norm_sub_lt (hf : HasValue x f a) : ‖a - constantCoeff f‖ < 1 := by
  have := hf.2.norm_evalAt_sub_le hf.1 (b := 0) (by simp)
  rw [hf.3, evalAt_origin, sub_zero, one_mul] at this
  exact this.trans_lt hf.1

end HasValue
end value

theorem norm_formalPoint_lt (G : IsGoodFibre Φ ι r y Z) {u} (hu : IsFormal Φ ι r y u) :
    ‖formalPoint Φ ι r y u‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by
  rw [formalPoint, ← show _ = parameter Φ r y a u from
    sum_mul_ratio_sub G.parameters G.integral.mem hu.1 (some a), map_sum]
  refine Finset.sum_induction _ (‖·‖ < 1)
    (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)) (by simp)
    fun i _ => ?_
  rw [map_mul]
  exact (norm_mul_le_right (G.norm_const_le_one _) _).trans_lt (hu.2 i)

namespace IsCoordinates
variable {U : Φ.ι → MvPowerSeries (Fin g) ℂ_[p]} (H : IsCoordinates Φ ι r y Z U) {x : Fin g → ℂ_[p]}
  {u v : Fin g → ℂ}
include H

theorem hasValue_ratio (hu : IsFormal Φ ι r y u) (i) :
    HasValue (formalPoint Φ ι r y u) (U i) (ι (ratio Φ r y i u)) := by
  have G := H.good
  have hx := norm_formalPoint_lt G hu
  obtain ⟨E, hE⟩ := exists_isQuadrics G.fam.choose_spec.2 G.parameters
  have c (f : Φ.Reg) := hasValue_C hx (G.norm_le_one f.2)
  have w (i) := hasValue hx (H.boundedBy i)
  have v (i) := (w i).sub (c (E.origin i))
  have s : E.Solves (ι.comp (regularValue Φ y)) (formalPoint Φ ι r y u)
      fun i => evalAt (formalPoint Φ ι r y u) (U i) := fun i =>
    (v i).unique ((HasValue.sum hx fun a => (c (E.linear i a)).mul (hasValue_X hx a)).sub
      (.sum hx fun s => (c (E.quadratic i s)).mul ((v s.1).mul (v s.2)))) (H.solves hE i)
  have o := hE.origin_eq y G.integral.mem
  exact ⟨hx, H.boundedBy i, congrFun (s.eq_of_norm_lt_one ((hE.solves y G.integral.mem u hu.1).map ι)
    (fun f => G.norm_le_one f.2) (fun i => by simpa [o, H.constantCoeff_eq] using (w i).norm_sub_lt)
    fun i => by simpa [o] using hu.2 i) i⟩

theorem form_mul (hx : ‖x‖ < 1) {c k : ℂ_[p]} (e : ∀ i, ι (Φ.θ i y u) * c = evalAt x (U i) * k) (j) :
    ι (form Φ r y j u) * c = j.elim 1 x * k := by
  have s := HasValue.sum hx fun i =>
    (hasValue_C hx (H.good.norm_const_le_one (r j i))).mul (hasValue hx (H.boundedBy i))
  simp only [← smul_eq_C_mul] at s
  have : ∑ i, ι (r j i) * evalAt x (U i) = j.elim 1 x := by
    cases j
    · exact s.unique (hasValue_C hx norm_one.le) H.sum_none
    · exact s.unique (hasValue_X hx _) (H.sum_some _)
  simp only [← this, form, map_sum, map_mul, Finset.sum_mul, mul_assoc, e]

theorem isFormal_of_mul_eq (hx : ‖x‖ < 1) {c k : ℂ_[p]} (hk : k ≠ 0)
    (e : ∀ i, ι (Φ.θ i y u) * c = evalAt x (U i) * k) :
    IsFormal Φ ι r y u ∧ formalPoint Φ ι r y u = x := by
  obtain rfl : ι (form Φ r y none u) * c = k := by simpa using H.form_mul hx e none
  obtain ⟨h0, hc⟩ := mul_ne_zero_iff.1 hk
  have key {t w} (e : ι t * c = w * (ι (form Φ r y none u) * c)) : ι (t / form Φ r y none u) = w := by
    rwa [map_div₀, div_eq_iff h0, ← mul_left_inj' hc, mul_assoc]
  refine ⟨⟨(map_ne_zero ι).1 h0, fun i => ?_⟩, funext fun a => key (H.form_mul hx e (some a))⟩
  rw [map_sub, ratio, key (e i), ← H.constantCoeff_eq]
  exact (hasValue hx (H.boundedBy i)).norm_sub_lt

theorem add {F : ThetaLaw ℂ_[p] g} (hF : F.IsOver (unitBall _))
    (hadd : ∀ i j, ∃ c : Φ.ι × Φ.ι × Φ.ι × Φ.ι → Φ.Reg,
      Φ.θ i y (u + v) * Φ.θ j y (u - v) =
        ∑ s, (c s).1 y * (Φ.θ s.1 y u * Φ.θ s.2.1 y u * (Φ.θ s.2.2.1 y v * Φ.θ s.2.2.2 y v)) ∧
      subst F.add (U i) * subst F.sub (U j) * F.parallelogram = ∑ s, C (ι ((c s).1 y)) *
        (left (U s.1) * left (U s.2.1) * (right (U s.2.2.1) * right (U s.2.2.2))))
    (hu : IsFormal Φ ι r y u) (hv : IsFormal Φ ι r y v) :
    letI x := Sum.elim (formalPoint Φ ι r y u) (formalPoint Φ ι r y v)
    letI ϑ := ι ∘ form Φ r y none
    IsFormal Φ ι r y (u + v) ∧ IsFormal Φ ι r y (u - v) ∧
      (∀ a, formalPoint Φ ι r y (u + v) a = evalAt x (F.add a)) ∧
      ϑ (u + v) * ϑ (u - v) = ϑ u ^ 2 * ϑ v ^ 2 * evalAt x F.parallelogram := by
  set x := Sum.elim (formalPoint Φ ι r y u) (formalPoint Φ ι r y v)
  have hx : ‖x‖ < 1 := (pi_norm_lt_iff one_pos).2 <| Sum.forall.2
    ⟨(pi_norm_lt_iff one_pos).1 (norm_formalPoint_lt H.good hu),
      (pi_norm_lt_iff one_pos).1 (norm_formalPoint_lt H.good hv)⟩
  have vA (a) := hasValue hx (hF.add_mem a)
  have vB (a) := hasValue hx (hF.sub_mem a)
  have vD := hasValue hx hF.parallelogram_mem
  have hA : ‖fun a => evalAt x (F.add a)‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by
    simpa [hF.constantCoeff_add] using (vA a).norm_sub_lt
  have hB : ‖fun a => evalAt x (F.sub a)‖ < 1 := (pi_norm_lt_iff one_pos).2 fun a => by
    simpa [hF.constantCoeff_sub] using (vB a).norm_sub_lt
  have hD : evalAt x F.parallelogram ≠ 0 := fun e => by
    simpa [e, hF.constantCoeff_parallelogram] using vD.norm_sub_lt
  have u0 := (map_ne_zero ι).2 hu.1
  have v0 := (map_ne_zero ι).2 hv.1
  let k := ι (form Φ r y none u) ^ 2 * ι (form Φ r y none v) ^ 2 * evalAt x F.parallelogram
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) hD
  have key (i j) : ι (Φ.θ i y (u + v)) * ι (Φ.θ j y (u - v)) =
      evalAt (fun a => evalAt x (F.add a)) (U i) * (evalAt (fun a => evalAt x (F.sub a)) (U j) * k) := by
    obtain ⟨c, e, e'⟩ := hadd i j
    have l (i) := (H.hasValue_ratio hu i).subst hx (fun _ => constantCoeff_X _)
      fun a => hasValue_X hx (.inl a)
    have m (i) := (H.hasValue_ratio hv i).subst hx (fun _ => constantCoeff_X _)
      fun a => hasValue_X hx (.inr a)
    have := ((((hasValue hA (H.boundedBy i)).subst hx hF.constantCoeff_add vA).mul
      ((hasValue hB (H.boundedBy j)).subst hx hF.constantCoeff_sub vB)).mul vD).unique
      (.sum hx fun s => (hasValue_C hx (H.good.norm_le_one (c s).2)).mul
        (((l s.1).mul (l s.2.1)).mul ((m s.2.2.1).mul (m s.2.2.2)))) e'
    rw [← mul_assoc, mul_left_comm, this, ← map_mul, e, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ratio, map_mul, map_div₀]
    field_simp
  have eB (j) : ι (Φ.θ j y (u - v)) * ι (form Φ r y none (u + v)) = _ :=
    (mul_comm _ _).trans ((H.form_mul hA (key · j) none).trans (one_mul _))
  have eA (i) : ι (Φ.θ i y (u + v)) * ι (form Φ r y none (u - v)) = _ :=
    (mul_comm _ _).trans ((H.form_mul hB
      (fun j => (mul_comm _ _).trans ((key i j).trans (mul_left_comm _ _ _))) none).trans (one_mul _))
  have s := H.isFormal_of_mul_eq hA hk eA
  exact ⟨s.1, (H.isFormal_of_mul_eq hB hk eB).1, congrFun s.2, (H.form_mul hA eA none).trans (one_mul _)⟩

end IsCoordinates
end MainClauses.AnabelianReciprocity.ProP.Comparison.Model
