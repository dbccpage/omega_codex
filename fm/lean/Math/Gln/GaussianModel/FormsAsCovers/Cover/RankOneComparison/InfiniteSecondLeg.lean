import Gln.GaussianModel.FormsAsCovers.Cover.RankOneComparison.PositiveThetaProfile
import Gln.GaussianModel.FormsAsCovers.Examples.Equation
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.FlatAtFinitePlaces
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.GraphOrders

noncomputable section

namespace FormsAsCovers.Cover.Link
open Grand Grand.𝔸 Grand.Chain Real FormsAsCovers.Tube FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders NumberField MeasureTheory Filter
open FormsAsCovers.Graph.Base (IsBalanced HasProfile IsRadial)
open scoped SchwartzMap

variable {n : ℕ} [NeZero n] {c : Chain n} {F G : 𝓢(Euc (Fin n), ℝ)} {Θ ψ : ℝ → ℝ}

theorem green_moved (h : Turns c) (z : c.z = 0) (z' : c.mirror.z ≠ 0) (p : IsPair F G) (a : F 0 = 0) (b : G 0 = 0) (t : ℝ) :
    c.G (Test.cell (moved F t (.refl ..)) 0 1) = exp (n * log 2) * c.G (Test.cell (moved F (t + n * log 2) (.refl ..)) 0 1) := by
  have none (σ) : densityTime c σ = 0 := by_contra fun k => z' ((c.mirror_z_eq_zero (inTube_of_mem (densityTime_ne_zero.1 k).some_mem)).2 z)
  have zero {φ : Test (Fin n) ℝ} (a : ∀ x, real x = 0 → φ x = 0) (b : ∀ ξ ∈ perp c.core, Test.mirror φ ξ = 0) : c.G φ = 0 := by
    have m (t) : c.mass 1 t φ = 0 := (em (t ∈ c.times 1)).elim (fun T => integral_eq_zero_of_ae ((c.ae_mem_group 1 z t).mono fun x m =>
      a x (h.real_eq_zero z none (c.atomic_radius T) (c.group_of_mem T ▸ m)))) (c.mass_of_notMem 1 · φ)
    simp [c.G_eq (φ := φ) 1 0 (by simpa using b 0 (zero_mem _)), before, m, a, second_half_eq_zero b]
  obtain ⟨g, p, b⟩ : ∃ g, IsPair (moved F t (.refl ..)) g ∧ g 0 = 0 := ⟨_, p.moved t _, by simpa⟩
  have e (x) : moved F (t + n * log 2) (.refl ..) x = moved F t (.refl ..) ((2 : ℝ) • x) := by simp [add_div, exp_add, smul_smul, NeZero.ne, exp_log]
  replace a : moved F t (.refl ..) 0 = 0 := by simpa
  generalize moved F (t + n * log 2) _ = F' at e
  generalize moved F t _ = F at e p a
  have q := (p.dilate two_pos).congr (e · |>.symm) fun _ => rfl
  by_cases l : HasRealLine c.core
  · rw [zero (fun x o => by simp [Test.cell_apply, o, a]) fun ξ m => by simp [p.mirror_apply, h.perp_real l m, b],
      zero (fun x o => by simp [Test.cell_apply, o, e, a]) fun ξ m => by simp [q.mirror_apply, h.perp_real l m, b], mul_zero]
  have two : (2⁻¹ : ℚ) ≠ 0 := by simp
  have := zero (φ := Test.cell F 0 1 - (2 ^ n : ℝ) • Chain.shrink 2⁻¹ (Test.cell F' 0 1)) (fun x o => by simp [shrink_apply two, Test.cell_apply, o, e, a]) fun ξ m => by
    simp only [map_sub, Test.mirror.map_smul, mirror_shrink two, inv_inv, Test.sub_apply, Test.smul_apply, shrink_apply two_ne_zero, p.mirror_apply,
      q.mirror_apply, real_two]
    by_cases o : finite ξ ∈ 𝔸.lattice (Fin n) 1 <;> simp only [h.double l m, o] <;> simp
  simp only [map_sub, map_smul, c.G_shrink two, q.integral_cell, cell_zero, e, smul_zero, a, b, sub_eq_zero] at this
  simpa [exp_nat_mul, exp_log] using this

omit [NeZero n] in
theorem cell_add (F G : 𝓢(Euc (Fin n), ℝ)) : Test.cell (F + G) 0 1 = Test.cell F 0 1 + Test.cell G 0 1 := by
  ext x; simp [Test.cell_apply]; split <;> simp

omit [NeZero n] in
theorem cell_smul (r : ℝ) (F : 𝓢(Euc (Fin n), ℝ)) : Test.cell (r • F) 0 1 = r • Test.cell F 0 1 := by
  ext x; simp [Test.cell_apply]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n]

omit [NeZero n] in
theorem band_eq_zero_of_not_isFinite (f : c.IsFixed) (no : ¬IsFinite c) (ψ) : band c ψ = 0 := by simp [band, fun σ => not_not.1 (mt (isFinite_of_graph (σ := σ) f) no)]

variable [IsGauss (Fld n)]

theorem thetaUnit_nonpos (f : c.IsFixed) (z : c.z = 0) (no : ¬IsFinite c) (j : ℕ) : c.val (thetaUnit n (j * (n * log 2))) ≤ 0 := by
  have p : IsPair (seedMap n) (seedMap n) := by simpa using isPair_seed
  have e (t) : c.val (thetaUnit n t) = (square c).G (Test.cell (moved (seedMap n) t (.refl ..)) 0 1) := by
    simp [thetaUnit, IsPair.exponent, square, smul_G, (p.moved t _).integral_cell]
  induction j with
  | zero => simpa using Graph.thetaUnit_nonpos f (.inl z) no
  | succ j ih =>
    rw [e, green_moved (turns f) (by simpa) (by simpa [IsFinite, z] using no) p (by simp) (by simp)] at ih
    rw [e, Nat.cast_succ, add_one_mul]; exact nonpos_of_mul_nonpos_right ih (exp_pos _)

theorem exists_ripple (k : IsBalanced F G) (e : ∀ σ O, theta F σ O = Θ σ) (r : ℝ) : ∃ φ : Exponent n, HasProfile φ (ripple (n * log 2) Θ r) ∧
    ∀ c : Chain n, c.IsFixed → c.z = 0 → c.val φ = band c (ripple (n * log 2) Θ r) := by
  obtain ⟨R, det, sq, turns⟩ := GraphEquationExamples.exists_square' n
  have one : absDet (ratGL (coords n).mat * Chain.join R 1) = 1 := by rw [map_mul, absDet_rationalGL, one_mul, Chain.join, absDet_joinGL _ ⟨1, rfl⟩, det]
  have mixed {c : Chain n} (h z z') := green_moved (c := c) h z z' k.pair k.zero k.zero'
  generalize n * log 2 = ℓ at mixed
  let M (t) := moved F t (.refl ..)
  let A := exp ℓ • M (r + ℓ + ℓ) + M r + (-(1 + exp ℓ)) • M (r + ℓ)
  have m (t) := k.pair.moved t (.refl ..)
  have p : IsPair A _ := (((m (r + ℓ + ℓ)).mul (exp ℓ)).add (m r)).add ((m (r + ℓ)).mul (-(1 + exp ℓ)))
  obtain ⟨B, eq⟩ := p.symm.schwartz
  have radial {f : Euc (Fin n) → ℝ} (h : IsRadial f) {x y} (e : ‖x‖ = ‖y‖) (s : ℝ) : f (s • x) = f (s • y) := h _ _ (by simp [norm_smul, e])
  have id (x : Euc (Fin n)) : (LinearIsometryEquiv.refl ℝ _).symm x = x := rfl
  have bal : IsBalanced A B := ⟨eq ▸ p, fun x y e => by simp [A, M, id, radial k.radial e], fun x y e => by simp [eq, id, radial k.radial' e],
    by simp [A, M, k.zero], by simp [eq, k.zero']⟩
  have prof (σ O) : theta A σ O = ripple ℓ Θ r σ := by
    have s (t) : HasSum (fun v => M t (node σ O v)) (Θ (σ - t)) := (((m t).dilate (exp_pos (-σ / n))).turn O).summable.hasSum_iff.2 ((theta_moved ..).trans (e ..))
    exact ((((s _).mul_left _).add (s _)).add ((s _).mul_left _)).tsum_eq
  let χ : Exponent n := ⟨Test.cell A 0 1, by simpa [Test.cell_apply] using bal.zero, bal.pair.integral_cell.trans bal.zero'⟩
  refine ⟨(ratGL (coords n).mat * Chain.join R 1) • χ, ⟨_, A, B, sq, bal, rfl, fun σ => by rw [one, log_one, add_zero, prof]⟩, fun c fix z => ?_⟩
  have view : (Chain.join R 1)⁻¹ • view c 1 = (ratGL (coords n).mat * Chain.join R 1)⁻¹ • c := by simp only [view, smul_smul]; congr 1; group
  have dw (σ) : densityTime ((Chain.join R 1)⁻¹ • Tube.view c 1) σ = graph c σ := by rw [← densityTime_join R 1, smul_inv_smul, det, log_one, sub_zero]; rfl
  obtain ⟨a, b⟩ := turns c fix
  rw [view] at a b dw
  generalize ratGL (coords n).mat * Chain.join R 1 = g at a b dw one
  have z' : (g⁻¹ • c).mirror.z = c.mirror.z := by rw [smul_mirror (by simpa), smul_z]
  rw [← inv_inv g, ← Chain.smul_val]
  by_cases fin : IsFinite c
  · exact ((a.hasSum b ⟨(smul_z ..).trans z, z'.trans fin.2⟩ bal.pair bal.zero bal.zero').congr_fun fun σ => by rw [dw, prof]).tsum_eq.symm
  have := mixed a ((smul_z ..).trans z) fun h => fin ⟨z, z' ▸ h⟩
  rw [band_eq_zero_of_not_isFinite fix fin]
  change (g⁻¹ • c).G (Test.cell A 0 1) = 0
  simp only [A, M, cell_add, cell_smul, map_add, map_smul, smul_eq_mul, this r, this (r + ℓ)]; ring

theorem summable_exp (f : c.IsFixed) {a : ℝ} (lo : 0 < a) (hi : a < 1) : Summable fun σ => graph c σ * exp (a * σ) := by
  by_cases! z : ∀ σ, graph c σ = 0
  · simp [z]
  obtain ⟨σ, z⟩ := z
  obtain ⟨-, k⟩ | ⟨v, p, q⟩ := (graph_cases f z).symm
  · exact (hasSum_single σ fun s n => by rw [k s n, zero_mul]).summable
  obtain ⟨⟨s, e⟩, -, k⟩ := isProgression f p q
  have L := step_pos (v := v)
  have A := mul_pos p L
  generalize c.zFin v * step v = x at k A; generalize c.fieldMirror.zFin v * step v = y at k
  have inj : Function.Injective fun j : ℤ => s + j * step v := fun _ _ => by simp [L.ne']
  have ev : ∀ᶠ σ in cofinite, graph c σ ≤ min x (exp (-σ) * y) := Set.Subsingleton.finite fun p P q Q => by
    have P := k (not_le.1 P); have Q := k (not_le.1 Q)
    simpa using mul_right_cancel₀ (right_ne_zero_of_mul (P.trans_ne A.ne')) (P.trans Q.symm)
  have geo {b} (p : 0 < b) : Summable fun j : ℕ => exp (j * -(step v * b)) := summable_exp_nat_mul_iff.2 (neg_neg_of_pos (mul_pos L p))
  have ev := inj.tendsto_cofinite.eventually ev
  refine (inj.summable_iff fun σ n => mul_eq_zero_of_left (by_contra fun z => n (((e σ).1 z).imp fun _ => Eq.symm)) _).1 (.of_nat_of_neg
    (((geo (sub_pos.2 hi)).mul_left (y * exp ((a - 1) * s))).of_norm_bounded_eventually ((Nat.cast_injective.tendsto_cofinite.eventually ev).mono fun j h => ?_))
    (((geo lo).mul_left (x * exp (a * s))).of_norm_bounded_eventually (((neg_injective.comp Nat.cast_injective).tendsto_cofinite.eventually ev).mono fun j h => ?_)))
  all_goals simp only [Function.comp_apply, norm_mul, norm_eq_abs, abs_of_nonneg (graph_nonneg ..), abs_exp, le_min_iff] at h ⊢
  · grw [h.2, mul_comm (exp _) y, mul_assoc, mul_assoc, ← exp_add, ← exp_add]; push_cast; ring_nf; rfl
  · grw [h.1, mul_assoc, ← exp_add]; push_cast; ring_nf; rfl

end FormsAsCovers.Cover.Link
