import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.Functoriality.SmallRank.LFunctions.LandauSiegelZeros.GlobalStatement
import Gln.Functoriality.SmallRank.AutomorphicForms.SatoTate.PrimeNumberTheorems
open NumberField Filter Topology Polynomial
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CyclicBaseChange.E.S.TripleLFunctionLocal
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
section an
variable {f g : ℂ → ℂ}
theorem hol_mul (h : Hol f) (h' : Hol g) : Hol fun s => f s * g s := by
  refine ⟨h.1.mul h'.1, fun a b ha => ?_⟩
  obtain ⟨C, N, e⟩ := h.2 a b ha
  obtain ⟨C', N', e'⟩ := h'.2 a b ha
  refine ⟨C * C', N + N', fun s h1 h2 => ?_⟩
  rw [norm_mul, pow_add, mul_mul_mul_comm]
  exact mul_le_mul (e s h1 h2) (e' s h1 h2) (norm_nonneg _) ((norm_nonneg _).trans (e s h1 h2))
theorem hol_one : Hol fun _ => 1 := ⟨differentiableOn_const _, fun a b _ => ⟨1, 0, fun s _ _ => by simp⟩⟩
theorem hol_mprod {I : Type*} (t : Multiset I) {F : I → ℂ → ℂ} (e : ∀ i ∈ t, Hol (F i)) : Hol fun s => (t.map fun i => F i s).prod := by
  induction t using Multiset.induction_on with
  | empty => simpa using hol_one
  | cons a t ih => simpa using hol_mul (e a (by simp)) (ih fun i m => e i (by simp [m]))
theorem hol_prod {I : Type*} (t : Finset I) {F : I → ℂ → ℂ} (e : ∀ i ∈ t, Hol (F i)) : Hol fun s => ∏ i ∈ t, F i s := hol_mprod t.val e
theorem hol_ent (d : Differentiable ℂ f) (p : RankinSelbergTheory.Poly f) : Hol f := ⟨d.differentiableOn, fun a b _ => p a b⟩
theorem hol_conj (d : Differentiable ℂ f) (p : RankinSelbergTheory.Poly f) : Hol fun s => conj (f (conj s)) := by
  have dc : Differentiable ℂ fun s => conj (f (conj s)) := fun s => by
    simpa [Function.comp_def] using (d (conj s)).conj_conj
  refine hol_ent dc fun a b => ?_
  obtain ⟨C, N, e⟩ := p a b
  exact ⟨C, N, fun s h1 h2 => by simpa using e (conj s) (by simpa using h1) (by simpa using h2)⟩
theorem hol_inv {q : ℝ} (hq : 1 < q) {P : ℂ[X]} (p0 : P.eval 0 = 1) (h : ∀ s : ℂ, 0 < s.re → P.eval ((q : ℂ) ^ (-s)) ≠ 0) {z : ℂ}
    (hz : z.re = 0) : Hol fun s => (P.eval ((q : ℂ) ^ (-(s + z))))⁻¹ := by
  have q0 : (q : ℂ) ≠ 0 := by exact_mod_cast (by linarith : q ≠ 0)
  have nm : ∀ s : ℂ, ‖(q : ℂ) ^ (-s)‖ = q ^ (-s.re) := fun s => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
  refine ⟨DifferentiableOn.inv (Differentiable.differentiableOn
    (P.differentiable.comp (Differentiable.const_cpow (by fun_prop) (.inl q0)))) fun s hs => h _ (by simpa [hz] using hs), fun a b ha => ?_⟩
  have nz : ∀ X ∈ Metric.closedBall (0 : ℂ) (q ^ (-a)), P.eval X ≠ 0 := fun X hX => by
    by_cases e : X = 0
    · simp [e, p0]
    have l : Complex.log q ≠ 0 := by
      rw [← Complex.ofReal_log (by linarith)]; exact_mod_cast (Real.log_pos hq).ne'
    have e2 : (q : ℂ) ^ (-(-(Complex.log X / Complex.log q))) = X := by
      rw [neg_neg, Complex.cpow_def_of_ne_zero q0, mul_div_cancel₀ _ l, Complex.exp_log e]
    rw [mem_closedBall_zero_iff, ← e2, nm, Real.rpow_le_rpow_left_iff hq] at hX
    rw [← e2]
    exact h _ (by linarith)
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (q ^ (-a))).exists_bound_of_continuousOn
    (f := fun X => (P.eval X)⁻¹) (P.continuous.continuousOn.inv₀ nz)
  refine ⟨C, 0, fun s h1 _ => ?_⟩
  rw [pow_zero, mul_one]
  refine hC _ ?_
  rw [mem_closedBall_zero_iff, nm, Real.rpow_le_rpow_left_iff hq]
  simp [hz, h1]
theorem eq_at (e : MeromorphicEq f g) {s : ℂ} (c : ContinuousAt f s) (c' : ContinuousAt g s) : f s = g s :=
  tendsto_nhds_unique_of_eventuallyEq (c.tendsto.mono_left nhdsWithin_le_nhds) (c'.tendsto.mono_left nhdsWithin_le_nhds) (meromorphicEq_iff.1 e s)
theorem hol_at (h : Hol f) {s : ℂ} (hs : 0 < s.re) : ContinuousAt f s :=
  (h.1.differentiableAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)).continuousAt
theorem multipliable_inv_one_sub₂ {ι : Type} {c : ι → ℝ} {y : ι → ℂ} (sc : Summable c) (hc : ∀ v, c v ≤ 1 / 2) (h : ∀ v, ‖y v‖ ≤ c v) :
    Multipliable fun v => (1 - y v)⁻¹ := by
  have l : ∀ v, 1 / 2 ≤ ‖1 - y v‖ := fun v => by
    have := norm_sub_norm_le (1 : ℂ) (y v)
    rw [norm_one] at this
    linarith [h v, hc v]
  have e : (fun v => (1 - y v)⁻¹) = fun v => 1 + y v / (1 - y v) := funext fun v => by
    have : 1 - y v ≠ 0 := fun z => by have := l v; rw [z, norm_zero] at this; linarith
    field_simp
    ring
  rw [e]
  refine Complex.multipliable_one_add_of_summable (Summable.of_norm_bounded (sc.mul_left 2) fun v => ?_)
  rw [norm_div, div_le_iff₀ (by linarith [l v])]
  nlinarith [h v, l v, norm_nonneg (y v)]
theorem continuousAt_complexGammaFactor₃ (l : ℤ) {u s : ℂ} (hu : u.re = 0) (hs : s.re < 1) : ContinuousAt (gC l u) s := by
  have d : Continuous fun s => (Complex.Gammaℂ s)⁻¹ := by
    have : (fun s => (Complex.Gammaℂ s)⁻¹) = fun s => (Complex.Gammaℝ s)⁻¹ * (Complex.Gammaℝ (s + 1))⁻¹ := funext fun s => by
      rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one, mul_inv]
    rw [this]
    exact Complex.differentiable_Gammaℝ_inv.continuous.mul (Complex.differentiable_Gammaℝ_inv.continuous.comp (by fun_prop))
  have c : Continuous (RankinSelbergTheory.iC l) := d.comp (by fun_prop)
  refine ContinuousAt.div (f := fun s => Complex.I ^ l.natAbs * RankinSelbergTheory.iC l (s + u)) (g := fun s => RankinSelbergTheory.iC l (1 - s - u))
    (Continuous.continuousAt (by fun_prop)) (Continuous.continuousAt (by fun_prop)) ?_
  have p : 0 < (1 - s - u + (l.natAbs : ℂ) / 2).re := by
    have : (0 : ℝ) ≤ l.natAbs := Nat.cast_nonneg _
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hu, Complex.div_ofNat_re, Complex.natCast_re]
    linarith
  refine inv_ne_zero ?_
  rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos p) (Complex.Gammaℝ_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.one_re]; linarith))
end an
variable {k : Fld} [NumberField k]
open CyclicBaseChange.L (dF pt2)
theorem euler (I : AutomorphicTensorProduct.In) (S : Finset (AutomorphicTensorProduct.Pl k)) (a b : CF k) (ua : a.f.Unitary) (ub : b.f.Unitary)
    (hs : ∀ v ∉ S, (a.f.loc v).Sph ∧ (b.f.loc v).Sph) {z : AutomorphicTensorProduct.Pl k → ℂ} (hz : ∀ v, (z v).re = 0) {s : ℂ} (h3 : 3 < s.re) :
    Multipliable fun v : {v // v ∉ S} => (dF (pt2 a b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + z v.1))))⁻¹ := by
  obtain ⟨α, ha⟩ := BaseChangeAndInduction.SupportCharacterSeparation.exists_heckeMatrix_satake I.glob a.f a.2
  obtain ⟨β, hb⟩ := BaseChangeAndInduction.SupportCharacterSeparation.exists_heckeMatrix_satake I.glob b.f b.2
  have e : (fun v : {v // v ∉ S} => (dF (pt2 a b v.1) ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + z v.1))))⁻¹) =
      fun v => ∏ i, ∏ j, (1 - α v.1 i * β v.1 j * (SymplecticTransfer.qv v.1 : ℂ) ^ (-(s + z v.1)))⁻¹ := funext fun v => by
    rw [pt2, CyclicBaseChange.L.GlobalFunctionalEquation.isobaricSatake_singleton_eq_local, CyclicBaseChange.L.GlobalFunctionalEquation.isobaricSatake_singleton_eq_local, (ha _ (hs _ v.2).1).2, (hb _ (hs _ v.2).2).2, ← CyclicBaseChange.L.TraceIntegralityDifferent.eul_eq]
    simp only [RankinSelbergTheory.eul, Finset.prod_inv_distrib]
  rw [e]
  have sc : Summable fun v : AutomorphicTensorProduct.Pl k => SymplecticTransfer.qv v ^ (-2 : ℝ) :=
    summable_of_sum_le (fun v => Real.rpow_nonneg (SymplecticTransfer.residueCard_pos₃ v).le _) (CyclicBaseChange.L.zB k)
  refine multipliable_prod fun i _ => multipliable_prod fun j _ => multipliable_inv_one_sub₂ (sc.subtype _) (fun v => ?_) fun v => ?_
  · have q2 : (2 : ℝ) ≤ SymplecticTransfer.qv v.1 := by
      have : (1 : ℝ) < (Ideal.absNorm v.1.asIdeal : ℕ) := SymplecticTransfer.one_lt_residueCard₇ v.1
      have : 2 ≤ Ideal.absNorm v.1.asIdeal := by exact_mod_cast this
      show (2 : ℝ) ≤ (Ideal.absNorm v.1.asIdeal : ℕ)
      exact_mod_cast this
    show SymplecticTransfer.qv v.1 ^ (-2 : ℝ) ≤ 1 / 2
    rw [Real.rpow_neg (by linarith), Real.rpow_two, one_div]
    exact inv_anti₀ two_pos (by nlinarith)
  · have q1 := SymplecticTransfer.one_lt_residueCard₇ v.1
    have h1 := (((I.exp k _ a.f v.1 a.2 ua).1 (hs _ v.2).1).1 (α v.1 i) (by
      rw [(ha _ (hs _ v.2).1).2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i))).1
    have h2 := (((I.exp k _ b.f v.1 b.2 ub).1 (hs _ v.2).2).1 (β v.1 j) (by
      rw [(hb _ (hs _ v.2).2).2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))).1
    have h4 : ‖α v.1 i‖ * ‖β v.1 j‖ ≤ SymplecticTransfer.qv v.1 ^ (1 : ℝ) := by rw [Real.rpow_one]; nlinarith [sq_nonneg (‖α v.1 i‖ - ‖β v.1 j‖)]
    show _ ≤ SymplecticTransfer.qv v.1 ^ (-2 : ℝ)
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    refine (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg (by linarith) _)).trans ?_
    rw [← Real.rpow_add (by linarith), Real.rpow_le_rpow_left_iff q1]
    simp [hz]
    linarith
end CyclicBaseChange.E.S.TripleLFunctionLocal
