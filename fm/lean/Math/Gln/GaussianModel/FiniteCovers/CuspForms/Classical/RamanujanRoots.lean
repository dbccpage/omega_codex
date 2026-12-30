import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.UpperHalfPlane
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.HeckeOperator

noncomputable section
namespace FiniteCoverTheory.Rational
open Filter Topology CongruenceSubgroup Statement Function
open UpperHalfPlane hiding I
open ModularForm (eta)
open Automorphic.Example (exists_pairing row column)
open scoped MatrixGroups ModularForm
variable {k : ℤ} {F G : ℂ → ℂ} {g : Mat} {z : ℂ} {M p : ℕ}

structure Nice (k : ℤ) (F : ℂ → ℂ) : Prop where
  analytic {z : ℂ} : 0 < z.im → AnalyticAt ℂ F z
  bounded : ∃ C, ∀ z : ℂ, 0 < z.im → ‖F z‖ * √z.im ^ k ≤ C

namespace Nice

protected theorem turn (h : Nice k F) (p : 0 < g.det) : Nice k (turn k F g) :=
  ⟨analyticAt_turn h.1 p, h.2.imp fun _ b _ y => (norm_turn p).trans_le (b _ (act_pos p y))⟩

theorem sum {ι : Type} [Fintype ι] {F : ι → ℂ → ℂ} (h : ∀ i, Nice k (F i)) : Nice k fun z => ∑ i, F i z := by
  choose C b using fun i => (h i).2
  refine ⟨fun y => Finset.analyticAt_fun_sum _ fun i _ => (h i).1 y, ∑ i, C i, fun z y => ?_⟩
  grw [norm_sum_le, Finset.sum_mul]; exact Finset.sum_le_sum fun i _ => b i z y

theorem pow (h : Nice k F) (M : ℕ) : Nice (k * M) (F · ^ M) := by
  obtain ⟨C, b⟩ := h.2
  refine ⟨fun y => (h.1 y).pow M, C ^ M, fun z y => ?_⟩
  rw [norm_pow, zpow_mul, zpow_natCast, ← mul_pow]; gcongr; exact b z y

theorem scale (h : Nice k F) (M : ℕ) [NeZero M] : Nice k fun z => F (M * z) := by
  have m := NeZero.pos M
  have i {z : ℂ} (y : 0 < z.im) : 0 < (M * z).im := by simp [y, m]
  obtain ⟨C, b⟩ := h.2
  refine ⟨fun y => (h.1 (i y)).comp (by fun_prop), C / √M ^ k, fun z y => (le_div_iff₀ (by positivity)).2 (.trans (le_of_eq ?_) (b _ (i y)))⟩
  simp [mul_zpow]; ring

theorem exists_cuspForm (h : Nice k F) (p : 0 < k) (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (e : ∀ g ∈ Γ, ∃ γ : SL(2, ℤ), γ.mapGL ℝ = g ∧ ∀ z : ℍ, turn k F (toReal γ) z = F z) : ∃ f : CuspForm Γ k, ∀ z, f z = F z := by
  refine ⟨⟨⟨(F ·), fun g m => ?_⟩, fun z => (h.1 z.2).differentiableAt.mdifferentiableAt.comp z (mdifferentiable_coe z), fun c => ?_⟩, fun _ => rfl⟩
  · obtain ⟨γ, rfl, e⟩ := e g m
    exact funext fun z => (turn_slash γ z).symm.trans (e z)
  refine (OnePoint.isZeroAt_iff_forall_SL2Z ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ).1 c)).2 fun γ _ => ?_
  obtain ⟨C, b⟩ := (h.turn (g := toReal γ) (by simp)).2
  refine squeeze_zero_norm (a := fun z : ℍ => C / √z.im ^ k) (fun z => ?_)
    (((tendsto_zpow_atTop_atTop p).comp (Real.tendsto_sqrt_atTop.comp tendsto_comap)).const_div_atTop C)
  have := z.im_pos
  exact (le_div_iff₀ (by positivity)).2 (turn_slash γ z ▸ b z z.2 :)

end Nice

theorem exists_mul_of_pow [NeZero M] {c : ℂ} (a : Nice k F) (b : Nice k G) (n : ∀ z : ℍ, F z ≠ 0) (e : ∀ z : ℍ, G z ^ M = c * F z ^ M) :
    ∃ c, ∀ z : ℍ, G z = c * F z := by
  have cont {F} (a : Nice k F) : Continuous fun z : ℍ => F z := continuous_iff_continuousAt.2 fun z => (a.1 z.2).continuousAt.comp continuous_coe.continuousAt
  refine ⟨_, fun z => (div_eq_iff (n z)).1 (isPreconnected_univ.constant_of_mapsTo (y := UpperHalfPlane.I)
    (Polynomial.nthRootsFinset M c).finite_toSet.isDiscrete ((cont b).div (cont a) n).continuousOn (fun w _ => ?_) trivial trivial)⟩
  simp [Polynomial.mem_nthRootsFinset (NeZero.pos M), div_pow, e, n]

abbrev reduce (M : ℕ) : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod M) := (Int.castRingHom _).mapMatrix

theorem det_reduce (γ : SL(2, ℤ)) : (reduce M γ).det = 1 := by rw [← RingHom.map_det, γ.2, map_one]

theorem exists_perm (p : ℕ) [Fact p.Prime] (γ : SL(2, ℤ)) :
    ∃ e : Option (ZMod p) → Option (ZMod p), Bijective e ∧ ∀ y, ∃ s : SL(2, ℤ), coset (e y) * γ = s * coset y := by
  obtain ⟨e, i, z⟩ := exists_pairing (M := reduce p γ) (by rw [det_reduce]; simp)
  refine ⟨e ∘ Option.map Neg.neg, (i.comp (Option.map_injective neg_injective)).bijective_of_finite, fun y => ?_⟩
  have a (x : Option (ZMod p)) : row x = reduce p (coset x) := by cases x <;> simp [← Matrix.ext_iff, row, coset]
  have b : column (y.map Neg.neg) = reduce p (coset y).adjugate := by cases y <;> simp [← Matrix.ext_iff, column, coset]
  replace z := z (y.map Neg.neg)
  rw [a, b, ← map_mul, ← map_mul] at z
  choose s q using fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (Matrix.ext_iff.2 z i j)
  have n : (p : ℤ) ≠ 0 := NeZero.ne _
  have r : coset (e (y.map Neg.neg)) * γ.1 = .of s * coset y := smul_right_injective _ n (by
    have : coset (e (y.map Neg.neg)) * γ.1 * (coset y).adjugate = (p : ℤ) • Matrix.of s := Matrix.ext q
    beta_reduce; rw [← smul_mul_assoc _ (Matrix.of s), ← this, mul_assoc _ _ (coset y), Matrix.adjugate_mul, det_coset, mul_smul_one])
  exact ⟨⟨.of s, mul_right_cancel₀ n (by simpa using congrArg Matrix.det r.symm)⟩, r⟩

structure IsRoot (k : ℤ) (F : ℂ → ℂ) (χ : DirichletCharacter ℂ M) (ψ : Matrix (Fin 2) (Fin 2) (ZMod M) → ℂ) : Prop where
  weight : k * M = 12
  analytic {z : ℂ} : 0 < z.im → AnalyticAt ℂ F z
  power (z : ℂ) : F z ^ M = eta z ^ 24
  modular (γ : SL(2, ℤ)) {z : ℂ} : 0 < z.im → turn k F (toReal γ) z = ψ (reduce M γ) * F z
  order (A) : ψ A ^ M = 1
  diagonal {A} : A 0 1 = 0 → A 1 0 = 0 → A.det = 1 → ψ A = χ (A 1 1)

namespace IsRoot
variable {χ : DirichletCharacter ℂ M} {ψ} (h : IsRoot k F χ ψ)
include h

theorem left (γ : SL(2, ℤ)) {A : Matrix _ _ ℤ} (p : 0 < A.det) (y : 0 < z.im) :
    turn k F (toReal (γ.1 * A)) z = ψ (reduce M γ) * turn k F (toReal A) z := by
  replace p : 0 < (toReal A).det := by simpa
  rw [map_mul, turn_mul p y, turn, h.modular γ (act_pos p y), mul_assoc]; rfl

variable [NeZero M]

theorem ne_zero (y : 0 < z.im) : F z ≠ 0 := ne_zero_pow (NeZero.ne M) (h.power z ▸ pow_ne_zero _ (ModularForm.eta_ne_zero y))

theorem nice : Nice k F := by
  obtain ⟨C, b⟩ := cusp_bounded CuspForm.discriminant
  refine ⟨h.analytic, max 1 C, fun z y => le_max_iff.2 ((le_total ..).imp_right fun l => (le_self_pow₀ l (NeZero.ne M)).trans ?_)⟩
  rw [mul_pow, ← norm_pow, h.power, ← zpow_natCast (_ ^ k), ← zpow_mul, h.weight]; exact b ⟨z, y⟩

variable [Fact p.Prime]

theorem eigen {δ : Option (ZMod p) → Matrix _ _ ℤ} (m : Equiv.Perm (Option (ZMod p))) (r : ∀ x, ∃ t : SL(2, ℤ), δ x = t.1 * coset (m x))
    {D} (u : IsUnit D) (d : ∀ x, reduce M (δ x) = D) : ∃ c, ∀ z : ℍ, ∑ x, turn k F (toReal (δ x)) z = c * F z := by
  choose t r using r
  have pos (x) : 0 < (δ x).det := by simp [r, NeZero.pos p]
  have n := Nice.sum fun x => h.nice.turn (g := toReal (δ x)) (by simpa using pos x)
  obtain ⟨f, e⟩ := (h.weight ▸ n.pow M).exists_cuspForm (by simp) 𝒮ℒ (by
    rintro _ ⟨γ, rfl⟩
    refine ⟨γ, rfl, fun z => ?_⟩
    obtain ⟨e, b, s⟩ := exists_perm p γ
    have (y : Option (ZMod p)) : ∃ s : SL(2, ℤ), δ (m.symm (e (m y))) * γ.1 = s.1 * δ y := (s (m y)).elim fun s q => ⟨t (m.symm (e (m y))) * s * (t y)⁻¹, by
      rw [r, m.apply_symm_apply, mul_assoc, q, r y, ← mul_assoc _ (t y).1, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_right, ← mul_assoc]; rfl⟩
    choose s q using this
    have same (y) : reduce M (s y) * D = D * reduce M γ := by simpa only [map_mul, d] using congrArg (reduce M) (q y).symm
    have : turn k (fun z => ∑ x, turn k F (toReal (δ x)) z) (toReal γ) z = ψ (reduce M (s none)) * ∑ x, turn k F (toReal (δ x)) z := by
      rw [turn, Finset.sum_mul, Finset.mul_sum, ← (m.symm.bijective.comp (b.comp m.bijective)).sum_comp]
      refine Fintype.sum_congr _ _ fun y => (turn_mul (by simp) z.2).symm.trans ?_
      rw [← map_mul, comp, comp, q, h.left _ (pos y) z.2, u.mul_right_cancel ((same y).trans (same none).symm)]
    rw [turn, ← h.weight, zpow_mul, zpow_natCast, ← mul_pow]
    exact (congrArg (· ^ M) this).trans (by rw [mul_pow, h.order, one_mul]))
  obtain ⟨c, rfl⟩ := f.exists_smul_discriminant_of_weight_eq_twelve
  exact exists_mul_of_pow (c := c) h.nice n (h.ne_zero ·.2) fun z => (e z).symm.trans (h.power z ▸ rfl)

theorem hecke (n : p.Coprime M) : ∃ c, ∀ z : ℍ,
    ∑ x : Option (ZMod p), x.elim (χ p) 1 * turn k (fun z => F (M * z)) (toReal (coset x)) z = c * F (M * z) := by
  obtain ⟨u, w, e⟩ := (n.mul_right n).isCoprime
  have o : (u * p : ZMod M) = 1 := by simpa using congrArg (Int.cast (R := ZMod M)) e
  obtain ⟨σ, s⟩ : ∃ σ : SL(2, ℤ), σ.1 = !![u, -w * M; M, p] := ⟨⟨_, by simpa [mul_assoc] using e⟩, rfl⟩
  let δ (x : Option (ZMod p)) : Matrix _ _ ℤ := x.elim (σ.1 * coset x) fun b => !![1, M * b.val; 0, p]
  obtain ⟨c, q⟩ := h.eigen (δ := δ) (ZMod.unitOfCoprime M n.symm).mulLeft.optionCongr (D := !![1, 0; 0, p])
    (by rintro (_ | b)
        · exact ⟨σ, rfl⟩
        · refine ⟨⟨!![1, M * b.val / p; 0, 1], by simp⟩, ?_⟩
          simp [δ, coset, ZMod.val_mul, Int.emod_add_ediv_mul, -ZMod.natCast_val])
    (by simpa [Matrix.isUnit_iff_isUnit_det] using IsUnit.of_mul_eq_one_right _ o) (by rintro (_ | b) <;> simp [← Matrix.ext_iff, δ, s, coset, o])
  refine ⟨c, fun z => ?_⟩
  have y : 0 < (M * z : ℂ).im := by simp [NeZero.pos M, z.im_pos]
  refine .trans (Fintype.sum_congr _ _ ?_) (q ⟨_, y⟩)
  rintro (_ | b)
  · refine .trans ?_ (h.left σ (by simp [NeZero.pos p]) y).symm
    rw [h.diagonal (by simp [s]) (by simp [s]) (det_reduce σ)]; simp [s, turn, act, den, coset, mul_left_comm (M : ℂ)]
  · simp [δ, turn, act, den, coset, ← mul_add, mul_div_assoc, -ZMod.natCast_val]

omit [Fact p.Prime] in
theorem exists_eigenform : ∃ (f : CuspForm (Gamma1 (M * M)) k) (a : ℕ → ℂ), (∀ z : ℍ, f z = F (M * z)) ∧
    IsHolomorphicEigenform (χ.changeLevel (dvd_mul_right M M)) f a := by
  have y (z : ℍ) : 0 < (M * z : ℂ).im := by simp [NeZero.pos M, z.im_pos]
  have modular (γ) (m : γ ∈ Gamma0 (M * M)) (z : ℍ) :
      turn k (fun z => F (M * z)) (toReal γ) z = χ.changeLevel (dvd_mul_right M M) (γ 1 1) * F (M * z) := by
    obtain ⟨c, e⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (Gamma0_mem.1 m)
    have d := γ.2
    rw [Matrix.det_fin_two, e] at d
    obtain ⟨σ, s⟩ : ∃ σ : SL(2, ℤ), σ.1 = !![γ 0 0, M * γ 0 1; M * c, γ 1 1] := ⟨⟨_, by simp at d ⊢; linear_combination d⟩, rfl⟩
    rw [χ.changeLevel_eq_cast_of_dvd' _ ⟨γ 0 0, -γ 0 1 * c, by linear_combination d⟩]
    refine .trans ?_ ((h.modular σ (y z)).trans ?_)
    · simp only [turn, det_toReal, σ.2, γ.2]; simp [act, den, s, e]; ring_nf
    · rw [h.diagonal (by simp [s]) (by simp [s]) (det_reduce σ)]; simp [s]
  obtain ⟨f, e⟩ := (h.nice.scale M).exists_cuspForm (pos_of_mul_pos_left (h.weight ▸ by simp) M.cast_nonneg) (Gamma1 (M * M)) (by
    rintro _ ⟨γ, m, rfl⟩
    exact ⟨γ, rfl, fun z => by rw [modular γ (Gamma1_in_Gamma0 _ m), ((Gamma1_mem ..).1 m).2.1, map_one, one_mul]⟩)
  suffices ∀ p : ℕ, p.Prime → ¬p ∣ M * M → ∃ c, ∀ z : ℍ, χ.changeLevel (dvd_mul_right M M) p * p ^ (k - 1) * f (ofComplex (p * z)) +
      (∑ b ∈ .range p, f (ofComplex ((z + b) / p))) / p = c * f z by
    choose! a k using this
    refine ⟨f, a, e, fun γ m z => ?_, fun o => h.ne_zero (y .I) ((e _).symm.trans (o ▸ rfl)), k⟩
    rw [e, e, mul_right_comm, ← modular γ m, turn_modular]
    exact (div_mul_cancel₀ _ (zpow_ne_zero _ (den_ne (g := toReal γ) (by simp) z.2))).symm
  intro p P n
  have := Fact.mk P
  rw [← P.coprime_iff_not_dvd] at n
  obtain ⟨c, q⟩ := h.hecke n.coprime_mul_left_right
  refine ⟨c * (√p : ℝ) ^ (k - 1) / √p, fun z => ?_⟩
  have r := root_ne p
  have l := χ.changeLevel_eq_cast_of_dvd' (dvd_mul_right M M) n.isCoprime
  have i (b : ℕ) : 0 < ((z + b) / p : ℂ).im := by simp [P.pos, z.im_pos]
  have j : 0 < (p * z : ℂ).im := by simp [P.pos, z.im_pos]
  rw [Int.cast_natCast, Int.cast_natCast] at l
  simp only [e, l, ofComplex_apply_of_im_pos (i _), ofComplex_apply_of_im_pos j]
  rw [div_mul_eq_mul_div, mul_right_comm c, ← q, sum_turn, div_mul_cancel₀ _ (zpow_ne_zero _ r), mul_div_cancel_left₀ _ r]

end FiniteCoverTheory.Rational.IsRoot
