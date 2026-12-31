import Gln.GaussianModel.AllRanks.SmallDirections.IntegerCubes

noncomputable section

namespace Grand.Scalar
open Finset Filter NumberField

variable {n k : ℕ} {F E E' : Type} [Field F] [NumberField F]

theorem apply_eq_sum {G : Type} [AddCommGroup G] (α : (Fin n → ℤ) →+ G) (t) : α t = ∑ j, t j • α (Pi.single j 1) := by
  simpa only [map_sum, map_zsmul] using congrArg α (pi_eq_sum_univ' t)

theorem eventually_norm_le {G : Type} [NormedAddCommGroup G] (f : (Fin n → ℤ) →+ G) : ∀ᶠ B in atTop, ∀ t, ‖f t‖ ≤ B * ‖t‖ := by
  filter_upwards [eventually_ge_atTop (∑ j, ‖f (Pi.single j 1)‖)] with B l t
  grw [← l, sum_mul, apply_eq_sum f t]
  exact norm_sum_le_of_le _ fun j _ => by grw [norm_zsmul_le, norm_le_pi_norm t j, mul_comm]

theorem exists_denominator {I : Type} [Finite I] (y : I → F) : ∃ N : ℕ, N ≠ 0 ∧ ∀ i, IsIntegral ℤ (N * y i) := by
  obtain ⟨N, z, h⟩ := exists_integral_multiples ℤ ℚ (Set.finite_range y).toFinset
  refine ⟨N.natAbs, by simpa, fun i => ?_⟩
  have := h (y i) (by simp)
  obtain e | e := N.natAbs_eq <;> generalize N.natAbs = M at e <;> subst e
  exacts [by simpa using this, by simpa using this.neg]

theorem exists_int_multiple (f : (Fin n → ℚ) →+ Fin n → ℚ) : ∃ N : ℕ, N ≠ 0 ∧ ∃ g : (Fin n → ℤ) →+ Fin n → ℤ,
    ∀ t, (fun i => (g t i : ℚ)) = N • f fun i => t i := by
  let c := (Int.castAddHom ℚ).compLeft (Fin n)
  obtain ⟨N, z, h⟩ := exists_denominator fun a : Fin n × Fin n => f (c (Pi.single a.1 1)) a.2
  choose m e using fun j i => IsIntegrallyClosed.isIntegral_iff.1 (h (j, i))
  refine ⟨N, z, (Fintype.linearCombination ℤ m).toAddMonoidHom, fun t => .trans ?_ (apply_eq_sum (N • f.comp c) t).symm⟩
  simp only [algebraMap_int_eq, eq_intCast] at e
  ext; simp [Fintype.linearCombination_apply, e]

variable (F n k) in
structure IntegralBasisVectors where
  coord : (Fin n → ℤ) →+ Fin k → F
  injective : Function.Injective coord
  integral (t i) : IsIntegral ℤ (coord t i)
  den : ℕ
  den_ne : den ≠ 0
  vec : Fin k → Fin n → ℤ
  coord_vec (i) : coord (vec i) = Pi.single i (den : F)
  op : Fin k → Fin n → (Fin n → ℤ) →+ Fin n → ℤ
  coord_op (i j t) : coord (op i j t) = coord (Pi.single j 1) i • coord t

theorem exists_integralBasisVectors (θ : (Fin n → ℚ) ≃ₗ[ℚ] Fin k → F) : ∃ (H : IntegralBasisVectors n k F) (N : ℕ), N ≠ 0 ∧ ∀ t i, H.coord t i = N * θ (fun i => t i) i := by
  let c := θ.toAddEquiv.toAddMonoidHom.comp ((Int.castAddHom ℚ).compLeft (Fin n))
  have eq (t) : c t = θ fun i => t i := rfl
  obtain ⟨A, a, int⟩ := exists_denominator fun a : Fin n × Fin k => c (Pi.single a.1 1) a.2
  obtain ⟨B, b, h⟩ := exists_denominator fun a : Fin k × Fin n => θ.symm (Pi.single a.1 1) a.2
  choose v vec using fun i j => IsIntegrallyClosed.isIntegral_iff.1 (h (i, j))
  choose N z g op using fun a : Fin k × Fin n => exists_int_multiple (.mk' (fun t => θ.symm ((A * c (Pi.single a.2 1) a.1) • θ t)) (by simp))
  obtain ⟨D, d, dvd⟩ : ∃ D ≠ 0, ∀ a, N a ∣ D := ⟨∏ a, N a, prod_ne_zero_iff.2 fun a _ => z a, fun a => dvd_prod_of_mem _ (mem_univ a)⟩
  choose q dvd using dvd
  refine ⟨⟨(D * A) • c, (nsmul_right_injective (mul_ne_zero d a)).comp (θ.injective.comp Int.cast_injective.comp_left), fun t i => ?_, D * A * B, by simp [*], v,
    fun i => ?_, fun i j => q (i, j) • g (i, j), fun i j t => ?_⟩, D * A, mul_ne_zero d a, by simp [eq]⟩
  · rw [apply_eq_sum, Finset.sum_apply]
    exact .sum _ fun j _ => by simpa [mul_assoc] using ((int (j, i)).nsmul D).zsmul (t j)
  · rw [AddMonoidHom.nsmul_apply, eq, show (fun j => (v i j : ℚ)) = B • θ.symm (Pi.single i 1) from funext fun j => by simpa using vec i j, map_nsmul,
      θ.apply_symm_apply]
    ext; simp [Pi.single_apply]
  · simp only [AddMonoidHom.nsmul_apply, map_nsmul]
    rw [eq (g _ t), op, map_nsmul, AddMonoidHom.mk'_apply, θ.apply_symm_apply, ← eq, dvd (i, j)]
    ext; simp; ring

namespace IntegralBasisVectors
variable (H : IntegralBasisVectors n k F)

theorem sum_op (j) : ∑ i, H.op i j (H.vec i) = H.den • Pi.single j 1 := H.injective <| by
  rw [map_nsmul]; ext; simp [coord_op, coord_vec, Pi.single_apply, mul_comm]

theorem exists_bound : ∃ B ≥ (H.den : ℝ), (∀ i, ‖H.vec i‖ ≤ B) ∧ (∀ i j t, ‖H.op i j t‖ ≤ B * ‖t‖) ∧ ∀ (σ : F →+* ℂ) i t, ‖σ (H.coord t i)‖ ≤ B * ‖t‖ :=
  ((eventually_ge_atTop _).and <| (eventually_all.2 fun _ => eventually_ge_atTop _).and <|
    (eventually_all.2 fun _ => eventually_all.2 fun _ => eventually_norm_le _).and <| eventually_all.2 fun σ : F →+* ℂ => eventually_all.2 fun i =>
      eventually_norm_le (σ.toAddMonoidHom.comp ((Pi.evalAddMonoidHom _ i).comp H.coord))).exists

def bound : ℝ := H.exists_bound.choose

theorem den_le : H.den ≤ H.bound := H.exists_bound.choose_spec.1

theorem one_le_den : (1 : ℝ) ≤ H.den := mod_cast H.den_ne.bot_lt

theorem one_le_bound : 1 ≤ H.bound := H.one_le_den.trans H.den_le

theorem norm_vec (i) : ‖H.vec i‖ ≤ H.bound := H.exists_bound.choose_spec.2.1 i

theorem norm_op (i j t) : ‖H.op i j t‖ ≤ H.bound * ‖t‖ := H.exists_bound.choose_spec.2.2.1 i j t

theorem norm_coord (σ : F →+* ℂ) (i t) : ‖σ (H.coord t i)‖ ≤ H.bound * ‖t‖ := H.exists_bound.choose_spec.2.2.2 σ i t

variable [CommRing E] [CommRing E'] (ι : F →+* E) (x : Fin k → E)

def form : (Fin n → ℤ) →+ E := .mk' (fun t => ∑ i, ι (H.coord t i) * x i) (by simp [add_mul, sum_add_distrib])

theorem form_apply (t) : H.form ι x t = ∑ i, ι (H.coord t i) * x i := rfl

theorem form_vec (i) : H.form ι x (H.vec i) = H.den * x i := by simp [form_apply, coord_vec, Pi.single_apply, apply_ite ι]

theorem form_op (i j t) : H.form ι x (H.op i j t) = ι (H.coord (Pi.single j 1) i) * H.form ι x t := by simp [form_apply, coord_op, mul_sum, mul_assoc]

theorem map_form (f : E →+* E') (t) : f (H.form ι x t) = H.form (f.comp ι) (f ∘ x) t := by simp [form_apply]

theorem norm_form_le {σ : F →+* ℂ} {x : Fin k → ℂ} {c : ℝ} (h : ∀ i, ‖H.form σ x (H.vec i)‖ ≤ c) (t) : ‖H.form σ x t‖ ≤ k * (H.bound * ‖t‖ * c) := by
  have := H.one_le_bound
  rw [form_apply]
  refine (norm_sum_le_of_le (n := fun _ => H.bound * ‖t‖ * c) univ fun i _ => ?_).trans_eq (by simp)
  grw [← h i, form_vec, norm_mul, norm_mul, norm_coord, Complex.norm_natCast, ← H.one_le_den, one_mul]

end IntegralBasisVectors
end Grand.Scalar
