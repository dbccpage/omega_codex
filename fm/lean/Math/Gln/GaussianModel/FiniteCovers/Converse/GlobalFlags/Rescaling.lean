import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Main

noncomputable section
namespace GaussianFoundations.Motives
open Set Real MeasureTheory
open Rules (IsOpenProfile mass comass)

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {n w : ℕ} {φ ψ : Z → ℝ}

def swell (n : ℕ) (ψ : Z → ℝ) : Z → ℝ := (n : ℝ) • Z.shift (Z.real (-log n)) ψ

theorem swell_apply (n ψ) (z : Z) : swell n ψ z = n * ψ (z * Z.real (log n)) := by simp [swell, Flow.shift, Z.real_neg]

theorem isOpen_swell (o : IsOpenProfile ψ) (n) : IsOpenProfile (swell n ψ) := (o.shift _).smul n.cast_nonneg

@[simp] theorem mass_swell : mass (swell n ψ) = n * mass ψ := by simp [swell]

theorem comass_swell (p : 0 < n) : comass (swell n ψ) = comass ψ := by
  have : (0 : ℝ) < n := mod_cast p
  simp [swell, Z.exp_real, exp_neg, exp_log this, this.ne']

theorem swell_strip (h ξ ι) (g : Z.ker) : swell n (stripOf h ξ ι g) = stripOf (n * h) (ξ - log n) ι g := by
  ext z
  have : Z.phase (z * Z.real (log n)) = Z.phase z := by rw [map_mul]; simp [Flow.phase, Z.pos_real, Z.real_neg]
  rw [swell_apply, stripOf, constIndicatorProfile, ← indicator_const_mul]
  rw [stripOf, constIndicatorProfile]; refine indicator_eq_indicator ?_ rfl
  rw [mem_ofPred_eq, mem_ofPred_eq, this, Z.pos_mul, Z.pos_real]; grind

theorem swell_lt (p : 0 < n) (m : mass ψ < w) : mass (swell n ψ) < (n * w : ℕ) := by
  rw [mass_swell, Nat.cast_mul]; gcongr

@[simps good frob sites K energy] def Curve.rescale (C : Curve D Z) (n : ℕ) (p : 0 < n) : Curve D Z :=
  have n0 : (0 : ℝ) < n := mod_cast p
  have E {ψ} (o : IsOpenProfile ψ) : C.energy (swell n ψ) = .ofReal n * C.energy ψ := by
    rw [swell, C.energy_const_smul (o.shift _) n0, C.energy_shift o, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _), Z.exp_real, exp_neg, exp_log n0]
    congr 2; field_simp
  have fin {ψ} (o : IsOpenProfile ψ) : C.energy (swell n ψ) ≠ ⊤ ↔ C.energy ψ ≠ ⊤ := by simp [E o, ENNReal.mul_eq_top, p.ne']
  { C with
    K w ψ := C.K (n * w) (swell n ψ)
    on_K _ _ := C.on_K ..
    rk_K o m := by rw [C.rk_K (isOpen_swell o n) (swell_lt p m), mass_swell, Nat.cast_mul, mul_div_mul_left _ _ n0.ne']
    K_sup {w φ ψ} o o' m := by
      have e : swell n (φ ⊔ ψ) = swell n φ ⊔ swell n ψ := by ext; simp [swell_apply, mul_max_of_nonneg]
      rw [e, C.K_sup (isOpen_swell o n) (isOpen_swell o' n) (e ▸ swell_lt p m)]
    bdl_K o m := (C.bdl_K (isOpen_swell o n) (swell_lt p m)).trans (fin o)
    ht_K o m e := by
      have := C.ht_K (isOpen_swell o n) (swell_lt p m) ((fin o).2 e)
      rw [E o, comass_swell p, mass_swell, ENNReal.toReal_mul, ENNReal.toReal_ofReal n0.le, Nat.cast_mul] at this
      exact mul_left_cancel₀ n0.ne' (by linarith)
    slopes_K o m b l := comass_swell (Z := Z) p ▸ C.slopes_K (isOpen_swell o n) (swell_lt p m) b l
    crossing q g := (C.crossing q g).mono fun v k w ψ α o o' s m h h0 l => by
      refine k _ _ _ (isOpen_swell o n) (isOpen_swell o' n) ((s.shift _).mono fun z q => pos_of_mul_pos_right q n0.le) (swell_lt p m) h h0 fun z q => ?_
      simp only [swell_apply] at q ⊢
      grw [mul_assoc, ← Z.real_comm _ _⁻¹, ← mul_assoc, ← l _ (pos_of_mul_pos_right q n0.le), Z.exp_mul, Z.exp_real, exp_log n0]
      apply le_of_eq; field_simp
    chain q g w w0 := by
      obtain ⟨T, a, b, c, d⟩ := C.chain q g (n * w) (by positivity)
      refine ⟨fun x => T (n * x), fun _ _ l => a (by gcongr), fun _ => b _, fun x m => ?_, d.mono fun v k x h ξ ι g h0 i m => ?_⟩
      · rw [c _ ⟨mul_nonneg n0.le m.1, by grw [m.2, Nat.cast_mul]⟩, Nat.cast_mul, mul_div_mul_left _ _ n0.ne']
      · convert k (n * x) (n * h) (ξ - log n) ι g (by positivity) i ⟨by nlinarith [m.1], by grw [m.2, Nat.cast_mul]⟩ using 2
        · rw [exp_sub, exp_log n0]; field_simp
        · exact swell_strip ..
    apart q g := (C.apart q g).mono fun v k w j h ξ ι h0 i l m => by
      have := k (n * w) j (n * h) (ξ - log n) ι (by positivity) i l (by push_cast; nlinarith)
      simp only [swell_strip, add_sub_right_comm, this, Nat.cast_mul]
      rw [← mul_div_mul_left _ (w : ℝ) n0.ne']; ring }

end GaussianFoundations.Motives
