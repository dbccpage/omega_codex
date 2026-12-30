import Gln.ArtinConjecture.GaloisFields.Statements.Hypotheses.GlobalAnalytic
set_option autoImplicit false
open NumberField Complex
noncomputable section
namespace ArtinGaloisProofs.EdgeLowerBound

theorem cond_one_le {F : Type} [Field F] [NumberField F] (f : RamanujanSelberg.Form F) : 1 ≤ ArtinGalois.AutomorphicAnalyticInputs.cond f := by
  unfold ArtinGalois.AutomorphicAnalyticInputs.cond
  apply one_le_mul_of_one_le_of_one_le
  · apply finprod_induction (fun x : ℝ => 1 ≤ x) le_rfl
      (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy)
    intro v
    apply one_le_pow₀
    have h : Ideal.absNorm v.asIdeal ≠ 0 := by
      rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
    unfold RamanujanSelberg.q
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  · apply Finset.prod_induction _ (fun x : ℝ => 1 ≤ x)
      (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
    intro τ _
    apply Multiset.prod_induction (fun x : ℝ => 1 ≤ x) _
      (fun x y hx hy => one_le_mul_of_one_le_of_one_le hx hy) le_rfl
    intro x hx
    obtain ⟨z, _, rfl⟩ := Multiset.mem_map.mp hx
    linarith [norm_nonneg z]

theorem core (X Y t A B K₁ c e d : ℝ) (hX : 1 ≤ X) (hY : 1 ≤ Y) (hK : 0 < K₁) (hc : 0 < c)
    (hE : c * (X * Y * (1 + |t|)) ^ (-A) ≤ e) (hg : K₁ * (X * Y) ^ (-B) * e ≤ d) :
    K₁ * c * (X * Y * (1 + |t|)) ^ (-(max A 0 + max B 0 + 1)) ≤ d / (1 + |t|) := by
  have hXY : 1 ≤ X * Y := one_le_mul_of_one_le_of_one_le hX hY
  have ht : 1 ≤ 1 + |t| := by linarith [abs_nonneg t]
  set Z := X * Y * (1 + |t|) with hZ
  have hZ1 : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hXY ht
  have hZ0 : 0 < Z := by linarith
  have h1 : Z ^ (-max A 0) ≤ Z ^ (-A) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 (by linarith [le_max_left A 0])
  have h2a : (X * Y) ^ (-max B 0) ≤ (X * Y) ^ (-B) :=
    Real.rpow_le_rpow_of_exponent_le hXY (by linarith [le_max_left B 0])
  have h2b : Z ^ (-max B 0) ≤ (X * Y) ^ (-max B 0) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by rw [hZ]; nlinarith) (by linarith [le_max_right B 0])
  have h3 : Z ^ (-(1 : ℝ)) ≤ (1 + |t|)⁻¹ := by
    rw [Real.rpow_neg_one]
    exact inv_anti₀ (by linarith) (by rw [hZ]; nlinarith)
  have hsplit : Z ^ (-(max A 0 + max B 0 + 1)) = Z ^ (-max A 0) * Z ^ (-max B 0) * Z ^ (-(1 : ℝ)) := by
    rw [← Real.rpow_add hZ0, ← Real.rpow_add hZ0]; ring_nf
  have he0 : 0 ≤ e := le_trans (mul_nonneg hc.le (Real.rpow_nonneg hZ0.le _)) hE
  have p1 : 0 ≤ Z ^ (-max A 0) := Real.rpow_nonneg hZ0.le _
  have p2 : 0 ≤ Z ^ (-max B 0) := Real.rpow_nonneg hZ0.le _
  have p3 : 0 ≤ Z ^ (-(1 : ℝ)) := Real.rpow_nonneg hZ0.le _
  have pXY : 0 ≤ (X * Y) ^ (-B) := Real.rpow_nonneg (by linarith) _
  rw [hsplit, div_eq_mul_inv]
  calc K₁ * c * (Z ^ (-max A 0) * Z ^ (-max B 0) * Z ^ (-(1 : ℝ)))
      = (K₁ * Z ^ (-max B 0)) * (c * Z ^ (-max A 0)) * Z ^ (-(1 : ℝ)) := by ring
    _ ≤ (K₁ * (X * Y) ^ (-B)) * e * (1 + |t|)⁻¹ := by
        apply mul_le_mul _ h3 p3 (by positivity)
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · exact mul_le_mul_of_nonneg_left (h2b.trans h2a) hK.le
        · exact (mul_le_mul_of_nonneg_left h1 hc.le).trans hE
    _ ≤ d * (1 + |t|)⁻¹ := by
        apply mul_le_mul_of_nonneg_right hg (by positivity)

end ArtinGaloisProofs.EdgeLowerBound
