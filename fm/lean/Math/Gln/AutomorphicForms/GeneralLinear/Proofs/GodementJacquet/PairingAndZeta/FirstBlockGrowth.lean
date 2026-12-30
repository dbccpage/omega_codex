import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.PairingAndZeta.FirstBlockIntegrand

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section

namespace GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquet

lemma one_le_size_and_entryBound {K : Type} [NormedField K] {n : ℕ} (x : GL (Fin n) K) : 1 ≤ sz x ∧ HasEntriesBoundedBy (sz x) x := by
  have hs : ∀ a b, ‖x.val a b‖ + ‖x.inv a b‖ ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := by
    intro a b
    have h1 : ‖x.val a b‖ + ‖x.inv a b‖ ≤ ∑ b', (‖x.val a b'‖ + ‖x.inv a b'‖) :=
      Finset.single_le_sum (f := fun b' => ‖x.val a b'‖ + ‖x.inv a b'‖) (fun _ _ => by positivity) (Finset.mem_univ b)
    have h2 : ∑ b', (‖x.val a b'‖ + ‖x.inv a b'‖) ≤ ∑ a', ∑ b', (‖x.val a' b'‖ + ‖x.inv a' b'‖) :=
      Finset.single_le_sum (f := fun a' => ∑ b', (‖x.val a' b'‖ + ‖x.inv a' b'‖)) (fun _ _ => by positivity)
        (Finset.mem_univ a)
    linarith
  have h0 : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := by positivity
  refine ⟨by unfold sz; linarith, fun a b => ⟨?_, ?_⟩⟩
  · unfold sz; linarith [hs a b, norm_nonneg (x.inv a b)]
  · unfold sz; linarith [hs a b, norm_nonneg (x.val a b)]

lemma exp_bd (y w t : ℝ) (l : ℕ) (ht : t ∈ Set.Icc 0 w) :
    ‖exp (-(y + l / 2) * t)‖ ≤ Real.exp (|y + l / 2| * w) := by
  rw [Complex.norm_exp]
  apply Real.exp_le_exp.2
  have hre : (-((y : ℂ) + (l : ℂ) / 2) * (t : ℂ)).re = -(y + l / 2) * t := by simp
  rw [hre]
  have h1 : -(y + l / 2) ≤ |y + l / 2| := neg_le_abs _
  nlinarith [ht.1, ht.2, abs_nonneg (y + (l : ℝ) / 2)]

section
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {i l : ℕ} {K : Type} [NormedField K]

lemma pw (S : ℝ) (hS : 1 ≤ S) (B : ℝ) (hB : 0 ≤ B) (Q : ℝ) (hQ0 : 0 ≤ Q) (ce m R0 : ℕ) (hm : ce * m ≤ R0)
    (hQ : Q ≤ B * S ^ ce) : Q ^ m ≤ B ^ m * S ^ R0 := by
  calc Q ^ m ≤ (B * S ^ ce) ^ m := pow_le_pow_left₀ hQ0 hQ m
    _ = B ^ m * S ^ (ce * m) := by rw [mul_pow, ← pow_mul]
    _ ≤ B ^ m * S ^ R0 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS hm) (pow_nonneg hB m)

lemma f1b (hht : St_ht) (w y : ℝ) (r : ℕ) (ι : K →ₙ+* Ad k) (j₁ : GL (Fin i) K →* G k (i + l))
    (hj : ∀ a, j₁ a = bl (emb ι a) 1) (Θ : G k (i + l) → ℂ) (CΘ : ℝ) (hCΘ : 0 ≤ CΘ) (e : G k i → ℂ) (d : G k l)
    (a : G k i) (ha : lnd a ∈ Set.Icc 0 w) (Ce : ℝ) (hCe0 : 0 ≤ Ce) (ce : ℕ) (hCe : ∀ x : GL (Fin i) K, hh (emb ι x) ≤ Ce * sz x ^ ce)
    (c0 : ℕ) (C0 : ℝ) (hB : ∀ X h, ‖Θ (bl a d * X)‖ * ‖e (transposeInverse₃ a * h)‖ ≤ CΘ * ((i + 1) * hh d * hh X) ^ r * (C0 * hh h ^ c0))
    (x : GL (Fin i) K) :
    ‖dnI y e (fun g => Θ (g * j₁ x)) d a‖ ≤ (Real.exp (|y + l / 2| * w) * CΘ * ((i + 1) * hh d * (Ce * hh (1 : G k l))) ^ r *
      (|C0| * hh (1 : G k i) ^ c0)) * sz x ^ (r * ce + c0 * ce) := by
  unfold dnI
  have h1 : (1 : ℝ) ≤ hh (1 : G k l) := ((hht k l).one 1).1
  have h1' : (1 : ℝ) ≤ hh (1 : G k i) := ((hht k i).one 1).1
  have hd : (1 : ℝ) ≤ hh d := ((hht k l).one d).1
  have hX1 : (1 : ℝ) ≤ hh (j₁ x) := ((hht k (i + l)).one _).1
  have hin : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have hX : hh (j₁ x) ≤ Ce * sz x ^ ce * hh (1 : G k l) := by
    rw [hj]
    calc hh (bl (emb ι x) 1) ≤ hh (emb ι x) * hh (1 : G k l) := (hht k i).bl l _ _
      _ ≤ Ce * sz x ^ ce * hh (1 : G k l) := mul_le_mul_of_nonneg_right (hCe x) (by linarith)
  have hS := (one_le_size_and_entryBound x).1
  have hB1 := hB (j₁ x) 1
  rw [mul_one] at hB1
  have hQ0 : 0 ≤ (i + 1 : ℝ) * hh d * hh (j₁ x) := mul_nonneg (mul_nonneg hin (by linarith)) (by linarith)
  have hB0 : 0 ≤ (i + 1 : ℝ) * hh d * (Ce * hh (1 : G k l)) := mul_nonneg (mul_nonneg hin (by linarith)) (mul_nonneg hCe0 (by linarith))
  have hQ : ((i + 1 : ℝ) * hh d * hh (j₁ x)) ^ r ≤ ((i + 1) * hh d * (Ce * hh (1 : G k l))) ^ r * sz x ^ (r * ce + c0 * ce) := by
    refine pw (sz x) hS _ hB0 _ hQ0 ce r (r * ce + c0 * ce) (by rw [Nat.mul_comm]; exact Nat.le_add_right _ _) ?_
    calc (i + 1 : ℝ) * hh d * hh (j₁ x) ≤ (i + 1) * hh d * (Ce * sz x ^ ce * hh (1 : G k l)) :=
          mul_le_mul_of_nonneg_left hX (mul_nonneg hin (by linarith))
      _ = (i + 1) * hh d * (Ce * hh (1 : G k l)) * sz x ^ ce := by ring
  have hE := exp_bd y w (lnd a) l ha
  have hc1 : 0 ≤ |C0| * hh (1 : G k i) ^ c0 := mul_nonneg (abs_nonneg _) (pow_nonneg (by linarith) _)
  have hC0 : C0 * hh (1 : G k i) ^ c0 ≤ |C0| * hh (1 : G k i) ^ c0 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
  rw [norm_mul, norm_mul]
  calc ‖Θ (bl a d * j₁ x)‖ * ‖exp (-(y + l / 2) * lnd a)‖ * ‖e (transposeInverse₃ a)‖
      = (‖Θ (bl a d * j₁ x)‖ * ‖e (transposeInverse₃ a)‖) * ‖exp (-(y + l / 2) * lnd a)‖ := by ring
    _ ≤ (CΘ * ((i + 1) * hh d * hh (j₁ x)) ^ r * (|C0| * hh (1 : G k i) ^ c0)) * Real.exp (|y + l / 2| * w) :=
        mul_le_mul (hB1.trans (mul_le_mul_of_nonneg_left hC0 (mul_nonneg hCΘ (pow_nonneg hQ0 r)))) hE (norm_nonneg _)
          (mul_nonneg (mul_nonneg hCΘ (pow_nonneg hQ0 r)) hc1)
    _ ≤ (CΘ * (((i + 1) * hh d * (Ce * hh (1 : G k l))) ^ r * sz x ^ (r * ce + c0 * ce)) *
          (|C0| * hh (1 : G k i) ^ c0)) * Real.exp (|y + l / 2| * w) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQ hCΘ) hc1) (Real.exp_pos _).le
    _ = _ := by ring

lemma f2b (hht : St_ht) (w y : ℝ) (r : ℕ) (ι : K →ₙ+* Ad k) (Θ : G k (i + l) → ℂ) (CΘ : ℝ) (hCΘ : 0 ≤ CΘ)
    (e : G k i → ℂ) (d : G k l) (a : G k i) (ha : lnd a ∈ Set.Icc 0 w) (Ce : ℝ) (hCe0 : 0 ≤ Ce) (ce : ℕ)
    (hCe : ∀ x : GL (Fin i) K, hh (emb ι x) ≤ Ce * sz x ^ ce)
    (c0 : ℕ) (C0 : ℝ) (hB : ∀ X h, ‖Θ (bl a d * X)‖ * ‖e (transposeInverse₃ a * h)‖ ≤ CΘ * ((i + 1) * hh d * hh X) ^ r * (C0 * hh h ^ c0))
    (x : GL (Fin i) K) :
    ‖dnI y (fun g => e (g * emb ι x)) Θ d a‖ ≤ (Real.exp (|y + l / 2| * w) * CΘ * ((i + 1) * hh d * hh (1 : G k (i + l))) ^ r *
      (|C0| * Ce ^ c0)) * sz x ^ (r * ce + c0 * ce) := by
  unfold dnI
  have h1 : (1 : ℝ) ≤ hh (1 : G k (i + l)) := ((hht k (i + l)).one 1).1
  have hd : (1 : ℝ) ≤ hh d := ((hht k l).one d).1
  have hin : (0 : ℝ) ≤ (i : ℝ) + 1 := by positivity
  have he1 : (1 : ℝ) ≤ hh (emb ι x) := ((hht k i).one (emb ι x)).1
  have hS := (one_le_size_and_entryBound x).1
  have hB1 := hB 1 (emb ι x)
  rw [mul_one] at hB1
  have hQ0 : 0 ≤ (i + 1 : ℝ) * hh d * hh (1 : G k (i + l)) := mul_nonneg (mul_nonneg hin (by linarith)) (by linarith)
  have hP : hh (emb ι x) ^ c0 ≤ Ce ^ c0 * sz x ^ (r * ce + c0 * ce) :=
    pw (sz x) hS Ce hCe0 _ (by linarith) ce c0 (r * ce + c0 * ce) (by rw [Nat.mul_comm ce c0]; exact Nat.le_add_left _ _) (hCe x)
  have hC0 : C0 * hh (emb ι x) ^ c0 ≤ |C0| * (Ce ^ c0 * sz x ^ (r * ce + c0 * ce)) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)).trans
      (mul_le_mul_of_nonneg_left hP (abs_nonneg _))
  have hc2 : 0 ≤ |C0| * (Ce ^ c0 * sz x ^ (r * ce + c0 * ce)) :=
    mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg hCe0 _) (pow_nonneg (by linarith) _))
  have hE := exp_bd y w (lnd a) l ha
  rw [norm_mul, norm_mul]
  calc ‖Θ (bl a d)‖ * ‖exp (-(y + l / 2) * lnd a)‖ * ‖e (transposeInverse₃ a * emb ι x)‖
      = (‖Θ (bl a d)‖ * ‖e (transposeInverse₃ a * emb ι x)‖) * ‖exp (-(y + l / 2) * lnd a)‖ := by ring
    _ ≤ (CΘ * ((i + 1) * hh d * hh (1 : G k (i + l))) ^ r * (|C0| * (Ce ^ c0 * sz x ^ (r * ce + c0 * ce)))) *
          Real.exp (|y + l / 2| * w) :=
        mul_le_mul (hB1.trans (mul_le_mul_of_nonneg_left hC0 (mul_nonneg hCΘ (pow_nonneg hQ0 r)))) hE (norm_nonneg _)
          (mul_nonneg (mul_nonneg hCΘ (pow_nonneg hQ0 r)) hc2)
    _ = _ := by ring
end

end GeneralLinearForms.GodementJacquet.BlockPairingZetaBound
