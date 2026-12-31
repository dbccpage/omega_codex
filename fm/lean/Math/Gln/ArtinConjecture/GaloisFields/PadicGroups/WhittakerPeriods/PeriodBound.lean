import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerPeriods.MirabolicSupport
import Gln.ForMathlib.Compatibility.MemLp
set_option autoImplicit false
set_option linter.all false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WhittakerVectorSizeBound
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGaloisProofs.a5_e1b ArtinGaloisProofs.SplitInversionFormula

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G)

def Bd (N m e : ℕ) : ℕ := (m + 1) * (N * (e * (m + 1)))

theorem torus_box {m e N : ℕ} (hN : (Q.x.q : ℝ) ≤ (Q.y.q : ℝ) ^ N) {a : Fin m → ℤ}
    (hp : (∏ i, ((Q.y.q : ℝ)⁻¹) ^ a i) = 1) (ha : ∀ i, (Q.y.q : ℝ) ^ a i ≤ (Q.x.q : ℝ) ^ (e * (m + 1))) (i : Fin m) :
    -(Bd N m e : ℤ) ≤ a i ∧ a i ≤ (Bd N m e : ℤ) := by
  have hy : (1 : ℝ) < Q.y.q := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q
  have hA : ∀ j, a j ≤ ((N * (e * (m + 1)) : ℕ) : ℤ) := by
    intro j
    have h1 : (Q.y.q : ℝ) ^ a j ≤ (Q.y.q : ℝ) ^ ((N * (e * (m + 1)) : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]
      exact (ha j).trans (pow_le_pow_left₀ qpos.le hN _)
    exact (zpow_le_zpow_iff_right₀ hy).1 h1
  have hsum : ∑ j, a j = 0 := by
    have h2 : ∀ s : Finset (Fin m), (∏ j ∈ s, ((Q.y.q : ℝ)⁻¹) ^ a j) = ((Q.y.q : ℝ)⁻¹) ^ ∑ j ∈ s, a j := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, _root_.zpow_add₀ (by positivity)]
    rw [h2] at hp
    exact (zpow_eq_one_iff_right₀ (by positivity) (by simpa using hy.ne')).1 hp
  have h3 : a i + ∑ j ∈ Finset.univ.erase i, a j = 0 := by rw [Finset.add_sum_erase _ _ (Finset.mem_univ i), hsum]
  have h4 : ∑ j ∈ Finset.univ.erase i, a j ≤ ((m * (N * (e * (m + 1))) : ℕ) : ℤ) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun j _ => hA j).trans ?_
    rw [nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_right (by have := Finset.card_le_univ (Finset.univ.erase i); simp at this ⊢) (by positivity)
  have h5 := hA i
  unfold Bd
  push_cast at h4 h5 ⊢
  constructor <;> nlinarith

theorem per_bound (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (e : ℕ) (d : Fin (m + 1) → Q.x.Kˣ) (t : Q.x.G (m + 1))
    (W₁ W₂ : Q.x.G (m + 1) → ℂ), 1 ≤ e → t.val = diagonal (fun i => (d i : Q.x.K)) →
    (∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      ‖((d i : Q.x.K) / (d ⟨i.val + 1, hi⟩ : Q.x.K))‖ = (Q.x.q : ℝ) ^ e) →
    (∀ g, W₁ g ≠ 0 → ∃ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u ∧ t⁻¹ * u * g * t ∈ CenterMulIntegralPoints Q.x (m + 1) ∧
      (t⁻¹ * u * g * t ∈ RamanujanSelberg.KO Q.x.v (m + 1) → ‖W₁ g‖ ≤ 1)) →
    (∀ g, W₂ g ≠ 0 → ∃ u : Q.x.G (m + 1), IsUpperUnitriangularLocal u ∧ t⁻¹ * u * g * t ∈ CenterMulIntegralPoints Q.x (m + 1) ∧
      (t⁻¹ * u * g * t ∈ RamanujanSelberg.KO Q.x.v (m + 1) → ‖W₂ g‖ ≤ 1)) →
    ‖LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h : Q.y.G m => W₁ (D1 Q (Q.up h)) * W₂ (D1 Q (Q.up h)))‖ ≤ C * (Q.x.q : ℝ) ^ (C * (e : ℝ)) := by
  have hy : (1 : ℝ) < Q.y.q := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q
  have hx : (1 : ℝ) < Q.x.q := ArtinGaloisProofs.TorusConjugationUnipotent.one_lt_q
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Q.x.q : ℝ) hy
  obtain ⟨N', hN'⟩ := pow_unbounded_of_one_lt (Q.y.q : ℝ) hx
  haveI : CompactSpace (RamanujanSelberg.KO Q.y.v m) := by
    rw [LocalCorrespondence.LocalFunctionalEquation.KO_eq_integralGL]; exact inferInstanceAs (CompactSpace (SymplecticTransfer.IntegralGLSubgroup Q.y.v (Fin m)))
  haveI := Q.Dy.haarK m
  set vol := (Q.Dy.dk m).real Set.univ
  set K' := (m + 1) * (N * (m + 1)) * (m * (2 * m + 1) + 3 * m)
  refine ⟨vol + ((N' * K' : ℕ) : ℝ) + 1, by positivity, fun e d t W₁ W₂ he ht hq h1 h2 => ?_⟩
  set f := fun h : Q.y.G m => W₁ (D1 Q (Q.up h)) * W₂ (D1 Q (Q.up h))
  have hf : ∀ h, ‖f h‖ ≤ 1 := by
    intro h
    by_cases hA : W₁ (D1 Q (Q.up h)) = 0
    · simp [f, hA]
    by_cases hB : W₂ (D1 Q (Q.up h)) = 0
    · simp [f, hB]
    obtain ⟨u, hu, hz, hb⟩ := h1 _ hA
    obtain ⟨u', hu', hz', hb'⟩ := h2 _ hB
    show ‖_ * _‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (hb (supp_torus Q ht hq hu hz).1) (norm_nonneg _) (hb' (supp_torus Q ht hq hu' hz').1)
  have hev : ∀ M : Matrix (Fin m) (Fin m) Q.y.K, ‖LocalCorrespondence.ev f M‖ ≤ 1 := by
    intro M
    unfold LocalCorrespondence.ev
    split_ifs
    · exact hf _
    · simp
  set B := Bd N m e with hBdef
  set T : (Fin m → ℤ) → ℂ := fun a => (∏ i, (Q.y.q : ℂ) ^ (((m : ℤ) - 1 - 2 * i.val) * a i)) *
    ∫ k, LocalCorrespondence.ev f (diagonal (fun i => (Q.Dy.ϖ ^ a i).val) * k.1.val) ∂Q.Dy.dk m
  let S : Finset (Fin m → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(B : ℤ)) B
  have hS : ∀ a ∉ S, T a = 0 := by
    intro a ha
    by_cases h0 : ∀ k : RamanujanSelberg.KO Q.y.v m, LocalCorrespondence.ev f (diagonal (fun i => (Q.Dy.ϖ ^ a i).val) * k.1.val) = 0
    · simp only [T, h0, integral_zero, mul_zero]
    push Not at h0
    obtain ⟨κ, hκ⟩ := h0
    rw [show diagonal (fun i => (Q.Dy.ϖ ^ a i).val) * κ.1.val = (dA Q a * κ.1).val from rfl, LocalCorrespondence.LocalFunctionalEquation.ev_val] at hκ
    obtain ⟨u, hu, hz, -⟩ := h1 _ (left_ne_zero_of_mul hκ)
    obtain ⟨hp, hb⟩ := (supp_torus Q ht hq hu hz).2 a κ.1 κ.2 rfl
    exact absurd (Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (torus_box Q hN.le hp hb i)) ha
  have hterm : ∀ a ∈ S, ‖T a‖ ≤ (Q.y.q : ℝ) ^ (m * ((2 * m + 1) * B)) * vol := by
    intro a ha
    rw [norm_mul, norm_prod]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity)
    · rw [pow_mul']
      refine (Finset.prod_le_prod₀ (g := fun _ => (Q.y.q : ℝ) ^ ((2 * m + 1) * B)) (fun i _ => norm_nonneg _) fun i _ => ?_).trans_eq (by simp)
      rw [norm_zpow, Complex.norm_natCast, ← zpow_natCast]
      refine zpow_le_zpow_right₀ hy.le ((le_abs_self _).trans ?_)
      rw [abs_mul]
      push_cast
      refine mul_le_mul (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 ha i))) (abs_nonneg _) (by positivity) <;>
        have := i.isLt <;> omega
    · exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun κ => hev _)).trans_eq (one_mul _)
  have hcard : (S.card : ℝ) ≤ (Q.y.q : ℝ) ^ (m * (2 * B + 1)) := by
    rw [pow_mul', show S.card = (2 * B + 1) ^ m from by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1; omega]
    push_cast
    refine pow_le_pow_left₀ (by positivity) ?_ m
    have h3 : ((2 * B + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * B + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : (2 : ℝ) ≤ Q.y.q := by exact_mod_cast (by exact_mod_cast hy : 1 < Q.y.q)
    push_cast at h3
    exact h3.trans (pow_le_pow_left₀ zero_le_two h4 _)
  have hvol : 0 ≤ vol := measureReal_nonneg
  have hsum : ‖LocalCorrespondence.iwasawaIntegral₂ Q.Dy f‖ ≤ vol * (Q.y.q : ℝ) ^ (e * K') := by
    show ‖∑' a, T a‖ ≤ _
    rw [tsum_eq_sum hS]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_)
    rw [nsmul_eq_mul]
    calc (S.card : ℝ) * ((Q.y.q : ℝ) ^ (m * ((2 * m + 1) * B)) * vol)
        ≤ (Q.y.q : ℝ) ^ (m * (2 * B + 1)) * ((Q.y.q : ℝ) ^ (m * ((2 * m + 1) * B)) * vol) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = vol * (Q.y.q : ℝ) ^ (m * (2 * B + 1) + m * ((2 * m + 1) * B)) := by rw [pow_add]; ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy.le ?_) hvol
        have hB1 : 1 ≤ B := by
          rcases Nat.eq_zero_or_pos N with rfl | hN0
          · rw [pow_zero] at hN; linarith
          · simp only [hBdef, Bd]; exact Nat.mul_pos (by omega) (Nat.mul_pos hN0 (Nat.mul_pos he (by omega)))
        have : e * K' = B * (m * (2 * m + 1) + 3 * m) := by simp only [hBdef, Bd, K']; ring
        rw [this]; nlinarith
  refine hsum.trans ?_
  have h5 : (Q.y.q : ℝ) ^ (e * K') ≤ (Q.x.q : ℝ) ^ (((N' * K' : ℕ) : ℝ) * (e : ℝ)) := by
    rw [← Nat.cast_mul, Real.rpow_natCast, mul_assoc N', mul_comm K' e, pow_mul (Q.x.q : ℝ) N']
    exact pow_le_pow_left₀ qpos.le hN'.le _
  refine mul_le_mul (by linarith [(N' * K' : ℕ).cast_nonneg (α := ℝ)]) (h5.trans ?_) (by positivity) (by positivity)
  exact Real.rpow_le_rpow_of_exponent_le hx.le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

end ArtinGaloisProofs.WhittakerVectorSizeBound
