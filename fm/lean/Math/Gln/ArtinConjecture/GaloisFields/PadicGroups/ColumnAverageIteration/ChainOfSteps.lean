import Gln.ArtinConjecture.GaloisFields.PadicGroups.ColumnAverageIteration.OneStep
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.a5y_x1iter3
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QL G)

theorem avg_eta (m r' : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (lev : ℕ)
    (hΦ : ∀ (s g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-(lev : ℤ))) → Φ (Q.act s g) = Φ s)
    (c₀ : ℤ) (hc₀ : ∀ x : Q.x.K, ‖x‖ ≤ (Q.x.q : ℝ) ^ c₀ → Q.Dx.ψ x = 1) (x₀ : Q.x.K)
    (hx₀ : ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1)) (hψ0 : Q.Dx.ψ x₀ ≠ 1)
    (i M : ℕ) (hM : ∀ k < i, lv k ≤ M) (dd : ℤ) (hd : 2 * (M : ℤ) + lev + ((4 * (m + 1) ^ 2 : ℕ) : ℤ) ≤ dd) (j : ℕ) :
    (fun s => ∫ x, eta Q (r' + 1) dd x * Phi Q (m + 1) (r' + 1) lv Φ i (Q.act s (Q.nRow (m + 1) (r' + 1) j x))
      ∂Measure.pi fun _ => Q.Dx.dx) = Phi Q (m + 1) (r' + 1) lv Φ i := by
  have hq1 : (1 : ℝ) ≤ Q.x.q := by linarith [q_gt Q]
  funext s
  have h : ∀ x, eta Q (r' + 1) dd x * Phi Q (m + 1) (r' + 1) lv Φ i (Q.act s (Q.nRow (m + 1) (r' + 1) j x)) =
      eta Q (r' + 1) dd x * Phi Q (m + 1) (r' + 1) lv Φ i s := by
    intro x
    by_cases hx : ∀ c, ‖x c‖ ≤ (Q.x.q : ℝ) ^ (-dd)
    · rw [inv_small Q (m + 1) (r' + 1) lv Φ lev hΦ i (ζ := (Q.x.q : ℝ) ^ M) (δ := (Q.x.q : ℝ) ^ (-dd))
        (one_le_pow₀ hq1) (fun k hk => pow_le_pow_right₀ hq1 (hM k hk)) _
        (nRow_bound Q (m + 1) (r' + 1) j x (zpow_pos (by linarith) _).le hx) (step_bound Q (m + 1) lev M dd hd) s]
    · rw [eta_zero Q _ _ x hx, zero_mul, zero_mul]
  simp_rw [h]
  rw [integral_mul_const, eta_int Q c₀ hc₀ x₀ hx₀ hψ0, one_mul]

theorem col_eq (m r' : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ)
    (c₀ : ℤ) (hc₀ : ∀ x : Q.x.K, ‖x‖ ≤ (Q.x.q : ℝ) ^ c₀ → Q.Dx.ψ x = 1) (x₀ : Q.x.K)
    (hx₀ : ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1)) (hψ0 : Q.Dx.ψ x₀ ≠ 1) (i : ℕ) (dd : ℤ) (hdd : c₀ + dd = lv i) :
    (fun s => ∫ z, (∫ x, eta Q (r' + 1) dd x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
      Phi Q (m + 1) (r' + 1) lv Φ i (Q.act s (Q.nCol (m + 1) (r' + 1) (r' + 1 + 1 + i) z)) ∂Measure.pi fun _ => Q.Dx.dx) =
      Phi Q (m + 1) (r' + 1) lv Φ (i + 1) := by
  funext s
  rw [Phi_succ]
  unfold QL.colInt
  have h : ∀ z, (∫ x, eta Q (r' + 1) dd x * (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
      Phi Q (m + 1) (r' + 1) lv Φ i (Q.act s (Q.nCol (m + 1) (r' + 1) (r' + 1 + 1 + i) z)) =
      Set.indicator {z : Fin (r' + 1) → Q.x.K | ∀ c, ‖z c‖ ≤ (Q.x.q : ℝ) ^ (lv i)}
        (fun z => Phi Q (m + 1) (r' + 1) lv Φ i (Q.act s (Q.nUp (m + 1) (r' + 1) (r' + 1 + 1 + i) z))) z := by
    intro z
    rw [ft Q c₀ hc₀ x₀ hx₀ hψ0, hdd, zpow_natCast]
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs
    · rw [one_mul]; rfl
    · rw [zero_mul]
  simp_rw [h]
  rw [integral_indicator (ArtinGaloisProofs.TestFunctionAverage.box_meas _ _)]

theorem step_eq (m r' : ℕ) (lv : ℕ → ℕ) (Φ : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K → ℂ) (lev : ℕ)
    (hΦ : ∀ (s g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖g i j - (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) i j‖ ≤
        (Q.x.q : ℝ) ^ (-(lev : ℤ))) → Φ (Q.act s g) = Φ s)
    (c₀ : ℤ) (hc₀ : ∀ x : Q.x.K, ‖x‖ ≤ (Q.x.q : ℝ) ^ c₀ → Q.Dx.ψ x = 1) (x₀ : Q.x.K)
    (hx₀ : ‖x₀‖ ≤ (Q.x.q : ℝ) ^ (c₀ + 1)) (hψ0 : Q.Dx.ψ x₀ ≠ 1)
    (i M : ℕ) (hM : ∀ k < i, lv k ≤ M) (hd : 2 * (M : ℤ) + lev + ((4 * (m + 1) ^ 2 : ℕ) : ℤ) + c₀ ≤ lv i)
    (g : Matrix (Fin (r' + 1)) (Fin (r' + 1)) Q.x.K) (K : ℂ)
    (hstep : Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + 1 + i - 1)
        (fun s => ∫ x, eta Q (r' + 1) ((lv i : ℤ) - c₀) x * Phi Q (m + 1) (r' + 1) lv Φ i
          (Q.act s (Q.nRow (m + 1) (r' + 1) (r' + 1 + 1 + i) x)) ∂Measure.pi fun _ => Q.Dx.dx) g =
      K * Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + 1 + i) (fun s => ∫ z, (∫ x, eta Q (r' + 1) ((lv i : ℤ) - c₀) x *
          (Q.Dx.ψ (-(∑ i, x i * z i)) : ℂ) ∂Measure.pi fun _ => Q.Dx.dx) *
        Phi Q (m + 1) (r' + 1) lv Φ i (Q.act s (Q.nCol (m + 1) (r' + 1) (r' + 1 + 1 + i) z)) ∂Measure.pi fun _ => Q.Dx.dx) g) :
    Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + i) (Phi Q (m + 1) (r' + 1) lv Φ i) g =
      K * Q.IteratedOrbitalIntegralOnSection (m + 1) (r' + 1) (r' + 1 + (i + 1)) (Phi Q (m + 1) (r' + 1) lv Φ (i + 1)) g := by
  rw [avg_eta Q m r' lv Φ lev hΦ c₀ hc₀ x₀ hx₀ hψ0 i M hM _ (by omega),
    col_eq Q m r' lv Φ c₀ hc₀ x₀ hx₀ hψ0 i _ (by ring), show r' + 1 + 1 + i - 1 = r' + 1 + i by omega,
    show r' + 1 + 1 + i = r' + 1 + (i + 1) by omega] at hstep
  exact hstep

theorem chain (O C : ℕ → ℂ) (Dt : ℂ) (S : ℕ) (h : ∀ i < S, O i = C i * Dt * O (i + 1)) :
    ∀ i ≤ S, O 0 = (∏ k ∈ Finset.range i, C k) * Dt ^ i * O i := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hi
    rw [ih (by omega), h i (by omega), Finset.prod_range_succ, pow_succ]
    ring

def IsDot (lam x : ℂ) : Prop := ∃ (c : kˣ) (J : ℤ), x = ((‖algebraMap k Q.x.K c‖ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * lam ^ J

theorem zpow_ex (lam : ℂ) (a b : ℤ) : ∃ J : ℤ, lam ^ a * lam ^ b = lam ^ J := by
  by_cases h : lam = 0
  · subst h
    by_cases ha : a = 0
    · exact ⟨b, by rw [ha, zpow_zero, one_mul]⟩
    · exact ⟨1, by rw [_root_.zero_zpow a ha, zero_mul, zpow_one]⟩
  · exact ⟨a + b, (zpow_add₀ h a b).symm⟩

theorem isDot_one (lam : ℂ) : IsDot Q lam 1 := ⟨1, 0, by simp⟩

theorem isDot_mul {lam x y : ℂ} (hx : IsDot Q lam x) (hy : IsDot Q lam y) : IsDot Q lam (x * y) := by
  obtain ⟨c1, J1, rfl⟩ := hx
  obtain ⟨c2, J2, rfl⟩ := hy
  obtain ⟨J, hJ⟩ := zpow_ex lam J1 J2
  refine ⟨c1 * c2, J, ?_⟩
  rw [Units.val_mul, map_mul, norm_mul, Complex.ofReal_mul,
    Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), ← hJ]
  ring

theorem isDot_prod (lam : ℂ) (f : ℕ → ℂ) (hf : ∀ i, IsDot Q lam (f i)) (s : Finset ℕ) :
    IsDot Q lam (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isDot_one Q lam
  | insert a s ha ih => rw [Finset.prod_insert ha]; exact isDot_mul Q (hf a) ih

end ArtinGaloisProofs.a5y_x1iter3
