import Gln.AbelianVarieties.MumfordTate.TateForms.Families.TorsionTower.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.DifferentialClosure

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG
open Raw
variable {K₀ : IntermediateField ℚ ℂ} {n g l N : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ}

theorem complex_two_pi_I_ne_zero : (2 * Real.pi * I : ℂ) ≠ 0 :=
  mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

theorem period_eq_two_pi_I_mul_periodMatrix (y : Fin n → ℂ) (a : Fin g) (b) :
    Φ.P y a b = (2 * Real.pi * I) * Φ.per y (Fin.castAdd g a) b := by
  simp only [Raw.per, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  first | rw [Fin.addCases_left] | erw [Fin.addCases_left]
  rw [← mul_assoc, mul_inv_cancel₀ complex_two_pi_I_ne_zero, one_mul]

theorem eta_eq_two_pi_I_mul_periodMatrix (y : Fin n → ℂ) (a : Fin g) (b) :
    Φ.η y a b = (2 * Real.pi * I) * Φ.per y (Fin.natAdd g a) b := by
  simp only [Raw.per, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  first | rw [Fin.addCases_right] | erw [Fin.addCases_right]
  rw [← mul_assoc, mul_inv_cancel₀ complex_two_pi_I_ne_zero, one_mul]

theorem analyticOnNhd_period_entry (h : Φ.Fam l) (a b) : AnalyticOnNhd ℂ (fun y => Φ.P y a b) Φ.T := by
  intro y hy
  have e : (fun y => Φ.P y a b) = fun y => (2 * Real.pi * I) * Φ.per y (Fin.castAdd g a) b :=
    funext fun y => period_eq_two_pi_I_mul_periodMatrix y a b
  rw [e]; exact analyticAt_const.fun_mul (h.an.2.1 _ _ y hy)

theorem analyticOnNhd_eta_entry (h : Φ.Fam l) (a b) : AnalyticOnNhd ℂ (fun y => Φ.η y a b) Φ.T := by
  intro y hy
  have e : (fun y => Φ.η y a b) = fun y => (2 * Real.pi * I) * Φ.per y (Fin.natAdd g a) b :=
    funext fun y => eta_eq_two_pi_I_mul_periodMatrix y a b
  rw [e]; exact analyticAt_const.fun_mul (h.an.2.1 _ _ y hy)

theorem analyticOnNhd_flatTheta_prod (h : Φ.Fam l) (i x) : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.Ψ i x w.1 w.2) (Φ.T ×ˢ Set.univ) := by
  intro w hw
  have hT : w.1 ∈ Φ.T := hw.1
  have hP : ∀ a b, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.P w.1 a b) w := fun a b =>
    (analyticOnNhd_period_entry h a b w.1 hT).comp analyticAt_fst
  have hη : ∀ a b, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.η w.1 a b) w := fun a b =>
    (analyticOnNhd_eta_entry h a b w.1 hT).comp analyticAt_fst
  have hPx : ∀ a, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => (Φ.P w.1 *ᵥ x) a) w := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun b _ => (hP a b).fun_mul analyticAt_const
  have hηx : ∀ a, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => (Φ.η w.1 *ᵥ x) a) w := fun a => by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.analyticAt_fun_sum _ fun b _ => (hη a b).fun_mul analyticAt_const
  have hz : ∀ a, AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => w.2 a) w := fun a =>
    analyticAt_pi_iff.mp analyticAt_snd a
  have hv : AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.P w.1 *ᵥ x + w.2) w :=
    analyticAt_pi_iff.mpr fun a => (hPx a).fun_add (hz a)
  have hθ : AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.θ i w.1 (Φ.P w.1 *ᵥ x + w.2)) w :=
    (h.an.2.2 i (w.1, Φ.P w.1 *ᵥ x + w.2) ⟨hT, Set.mem_univ _⟩).comp_of_eq (analyticAt_fst.prod hv) rfl
  have he : AnalyticAt ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) =>
      -((Φ.η w.1 *ᵥ x) ⬝ᵥ ((1 / 2 : ℂ) • Φ.P w.1 *ᵥ x + w.2))) w := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.analyticAt_fun_sum _ fun a _ => (hηx a).fun_mul ((analyticAt_const.fun_mul (hPx a)).fun_add (hz a))).fun_neg
  exact he.cexp'.fun_mul hθ

theorem analyticOnNhd_flatTheta_univ (h : Φ.Fam l) (i x) {τ} (hτ : τ ∈ Φ.T) : AnalyticOnNhd ℂ (Φ.Ψ i x τ) Set.univ := by
  intro z _
  have hf : AnalyticAt ℂ (fun z : Fin g → ℂ => ((τ, z) : (Fin n → ℂ) × (Fin g → ℂ))) z :=
    analyticAt_const.prod analyticAt_id
  have key : AnalyticAt ℂ ((fun w : (Fin n → ℂ) × (Fin g → ℂ) => Φ.Ψ i x w.1 w.2) ∘
      (fun z : Fin g → ℂ => ((τ, z) : (Fin n → ℂ) × (Fin g → ℂ)))) z :=
    (analyticOnNhd_flatTheta_prod h i x (τ, z) ⟨hτ, Set.mem_univ _⟩).comp hf
  exact key

theorem thetaJet_apply (m i) (α : Fin g →₀ ℕ) (τ : Φ.T) :
    dz Φ N m i α τ = α.toMultiset.toList.foldr partialDerivAt (Φ.Ψ i (rq N (8 • m)) τ) 0 := by
  simp only [dz, coeff_taylorSeries_apply]
  rw [Nat.cast_prod, mul_comm, div_mul_cancel₀ _ (prod_factorial_cast_ne_zero α)]

theorem thetaJet_zero (m i) : dz Φ N m i 0 = fun τ : Φ.T => Φ.Y N m i τ := by
  funext τ
  simp only [dz, taylorCoeff_zero₄, Raw.Y, Finsupp.coe_zero, Pi.zero_apply, Nat.factorial_zero, Finset.prod_const_one,
    Nat.cast_one, one_mul]

theorem analyticOnNhd_partialDeriv_param {s : Set ((Fin n → ℂ) × (Fin g → ℂ))} (hs : IsOpen s) {H : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (hH : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => H w.1 w.2) s) (k : Fin g) :
    AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => partialDerivAt k (H w.1) w.2) s := by
  intro w hw
  have ha : AnalyticAt ℂ (fun w' => fderiv ℂ (fun q : (Fin n → ℂ) × (Fin g → ℂ) => H q.1 q.2) w'
      ((0 : Fin n → ℂ), (Pi.single k (1 : ℂ) : Fin g → ℂ))) w :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : Fin n → ℂ), (Pi.single k (1 : ℂ) : Fin g → ℂ))).analyticAt _).comp (hH w hw).fderiv
  refine ha.congr ?_
  filter_upwards [hs.mem_nhds hw] with w' hw'
  have hd := ((hH w' hw').differentiableAt.hasFDerivAt).comp w'.2 (hasFDerivAt_prodMk_right (𝕜 := ℂ) w'.1 w'.2)
  rw [partialDerivAt, show H w'.1 = (fun q : (Fin n → ℂ) × (Fin g → ℂ) => H q.1 q.2) ∘ (fun z => (w'.1, z)) from rfl, hd.fderiv]
  rfl

theorem analyticOnNhd_foldr_partialDeriv_param {s : Set ((Fin n → ℂ) × (Fin g → ℂ))} (hs : IsOpen s) {H : (Fin n → ℂ) → (Fin g → ℂ) → ℂ}
    (hH : AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => H w.1 w.2) s) (L : List (Fin g)) :
    AnalyticOnNhd ℂ (fun w : (Fin n → ℂ) × (Fin g → ℂ) => L.foldr partialDerivAt (H w.1) w.2) s := by
  induction L with
  | nil => exact hH
  | cons k L ih => exact analyticOnNhd_partialDeriv_param hs (H := fun y => L.foldr partialDerivAt (H y)) ih k

theorem thetaJet_mem_analytic (h : Φ.Fam l) (m i α) : dz Φ N m i α ∈ AnalyticFunctionRing h := by
  have hF : AnalyticOnNhd ℂ (fun y => α.toMultiset.toList.foldr partialDerivAt (Φ.Ψ i (rq N (8 • m)) y) 0) Φ.T := by
    intro y hy
    have := analyticOnNhd_foldr_partialDeriv_param (h.dom.1.prod isOpen_univ) (analyticOnNhd_flatTheta_prod h i (rq N (8 • m))) α.toMultiset.toList (y, 0) ⟨hy, Set.mem_univ _⟩
    have hf : AnalyticAt ℂ (fun y : Fin n → ℂ => ((y, 0) : (Fin n → ℂ) × (Fin g → ℂ))) y :=
      analyticAt_id.prod analyticAt_const
    have key := this.comp_of_eq hf rfl
    exact key
  have e : dz Φ N m i α = fun τ : Φ.T => α.toMultiset.toList.foldr partialDerivAt (Φ.Ψ i (rq N (8 • m)) τ) 0 :=
    funext (thetaJet_apply m i α)
  rw [e]; exact isAnalytic_restrict h hF

theorem thetaJet_mul_level {M : ℕ} (hM : M ≠ 0) (m) : dz Φ (M * N) ((M : ℤ) • m) = dz Φ N m := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  have e : rq (M * N) (8 • ((M : ℤ) • m)) = rq N (8 • m) := by
    funext a; simp only [rq, Pi.smul_apply, smul_eq_mul]; simp only [nsmul_eq_mul]; push_cast
    rw [show (8 : ℂ) * (M * m a) = M * (8 * m a) by ring, mul_div_mul_left _ _ hM']
  funext i α τ; simp only [dz, e]

theorem rootOfUnity_mul_level_pow {M : ℕ} (hM : M ≠ 0) : ze Φ (M * N) ^ M = ze Φ N := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM
  funext τ
  simp only [ze, Pi.pow_apply, ee]
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  linear_combination (2 * Real.pi * I * (N : ℂ)⁻¹) * mul_inv_cancel₀ hM'

theorem levelRing_le_levelRing_mul {M : ℕ} (hM : M ≠ 0) : LevelRing Φ K N ≤ LevelRing Φ K (M * N) := by
  refine Subring.closure_le.mpr ?_
  rintro f (hf | rfl | ⟨m, i, rfl⟩)
  · exact regularRing_le_levelRing Φ K _ hf
  · rw [← rootOfUnity_mul_level_pow (N := N) hM]; exact Subring.pow_mem _ (rootOfUnity_mem_levelRing Φ K _) _
  · rw [← thetaJet_mul_level (N := N) hM m]; exact thetaJet_zero_mem_levelRing Φ K _ _ _

theorem root_isPrimitiveRoot (h : Φ.Fam l) (hN : N ≠ 0) : IsPrimitiveRoot (ze Φ N) N := by
  obtain ⟨τ, hτ⟩ := h.dom.2.1.nonempty
  have hc : Function.Injective (cst Φ) := fun a b hab => congrFun hab ⟨τ, hτ⟩
  have h1 : ze Φ N = cst Φ (exp (2 * Real.pi * I / N)) := by
    funext σ
    show ee (1 / (N : ℝ)) = exp (2 * Real.pi * I / N)
    simp only [ee]; congr 1; push_cast; ring
  rw [h1]; exact (Complex.isPrimitiveRoot_exp N hN).map_of_injective hc

theorem psi_per (h : Φ.Fam l) (i x) (u : Fin (g + g) → ℤ) {τ} (hτ : τ ∈ Φ.T) (z) :
    Φ.Ψ i (x + zc (8 • u)) τ z = exp (8 * Real.pi * I * IntMatrixBilinearForm Φ.E x (zc u)) * Φ.Ψ i x τ z := by
  obtain ⟨Θ, -, hE, hP, hη, hθ⟩ := h.klein τ hτ
  obtain ⟨ε, -, hε1, hε⟩ := Θ.per i (8 • u)
  rw [hε1 (fun a => ⟨u a, by simp⟩)] at hε
  have hleg := Θ.leg x (zc (8 • u))
  rw [hP, hη, hE] at hleg
  simp only [hθ, hP, hη, one_mul] at hε
  have hEf : IntMatrixBilinearForm Φ.E x (zc (8 • u)) = 8 * IntMatrixBilinearForm Φ.E x (zc u) := by
    simp only [IntMatrixBilinearForm, zc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [Pi.smul_apply, nsmul_eq_mul]; push_cast; ring
  have harg : Φ.P τ *ᵥ (x + zc (8 • u)) + z = (Φ.P τ *ᵥ x + z) + Φ.P τ *ᵥ zc (8 • u) := by
    rw [mulVec_add]; abel
  simp only [Raw.Ψ]
  rw [harg, hε, ← mul_assoc, ← Complex.exp_add, ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_smul, smul_add, smul_eq_mul]
  linear_combination (1 / 2 : ℂ) * hleg + (Real.pi * I) * hEf

theorem thetaJet_periodic (h : Φ.Fam l) (hN : N ≠ 0) : Per N (ze Φ N) (dz Φ N) := by
  unfold Per
  refine ⟨(root_isPrimitiveRoot h hN).pow_eq_one, fun m m' hm => ?_⟩
  choose u hu using fun s => (show ∃ c, m' s - m s = (N : ℤ) * c from
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (hm s))
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hrq : rq N (8 • m') = rq N (8 • m) + zc (8 • u) := by
    funext s
    have hs : m' s = m s + N * u s := by linarith [hu s]
    simp only [rq, zc, Pi.add_apply, Pi.smul_apply]; simp only [nsmul_eq_mul]
    rw [hs]; push_cast
    linear_combination (8 * (u s : ℂ)) * mul_inv_cancel₀ hN'
  obtain ⟨k, hk⟩ : ∃ k : ℤ, IntMatrixBilinearForm Φ.E (rq N (8 • m)) (zc u) = 8 * (k : ℂ) / N := by
    refine ⟨∑ a, ∑ b, m a * Φ.E a b * u b, ?_⟩
    simp only [IntMatrixBilinearForm, rq, zc, Pi.smul_apply]; simp only [nsmul_eq_mul]; push_cast
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have he : (((32 * k % N).toNat : ℕ) : ℤ) = 32 * k % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hN))
  have he' : (((32 * k % N).toNat : ℕ) : ℂ) = ((32 * k % N : ℤ) : ℂ) := by
    exact_mod_cast he
  have hc : exp (8 * Real.pi * I * IntMatrixBilinearForm Φ.E (rq N (8 • m)) (zc u)) = ee (1 / N) ^ (32 * k % N).toNat := by
    rw [hk, ee, ← Complex.exp_nat_mul, Complex.exp_eq_exp_iff_exists_int]
    refine ⟨32 * k / N, ?_⟩
    rw [he', Int.emod_def]; push_cast
    linear_combination (2 * Real.pi * I * ((32 * k / N : ℤ) : ℂ)) * mul_inv_cancel₀ hN'
  refine ⟨(32 * k % N).toNat, fun i α => ?_⟩
  funext τ
  have hΨ : Φ.Ψ i (rq N (8 • m')) τ = fun z => exp (8 * Real.pi * I * IntMatrixBilinearForm Φ.E (rq N (8 • m)) (zc u)) * Φ.Ψ i (rq N (8 • m)) τ z := by
    funext z; rw [hrq]; exact psi_per h i _ u τ.2 z
  simp only [dz, Pi.mul_apply, Pi.pow_apply, ze]
  rw [hΨ, coeff_taylorSeries_const_mul, hc]; ring

theorem thetaJet_level_smul (h : Φ.Fam l) (hN : N ≠ 0) (m) : dz Φ N ((N : ℤ) • m) = dz Φ N 0 := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : rq N (8 • ((N : ℤ) • m)) = 0 + zc (8 • m) := by
    funext s; simp only [rq, zc, Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.zero_apply, zero_add]
    simp only [nsmul_eq_mul]; push_cast
    linear_combination (8 * (m s : ℂ)) * mul_inv_cancel₀ hN'
  have h0 : rq N (8 • (0 : Fin (g + g) → ℤ)) = 0 := by funext s; simp [rq]
  funext i α τ
  simp only [dz]
  rw [h1, h0]
  have e : Φ.Ψ i (0 + zc (8 • m)) τ = Φ.Ψ i 0 τ := by
    funext z; rw [psi_per h i 0 m τ.2 z]; simp [IntMatrixBilinearForm]
  rw [e]

theorem exists_thetaJet_zero_ne_zero (h : Φ.Fam l) (m) (τ : Φ.T) : ∃ i, dz Φ N m i 0 τ ≠ 0 := by
  obtain ⟨Θ, -, -, -, -, hθ⟩ := h.klein τ τ.2
  obtain ⟨i, hi⟩ := Θ.nz (Φ.P τ *ᵥ rq N (8 • m) + 0)
  refine ⟨i, ?_⟩
  rw [thetaJet_zero]; simp only [Raw.Y, Raw.Ψ]
  rw [hθ] at hi
  exact mul_ne_zero (Complex.exp_ne_zero _) hi

theorem torsionThetaValue_zero (M : ℕ) (i) (y : Fin n → ℂ) : Φ.Y M 0 i y = Φ.θ i y 0 := by
  have e : rq M (0 : Fin (g + g) → ℤ) = 0 := by funext s; simp [rq]
  simp [Raw.Y, Raw.Ψ, e]

theorem apt_fibreDerivative_prime_level (h : Std Φ K l) (ν : ℕ) : Apt (LevelRing Φ K l) l (l ^ ν) (dz Φ (l ^ ν)) := by
  intro u hu hnu
  rcases ν with _ | ν
  · exact absurd (fun s => by simp) hnu
  have hl : l ≠ 0 := h.fam.b_dvd.1.pos.ne'
  have hl' : (l : ℤ) ≠ 0 := by exact_mod_cast hl
  have hdvd : ∀ s, ((l : ℤ) ^ ν) ∣ u s := fun s => by
    have := hu s
    push_cast at this
    rw [pow_succ'] at this
    exact (mul_dvd_mul_iff_left hl').mp this
  choose v hv using fun s => (show ∃ c, u s = (l : ℤ) ^ ν * c from hdvd s)
  have hu' : u = ((l ^ ν : ℕ) : ℤ) • v := funext fun s => by simp [hv s]
  have hnv : ¬ ∀ s, (l : ℤ) ∣ v s := fun H => hnu fun s => by
    rw [hv s]; push_cast; rw [pow_succ]; exact mul_dvd_mul_left _ (H s)
  obtain ⟨r, hr, hsum⟩ := h.fam.apart v hnv
  have hZ : ∀ w, dz Φ (l ^ (ν + 1)) (((l ^ ν : ℕ) : ℤ) • w) = dz Φ l w := fun w => by
    rw [pow_succ]; exact thetaJet_mul_level (pow_ne_zero _ hl) w
  have h0 : dz Φ (l ^ (ν + 1)) 0 = dz Φ l 0 := by
    have := hZ 0; rwa [smul_zero] at this
  have key : ∀ F ∈ Algebra.adjoin Φ.Reg {f | ∃ m i, f = Φ.Y l m i}, (fun τ : Φ.T => F τ) ∈ LevelRing Φ K l := by
    intro F hF
    induction hF using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨m, i, rfl⟩ := hx
      have := thetaJet_zero_mem_levelRing Φ K l m i; rwa [thetaJet_zero] at this
    | algebraMap c => exact regularRing_le_levelRing Φ K l (reg_mem h c)
    | add x y _ _ hx hy => exact Subring.add_mem _ hx hy
    | mul x y _ _ hx hy => exact Subring.mul_mem _ hx hy
  refine ⟨fun s τ => r s τ, fun s => key _ (hr s), ?_⟩
  funext τ
  have := hsum τ τ.2
  rw [hu', hZ, h0]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, thetaJet_zero, torsionThetaValue_zero]
  exact this

theorem apt_fibreDerivative_primePow_level (h : Std Φ K l) (ν : ℕ) : Apt (LevelRing Φ K (l ^ ν)) l (l ^ ν) (dz Φ (l ^ ν)) := by
  intro u hu hnu
  rcases ν with _ | ν
  · exact absurd (fun s => by simp) hnu
  obtain ⟨r, hr, hs⟩ := apt_fibreDerivative_prime_level h (ν + 1) u hu hnu
  have hl : l ≠ 0 := h.fam.b_dvd.1.pos.ne'
  have hle : LevelRing Φ K l ≤ LevelRing Φ K (l ^ (ν + 1)) := by rw [pow_succ]; exact levelRing_le_levelRing_mul (pow_ne_zero _ hl)
  exact ⟨r, fun s => hle (hr s), hs⟩

theorem inv_reg (h : Φ.Fam l) (ν : ℕ) : ∃ u ∈ RegK Φ K, u * ((2 * l ^ ν : ℕ) : BaseFunction Φ) = 1 := by
  obtain ⟨-, hb, hdvd⟩ := h.b_dvd
  have hd : 2 * l ^ ν ∣ Φ.b ^ (ν + 1) := by
    rw [pow_succ']
    exact mul_dvd_mul (dvd_trans (dvd_mul_right 2 l) hdvd) (pow_dvd_pow_of_dvd (dvd_trans (dvd_mul_left l 2) hdvd) ν)
  obtain ⟨k, hk⟩ := hd
  have hbinv : (fun _ : Φ.T => (Φ.b : ℂ)⁻¹) ∈ RegK Φ K := Subring.subset_closure (Or.inr (by simp))
  refine ⟨(k : BaseFunction Φ) * (fun _ => (Φ.b : ℂ)⁻¹) ^ (ν + 1),
    Subring.mul_mem _ (natCast_mem _ k) (Subring.pow_mem _ hbinv _), ?_⟩
  funext τ
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.natCast_apply, Pi.one_apply]
  have hb' : (Φ.b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have hk' : (Φ.b : ℂ) ^ (ν + 1) = ((2 * l ^ ν : ℕ) : ℂ) * k := by exact_mod_cast hk
  rw [inv_pow, show (k : ℂ) * ((Φ.b : ℂ) ^ (ν + 1))⁻¹ * ((2 * l ^ ν : ℕ) : ℂ) =
    (((2 * l ^ ν : ℕ) : ℂ) * k) * ((Φ.b : ℂ) ^ (ν + 1))⁻¹ by ring, ← hk', mul_inv_cancel₀ (pow_ne_zero _ hb')]

end MumfordTateTateForms.LG
