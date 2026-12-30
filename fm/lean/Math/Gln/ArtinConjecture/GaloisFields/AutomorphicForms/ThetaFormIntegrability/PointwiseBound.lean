import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ThetaFormIntegrability.Vanishing
set_option autoImplicit false
open NumberField Matrix MeasureTheory Complex ArtinSoluble.Z.K Metric
open scoped Classical ComplexOrder ContDiff
noncomputable section
namespace ArtinGaloisProofs.OmegaIntegrability
open ArtinGalois.Z ArtinGalois.QuotientStokesForms ArtinGaloisProofs.StabilizerFiniteness ArtinGaloisProofs.ThetaIntegralHolomorphy
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N)

lemma norm_cf_le (η : X.ValuedDifferentialForm X.q) (v : Fin X.q → X.H) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (d s t : X.δ) (z : X.Z) :
    ‖cf X η v τ d s t z‖ ≤ ‖(cst X)⁻¹‖ * ‖ηv X η v τ z t‖ := by
  have h1 : ‖((Equiv.Perm.sign τ : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
  have h2 : ‖sg X‖ = 1 := by simp [sg]
  have h3 : ‖(Pi.single d 1 : X.δ → ℂ) s‖ ≤ 1 := by
    by_cases h : s = d
    · subst h; simp
    · simp [Pi.single_apply, h]
  simp only [cf, norm_mul, h1, h2, mul_one]
  calc ‖(cst X)⁻¹‖ * ‖(Pi.single d 1 : X.δ → ℂ) s‖ * ‖ηv X η v τ z t‖ ≤ ‖(cst X)⁻¹‖ * 1 * ‖ηv X η v τ z t‖ := by
        gcongr
    _ = _ := by ring

theorem pb (hD : ArtinGalois.OmegaClosedThetaDecay.ThD) (hP : PullbackHasSum)
    {P : ∀ σ, Matrix (Fin N) (Fin N) ℂ → Matrix (Fin (X.d σ)) (Fin (X.d σ)) ℂ}
    (hPol : X.IsPol P) {φ : Setup.Test (K := K) (N := N)} (hφ : X.IsTest φ) {η : X.ValuedDifferentialForm X.q}
    (hη : X.Closed false η) (a : FiniteAdelicGeneralLinear₂ K N) (v : Fin X.q → X.H) {C : Set X.H} (hC : IsCompact C)
    (hCc : C ⊆ X.cone) (A : Finset (FiniteAdelicGeneralLinear₂ K N)) {x₀ : X.H} {ρ : ℝ} (hcb : closedBall x₀ ρ ⊆ X.cone) (k : ℕ) :
    ∃ c' : ℝ, ∀ x ∈ ball x₀ ρ, ∀ z ∈ ConeAsCompactUnion X C ×ˢ ClassesOfFinset X A,
      ‖iteratedFDeriv ℝ k (fun x => omI X φ η x a v z) x‖ ≤
        c' * (1 + ‖z.1‖) ^ (-((Module.finrank ℝ X.H : ℝ) + 1)) := by
  set Rr : ℝ := (Module.finrank ℝ X.H : ℝ) + 1 with hRr
  set n := Fintype.card X.ι
  set M : ℕ := X.q + k + n + Module.finrank ℝ X.H + 1 with hM
  obtain ⟨c2, hc2⟩ := hC.exists_bound_of_continuousOn continuousOn_id
  set c2' := max c2 0
  have hηc : ∀ (a' : FiniteAdelicGeneralLinear₂ K N) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (t : X.δ),
      ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ C, ‖η y a' (fun i => (ThetaFormArgumentVectors X v (τ (.inr i))).2) t‖ ≤ B := fun a' τ t =>
    bdd_on hC ((continuous_apply t).comp_continuousOn ((continuous_eval_const _).comp_continuousOn
      ((hη.smooth a').continuousOn.mono hCc)))
  choose Bη hBη0 hBη using hηc
  have hth : ∀ (a₀ : FiniteAdelicGeneralLinear₂ K N) (τ : Equiv.Perm (X.ι ⊕ Fin X.q)) (s t : X.δ), ∃ c : ℝ, ∀ x ∈ ball x₀ ρ, ∀ y ∈ C,
      ∀ r : ℝ, 0 < r → ‖iteratedFDeriv ℝ k (Θf X (αf X P φ a (QuotientGroup.mk a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out s t)
        (wτ X v τ) (r • y)) x‖ ≤ c * (max 1 r) ^ (k + n) * (min r r⁻¹) ^ M := fun a₀ τ s t =>
    thBound X hD (good_of X hP hPol hφ a _ s t) (dom_of X hP hPol hφ a) (wτ X v τ) hcb hC hCc k M
  choose cΘ hcΘ using hth
  set BT := ∑ a₀ ∈ A, ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ∑ t : X.δ,
    Bη (QuotientGroup.mk a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out τ t with hBT
  set CT := ∑ a₀ ∈ A, ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ∑ s : X.δ, ∑ t : X.δ, |cΘ a₀ τ s t| with hCT
  have hBT0 : 0 ≤ BT := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    hBη0 _ _ _
  have hCT0 : 0 ≤ CT := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨Fintype.card (ThetaSumIndex X) * (‖(cst X)⁻¹‖ * BT * CT) * (1 + c2') ^ Rr, fun x hx z hzE => ?_⟩
  have hxc : x ∈ X.cone := hcb (ball_subset_closedBall hx)
  obtain ⟨r, hr, y, hy, hzy⟩ := Sc_mem X hzE.1
  obtain ⟨a₀, ha₀, hza⟩ := hzE.2
  have hz : z.1 ∈ X.cone := Sc_cone X hCc hzE.1
  have hyc : y ∈ X.cone := hCc hy
  rw [omI_iter X hP hPol hφ η a v z hz hxc k]
  refine (gz_iterated_bound_of_isPol X hD hP hPol hφ η a v z hz hxc k).trans ?_
  have hterm : ∀ p : ThetaSumIndex X, ‖cf X η v p.2.1 p.1 p.2.2.1 p.2.2.2 z‖ *
      ‖iteratedFDeriv ℝ k (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1) x‖ ≤
        (‖(cst X)⁻¹‖ * BT * CT) * ((r⁻¹) ^ X.q * (max 1 r) ^ (k + n) * (min r r⁻¹) ^ M) := by
    intro p
    have hηv : ‖ηv X η v p.2.1 z p.2.2.2‖ ≤ (r⁻¹) ^ X.q * BT := by
      simp only [ηv, hzy, hza]
      rw [eta_scale X hη hr hyc, Pi.smul_apply, norm_smul, norm_pow, norm_inv, Real.norm_of_nonneg hr.le]
      gcongr
      refine (hBη _ _ _ y hy).trans ?_
      rw [hBT]
      refine (Finset.single_le_sum (f := fun τ => ∑ t : X.δ, Bη (QuotientGroup.mk a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out τ t)
        (fun _ _ => Finset.sum_nonneg fun _ _ => hBη0 _ _ _) (Finset.mem_univ p.2.1)).trans' ?_ |>.trans ?_
      · exact Finset.single_le_sum (f := fun t => Bη (QuotientGroup.mk a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out p.2.1 t)
          (fun _ _ => hBη0 _ _ _) (Finset.mem_univ _)
      · exact Finset.single_le_sum (f := fun a₀ => ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ∑ t : X.δ,
          Bη (QuotientGroup.mk a₀ : FiniteAdelicGeneralLinear₂ K N ⧸ X.U).out τ t)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hBη0 _ _ _) ha₀
    have hΘ : ‖iteratedFDeriv ℝ k (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1) x‖ ≤
        CT * (max 1 r) ^ (k + n) * (min r r⁻¹) ^ M := by
      rw [hzy, hza]
      refine (hcΘ a₀ p.2.1 p.2.2.1 p.2.2.2 x hx y hy r hr).trans ?_
      gcongr
      refine (le_abs_self _).trans ?_
      rw [hCT]
      refine (Finset.single_le_sum (f := fun s => ∑ t : X.δ, |cΘ a₀ p.2.1 s t|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ p.2.2.1)).trans' ?_ |>.trans ?_
      · exact Finset.single_le_sum (f := fun t => |cΘ a₀ p.2.1 p.2.2.1 t|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ _)
      · refine (Finset.single_le_sum (f := fun τ => ∑ s : X.δ, ∑ t : X.δ, |cΘ a₀ τ s t|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.mem_univ p.2.1)).trans ?_
        exact Finset.single_le_sum (f := fun a₀ => ∑ τ : Equiv.Perm (X.ι ⊕ Fin X.q), ∑ s : X.δ, ∑ t : X.δ,
          |cΘ a₀ τ s t|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _) ha₀
    have hmin : 0 ≤ (min r r⁻¹) ^ M := pow_nonneg (le_min hr.le (inv_nonneg.2 hr.le)) _
    calc ‖cf X η v p.2.1 p.1 p.2.2.1 p.2.2.2 z‖ *
          ‖iteratedFDeriv ℝ k (Θf X (αf X P φ a z.2.out p.2.2.1 p.2.2.2) (wτ X v p.2.1) z.1) x‖
        ≤ (‖(cst X)⁻¹‖ * ((r⁻¹) ^ X.q * BT)) * (CT * (max 1 r) ^ (k + n) * (min r r⁻¹) ^ M) := by
          gcongr
          exact (norm_cf_le X η v _ _ _ _ z).trans (by gcongr)
      _ = _ := by ring
  refine (Finset.sum_le_sum fun p _ => hterm p).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hkey := key_ineq (e := -(X.q : ℝ)) (Rr := Rr) hr (norm_nonneg z.1) (le_max_right c2 0)
    (by rw [hzy, norm_smul, Real.norm_of_nonneg hr.le, mul_comm]; gcongr; exact (hc2 y hy).trans (le_max_left _ _))
    (by positivity) (k + n) M (by rw [abs_neg, Nat.abs_cast, hRr, hM]; push_cast; linarith)
  have e1 : (r⁻¹) ^ X.q = r ^ (-(X.q : ℝ)) := by rw [Real.rpow_neg hr.le, Real.rpow_natCast, inv_pow]
  rw [e1]
  have hA : 0 ≤ ‖(cst X)⁻¹‖ * BT * CT := mul_nonneg (mul_nonneg (norm_nonneg _) hBT0) hCT0
  calc (Fintype.card (ThetaSumIndex X) : ℝ) * (‖(cst X)⁻¹‖ * BT * CT *
        (r ^ (-(X.q : ℝ)) * (max 1 r) ^ (k + n) * (min r r⁻¹) ^ M))
      ≤ (Fintype.card (ThetaSumIndex X) : ℝ) * (‖(cst X)⁻¹‖ * BT * CT * ((1 + c2') ^ Rr * (1 + ‖z.1‖) ^ (-Rr))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkey hA) (Nat.cast_nonneg _)
    _ = _ := by ring

end ArtinGaloisProofs.OmegaIntegrability
