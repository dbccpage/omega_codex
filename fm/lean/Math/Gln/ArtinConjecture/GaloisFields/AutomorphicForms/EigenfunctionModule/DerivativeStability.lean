import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigenfunctionModule.FiniteArchimedeanFactors
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EigenfunctionModule₂
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem der_zero [IsTotallyComplex k] (l : List (LieAlgebraBasisIndex k r)) : der l (0 : RamanujanSelberg.G k r → ℂ) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [der_cons, ih]; funext g; simp [RamanujanSelberg.lie]

theorem der_add [IsTotallyComplex k] (φ ψ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAtInfinity₃ φ) (hψ : IsSmoothAtInfinity₃ ψ) (l : List (LieAlgebraBasisIndex k r)) :
    der l (φ + ψ) = der l φ + der l ψ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [der_cons, der_cons, der_cons, ih]; funext g
    simp only [RamanujanSelberg.lie, Pi.add_apply]
    exact deriv_add ((hφ l).2 a g) ((hψ l).2 a g)

theorem der_smul [IsTotallyComplex k] (c : ℂ) (φ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAtInfinity₃ φ) (l : List (LieAlgebraBasisIndex k r)) :
    der l (c • φ) = c • der l φ := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [der_cons, der_cons, ih]; funext g
    simp only [RamanujanSelberg.lie, Pi.smul_apply, smul_eq_mul]
    exact deriv_const_mul c ((hφ l).2 a g)

theorem moDerLin : ArtinGalois.AutomorphicHeckeAnalysis.Mo.DerivativesLinearOnGood := by
  intro k _ _ _ r Z hr l φ ψ c hφ hψ
  exact ⟨der_add φ ψ hφ.1 hψ.1 l, der_smul c φ hφ.1 l⟩

theorem valued_natCast_le_one₃ (v : RamanujanSelberg.Pl k) (M : ℕ) : Valued.v ((M : v.adicCompletion k)) ≤ 1 := by
  induction M with
  | zero => simp
  | succ n ih => push_cast; exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

theorem lev_mul (L M : ℕ) (w : RamanujanSelberg.G k r → ℂ) (h : Lev L w) : Lev (L * M) w := by
  intro u hu hv g
  refine h u hu (fun v => ⟨(hv v).1, fun i j => ((hv v).2 i j).trans ?_⟩) g
  push_cast
  rw [map_mul]
  exact mul_le_of_le_one_right' (valued_natCast_le_one₃ v M)

theorem htI_ge [IsTotallyComplex k] (g : RamanujanSelberg.G k r) : 1 ≤ htI g := by
  unfold htI
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ?_)
  positivity

theorem smooth_add₃ [IsTotallyComplex k] (φ ψ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAtInfinity₃ φ) (hψ : IsSmoothAtInfinity₃ ψ) : IsSmoothAtInfinity₃ (φ + ψ) := by
  intro l
  rw [der_add φ ψ hφ hψ l]
  exact ⟨(hφ l).1.add (hψ l).1, fun a g => ((hφ l).2 a g).add ((hψ l).2 a g)⟩

theorem smooth_smul₂ [IsTotallyComplex k] (c : ℂ) (φ : RamanujanSelberg.G k r → ℂ) (hφ : IsSmoothAtInfinity₃ φ) : IsSmoothAtInfinity₃ (c • φ) := by
  intro l
  rw [der_smul c φ hφ l]
  exact ⟨(hφ l).1.const_smul c, fun a g => ((hφ l).2 a g).const_mul c⟩

theorem moGoodLin : ArtinGalois.AutomorphicHeckeAnalysis.Mo.GoodFunctionsSubspace := by
  intro k _ _ _ r Z hr
  refine ⟨⟨fun l => ?_, fun _ _ => rfl, ⟨1, one_pos, fun _ _ _ _ => rfl⟩, fun Ω _ => ⟨0, fun l => ⟨0, fun a _ b _ g _ => ?_⟩⟩⟩,
    fun φ ψ hφ hψ => ?_, fun c φ hφ => ?_⟩
  · rw [der_zero]; exact ⟨continuous_const, fun _ _ => differentiableAt_const _⟩
  · rw [der_zero]; simp
  · obtain ⟨L1, hL1, hl1⟩ := hφ.2.2.1
    obtain ⟨L2, hL2, hl2⟩ := hψ.2.2.1
    refine ⟨smooth_add₃ φ ψ hφ.1 hψ.1, fun a g => by simp [hφ.2.1 a g, hψ.2.1 a g], ⟨L1 * L2, Nat.mul_pos hL1 hL2, ?_⟩, ?_⟩
    · intro u hu hv g
      have e1 := lev_mul L1 L2 φ hl1 u hu hv g
      have e2 := (mul_comm L2 L1 ▸ lev_mul L2 L1 ψ hl2) u hu hv g
      simp [e1, e2]
    · intro Ω hΩ
      obtain ⟨A1, hA1⟩ := hφ.2.2.2 Ω hΩ
      obtain ⟨A2, hA2⟩ := hψ.2.2.2 Ω hΩ
      refine ⟨max A1 A2, fun l => ?_⟩
      obtain ⟨C1, hC1⟩ := hA1 l
      obtain ⟨C2, hC2⟩ := hA2 l
      refine ⟨max C1 0 + max C2 0, fun a ha b hb g hg => ?_⟩
      rw [der_add φ ψ hφ.1 hψ.1 l, Pi.add_apply]
      have h1 := hC1 a ha b hb g hg
      have h2 := hC2 a ha b hb g hg
      have hh := htI_ge g
      have p1 : htI g ^ A1 ≤ htI g ^ max A1 A2 := Real.rpow_le_rpow_of_exponent_le hh (le_max_left _ _)
      have p2 : htI g ^ A2 ≤ htI g ^ max A1 A2 := Real.rpow_le_rpow_of_exponent_le hh (le_max_right _ _)
      have q1 : 0 ≤ htI g ^ A1 := Real.rpow_nonneg (by linarith) _
      have q2 : 0 ≤ htI g ^ A2 := Real.rpow_nonneg (by linarith) _
      calc ‖der l φ (a * g * b) + der l ψ (a * g * b)‖ ≤ ‖der l φ (a * g * b)‖ + ‖der l ψ (a * g * b)‖ := norm_add_le _ _
        _ ≤ max C1 0 * htI g ^ A1 + max C2 0 * htI g ^ A2 := by
          gcongr
          · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q1)
          · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) q2)
        _ ≤ max C1 0 * htI g ^ max A1 A2 + max C2 0 * htI g ^ max A1 A2 := by
          gcongr
        _ = _ := by ring
  · refine ⟨smooth_smul₂ c φ hφ.1, fun a g => by simp [hφ.2.1 a g], hφ.2.2.1.imp fun L hL => ⟨hL.1, fun u hu hv g => ?_⟩, ?_⟩
    · simp [hL.2 u hu hv g]
    · intro Ω hΩ
      obtain ⟨A, hA⟩ := hφ.2.2.2 Ω hΩ
      refine ⟨A, fun l => ?_⟩
      obtain ⟨C, hC⟩ := hA l
      refine ⟨‖c‖ * C, fun a ha b hb g hg => ?_⟩
      rw [der_smul c φ hφ.1 l, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc ‖c‖ C]
      exact mul_le_mul_of_nonneg_left (hC a ha b hb g hg) (norm_nonneg c)

theorem der_app [IsTotallyComplex k] (l l' : List (LieAlgebraBasisIndex k r)) (w : RamanujanSelberg.G k r → ℂ) : der l' (der l w) = der (l' ++ l) w := by
  simp only [der, List.foldr_append]

theorem der_left [IsTotallyComplex k] (γ : RamanujanSelberg.G k r) (F : RamanujanSelberg.G k r → ℂ) (hF : ∀ g, F (γ * g) = F g)
    (l : List (LieAlgebraBasisIndex k r)) : ∀ g, der l F (γ * g) = der l F g := by
  induction l with
  | nil => exact hF
  | cons a l ih =>
    intro g; rw [der_cons]; simp only [RamanujanSelberg.lie]; congr 1; funext t; rw [mul_assoc, ih]

theorem moGoodDer : ArtinGalois.AutomorphicHeckeAnalysis.Mo.GoodUnderDerivatives := by
  intro k _ _ _ r Z hr φ l hφ
  refine ⟨fun l' => ?_, fun a g => der_left a.1 φ (hφ.2.1 a) l g, hφ.2.2.1.imp fun L hL => ⟨hL.1, fun u hu hv g => ?_⟩,
    fun Ω hΩ => ?_⟩
  · rw [der_app]; exact hφ.1 (l' ++ l)
  · have h := der_tr u hu φ l
    have e : (fun a => φ (a * u)) = φ := funext fun a => hL.2 u hu hv a
    rw [e] at h
    exact (congrFun h g).symm
  · obtain ⟨A, hA⟩ := hφ.2.2.2 Ω hΩ
    exact ⟨A, fun l' => by rw [der_app]; exact hA (l' ++ l)⟩

end ArtinGaloisProofs.EigenfunctionModule₂
