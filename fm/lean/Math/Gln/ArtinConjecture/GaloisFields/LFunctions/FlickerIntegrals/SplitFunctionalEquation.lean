import Gln.ArtinConjecture.GaloisFields.PadicGroups.LocalIdentity.SplitSlices
import Gln.ArtinConjecture.GaloisFields.LFunctions.FlickerIntegrals.LaurentRatio
set_option autoImplicit false
open NumberField Matrix MeasureTheory LocalCorrespondence LocalCorrespondence.LF Polynomial
noncomputable section
namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.a5_l5s
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

theorem flickerIntegral_tr {G : Glob F k} (Q : QS G) {r : ℕ} (c : Q.y.Kˣ) : ∃ (C : ℂ) (j : ℤ), C ≠ 0 ∧
    ∀ (K : ℂ) (W₁ W₂ : Q.x.G (r + 1) → ℂ) (Fs : (Fin (r + 1) → Q.y.K) → ℂ) (z : ℂ),
      LocalCorrespondence.iwasawaIntegral₂ Q.Dy (fun h => K * (W₂ (upE Q.e (diagonalUnit (tA c) * h)) * W₁ (upE Q.e (diagonalUnit (tA c) * h)) *
        Fs (h.val (Fin.last r)) * ((‖h.val.det‖ : ℝ) : ℂ) ^ z)) =
      K * C * X0 Q.y z ^ j * Q.flickerIntegral W₁ W₂ Fs z := by
  obtain ⟨C, hC, hC'⟩ := integral_diagonalUnit_left_translate Q.Dy (tA (r := r) c)
  obtain ⟨j, hj⟩ := norm_det (y := Q.y) (tA (r := r) c)
  refine ⟨C, -j, hC, fun K W₁ W₂ Fs z => ?_⟩
  rw [QS.flickerIntegral]
  set A : Q.y.G (r + 1) := diagonalUnit (tA c) with hA
  have e1 : K * C * X0 Q.y z ^ (-j) = (K * X0 Q.y z ^ (-j)) * C := by ring
  rw [e1, ← hC']
  congr 1
  funext h
  have hl : (A * h).val (Fin.last r) = h.val (Fin.last r) := by
    funext i
    rw [Units.val_mul, hA, diagonalUnit_val, Matrix.diagonal_mul, tA_last_eq_one]
    simp
  have hn : ((‖Q.e.f (A * h).val.det‖ : ℝ) : ℂ) ^ z = X0 Q.y z ^ j * ((‖h.val.det‖ : ℝ) : ℂ) ^ z := by
    rw [norm_f Q.e Q.deg1, Units.val_mul, Matrix.det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), hj]
    rfl
  simp only [QS.up, LocalFunctionalEquation.ev_val]
  rw [hl, hn]
  have hX : X0 Q.y z ^ (-j) * X0 Q.y z ^ j = 1 := by
    rw [← zpow_add₀ (negCpow_variable_ne_zero z), neg_add_cancel, zpow_zero]
  show _ = K * X0 Q.y z ^ (-j) * (W₁ (upE Q.e (A * h)) * W₂ (upE Q.e (A * h)) * _ * _)
  linear_combination (-(K * W₁ (upE Q.e (A * h)) * W₂ (upE Q.e (A * h)) * Fs (h.val (Fin.last r)) *
    ((‖h.val.det‖ : ℝ) : ℂ) ^ z)) * hX

theorem split_flicker_functional_equation : ArtinGalois.EllipticWhittakerLocal.L5S (F := F) (k := k) := by
  intro G Q r σ₁ σ₂ g₁ g₂
  have hc0 : (eqv Q.e Q.deg1).symm (2 * algebraMap k (LocalCorrespondence.lf Q.w).K G.δ) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (RingEquiv.injective _), mul_eq_zero, not_or]
    exact ⟨two_ne_zero, (_root_.map_ne_zero _).2 G.δne⟩
  set c : Q.y.Kˣ := Units.mk0 _ hc0
  have hψ : ∀ a, Q.Dy.ψ a = Q.D.ψ (Q.e.f (c.val * a)) := fun a => by
    rw [Q.psiF, map_mul Q.e.f]
    congr 2
    exact ((eqv Q.e Q.deg1).apply_symm_apply _).symm
  have hψ' : ∀ a, Q.Dy.ψ⁻¹ a = Q.D.ψ⁻¹ (Q.e.f (c.val * a)) := fun a => by
    rw [AddChar.inv_apply, AddChar.inv_apply, hψ, mul_neg, map_neg]
  have cx : Continuous (Q.D.ψ⁻¹ : AddChar Q.x.K Circle) :=
    (Q.D.cont.comp continuous_neg).congr fun a => (AddChar.inv_apply _ _).symm
  have cy : Continuous (Q.Dy.ψ⁻¹ : AddChar Q.y.K Circle) :=
    (Q.Dy.cont.comp continuous_neg).congr fun a => (AddChar.inv_apply _ _).symm
  have p₁ := pull_gen Q.e Q.deg1 c σ₁ g₁ _ cx (inv_ne_one.2 Q.D.ne) _ cy (inv_ne_one.2 Q.Dy.ne) hψ'
  have p₂ := pull_gen Q.e Q.deg1 c σ₂ g₂ _ Q.D.cont Q.D.ne _ Q.Dy.cont Q.Dy.ne hψ
  set τ₁ := pullbackIrreducible Q.e Q.deg1 σ₁
  set τ₂ := pullbackIrreducible Q.e Q.deg1 σ₂
  have w : ∀ τ : LocalCorrespondence.Irr Q.y (r + 1), τ.Generic → LocalHarmonicAnalysis.WhittakerTypeLFactors.HasWhittakerTypeFunctional τ.rp Q.Dy.ψ := fun τ g =>
    LocalHarmonicAnalysis.WhittakerTypeLFactors.wt_good Q.Dy.cont Q.Dy.ne (LocalCorrespondence.generic_induced_data_holds.good _ _ τ) ((LocalCorrespondence.generic_induced_data_holds.gen _ _ τ _ Q.Dy.cont Q.Dy.ne).1 g)
  obtain ⟨P, Pd, ε, hLE⟩ := LocalHarmonicAnalysis.WhittakerTypeLFactors.exists_LE (Nat.succ_pos r) (Nat.succ_pos r) (w τ₂ p₂) (w τ₁ p₁)
  obtain ⟨hP, hPd⟩ := LocalCorrespondence.LocalPairPullback.le_one hLE
  have hP0 : P ≠ 0 := fun h => by simp [h] at hP
  have hPd0 : Pd ≠ 0 := fun h => by simp [h] at hPd
  obtain ⟨ω, -, hω⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ _ _ τ₁
  obtain ⟨ω₁, -, hω₁⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ _ _ σ₁
  obtain ⟨ω₂, -, hω₂⟩ := LocalCorrespondence.generic_induced_data_holds.auxiliary_fact₂ _ _ σ₂
  have hFE := ((LocalCorrespondence.Fin1.aux_term_four Q.y Q.Dy _ _ τ₂ τ₁ _ _ _).2
    (LocalCorrespondence.Fin1.jacquet_piatetski_shapiro_shalika_second_property Q.y Q.Dy.ψ _ _ τ₂ τ₁ P Pd ε Q.Dy.cont Q.Dy.ne (Nat.succ_pos r) p₂ p₁ hLE) ω hω).2 r rfl rfl
  obtain ⟨C, j, hC, hCj⟩ := flickerIntegral_tr Q (r := r) c
  set u : ℂ := (ω₂ (Units.map (Q.e.f : Q.y.K →* Q.x.K) (c ^ r)) : ℂ) *
    (ω₁ (Units.map (Q.e.f : Q.y.K →* Q.x.K) (c ^ r)) : ℂ)
  have hu : u ≠ 0 := mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)
  obtain ⟨pa, pb, hpb, H⟩ := ratio hFE hP0 hPd0 hC (mul_ne_zero hu hC) j
  refine ⟨pa, pb, hpb, fun W₁ hW₁ W₂ hW₂ Fs hl hs => ?_⟩
  refine H (RankinSelbergIntegralEqualRank Q.Dy (mv Q.e c W₂) (mv Q.e c W₁) Fs)
    (RankinSelbergIntegralEqualRank Q.Dy (tilde (mv Q.e c W₂)) (tilde (mv Q.e c W₁)) (hat Q.Dy Fs))
    (Q.flickerIntegral W₁ W₂ Fs) (Q.dualFlickerIntegral W₁ W₂ Fs)
    ⟨_, transport_mem_whittakerModel_pullback Q.e Q.deg1 c σ₂ _ _ hψ hW₂, _, transport_mem_whittakerModel_pullback Q.e Q.deg1 c σ₁ _ _ hψ' hW₁, Fs, hl, hs, rfl⟩
    (fun z => ?_) fun z => ?_
  · have := hCj 1 W₁ W₂ Fs z
    simp only [one_mul] at this
    exact this
  · rw [QS.dualFlickerIntegral, ← hCj u (tilde W₁) (tilde W₂) (hat Q.Dy Fs) z]
    show LocalCorrespondence.iwasawaIntegral₂ Q.Dy _ = LocalCorrespondence.iwasawaIntegral₂ Q.Dy _
    congr 1
    funext h
    rw [mv_tilde Q.e c σ₂ ω₂ hω₂ _ hW₂, mv_tilde Q.e c σ₁ ω₁ hω₁ _ hW₁]
    ring

end ArtinGalois.EllipticWhittakerLocal
