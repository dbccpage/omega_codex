import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.MackeyCoefficient
import Gln.ArtinConjecture.GaloisFields.PadicGroups.DeepLevelTestFunctions.MinorBounds
set_option autoImplicit false
open MeasureTheory Matrix Filter NumberField
open scoped Topology
noncomputable section
namespace ArtinGaloisProofs.DeepPlaceGluing
open ArtinGalois.EllipticWhittakerLocal
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k] {G : Glob F k} (Q : QS G) {m : ℕ}

theorem fld {L : Type} [Field L] (a b d M : L) (ha : a ≠ 0) (hb : b ≠ 0) (h : a * d * b⁻¹ = d) :
    a * (d + a⁻¹ * (M - d) * b) * b⁻¹ = M := by
  rw [mul_add, add_mul, h, ← mul_assoc, mul_inv_cancel_left₀ ha, mul_inv_cancel_right₀ hb]
  ring

theorem unipotentQuotientIntegral_mul_left {x : LocalCorrespondence.LF} {n : ℕ} (D : LocalCorrespondence.Ms x) (f : x.G n → ℂ) (c : ℂ) :
    LocalCorrespondence.iwasawaIntegral₂ D (fun g => c * f g) = c * LocalCorrespondence.iwasawaIntegral₂ D f := by
  have he : ∀ M : Matrix (Fin n) (Fin n) x.K, LocalCorrespondence.ev (fun g => c * f g) M = c * LocalCorrespondence.ev f M := fun M => by
    unfold LocalCorrespondence.ev
    split_ifs
    · rfl
    · rw [mul_zero]
  simp only [LocalCorrespondence.iwasawaIntegral₂, he, integral_const_mul, mul_left_comm _ c, tsum_mul_left]

theorem per_mul (W₁ W₂ : Q.x.G (m + 1) → ℂ) (c : ℂ) : Q.per W₁ (fun a => c * W₂ a) = c * Q.per W₁ W₂ := by
  have he : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K, LocalCorrespondence.ev (fun g => c * W₂ g) M = c * LocalCorrespondence.ev W₂ M := fun M => by
    unfold LocalCorrespondence.ev
    split_ifs
    · rfl
    · rw [mul_zero]
  unfold QS.per
  rw [← unipotentQuotientIntegral_mul_left]
  refine congrArg (LocalCorrespondence.iwasawaIntegral₂ Q.Dy) (funext fun h => ?_)
  rw [he, mul_left_comm]

theorem whittaker_mul_scalarMatrix {σ : LocalCorrespondence.Irr Q.x (m + 1)} {ψ : AddChar Q.x.K Circle} {ω : Q.x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω)
    {W : Q.x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) (z : Q.x.Kˣ) (g : Q.x.G (m + 1)) :
    W (g * RamanujanSelberg.blockScalarDiagonal (m + 1) z) = (ω z : ℂ) * W g := by
  obtain ⟨Λ, a, -, rfl⟩ := hW
  show Λ (σ.π (g * RamanujanSelberg.blockScalarDiagonal (m + 1) z) a) = _
  rw [map_mul, Module.End.mul_apply, hω z a, map_smul, map_smul, smul_eq_mul]

theorem ev_smul {σ : LocalCorrespondence.Irr Q.x (m + 1)} {ψ : AddChar Q.x.K Circle} {ω : Q.x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω)
    {W : Q.x.G (m + 1) → ℂ} (hW : W ∈ σ.Wh ψ) (z : Q.x.Kˣ) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    LocalCorrespondence.ev W ((z : Q.x.K) • M) = (ω z : ℂ) * LocalCorrespondence.ev W M := by
  have hd : ((z : Q.x.K) • M).det = (z : Q.x.K) ^ (m + 1) * M.det := by rw [Matrix.det_smul, Fintype.card_fin]
  by_cases h : M.det = 0
  · simp [LocalCorrespondence.ev, h]
  have h' : ((z : Q.x.K) • M).det ≠ 0 := by rw [hd]; exact mul_ne_zero (pow_ne_zero _ z.ne_zero) h
  rw [LocalCorrespondence.ev, LocalCorrespondence.ev, dif_pos h', dif_pos h, ← whittaker_mul_scalarMatrix Q hω hW z]
  congr 1
  refine Units.ext (Matrix.ext fun i j => ?_)
  simp [RamanujanSelberg.blockScalarDiagonal, Matrix.mul_diagonal, mul_comm]
  intro hj
  omega

theorem phi_smul {σ : LocalCorrespondence.Irr Q.x (m + 1)} {ψ : AddChar Q.x.K Circle} {ω : Q.x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω)
    (W₁ : Q.x.G (m + 1) → ℂ) {W₂ : Q.x.G (m + 1) → ℂ} (hW : W₂ ∈ σ.Wh ψ) (z : Q.x.Kˣ)
    (s : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K) :
    Q.SplitTestFunctionOfWhittaker W₁ W₂ ((z : Q.x.K) • s) = (ω z : ℂ) * Q.SplitTestFunctionOfWhittaker W₁ W₂ s := by
  unfold QS.SplitTestFunctionOfWhittaker
  rw [← per_mul]
  congr 1
  funext a
  rw [Matrix.mul_smul, ev_smul Q hω hW]

theorem test_of {σ : LocalCorrespondence.Irr Q.x (m + 1)} {ψ : AddChar Q.x.K Circle} {ω : Q.x.Kˣ →* ℂˣ} (hω : σ.IsCentralCharacter ω)
    (W₁ : Q.x.G (m + 1) → ℂ) {W₂ : Q.x.G (m + 1) → ℂ} (hW : W₂ ∈ σ.Wh ψ) (e : ℕ) (t : Fin (m + 1) → Q.x.Kˣ)
    (hs : ∀ s, Q.SplitTestFunctionOfWhittaker W₁ W₂ s ≠ 0 → ∃ (z : Q.x.Kˣ) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), IsIntegralUnitDet g ∧
        s = (z : Q.x.K) • cj t g)
    (hi : ∀ (s X : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K), (∀ i j, ‖X i j‖ ≤ 1) →
        Q.SplitTestFunctionOfWhittaker W₁ W₂ ((cj t (1 + ((Q.D.ϖ : Q.x.K) ^ e) • X))⁻¹ * s) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s ∧
        Q.SplitTestFunctionOfWhittaker W₁ W₂ (s * cj t (1 + ((Q.D.ϖ : Q.x.K) ^ e) • X)) = Q.SplitTestFunctionOfWhittaker W₁ W₂ s) :
    Q.Test ω (Q.SplitTestFunctionOfWhittaker W₁ W₂) := by
  set ρ : Q.x.K := (Q.D.ϖ : Q.x.K) ^ e with hρ
  have hρ0 : ρ ≠ 0 := pow_ne_zero _ Q.D.ϖ.ne_zero
  refine ⟨⟨{M | ∀ i j, ‖((t i : Q.x.K))⁻¹ * (M - 1) i j * (t j : Q.x.K)‖ < ‖ρ‖}, ?_, ?_⟩,
    ⟨_, compact_int t, ?_, ?_⟩, phi_smul Q hω W₁ hW⟩
  · refine IsOpen.mem_nhds ?_ fun i j => by simp [hρ0]
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [Set.setOf_forall]
    refine isOpen_iInter_of_finite fun j => isOpen_lt ?_ continuous_const
    exact ((continuous_const.mul ((continuous_id.sub continuous_const).matrix_elem i j)).mul continuous_const).norm
  · intro s g₁ g₂ h1 h2 _ _
    have key : ∀ M : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K,
        (∀ i j, ‖((t i : Q.x.K))⁻¹ * (M - 1) i j * (t j : Q.x.K)‖ < ‖ρ‖) →
        ∃ X : Matrix (Fin (m + 1)) (Fin (m + 1)) Q.x.K, (∀ i j, ‖X i j‖ ≤ 1) ∧ cj t (1 + ρ • X) = M := by
      intro M hM
      refine ⟨Matrix.of fun i j => ρ⁻¹ * (((t i : Q.x.K))⁻¹ * (M - 1) i j * (t j : Q.x.K)), fun i j => ?_, ?_⟩
      · rw [Matrix.of_apply, norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 hρ0), mul_one]
        exact (hM i j).le
      · refine Matrix.ext fun i j => ?_
        rw [diagonalConj_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_inv_cancel_left₀ hρ0,
          Matrix.sub_apply]
        refine fld _ _ _ _ (t i).ne_zero (t j).ne_zero ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h]
    obtain ⟨X₁, hX₁, rfl⟩ := key g₁ h1
    obtain ⟨X₂, hX₂, rfl⟩ := key g₂ h2
    rw [(hi _ X₂ hX₂).2, (hi _ X₁ hX₁).1]
  · rintro _ ⟨g, hg, rfl⟩
    rw [det_diagonalConj]
    exact isUnit_iff_ne_zero.2 fun h => by simpa [h] using hg.2
  · intro s h
    obtain ⟨z, g, hg, rfl⟩ := hs s h
    refine ⟨?_, z⁻¹, g, hg, ?_⟩
    · rw [Matrix.det_smul, det_diagonalConj]
      exact isUnit_iff_ne_zero.2 (mul_ne_zero (pow_ne_zero _ z.ne_zero) fun h => by simpa [h] using hg.2)
    · rw [smul_smul, Units.inv_mul, one_smul]

end ArtinGaloisProofs.DeepPlaceGluing

namespace ArtinGalois.EllipticWhittakerLocal
open ArtinGaloisProofs.DeepPlaceGluing

theorem deepTestFunctionAllFields_holds : ArtinGalois.EllipticWhittakerLocal.DeepTestFunctionAllFields := by
  intro F k _ _ _ _ _ hD hE hB G Q m hodd hn hny
  obtain ⟨c, C, hc, hC, h⟩ := hD G Q m hodd hn hny
  set N : ℕ := 2 * (m + 1) * (m + 1) with hN
  set C' : ℝ := max C (max 1 c⁻¹ ^ N) with hC'
  refine ⟨c, C', hc, lt_of_lt_of_le hC (le_max_left _ _), fun e σ₁ σ₂ ω hell hg1 hg2 hω hd => ?_⟩
  obtain ⟨W₁, hW₁, W₂, hW₂, e1, e2, t, ht, hs, hi, b, hb, hb1, hb2⟩ := h e σ₁ σ₂ ω hell hg1 hg2 hω hd
  refine ⟨W₁, hW₁, W₂, hW₂, e1, e2, test_of Q hω W₁ hW₂ e t hs hi,
    hB G Q m hn hny σ₁ σ₂ (hE Q.x (m + 1) e σ₁ (Nat.succ_pos m) hell) hd W₁ hW₁ W₂ hW₂,
    ⟨b, hb, hb1, hb2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩,
    fun s hne r hr h1 h2 => ?_⟩
  obtain ⟨z, g, hg, rfl⟩ := hs s hne
  have hq : (0 : ℝ) < Q.x.q := lt_trans zero_lt_one (SymplecticTransfer.one_lt_residueCard₇ _)
  have hqe : (0 : ℝ) < (Q.x.q : ℝ) ^ e := pow_pos hq _
  set A : ℝ := c⁻¹ * ((Q.x.q : ℝ) ^ e)⁻¹ with hA
  have hA0 : 0 ≤ A := mul_nonneg (inv_nonneg.2 hc.le) (inv_nonneg.2 hqe.le)
  have hstep : ∀ (i : Fin (m + 1)) (hi : i.val + 1 < m + 1),
      ‖(t ⟨i.val + 1, hi⟩ : Q.x.K)‖ ≤ A * ‖(t i : Q.x.K)‖ := by
    intro i hi
    have := (ht i hi).1
    rw [norm_div, le_div_iff₀ (norm_pos_iff.2 (t _).ne_zero)] at this
    rw [hA, ← mul_inv, ← div_eq_inv_mul, le_div_iff₀ (mul_pos hc hqe), mul_comm]
    exact this
  show ‖ArtinGalois.KA.lowMinor ((z : Q.x.K) • cj t g) r hr‖ * ‖ArtinGalois.KA.lowMinor ((z : Q.x.K) • cj t g)⁻¹ r hr‖ ≤ _
  rw [inv_smul_diagonalConj t z g hg]
  refine (mul_le_mul (minor_le t A hA0 hstep z g hg.1 r hr) (minor_le t A hA0 hstep z⁻¹ g⁻¹ (inv_int g hg) r hr)
    (norm_nonneg _) (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (pow_nonneg hA0 _) _))).trans ?_
  rw [mul_mul_mul_comm, ← mul_pow, ← norm_mul, Units.mul_inv, norm_one, one_pow, one_mul, ← pow_mul, ← pow_add, hA,
    mul_pow, inv_pow ((Q.x.q : ℝ) ^ e), ← pow_mul, show Q.y.q = Q.x.q from ArtinGaloisProofs.a5_l5s.q_eq Q.e Q.deg1]
  refine mul_le_mul ?_ (le_of_eq ?_) (inv_nonneg.2 (pow_nonneg hq.le _)) (le_trans hC.le (le_max_left _ _))
  · refine le_trans ?_ (le_max_right _ _)
    refine (pow_le_pow_left₀ (inv_nonneg.2 hc.le) (le_max_right 1 c⁻¹) _).trans (pow_le_pow_right₀ (le_max_left _ _) ?_)
    have h3 : (m + 1 - r) * r ≤ (m + 1) * (m + 1) := Nat.mul_le_mul (Nat.sub_le _ _) hr
    rw [hN]; linarith
  · rw [Real.rpow_neg hq.le, ← Real.rpow_natCast]
    push_cast [Nat.cast_sub hr]
    ring_nf

end ArtinGalois.EllipticWhittakerLocal
