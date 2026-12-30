import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.BlockPairing.Linearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.DescentByCuspPairing
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

variable {k : Type} [Field k] [NumberField k]

variable [IsTotallyReal k] [AdeleTopologyProperties k] {i l : ℕ}

theorem step1 (ht : St_ht) (hbl : AllBlockMatrixIdentities) (hkk : AdelicIwasawaDecomposition₃) (nv : NonzeroCuspidalEigenfunction) {ℬ : Submodule ℂ (G k (i + l) → ℂ)} {z : (Ad k)ˣ} {c : ℂ} {w : ℝ}
    (hne : ℬ ≠ ⊥) (hmg : ∀ Θ ∈ ℬ, MGs Θ) (hK : ∀ Θ ∈ ℬ, ∀ κ, InAdelicMaximalCompact κ → (fun g => Θ (g * κ)) ∈ ℬ) (hi : 0 < i) (hw : 0 < w)
    (hz : lnd (blockScalarDiagonal i z : G k i) = -w) (hP : ∀ Θ ∈ ℬ, PP z c Θ ∧ ∀ d, IsCuspidalFunction₂ fun x => Θ (bl x d)) :
    ∃ (y : ℝ) (S₁ : Finset (Pl k)) (b : Sys k) (ω : (Ad k)ˣ →* ℂ) (e : G k i → ℂ), ∃ Θ ∈ ℬ,
      CentralExponentRelation i l z c w y ω ∧ ModerateHeckeVector S₁ b ω e ∧ dn w y e Θ ≠ 0 := by
  obtain ⟨Θ₀, h0, hn0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨g₀, hg₀⟩ := Function.ne_iff.1 hn0
  obtain ⟨u, t, κ, hu, hκ, rfl⟩ := (hkk k (i + l)).2.2 g₀
  have B := hbl (Ad k) i l
  obtain ⟨x, a, d, -, -, rfl⟩ := (B.uni u).1 hu
  rw [B.dg t, mul_assoc (uni x), ← B.mul.2, mul_assoc (uni x), (hP Θ₀ h0).1.1] at hg₀
  set A := a * dg fun a => t (Fin.castAdd l a) with hA
  set Dd := d * dg fun a => t (Fin.natAdd i a) with hDd
  let Θ₁ : G k (i + l) → ℂ := fun g => Θ₀ (g * κ)
  have h1 : Θ₁ ∈ ℬ := hK Θ₀ h0 κ hκ
  let D : G k i → ℂ := fun x => Θ₁ (bl x Dd)
  obtain ⟨r, hc, C, hC⟩ := hmg Θ₁ h1
  have hMG : HasModerateGrowthOfOrder r D := by
    refine ⟨hc.comp (continuous_blockDiag_left Dd), |C| * hh Dd ^ r, fun x => (hC _).trans ?_⟩
    have e1 : hh (bl x Dd) ^ r ≤ (hh x * hh Dd) ^ r := pow_le_pow_left₀ (adelicHeight_nonneg ht _) ((ht k i).bl l x Dd) r
    calc C * hh (bl x Dd) ^ r ≤ |C| * (hh x * hh Dd) ^ r :=
          mul_le_mul (le_abs_self C) e1 (pow_nonneg (adelicHeight_nonneg ht _) r) (abs_nonneg C)
      _ = |C| * hh Dd ^ r * hh x ^ r := by rw [mul_pow]; ring
  have descentField1 : ∀ g, D (blockScalarDiagonal i z * g) = c * D g := by
    intro g
    have : bl (blockScalarDiagonal i z * g) Dd = blockScalarDiagonal i z * bl g Dd := by
      rw [B.diagonalEqBlock z, ← B.mul.2, one_mul]
    show Θ₁ (bl (blockScalarDiagonal i z * g) Dd) = c * Θ₁ (bl g Dd)
    rw [this, (hP Θ₁ h1).1.2.2]
  have hD0 : D ≠ 0 := fun h => hg₀ (congrFun h A)
  obtain ⟨y₀, S₁, b, ω, e, hCp, hV, hint⟩ := nv k i r z w c D hi hw hz hMG ((hP Θ₁ h1).2 Dd) hD0 descentField1
  have hy : (((y₀ - l / 2 : ℝ) : ℝ) : ℂ) + (l : ℂ) / 2 = y₀ := by push_cast; ring
  refine ⟨y₀ - l / 2, S₁, b, ω, e, Θ₁, h1, ⟨hi, hw, hz, hCp.2.2.2.1, ?_⟩, hV, fun h => ?_⟩
  · rw [hy, ← hCp.2.2.2.2]; simp
  · have h2 := congrFun h Dd
    simp only [dn, Pi.zero_apply, mul_eq_zero, Complex.exp_ne_zero, or_false] at h2
    apply hint
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [dnI, hy]
    rfl

end GeneralLinearForms.GodementJacquet.DescentByCuspPairing
