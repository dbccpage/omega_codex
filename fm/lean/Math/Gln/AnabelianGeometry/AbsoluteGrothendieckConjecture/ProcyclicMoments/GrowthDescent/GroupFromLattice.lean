import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthDescent.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules
noncomputable section
variable (p : ℕ) [Fact p.Prime]

def PushforwardLatticeNearPoint : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (φ : MulAut F) (χ : ℤ_[p]) (Q : Dist p F) (j : ℕ),
    TopHyp p φ χ Q j → ∀ (V : Subgroup F) (z : F), IsOpen (V : Set F) → z ∈ V →
    z ∉ NN p 1 V → IsNotEigenvector p φ V z →
    ∃ (n₀ C₁ R : ℕ), ∀ k ≥ n₀, ∀ z' : F, z⁻¹ * z' ∈ NN p n₀ V →
      ∃ (h' : ℕ) (μ : Dist p (Lat p (Fin h'))) (Ψ : Module.End ℤ_[p] (Lat p (Fin h')))
        (s s'' : Lat p (Fin h') →ₗ[ℤ_[p]] ℤ_[p]) (C₀ : ℕ), C₀ ≤ C₁ ∧ h' ≤ R * p ^ k ∧
        LatticePassData p μ Ψ s s'' k C₀ ∧
        (∀ i : ℕ, PP p φ Q (i + 2) → OrdOn p μ (FormCongruentOneSet p s k) (i + 2)) ∧
        (PP p φ Q 1 → OrdOn p μ (FormCongruentOneSet p s k) 1) ∧
        ∀ B : ℝ, (∀ x g, IsInd p g (FormCongruentOneSet p s k ∩ cell p 1 x) → ‖μ g‖ ≤ B) →
          ∀ f, IsInd p f {x | z'⁻¹ * x ∈ NN p k V} → ‖(V.index : ℂ_[p]) * Q f‖ ≤ B

theorem groupGrowthOrderDescent_of_latticePass (hPC : LatticePass p) (hFixedPointSumPushforward : PushforwardLatticeNearPoint p) : GroupGrowthOrderDescent p := by
  intro F _ _ _ _ _ _ φ χ Q j hTH
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  refine ⟨fun i hPP => ?_, fun hPP1 => ?_⟩
  · intro V z hV hz hprim hne
    obtain ⟨n₀, C₁, R, hpush⟩ := hFixedPointSumPushforward F φ χ Q j hTH V z hV hz hprim hne
    refine ⟨n₀, (p : ℝ) ^ (C₁ + i + 3) * (R : ℝ) ^ i, fun k hk z' hz' f hf => ?_⟩
    obtain ⟨h', μ, Ψ, s, s'', C₀, hC₀, hcard, hD, hOrd, -, hB⟩ := hpush k hk z' hz'
    have hcard' : (h' : ℝ) ≤ (R : ℝ) * (p : ℝ) ^ k := by exact_mod_cast hcard
    refine hB _ (fun x g hg => ((hPC (Fin h') μ Ψ s s'' k C₀ hD x g hg).1 i
      (hOrd i hPP)).trans ?_) f hf
    rw [Fintype.card_fin]
    calc (p : ℝ) ^ (k + C₀ + i + 3) * (h' : ℝ) ^ i
        ≤ (p : ℝ) ^ (k + C₁ + i + 3) * ((R : ℝ) * (p : ℝ) ^ k) ^ i :=
          mul_le_mul (pow_le_pow_right₀ hp1 (by omega))
            (pow_le_pow_left₀ (by positivity) hcard' i) (by positivity) (by positivity)
      _ = (p : ℝ) ^ (C₁ + i + 3) * (R : ℝ) ^ i * (p : ℝ) ^ ((i + 1) * k) := by
          rw [mul_pow, ← pow_mul, show (i + 1) * k = k * i + k by ring,
            show k + C₁ + i + 3 = (C₁ + i + 3) + k by ring, pow_add, pow_add]
          ring
  · intro V z hV hz hprim hne
    obtain ⟨n₀, C₁, R, hpush⟩ := hFixedPointSumPushforward F φ χ Q j hTH V z hV hz hprim hne
    refine ⟨n₀, fun n hn z' hz' f hf => ?_⟩
    obtain ⟨h', μ, Ψ, s, s'', C₀, -, -, hD, -, hOrd1, hB⟩ := hpush n hn z' hz'
    have h0 := hB 0 (fun x g hg => by
      rw [(hPC (Fin h') μ Ψ s s'' n C₀ hD x g hg).2 (hOrd1 hPP1), norm_zero]) f hf
    have h1 : (V.index : ℂ_[p]) * Q f = 0 := norm_le_zero_iff.mp h0
    have : Finite (F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
    have hi : (V.index : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Subgroup.index_ne_zero_of_finite)
    exact (mul_eq_zero.mp h1).resolve_left hi

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.GrowthDescent
