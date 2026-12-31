import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeightMultiplicities.OrderOneMatrices.FourierInversion

namespace AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
open AbsoluteGrothendieck.FreeProPHodgeTateWeights.D AbsoluteGrothendieck.DualityKoszulLatticeNorm AbsoluteGrothendieck.SenOperatorClosedSurface.FreeCoverTraces Polynomial
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem mem_complexPadicInt_iff_norm_le_one (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplex.norm_eq_norm]
  exact (Valued.toNormedField.norm_le_one_iff (L := ℂ_[p]) (x := x)).symm

theorem norm_prime_complexPadic : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_p]

def algHomGeneratorValue {d n : ℕ} (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (k : Fin d) : ℂ_[p] :=
  ψ (AddMonoidAlgebra.single (Pi.single k 1) 1)

theorem algHomGeneratorValue_mem_rootsOfUnityTuples {d n : ℕ} (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p]) : algHomGeneratorValue p ψ ∈ rootsOfUnityTuples p d n := by
  refine (mem_rootsOfUnityTuples p).2 fun k => ?_
  have h0 : (p ^ n) • (Pi.single k 1 : Fin d → ZMod (p ^ n)) = 0 := by
    funext j
    rw [Pi.smul_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [algHomGeneratorValue, ← map_pow, AddMonoidAlgebra.single_pow, h0, one_pow, ← AddMonoidAlgebra.one_def,
    map_one]

theorem algHom_single_eq_prod_generatorValue {d n : ℕ} (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (a : Fin d → ZMod (p ^ n)) :
    ψ (AddMonoidAlgebra.single a 1) = ∏ k, algHomGeneratorValue p ψ k ^ (a k).val := by
  classical
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have ha : a = ∑ k, (a k).val • (Pi.single k 1 : Fin d → ZMod (p ^ n)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun k _ hk => by rw [Pi.smul_apply, Pi.single_eq_of_ne hk.symm, smul_zero])
      (fun h => absurd (Finset.mem_univ j) h), Pi.smul_apply, Pi.single_eq_same, nsmul_one,
      ZMod.natCast_zmod_val]
  have hs : ∀ s : Finset (Fin d), (AddMonoidAlgebra.single
      (∑ k ∈ s, (a k).val • (Pi.single k 1 : Fin d → ZMod (p ^ n))) 1 : KoszulGroupRing p d n) =
      ∏ k ∈ s, AddMonoidAlgebra.single (Pi.single k 1) 1 ^ (a k).val := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [AddMonoidAlgebra.one_def]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.prod_insert hx, ← ih, AddMonoidAlgebra.single_pow,
        AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
  conv_lhs => rw [ha, hs, map_prod]
  exact Finset.prod_congr rfl fun k _ => map_pow _ _ _

theorem algHom_KT_eq_sub_one {d n : ℕ} (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p]) (k : Fin d) :
    ψ (KoszulGenerator p d n k) = algHomGeneratorValue p ψ k - 1 := by
  rw [KoszulGenerator, map_sub, map_one, algHomGeneratorValue]

def groupAlgebraOfCoeffs {d n : ℕ} (c : (Fin d → ZMod (p ^ n)) → 𝓞_ℂ_[p]) : KoszulGroupRing p d n :=
  have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  ∑ a, AddMonoidAlgebra.single a (c a)

theorem algHom_groupAlgebra_element {d n : ℕ} (ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p])
    (c : (Fin d → ZMod (p ^ n)) → 𝓞_ℂ_[p]) :
    have : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
    ψ (groupAlgebraOfCoeffs p c) = ∑ a, (c a : ℂ_[p]) * ∏ k, algHomGeneratorValue p ψ k ^ (a k).val := by
  intro _
  rw [groupAlgebraOfCoeffs, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have : (AddMonoidAlgebra.single a (c a) : KoszulGroupRing p d n) = c a • AddMonoidAlgebra.single a 1 := by
    rw [AddMonoidAlgebra.smul_single', mul_one]
  rw [this, map_smul, algHom_single_eq_prod_generatorValue, Algebra.smul_def]
  rfl

theorem exists_groupAlgebra_fourier_transform_eq (d n A : ℕ) (F : Fin d → Fin d → (Fin d → ℂ_[p]) → ℂ_[p])
    (hF : ∀ i j a, ‖rootsOfUnityFourierCoeff p d n (F i j) a‖ ≤ (p : ℝ) ^ A) :
    ∃ Cm : Matrix (Fin d) (Fin d) (KoszulGroupRing p d n), ∀ ψ : KoszulGroupRing p d n →ₐ[𝓞_ℂ_[p]] ℂ_[p],
      ∀ i j, ψ (Cm i j) = (p : ℂ_[p]) ^ A * F i j (algHomGeneratorValue p ψ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hm : ∀ i j a, (p : ℂ_[p]) ^ A * rootsOfUnityFourierCoeff p d n (F i j) a ∈ 𝓞_ℂ_[p] := fun i j a => by
    rw [mem_complexPadicInt_iff_norm_le_one, norm_mul, norm_pow, norm_prime_complexPadic, inv_pow]
    rw [inv_mul_le_iff₀ (pow_pos hp0 A), mul_one]
    exact hF i j a
  refine ⟨fun i j => groupAlgebraOfCoeffs p fun a => ⟨_, hm i j a⟩, fun ψ i j => ?_⟩
  rw [algHom_groupAlgebra_element]
  simp only [mul_assoc]
  rw [← Finset.mul_sum, rootsOfUnityFourierCoeff_inversion p (F i j) (algHomGeneratorValue_mem_rootsOfUnityTuples p ψ)]

end
end AbsoluteGrothendieck.SenWeightsSurfaceGroups.OrderOneMatrices
