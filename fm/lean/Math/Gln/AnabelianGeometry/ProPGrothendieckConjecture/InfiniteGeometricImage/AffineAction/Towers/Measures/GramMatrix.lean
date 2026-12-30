import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Measures.TopWeightCombinations

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Function Matrix
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {O : Type} [Group O] [TopologicalSpace O] {V : ℕ → Subgroup O} {s : MulAut O} {k : ℕ} (Γ : FloorPairingModule p O V s k) {ι : Type} [Fintype ι]
def shiftedPowerCombination (h : Γ.M) (τ : ι → Γ.M) : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Γ.M := Fintype.linearCombination ℤ_[p] fun a => h + (Γ.D ^ k) (τ a)
def familyLinearCombination (τ : ι → Γ.M) : (ι → ℤ_[p]) →ₗ[ℤ_[p]] Γ.M := Fintype.linearCombination ℤ_[p] τ
theorem pairing_rho_right (i : ℕ) (z : O) (m w : Γ.M) : Γ.I i m (Γ.ρ z w) = Γ.I i (Γ.ρ z⁻¹ m) w := by simpa using pairing_rho_rho₂ Γ i 1 z m w
theorem shiftedPowerCombination_eq (h : Γ.M) (τ : ι → Γ.M) (ν : ι → ℤ_[p]) : shiftedPowerCombination Γ h τ ν = (∑ a, ν a) • h + (Γ.D ^ k) (familyLinearCombination Γ τ ν) := by
  simp only [shiftedPowerCombination, familyLinearCombination, Fintype.linearCombination_apply, smul_add, Finset.sum_add_distrib, Finset.sum_smul, map_sum, map_smul]
variable {h : Γ.M} {g : Γ.M → Γ.M → ℕ → O → ℤ_[p]} {τ : ι → Γ.M} {G : Matrix ι ι ℤ_[p]} (gf : Γ.IsGreenFunction h g) (hG : ∀ a b i x, g (τ a) (τ b) i x = if x ∈ V i then G a b else 0)
include gf in
theorem D_shiftedPowerCombination (τ : ι → Γ.M) (ν : ι → ℤ_[p]) : Γ.D (shiftedPowerCombination Γ h τ ν) = 0 := by
  have e : ∀ u, Γ.D ((Γ.D ^ k) u) = 0 := fun u => by rw [← Module.End.mul_apply, ← pow_succ', Γ.du.2.1]; rfl
  simp [shiftedPowerCombination, Fintype.linearCombination_apply, gf.1, e]
include gf hG
omit [Fintype ι] in
theorem pairing_rho_affineAction_sub_eq_gram (a b b' : ι) (y' : O) (i : ℕ) (x : O) :
    Γ.I i (Γ.ρ x (h + (Γ.D ^ k) (τ a))) (Γ.st y' (τ b) - τ b') = (if y'⁻¹ * x ∈ V i then G a b else 0) - if x ∈ V i then G a b' else 0 := by
  rw [← ((gf.2.2 (τ a) (Γ.st y' (τ b))).2.1 i x).2.2 (τ b'), ((gf.2.2 (τ a) (τ b)).2.1 i x).2.1 y', hG, hG]
theorem pairing_shiftedPowerCombination_affineAction_sub (ν : ι → ℤ_[p]) (b b' : ι) (y' : O) (i : ℕ) (x : O) :
    Γ.I i (Γ.ρ x (shiftedPowerCombination Γ h τ ν)) (Γ.st y' (τ b) - τ b') = (if y'⁻¹ * x ∈ V i then (ν ᵥ* G) b else 0) - if x ∈ V i then (ν ᵥ* G) b' else 0 := by
  simp only [shiftedPowerCombination, Fintype.linearCombination_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, pairing_rho_affineAction_sub_eq_gram Γ gf hG, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
  congr 1 <;> split_ifs <;> simp [vecMul, dotProduct]
omit [Fintype ι] in
theorem gram_eq_neg_one_pow_mul_swap (a b : ι) : G a b = (-1) ^ (k + 1) * G b a := by
  have := ((gf.2.2 (τ a) (τ b)).2.1 0 1).1
  rwa [hG, hG, inv_one, if_pos (V 0).one_mem, if_pos (V 0).one_mem] at this
theorem shiftedPowerCombination_eq_zero_of_vecMul_eq_zero [MeasureValuedCocycles.Pf O] (fm : FixedMeasuresVanish) (ch : IsOpenNormalChain p V) (lh : Γ.IsPowerCoboundary h)
    (sp : ∀ i m, (∀ x y a b, Γ.I i (Γ.ρ x ((Γ.D ^ k) m)) (Γ.st y (τ a) - τ b) = 0) → Γ.I i ((Γ.D ^ k) m) = 0) {ν : ι → ℤ_[p]} (hν : ν ᵥ* G = 0) : shiftedPowerCombination Γ h τ ν = 0 := by
  refine eq_zero_of_forall_rho_eq Γ fm ch fun y0 => sub_eq_zero.1 ?_
  have e : (Γ.D ^ k) (∑ a, ν a • (Γ.st y0 (τ a) - τ a)) = Γ.ρ y0 (shiftedPowerCombination Γ h τ ν) - shiftedPowerCombination Γ h τ ν := by
    rw [map_sum]
    simp only [map_smul, D_pow_affineAction_sub Γ lh]
    simp only [shiftedPowerCombination, Fintype.linearCombination_apply, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib]
  rw [← e]
  refine Γ.iv.2.2 _ fun i => sp i _ fun x y a b => ?_
  rw [e, map_sub (Γ.ρ x), map_sub (Γ.I i), LinearMap.sub_apply, ← Module.End.mul_apply, ← map_mul, pairing_shiftedPowerCombination_affineAction_sub Γ gf hG, pairing_shiftedPowerCombination_affineAction_sub Γ gf hG, hν]
  simp
theorem pairing_combinations_of_sum_eq_zero (b0 : ι) (ν ν' : ι → ℤ_[p]) (h0 : ∑ a, ν' a = 0) (i : ℕ) (x : O) :
    Γ.I i (Γ.ρ x (shiftedPowerCombination Γ h τ ν)) (familyLinearCombination Γ τ ν') = if x ∈ V i then (ν ᵥ* G) ⬝ᵥ ν' else 0 := by
  have e : familyLinearCombination Γ τ ν' = ∑ b, ν' b • (Γ.st 1 (τ b) - τ b0) := by
    simp only [familyLinearCombination, Fintype.linearCombination_apply, affineAction_one, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, h0, zero_smul, sub_zero]
  rw [e, map_sum]
  simp only [map_smul, pairing_shiftedPowerCombination_affineAction_sub Γ gf hG, inv_one, one_mul, smul_eq_mul]
  split_ifs
  · simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, sub_zero, dotProduct]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · simp
end
end ProPGrothendieck.SO.A.B
