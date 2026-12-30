import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.Exponents

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace ExponentsInStages
open JacquetExponents
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m m' i j : ℕ} {L : Place v} {c c' : ℂ}
theorem half_mul (h : m + m' = n) (hi : i ≤ m) (hj : j ≤ m') (a : j = 0 ∨ i = m) :
    half v n (i + j) * sqrtDelta (blockScalarDiagonal i L.ϖ : GLv v m) (blockScalarDiagonal j L.ϖ : GLv v m') = half v m i * half v m' j := by
  have : ((√(q v) : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 q_pos).ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hj
  have b : n - (i + j) = r + s := by omega
  simp only [sqrtDelta_dia_uniformizer L.unif hi hj, half, b, Nat.add_sub_cancel_left, ← zpow_natCast, ← zpow_add₀ this]
  congr 1
  rcases a with rfl | a
  · push_cast; ring
  · obtain rfl : r = 0 := by omega
    push_cast; ring
theorem exponent {h : m + m' = n} {π : Irr v n} {τ τ'} (H : π.Embeds h τ τ') (a : τ.Exponent L i c) (b : τ'.Exponent L j c') (d : j = 0 ∨ i = m) : π.Exponent L (i + j) (c * c') := by
  obtain ⟨ℓ, h0, hℓ⟩ := H
  obtain ⟨φ, φ0, hφ⟩ := (functional a.1).1 a
  obtain ⟨ψ, ψ0, hψ⟩ := (functional b.1).1 b
  have hu (u : GLv v n) (hu : u ∈ upper (i + j)) : ∃ a ∈ upper (v := v) i, ∃ b ∈ upper (v := v) j, Blocks h u a b := by
    rcases d with rfl | rfl
    · exact have ⟨x, y, z⟩ := blocks_upper_left h a.1 hu; ⟨x, y, 1, (upperGrp 0).one_mem, z⟩
    · exact ⟨1, (upperGrp i).one_mem, blocks_upper_right h hu⟩
  have hd : Blocks h (blockScalarDiagonal (i + j) L.ϖ) (blockScalarDiagonal i L.ϖ) (blockScalarDiagonal j L.ϖ) := by
    rcases d with rfl | rfl
    · rw [partialScalar_zero, add_zero, dia_eq_blockDiagonal_left h a.1]; exact blocks_bd ..
    · rw [dia_eq_blockDiagonal_right h]; exact blocks_bd ..
  refine (functional (by have := a.1; have := b.1; omega)).2 ⟨φ ∘ₗ contractRight ψ ∘ₗ ℓ, fun z => ?_, mul_ne_zero hφ.1 hψ.1, fun x => ⟨fun u hu' => ?_, ?_⟩⟩
  · obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 φ0
    obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 ψ0
    obtain ⟨w, hw⟩ := hℓ.surjective h0 (x ⊗ₜ y)
    exact mul_ne_zero hy hx (by simpa [hw] using congr($z w))
  · obtain ⟨a, ha, b, hb, z⟩ := hu u hu'
    simp only [LinearMap.comp_apply]
    rw [hℓ _ _ _ _ z, levi_unit τ τ' (by simp [Pairs.uni_det (uni_of_upper ha)]) (by simp [Pairs.uni_det (uni_of_upper hb)])]
    induction ℓ x <;> simp_all [(hφ.2 _).1 a ha, (hψ.2 _).1 b hb]
  · simp only [LinearMap.comp_apply]
    rw [hℓ _ _ _ _ hd, levi_eq, LinearMap.smul_apply, map_smul, map_smul, smul_smul, half_mul h a.1 b.1 d]
    induction ℓ x with
    | add x y hx hy => simp only [map_add, smul_add, hx, hy]
    | tmul x y =>
      have := (hφ.2 x).2; have := (hψ.2 y).2
      simp only [TensorProduct.map_tmul, contractRight_tmul, map_smul, smul_eq_mul] at *
      grind
end ExponentsInStages

theorem s_stages {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_stages L :=
  fun _ _ _ _ _ _ τ' H => ⟨fun _ _ a => by simpa using ExponentsInStages.exponent H a ((JacquetExponents.exponent_zero τ').2 rfl) (.inl rfl), fun _ _ _ a b => ExponentsInStages.exponent H a b (.inr rfl)⟩

end GeneralLinearForms.LocalBijection
