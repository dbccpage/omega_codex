import Gln.AbelianVarieties.ThetaFunctions.Galois.TorsionDefs

namespace ThetaGeometricPoints.C2

open NumberField IntermediateField Five
section
variable (k : Type) [Field k] [NumberField k] [Algebra k Qb]

theorem galois : IsGalois k Qb := by
  have : Algebra.IsAlgebraic ℚ Qb := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k Qb := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k Qb

instance : SMulCommClass (Qb ≃ₐ[k] Qb) (𝓞 k) (𝓞 Qb) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k Qb a * x) = algebraMap k Qb a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 Qb) (Qb ≃ₐ[k] Qb) := ⟨fun x hx => by
  have := galois k
  have h1 : (x : Qb) ∈ (⊥ : IntermediateField k Qb) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k Qb).toIntAlgHom (algebraMap k Qb).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k Qb q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_conj (P Q : Ideal (𝓞 Qb)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : Qb ≃ₐ[k] Qb, ∀ x : 𝓞 Qb, x ∈ Q ↔ g • x ∈ P := by
  have := galois k
  have := invariant k
  let _ : TopologicalSpace (𝓞 Qb) := ⊥
  have : DiscreteTopology (𝓞 Qb) := ⟨rfl⟩
  have : ContinuousSMul (Qb ≃ₐ[k] Qb) (𝓞 Qb) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : Qb) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := Qb ≃ₐ[k] Qb) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : Qb →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : Qb →+* PadicAlgCl p} {e' : Qb →+* PadicAlgCl p'}
end ThetaGeometricPoints.C2
