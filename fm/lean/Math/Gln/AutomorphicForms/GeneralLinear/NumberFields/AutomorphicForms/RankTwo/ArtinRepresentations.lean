import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.RankTwo.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.InfinitePlaces.GaloisArtinRepresentationParameters
import Gln.GaussianModel.FiniteCovers.MainTheoremPart01

open Filter RamanujanSelberg Matrix
open scoped Classical ComplexOrder MatrixOrder
noncomputable section

namespace GeneralLinearForms.RankTwo
open GeneralLinearForms.LanglandsGroupStatements

theorem exists_unitary {d : ℕ} (H : Subgroup (GL (Fin d) ℂ)) [Fintype H] :
    ∃ B : GL (Fin d) ℂ, ∀ g ∈ H, (B * g * B⁻¹).val ∈ unitaryGroup (Fin d) ℂ := by
  have p : (∑ a : H, a.1.valᴴ * a.1.val).PosDef := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : H))]
    exact PosDef.add_posSemidef (by simpa using PosDef.one) (posSemidef_sum _ fun _ _ => posSemidef_conjTranspose_mul_self _)
  obtain ⟨_, ⟨B, rfl⟩, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 p.isStrictlyPositive
  refine ⟨B, fun g hg => mem_unitaryGroup_iff'.2 ?_⟩
  have i : star g.val * (star B.val * B.val) * g.val = star B.val * B.val := by
    rw [← e, Finset.mul_sum, Finset.sum_mul]
    exact Fintype.sum_equiv (.mulRight ⟨g, hg⟩) _ _ fun a => by simp [star_eq_conjTranspose, mul_assoc]
  calc _ = star B⁻¹.val * (star g.val * (star B.val * B.val) * g.val) * B⁻¹.val := by simp only [Units.val_mul, star_mul, mul_assoc]
    _ = 1 := by rw [i, ← mul_assoc, ← star_mul, mul_assoc, B.mul_inv, star_one, one_mul]

theorem s_artin (K : Type) [Field K] [NumberField K] : St_artin K := fun L _ _ Θ hE d r hr => by
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L Θ).2
  obtain ⟨ι, hι⟩ := FiniteCoverTheory.Main.setting.infinite N hE
  obtain ⟨B, hB⟩ := @exists_unitary d r.toMonoidHom.range hr.fintype
  let ρ : GaloisGroup K →ₜ* unitaryGroup (Fin d) ℂ :=
    { toFun σ := ⟨_, hB (r σ) ⟨σ, rfl⟩⟩
      map_one' := Subtype.ext (by simp)
      map_mul' σ τ := Subtype.ext ((congrArg Units.val (show B * r (σ * τ) * B⁻¹ = B * r σ * B⁻¹ * (B * r τ * B⁻¹) by rw [map_mul]; group)).trans (Units.val_mul _ _))
      continuous_toFun := (Units.continuous_val.comp ((r.continuous.const_mul B).mul_const _)).subtype_mk _ }
  have u σ : Unitary.toUnits (ρ σ) = B * r σ * B⁻¹ := Units.ext rfl
  obtain ⟨α, a, h⟩ := Link.I.galois hE hA hι (FiniteCoverTheory.Main.setting.labels hE hA hι K).1.some d ρ
    (((hr.image fun g => (B * g * B⁻¹).val).preimage Subtype.val_injective.injOn).subset fun _ ⟨σ, e⟩ => ⟨_, ⟨σ, rfl⟩, congrArg Subtype.val e⟩)
  refine ⟨α, a, h.mono fun v h => ⟨?_, fun 𝔓 p l σ => (h 𝔓 p l σ).imp (fun h i => ?_) fun h f => ?_⟩⟩
  · obtain ⟨𝔓, p, l, σ, f⟩ := FiniteCoverTheory.Main.frobenius_exists K v
    simpa [pol] using congrArg Polynomial.natDegree ((h 𝔓 p l σ).2 f).symm
  · simpa [u] using h i
  · rw [← h f]
    exact (charpoly_units_conj B (r σ).val).symm.trans (by simp [u])

end GeneralLinearForms.RankTwo
