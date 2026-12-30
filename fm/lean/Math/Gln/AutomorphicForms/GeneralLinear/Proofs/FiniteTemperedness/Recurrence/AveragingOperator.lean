import Gln.AutomorphicForms.GeneralLinear.FiniteTemperedness.Statement

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdaptedFunctions

section
variable {K V : Type} [Group K] [AddCommGroup V] [Module ℂ V] (ρ : K →* Module.End ℂ V)

def QuotientAverage (N : Subgroup K) [Fintype (K ⧸ N)] : Module.End ℂ V := (Fintype.card (K ⧸ N) : ℂ)⁻¹ • ∑ c : K ⧸ N, ρ c.out

theorem out_eq {N : Subgroup K} {x : V} (h : ∀ y ∈ N, ρ y x = x) (g : K) : ρ (QuotientGroup.mk g : K ⧸ N).out x = ρ g x := by
  obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul N g
  rw [hy, map_mul, Module.End.mul_apply, h _ y.2]

theorem quotientAverage_apply (N : Subgroup K) [Fintype (K ⧸ N)] (x : V) : QuotientAverage ρ N x = (Fintype.card (K ⧸ N) : ℂ)⁻¹ • ∑ c : K ⧸ N, ρ c.out x := by
  simp [QuotientAverage, LinearMap.sum_apply]

theorem apply_quotientAverage {N : Subgroup K} [N.Normal] [Fintype (K ⧸ N)] {x : V} (h : ∀ y ∈ N, ρ y x = x) (g : K) : ρ g (QuotientAverage ρ N x) = QuotientAverage ρ N x := by
  rw [quotientAverage_apply, map_smul, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g : K ⧸ N)) _ _ fun c => ?_
  have : (Equiv.mulLeft (QuotientGroup.mk g : K ⧸ N)) c = QuotientGroup.mk (g * c.out) := by simp
  rw [this, out_eq ρ h, map_mul, Module.End.mul_apply]

theorem quotientAverage_apply_rep {N : Subgroup K} [N.Normal] [Fintype (K ⧸ N)] {x : V} (h : ∀ y ∈ N, ρ y x = x) (g : K) : QuotientAverage ρ N (ρ g x) = QuotientAverage ρ N x := by
  rw [quotientAverage_apply, quotientAverage_apply]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight (QuotientGroup.mk g : K ⧸ N)) _ _ fun c => ?_
  have : (Equiv.mulRight (QuotientGroup.mk g : K ⧸ N)) c = QuotientGroup.mk (c.out * g) := by simp
  rw [this, out_eq ρ h, map_mul, Module.End.mul_apply]

theorem mean_const {ι : Type} [Fintype ι] [Nonempty ι] (x : V) : (Fintype.card ι : ℂ)⁻¹ • ∑ _c : ι, x = x := by
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by simp), one_smul]

theorem quotientAverage_eq_self_of_fixed (N : Subgroup K) [Fintype (K ⧸ N)] {x : V} (h : ∀ y, ρ y x = x) : QuotientAverage ρ N x = x := by
  rw [quotientAverage_apply]; simp only [h]; exact mean_const x

theorem quotientAverage_eq_of_subgroups {N N' : Subgroup K} [N.Normal] [N'.Normal] [Fintype (K ⧸ N)] [Fintype (K ⧸ N')] {x : V} (h : ∀ y ∈ N, ρ y x = x) (h' : ∀ y ∈ N', ρ y x = x) :
    QuotientAverage ρ N x = QuotientAverage ρ N' x := by
  rw [← quotientAverage_eq_self_of_fixed ρ N' (apply_quotientAverage ρ h), quotientAverage_apply ρ N, map_smul, map_sum]
  simp only [quotientAverage_apply_rep ρ h']
  exact mean_const _

theorem exists_e : ∃ e : Module.End ℂ V, ∀ (N : Subgroup K) [N.Normal] [Fintype (K ⧸ N)] (x : V), (∀ y ∈ N, ρ y x = x) → e x = QuotientAverage ρ N x := by
  let P : V → Subgroup K → Prop := fun x N => N.Normal ∧ N.FiniteIndex ∧ ∀ y ∈ N, ρ y x = x
  have Pi : ∀ x x' N N', P x N → P x' N' → P x (N ⊓ N') ∧ P x' (N ⊓ N') ∧ P (x + x') (N ⊓ N') := fun x x' N N' ⟨a, b, c⟩ ⟨a', b', c'⟩ =>
    ⟨⟨inferInstance, inferInstance, fun y hy => c y hy.1⟩, ⟨inferInstance, inferInstance, fun y hy => c' y hy.2⟩,
      inferInstance, inferInstance, fun y hy => by rw [map_add, c y hy.1, c' y hy.2]⟩
  let S : Submodule ℂ V :=
    { carrier := {x | ∃ N, P x N}
      add_mem' := fun ⟨N, h⟩ ⟨N', h'⟩ => ⟨_, (Pi _ _ _ _ h h').2.2⟩
      zero_mem' := ⟨⊤, inferInstance, inferInstance, fun y _ => map_zero _⟩
      smul_mem' := fun c x ⟨N, a, b, h⟩ => ⟨N, a, b, fun y hy => by rw [map_smul, h y hy]⟩ }
  have ex : ∀ x : S, ∃ z : V, ∀ (N : Subgroup K) [N.Normal] [Fintype (K ⧸ N)], (∀ y ∈ N, ρ y x = x) → z = QuotientAverage ρ N x := fun x => by
    obtain ⟨N, a, b, h⟩ := x.2
    letI := Fintype.ofFinite (K ⧸ N)
    exact ⟨QuotientAverage ρ N x, fun N' _ _ h' => quotientAverage_eq_of_subgroups ρ h h'⟩
  choose f hf using ex
  let F : S →ₗ[ℂ] V :=
    { toFun := f
      map_add' := fun x x' => by
        obtain ⟨N, h⟩ := x.2
        obtain ⟨N', h'⟩ := x'.2
        obtain ⟨⟨a, b, p1⟩, ⟨-, -, p2⟩, -, -, p3⟩ := Pi _ _ _ _ h h'
        letI := Fintype.ofFinite (K ⧸ (N ⊓ N'))
        rw [hf _ (N ⊓ N') p1, hf _ (N ⊓ N') p2, hf (x + x') (N ⊓ N') p3, ← map_add]; rfl
      map_smul' := fun c x => by
        obtain ⟨N, a, b, h⟩ := x.2
        letI := Fintype.ofFinite (K ⧸ N)
        rw [hf _ N h, hf (c • x) N fun y hy => by rw [Submodule.coe_smul, map_smul, h y hy], RingHom.id_apply, ← map_smul]; rfl }
  obtain ⟨e, he⟩ := F.exists_extend
  refine ⟨e, fun N _ _ x h => ?_⟩
  have hx : x ∈ S := ⟨N, inferInstance, Subgroup.finiteIndex_of_finite_quotient, h⟩
  exact (LinearMap.congr_fun he ⟨x, hx⟩).trans (hf ⟨x, hx⟩ N h)
end

end GeneralLinearForms.Proofs₂.FiniteTemperedness_rec
