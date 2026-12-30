import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LanglandsClassification.JacquetLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.AdmissibleRepresentations.TwistsAndTensorProducts

open NumberField Filter Complex RamanujanSelberg Matrix
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (lastRow₄ AdeleTopologyProperties)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.Pairs (Place)

namespace JacquetExponents
variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n k : ℕ} {L : Place v} {c : ℂ}
theorem subquotient {π σ : Adm v n} (h : π.Subquotient σ) (a : σ.Exponent L k c) : π.Exponent L k c := by
  obtain ⟨τ, i, f, hi, hf⟩ := Adm.subquotient_iff.1 h
  obtain ⟨ℓ, b, d⟩ := (functional a.1).1 a
  have z g x : f.toLinearMap (τ.ρ g x) = σ.ρ g (f.toLinearMap x) := f.isIntertwining _ _ g x
  refine ((functional a.1).2 ⟨ℓ ∘ₗ f.toLinearMap, fun z => b (LinearMap.ext (hf.forall.2 fun x => congr($z x))), d.1, fun x => ?_⟩).of_injective i.toLinearMap (i.isIntertwining _ _) hi
  simpa only [LinearMap.comp_apply, z] using d.2 _
theorem eigenmap_move {π : Adm v n} {J : Type} [AddCommGroup J] [Module ℂ J] {ℓ : π.V →ₗ[ℂ] J} (h : π.Eigenmap L k c ℓ) {y} (hy : y ∈ diagBlocks k) : π.Eigenmap L k c (ℓ ∘ₗ π.ρ y) :=
  ⟨h.1, fun x => ⟨fun u hu => by simpa using (h.2 (π.ρ y x)).1 _ (upper_conj (mem_diagBlocks.1 hy).1 hu), by
    simp only [LinearMap.comp_apply]; rw [← rep_mul, ← dia_mul_comm_of_mem_diagBlocks hy, rep_mul, (h.2 _).2]⟩⟩
variable (π : Irr v n)
theorem exists_eigenvector {e : Level v} {x} (hx : x ≠ 0) (h : Fixed π.ρ (e.grp n) x) (a : π.Exponent L k c) : ∃ y, π.Eigenvector L k c e y := by
  obtain ⟨ℓ, b, d⟩ := (functional a.1).1 a
  obtain ⟨g, hg⟩ := π.exists_apply_ne b hx
  obtain ⟨u, hu, y, hy, κ, hκ, rfl⟩ := iwasawa_upper k g
  rw [rep_mul, rep_mul, (d.2 _).1 u hu] at hg
  exact vector_fixed (eigenmap_move d hy) (Adm.move_mem_fixed hκ h) hg
theorem finite (k : ℕ) : {c | π.Exponent L k c}.Finite := have ⟨e, _, a, b⟩ := π.exists_fixed
  (Module.End.finite_hasEigenvalue (π.HeckeOnFixed e L k)).subset fun _ h => (Adm.exists_eigenvector_iff.1 (exists_eigenvector π a b h)).2
theorem exponent_iff {c' : ℂ} (hk : k ≤ n) (hh : half v n k = 1) (h : ∀ x, π.ρ (blockScalarDiagonal k L.ϖ) x = c • x) : π.Exponent L k c' ↔ c' = c := by
  have (e : Level v) (x : π.V) (a : Fixed π.ρ (e.grp n) x) : π.T L k e x = c • x := by rw [π.T_eq, hh, one_smul, h, map_smul, π.avg_of_fixed e a]
  obtain ⟨e, x, a, b⟩ := π.exists_fixed
  exact ⟨fun ⟨_, d, y, i⟩ => smul_left_injective ℂ i.2.1 (i.2.2.symm.trans (this d y i.fixed)),
    fun z => z ▸ ⟨hk, e, x, fun z => rep_ne_zero (ρ := π.ρ) _ a (by rw [h, z, zero_smul]), a, this e x b⟩⟩
theorem exponent_zero : π.Exponent L 0 c ↔ c = 1 := exponent_iff π n.zero_le half_zero (by simp [partialScalar_zero])
theorem exponent_top : π.Exponent L n c ↔ c = π.central L.ϖ := exponent_iff π le_rfl (half_of_le le_rfl) (π.scalarMatrix_action_eq_central_smul _)
variable {π}
theorem twist {π' : Irr v n} {s} (h : π.Twist π' (absPow s)) (a : π.Exponent L k c) : π'.Exponent L k (absPow s L.ϖ ^ k * c) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨hk, e, x, b⟩ := a
  refine ⟨hk, e, f x, mul_ne_zero (pow_ne_zero _ (absPow_ne_zero _ _)) b.1, by simpa using b.2.1, ?_⟩
  have (y : π.V) : f (π.avg e y) = π'.avg e (f y) := π.map_avg e f.toLinearMap (fun κ a x => by simp [hf, absPow_det_of_mem_maximalCompact s a.1]) y
  rw [π'.T_eq, hf, det_partialScalar hk, absPow_pow, map_smul, smul_comm, ← this, ← map_smul, ← π.T_eq, b.2.2, map_smul, mul_smul]
end JacquetExponents
open JacquetExponents

theorem s_exponents {K : Type} [Field K] [NumberField K] [RankinSelbergDefinitions.AdeleTopologyProperties K] {v : Pl K} (L : Pairs.Place v) : St_exponents L :=
  { vector := fun _ _ _ _ _ _ _ => vector
    functional := fun _ _ _ _ => functional
    subquotient := fun _ _ _ _ _ => subquotient
    finite := fun _ π k => ⟨finite π k, fun _ => exponent_zero π, _, LinearMap.ext (π.scalarMatrix_action_eq_central_smul _), fun _ => exponent_top π⟩
    twist := fun _ π s => ⟨π.exists_twist s, fun _ k c h => ⟨twist h, fun a => by
      simpa [absPow_neg, absPow_ne_zero] using twist h.absPow_neg a⟩⟩
    jacquet := fun _ _ _ _ _ _ _ _ e _ => jacquet e }

end GeneralLinearForms.LocalBijection
