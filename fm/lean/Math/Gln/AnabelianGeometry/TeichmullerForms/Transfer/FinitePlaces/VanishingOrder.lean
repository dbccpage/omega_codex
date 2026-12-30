import Gln.AnabelianGeometry.TeichmullerForms.Transfer.FinitePlaces.Restriction

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
open Filter Topology

variable {F : Type} [Field F] [Algebra Qbar F] {d m n : ℕ} {C : Coordinates F d} {z : Point F} {f g : F}
  {K : IntermediateField Qbar F} {t : Set F}

def VanishesTo (C : Coordinates F d) (z : Point F) (n : ℕ) (f : F) : Prop :=
  ∀ α, taylorCoeff C α f ∈ z.ring ∧ (α.degree < n → z (taylorCoeff C α f) = 0)

namespace VanishesTo

theorem add (hf : VanishesTo C z n f) (hg : VanishesTo C z n g) : VanishesTo C z n (f + g) := fun α => by
  rw [← coeff_taylor, map_add, map_add, coeff_taylor, coeff_taylor, z.value_add (hf α).1 (hg α).1]
  exact ⟨add_mem (hf α).1 (hg α).1, fun h => by rw [(hf α).2 h, (hg α).2 h, add_zero]⟩

theorem smul (hf : VanishesTo C z n f) (a : Qbar) : VanishesTo C z n (a • f) := fun α => by
  rw [← coeff_taylor, map_smul, LinearMap.map_smul_of_tower, coeff_taylor, z.value_smul]
  exact ⟨z.smul_mem a (hf α).1, fun h => by rw [(hf α).2 h, mul_zero]⟩

theorem mul (hf : VanishesTo C z m f) (hg : VanishesTo C z n g) : VanishesTo C z (m + n) (f * g) := fun α => by
  rw [← coeff_taylor, map_mul, MvPowerSeries.coeff_mul]
  simp only [coeff_taylor]
  refine ⟨sum_mem fun _ _ => mul_mem (hf _).1 (hg _).1, fun h => ?_⟩
  rw [z.value_sum _ fun _ _ => mul_mem (hf _).1 (hg _).1]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hβ, map_add] at h
  rw [z.value_mul (hf _).1 (hg _).1, mul_eq_zero]
  exact (lt_or_lt_of_add_lt_add h).imp (hf _).2 (hg _).2

theorem of_mem_stalk (h : C.IsEtaleAt K t z) (ht : IsLinearSystem K t) (hf : f ∈ z.stalk K t) :
    VanishesTo C z 0 f := fun α => by
  refine ⟨Point.mem_ring_of_mem_stalk (K := K) (t := t) ?_, by simp⟩
  unfold taylorCoeff
  induction List.finRange d with
  | nil => exact hf
  | cons i l ih =>
    refine (z.localRing ht).mul_mem ?_ (Set.MapsTo.iterate (fun f => h.D_mem i f) _ ih)
    simpa using (z.localRing ht).algebraMap_mem ((α i).factorial : Qbar)⁻¹

theorem one (h : VanishesTo C z 0 f) (hf : z f = 0) : VanishesTo C z 1 f := fun α =>
  ⟨(h α).1, fun hα => by rwa [(Finsupp.degree_eq_zero_iff α).1 (Nat.lt_one_iff.1 hα), taylorCoeff_zero]⟩

theorem of_mem_pow (h : C.IsEtaleAt K t z) (ht : IsLinearSystem K t)
    (hf : f ∈ Submodule.span Qbar {f | f ∈ z.stalk K t ∧ z f = 0} ^ n) : VanishesTo C z n f := by
  induction hf using Submodule.pow_induction_on_right' with
  | algebraMap c => exact of_mem_stalk h ht ((z.localRing ht).algebraMap_mem c)
  | add _ _ _ _ _ hf hg => exact hf.add hg
  | mul_mem i f _ hf g hg =>
    refine hf.mul (n := 1) ?_
    induction hg using Submodule.span_induction with
    | mem g hg => exact (of_mem_stalk h ht hg.1).one hg.2
    | zero => exact (of_mem_stalk h ht (z.localRing ht).zero_mem).one z.value_zero
    | add _ _ _ _ hf hg => exact hf.add hg
    | smul a _ _ hf => exact hf.smul a

theorem eventually_le (h : VanishesTo C z (n + 1) f) {v : AbsoluteValue Qbar ℝ} {r₁ ε : ℝ} (hr₁ : 0 < r₁)
    (hf : HasRadius C (v ∘ z) r₁ f) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝 0, 0 ≤ r → ∀ α, v (z (taylorCoeff C α f)) * r ^ α.degree ≤ ε * r ^ n := by
  obtain ⟨M, hM⟩ := hf
  filter_upwards [eventually_le_nhds hr₁,
    ((continuous_mul_const (M / r₁ ^ (n + 1))).tendsto' 0 0 (zero_mul _)).eventually_le_const hε] with r h₁ h₂ h₀ α
  by_cases hα : α.degree < n + 1
  · rw [(h α).2 hα, map_zero, zero_mul]; positivity
  have hMα : v (z (taylorCoeff C α f)) * r₁ ^ α.degree ≤ M := hM α
  calc v (z (taylorCoeff C α f)) * r ^ α.degree
      = v (z (taylorCoeff C α f)) * r₁ ^ α.degree * (r / r₁) ^ α.degree := by rw [div_pow]; field_simp
    _ ≤ M * (r / r₁) ^ (n + 1) := mul_le_mul hMα (pow_le_pow_of_le_one (by positivity)
        ((div_le_one hr₁).2 h₁) (not_lt.1 hα)) (by positivity) (le_trans (by positivity) hMα)
    _ = r * (M / r₁ ^ (n + 1)) * r ^ n := by ring
    _ ≤ _ := by gcongr

end VanishesTo
end MainClauses.AnabelianReciprocity.Forms.Transfer.Nonarch.Level
