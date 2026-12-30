import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.Statements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.Lemmas
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.LowerCentralSeries.CharacterSeparation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.AutomorphismFiltration.KernelTopology

noncomputable section

namespace PadicSections
namespace G
namespace AutFiltrationInduction

open NrLE GenusZeroNumberField

def continuousConjEquiv {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (c : D) : D ≃ₜ* D :=
  { MulAut.conj c with
    continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
    continuous_invFun := by
      show Continuous fun w => c⁻¹ * w * c
      exact (continuous_const.mul continuous_id).mul continuous_const }

theorem continuousConjEquiv_apply {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] (c w : D) :
    continuousConjEquiv c w = c * w * c⁻¹ := rfl

theorem intertwine_pow_and_conj_pow_pow {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} {x : I → D} {r r' : H → D ≃ₜ* D} (hr : IsMarkedContinuousAction x r)
    (hr' : IsMarkedContinuousAction x r') (h1 : H) (b : D ≃ₜ* D) (q : ℕ) (hb : ∀ y, r' h1 (b y) = b (r h1 y))
    (hq : ∀ i, ∃ g : D, r' h1 (x i) = g * x i ^ q * g⁻¹) (k : ℕ) :
    (∀ y, r' (h1 ^ k) (b y) = b (r (h1 ^ k) y)) ∧
      ∀ i, ∃ g : D, r' (h1 ^ k) (x i) = g * x i ^ (q ^ k) * g⁻¹ := by
  induction k with
  | zero =>
    refine ⟨fun y => ?_, fun i => ⟨1, ?_⟩⟩
    · rw [pow_zero, hr.2.1, hr'.2.1]
    · rw [pow_zero, hr'.2.1, pow_zero, pow_one, one_mul, inv_one, mul_one]
  | succ k ih =>
    refine ⟨fun y => ?_, fun i => ?_⟩
    · rw [pow_succ, hr.1, hr'.1, hb, ih.1]
    · obtain ⟨g, hg⟩ := hq i
      obtain ⟨G, hG⟩ := ih.2 i
      refine ⟨r' (h1 ^ k) g * G, ?_⟩
      rw [pow_succ, hr'.1, hg, map_mul, map_mul, map_inv, map_pow, hG, conj_pow, pow_succ q,
        pow_mul]
      group

theorem comparisonAut_mul_inner_eq_conj {H D : Type} [Group H] [TopologicalSpace H] [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} {x : I → D} {r r' : H → D ≃ₜ* D} (hr : IsMarkedContinuousAction x r)
    (hr' : IsMarkedContinuousAction x r') (p j' : H) (b : D ≃ₜ* D) (hb : ∀ y, r' p (b y) = b (r p y))
    (hj : IsInnerContinuousAut (r j') ∧ IsInnerContinuousAut (r' j')) :
    ∃ c : D, ∀ w, zA r r' (p * j') w = c * (r' p) (b.symm ((r' p).symm (b w))) * c⁻¹ := by
  obtain ⟨⟨a, ha⟩, ⟨a', ha'⟩⟩ := hj
  refine ⟨r' p (a' * a⁻¹), fun w => ?_⟩
  have hR : (r p).symm w = b.symm ((r' p).symm (b w)) := by
    rw [ContinuousMulEquiv.symm_apply_eq]
    apply b.injective
    rw [← hb, ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]
  have hu : (r (p * j')).symm w = a⁻¹ * (r p).symm w * a := by
    rw [ContinuousMulEquiv.symm_apply_eq, hr.1, ha]
    rw [show a * (a⁻¹ * (r p).symm w * a) * a⁻¹ = (r p).symm w by group,
      ContinuousMulEquiv.apply_symm_apply]
  rw [comparisonAut_apply, hu, hr'.1, ha', ← hR]
  rw [show a' * (a⁻¹ * (r p).symm w * a) * a'⁻¹ =
      (a' * a⁻¹) * (r p).symm w * (a' * a⁻¹)⁻¹ by group]
  rw [map_mul, map_mul, map_inv]

theorem toAdd_ch_conj_pow_eq_natCast {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] {I : Type} [DecidableEq I] {x : I → D}
    {ch : I → D →* Multiplicative ℤ_[l]} (hAb2 : IsDualCharacterFamily₂ l x ch) (i : I) (g : D) (Q : ℕ) :
    Multiplicative.toAdd (ch i (g * x i ^ Q * g⁻¹)) = (Q : ℤ_[l]) := by
  have e : ch i (g * x i ^ Q * g⁻¹) = Multiplicative.ofAdd (Q : ℤ_[l]) := by
    rw [map_mul, map_mul, map_inv, map_pow, hAb2.2.1 i i, if_pos rfl,
      mul_comm (ch i g * _), ← mul_assoc, inv_mul_cancel, one_mul, ← ofAdd_nsmul,
      nsmul_eq_mul, mul_one]
  rw [e, toAdd_ofAdd]

theorem autFiltration_of_conj_comp {l : ℕ} [Fact l.Prime] {D : Type} [Group D] [TopologicalSpace D]
    [IsTopologicalGroup D] [CompactSpace D] [T2Space D] {I : Type} [Finite I] [DecidableEq I]
    {x : I → D} {i0 : I} {ch : I → D →* Multiplicative ℤ_[l]} (hne : ∃ i, i ≠ i0)
    (hD : IsMarkedProLGroup l D x ch) {j : ℕ} (hj : 1 ≤ j) (F B E : D ≃ₜ* D) (c : D) (hF : ExistsConjugatorAtDepth x i0 j F)
    (hB : ExistsConjugatorAtDepth x i0 j B) (he : ∀ w, F w = c * E (B w) * c⁻¹) : ExistsConjugatorAtDepth x i0 j E := by
  obtain ⟨hsep, -, hGen, hCe, -, hAb2, -, hlp⟩ := hD
  have hAb : AbelianizationIndependence x := (padicCharactersFirstFiltrationStep_holds l D I x i0 ch hAb2 hne hsep).1 hlp
  obtain ⟨-, h2, h3, h4, -⟩ := conjugatorClassMultiplicative_holds D I x i0 hGen hCe hAb hne
  have eq : E = (B.symm.trans F).trans (continuousConjEquiv c⁻¹) := by
    ext w
    rw [ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.trans_apply, continuousConjEquiv_apply, he,
      ContinuousMulEquiv.apply_symm_apply]
    group
  rw [eq]
  exact h3 j hj _ _ (h2 j hj _ c⁻¹ (fun w => continuousConjEquiv_apply _ _)) (h3 j hj _ _ hF (h4 j hj _ hB))

end AutFiltrationInduction
end G
end PadicSections
