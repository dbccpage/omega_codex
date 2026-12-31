import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Statement
import Gln.AnabelianGeometry.Foundations.Curves.IntegralClosureLift.Subalgebra
noncomputable section
open Classical Filter IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
namespace IntegralShiftInverse
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
lemma key {u : F} (hu : u ≠ 0) {y : F} (hy : y ∈ Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) :
    ∃ e : ℕ, ∀ m ≥ e, u⁻¹ ^ m * y ∈ Subring.closure (insert u⁻¹ (algebraMap Ω F '' (b.O : Set Ω))) := by
  have hui : u⁻¹ ∈ Subring.closure (insert u⁻¹ (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert _ _)
  induction hy using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, hx⟩
    · refine ⟨1, fun m hm => ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      have e : u⁻¹ ^ (k + 1) * x = u⁻¹ ^ k := by rw [hx, pow_succ, mul_assoc, inv_mul_cancel₀ hu, mul_one]
      rw [e]; exact pow_mem hui _
    · exact ⟨0, fun m _ => by rw [← hx]; exact mul_mem (pow_mem hui m) (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨c, hc, rfl⟩))⟩
  | zero => exact ⟨0, fun m _ => by rw [mul_zero]; exact zero_mem _⟩
  | one => exact ⟨0, fun m _ => by rw [mul_one]; exact pow_mem hui m⟩
  | add x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    exact ⟨max e1 e2, fun m hm => by
      rw [mul_add]; exact add_mem (h1 m (le_trans (le_max_left _ _) hm)) (h2 m (le_trans (le_max_right _ _) hm))⟩
  | neg x _ hx =>
    obtain ⟨e1, h1⟩ := hx
    exact ⟨e1, fun m hm => by rw [mul_neg]; exact neg_mem (h1 m hm)⟩
  | mul x y _ _ hx hy =>
    obtain ⟨e1, h1⟩ := hx
    obtain ⟨e2, h2⟩ := hy
    refine ⟨e1 + e2, fun m hm => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, m = k + e2 := ⟨m - e2, by omega⟩
    have e : u⁻¹ ^ (k + e2) * (x * y) = (u⁻¹ ^ k * x) * (u⁻¹ ^ e2 * y) := by rw [pow_add]; ring
    rw [e]; exact mul_mem (h1 _ (by omega)) (h2 _ le_rfl)
end IntegralShiftInverse
open IntegralShiftInverse in
theorem integralShift_holds : IntegralShift := by
  intro l _ Ω κ _ _ F _ _ b u a hu ha
  obtain ⟨p, hpm, hp⟩ := ha
  choose ec hec using fun i => key (b := b) hu (p.coeff i).2
  refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), ec i, fun m hm => ?_⟩
  have hui : u⁻¹ ∈ Subring.closure (insert u⁻¹ (algebraMap Ω F '' (b.O : Set Ω))) :=
    Subring.subset_closure (Set.mem_insert _ _)
  have hdeg : (p.map (algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F)).natDegree = p.natDegree :=
    hpm.natDegree_map _
  have hqm : ((p.map (algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F)).scaleRoots (u⁻¹ ^ m)).Monic :=
    (Polynomial.monic_scaleRoots_iff _).2 (hpm.map _)
  have hq0 : Polynomial.aeval (u⁻¹ ^ m * a) ((p.map (algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F)).scaleRoots (u⁻¹ ^ m)) = 0 := by
    have h := Polynomial.scaleRoots_aeval_eq_zero (A := F)
      (p := p.map (algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F)) (a := a) (r := u⁻¹ ^ m)
      (by rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def]; exact hp)
    simpa using h
  have hlift : (p.map (algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F)).scaleRoots (u⁻¹ ^ m) ∈
      Polynomial.lifts (algebraMap (Subring.closure (insert u⁻¹ (algebraMap Ω F '' (b.O : Set Ω)))) F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hdeg]
    suffices h : (algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F (p.coeff n)) * (u⁻¹ ^ m) ^ (p.natDegree - n) ∈
        Subring.closure (insert u⁻¹ (algebraMap Ω F '' (b.O : Set Ω))) from ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy n p.natDegree with hn | hn | hn
    · have h1 : u⁻¹ ^ m * algebraMap (Subring.closure (insert u (algebraMap Ω F '' (b.O : Set Ω)))) F (p.coeff n) ∈
          Subring.closure (insert u⁻¹ (algebraMap Ω F '' (b.O : Set Ω))) :=
        hec n m (le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))) hm)
      obtain ⟨k, hk⟩ : ∃ k, p.natDegree - n = k + 1 := ⟨p.natDegree - n - 1, by omega⟩
      rw [hk, pow_succ, show ∀ z w : F, z * (w ^ k * w) = (w * z) * w ^ k from fun z w => by ring]
      exact mul_mem h1 (pow_mem (pow_mem hui _) _)
    · rw [hn, hpm.coeff_natDegree, Nat.sub_self, pow_zero, map_one, one_mul]; exact one_mem _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero, zero_mul]; exact zero_mem _
  obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hqm
  refine ⟨q', hq'm, ?_⟩
  rw [Polynomial.eval₂_eq_eval_map, hq'map]
  simpa using hq0
end PadicSections.G.LocalCurveModels
