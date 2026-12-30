import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.UniversalNorms.Restriction.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Centralizers.TowerIndex

noncomputable section
namespace ProPGrothendieck.SO.A
open Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.F (formSubmodule)
open ProPGrothendieck.SO.C (isForm_padicComplex_comp exists_monoidHom_eq_form hasMultiplier_conj_one normal_of_Cr Ke_of_Cr cor_eq_sum_conj_out IsOpenInvariant)
open ProPGrothendieck.SO.U (IsIntersectionPairingFamily u_ho isPairingDual_iff intersectionPairing_pow_pow u_off IsPairingDual)
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} {D : Subgroup (MulAut Y.Q)} {U O : Subgroup Y.Q} {k : ℕ} {I : Subgroup Y.Q → Y.Q → Y.Q → ℤ_[p]}

section
variable (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q))
include h o
theorem Dy_pairing {y} (m : y ∈ U) : IsPairingWith U y (zC p ∘ I U y) :=
  let ⟨f, hf⟩ := exists_monoidHom_eq_form (u_ho h o m)
  ⟨isForm_padicComplex_comp (u_ho h o m), f, (isPairingDual_iff h o m f).2 ⟨1, fun z => by simp [← hf]⟩, fun z => by simp [hf]⟩

theorem exists_eq_smul_pairing_of_Dy {y l} (m : y ∈ U) (d : IsPairingWith U y l) : ∃ c : ℂ_[p], l = c • (zC p ∘ I U y) := by
  obtain ⟨a, f, dz, e⟩ := d
  obtain ⟨c, hc⟩ := (isPairingDual_iff h o m f).1 dz
  refine ⟨zC p c, funext fun q => ?_⟩
  by_cases n : q ∈ U
  · simpa [hc] using e ⟨q, n⟩
  · simp [a.2.1 q n, (u_ho h o m).2.1 q n]

theorem zC_comp_pairing_mul {a b} (ma : a ∈ U) (mb : b ∈ U) : zC p ∘ I U (a * b) = zC p ∘ I U a + zC p ∘ I U b := funext fun z => by
  by_cases n : z ∈ U
  · simp only [Function.comp, Pi.add_apply, (h U o).2.1 _ z, (u_ho h o n).2.2 a ma b mb]
    simp; ring
  · simp [(u_ho h o ma).2.1 z n, (u_ho h o mb).2.1 z n, (u_ho h o (mul_mem ma mb)).2.1 z n]

theorem zC_comp_pairing_pow {a} (ma : a ∈ U) (n : ℕ) : zC p ∘ I U (a ^ n) = (n : ℂ_[p]) • (zC p ∘ I U a) := by
  induction n with
  | zero =>
    have e := zC_comp_pairing_mul h o U.one_mem U.one_mem
    rw [mul_one] at e
    simpa using (left_eq_add.1 e : zC p ∘ I U 1 = 0)
  | succ n ih => rw [pow_succ, zC_comp_pairing_mul h o (pow_mem ma n) ma, ih]; push_cast; rw [add_smul, one_smul]
end

theorem indicator_pairing_eq_sum_conj (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q)) (c : IsOpenCharacteristicSubgroup O) (le : O ≤ U) {y} (m : y ∈ O) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → U), Set.indicator O (zC p ∘ I U y) = ∑ i, zC p ∘ I O (g i * y * (g i : Y.Q)⁻¹) := by
  have nO := normal_of_Cr c
  obtain ⟨ft, hs⟩ := cor_eq_sum_conj_out (V := U) c.1
  refine ⟨_, ft, fun q => q.out, funext fun z => ?_⟩
  rw [Finset.sum_apply]
  by_cases n : z ∈ O
  · rw [Set.indicator_of_mem (show z ∈ (O : Set Y.Q) from n), Function.comp, ((h U o).2.2.2.1 O le c.1 y m).2.2 z fun v _ => by simpa using nO.conj_mem z n v⁻¹, hs, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have := (h O c.1).2.2.1 (MulAut.conj q.out.1) 1 (hasMultiplier_conj_one _) (Ke_of_Cr c (hasMultiplier_conj_one _).1) y (q.out.1⁻¹ * z * q.out.1)
    simp only [MulAut.conj_apply, Units.val_one, one_mul] at this
    rw [Function.comp, ← this]
    congr 2; group
  · rw [Set.indicator_of_notMem (show z ∉ (O : Set Y.Q) from n)]
    exact (Finset.sum_eq_zero fun q _ => by simp [(u_ho h c.1 (nO.conj_mem y m q.out.1)).2.1 z n]).symm

variable (hD : ∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1)
include hD
theorem logWord_sum (o : IsOpen (U : Set Y.Q)) (w : List D) {ι : Type} (s : Finset ι) (l : ι → Y.Q → ℂ_[p]) (a : ∀ i, IsZeroExtendedHom U (l i)) : w.foldr (lg ·.1) (∑ i ∈ s, l i) = ∑ i ∈ s, w.foldr (lg ·.1) (l i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using word_lg_zero w
  | insert i s n ih =>
    rw [Finset.sum_insert n, Finset.sum_insert n, ← ih, ← one_smul ℂ_[p] (∑ i ∈ s, l i), word_lg_add_smul hD o (a i) ((formSubmodule U).sum_mem fun i _ => a i), one_smul, one_smul]

theorem indicator_mem_Fb (h : IsIntersectionPairingFamily I) (o : IsOpen (U : Set Y.Q)) (c : IsOpenCharacteristicSubgroup O) (le : O ≤ U)
    (T : ∀ y, IsRootDifference D U y → (∀ w : List D, w.length = k → w.foldr (lg ·.1) (zC p ∘ I U y) = 0) ∨ ∃ n : ℕ, n ≠ 0 ∧ ∃ y' ∈ O, ∃ b ∈ U, y ^ n = y' * b ∧ (∀ w : List D, w.length = k → w.foldr (lg ·.1) (zC p ∘ I U b) = 0) ∧ ∀ g ∈ U, IsRootDifference D O (g * y' * g⁻¹))
    {f} (hf : f ∈ RootDualWordSpan D k U) : Set.indicator O f ∈ RootDualWordSpan D k O := by
  induction hf using Submodule.span_induction with
  | mem f hh =>
    obtain ⟨w, l, y, e, r, d, rfl⟩ := hh
    have my : y ∈ U := by
      obtain ⟨_, _, _, c, i, j, _, _, _, rfl⟩ := r
      exact mul_mem (c i).2 (inv_mem (c j).2)
    obtain ⟨γ, rfl⟩ := exists_eq_smul_pairing_of_Dy h o my d
    have hy := isForm_padicComplex_comp (p := p) (u_ho h o my)
    rcases T y r with z | ⟨n, n0, y', m', b, mb, ey, kb, R⟩
    · rw [word_lg_smul hD o hy, z w e]; simp
    obtain ⟨ι, _, g, eg⟩ := indicator_pairing_eq_sum_conj h o c le m'
    have hy' := isForm_padicComplex_comp (p := p) (u_ho h o (le m'))
    have hb := isForm_padicComplex_comp (p := p) (u_ho h o mb)
    have nO := normal_of_Cr c
    have e1 : (n : ℂ_[p]) • w.foldr (lg ·.1) (zC p ∘ I U y) = w.foldr (lg ·.1) (zC p ∘ I U y') := by
      rw [← word_lg_smul hD o hy, ← zC_comp_pairing_pow h o my, ey, zC_comp_pairing_mul h o (le m') mb, ← one_smul ℂ_[p] (zC p ∘ I U b), word_lg_add_smul hD o hy' hb, kb w e, smul_zero, add_zero]
    have e2 : Set.indicator O (w.foldr (lg ·.1) (zC p ∘ I U y')) ∈ RootDualWordSpan D k O := by
      rw [indicator_word_lg hD c.1, eg, logWord_sum hD c.1 w _ _ fun i => isForm_padicComplex_comp (u_ho h c.1 (nO.conj_mem y' m' _))]
      exact sum_mem fun i _ => Submodule.subset_span ⟨w, _, _, e, R _ (g i).2, Dy_pairing h c.1 (nO.conj_mem y' m' _), rfl⟩
    have n1 : (n : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 n0
    have e3 : w.foldr (lg ·.1) (γ • (zC p ∘ I U y)) = (γ * (n : ℂ_[p])⁻¹) • w.foldr (lg ·.1) (zC p ∘ I U y') := by
      rw [word_lg_smul hD o hy, ← e1, smul_smul, mul_assoc, inv_mul_cancel₀ n1, mul_one]
    rw [e3, ← zero_add ((γ * (n : ℂ_[p])⁻¹) • _), indicator_add_smul]
    simpa using Submodule.smul_mem _ _ e2
  | zero => simp
  | add f g _ _ a b => rw [← one_smul ℂ_[p] g, indicator_add_smul, one_smul]; exact add_mem a b
  | smul c f _ a => rw [← zero_add (c • f), indicator_add_smul]; simpa using Submodule.smul_mem _ c a

end ProPGrothendieck.SO.A
