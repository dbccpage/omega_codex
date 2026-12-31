import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.CurveStatements.BasicProperties
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticRiemannRoch.Spaces
import Gln.AnabelianGeometry.Foundations.Curves.Curves.HyperellipticDivisors.ValuationsAtPlace

universe u

namespace PadicSections
namespace V

open B

section H

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem isValue_pow {V : HPlace k F} {f : F} {c : k} (hf : V.1.valuation f ≤ 1)
    (h : IsValueAtPlace V f c) : ∀ n : ℕ, IsValueAtPlace V (f ^ n) (c ^ n) := by
  intro n
  induction n with
  | zero => simp [IsValueAtPlace]
  | succ n ih =>
    unfold IsValueAtPlace at *
    have e : f ^ (n + 1) - algebraMap k F (c ^ (n + 1)) =
        f ^ n * (f - algebraMap k F c) + (f ^ n - algebraMap k F (c ^ n)) * algebraMap k F c := by
      rw [map_pow, map_pow]; ring
    rw [e]
    refine lt_of_le_of_lt (V.1.valuation.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul, map_pow]
      exact (mul_le_of_le_one_left' (pow_le_one' hf n)).trans_lt h
    · rw [map_mul]
      exact (mul_le_of_le_one_right' ((V.1.valuation_le_one_iff _).2 (V.2.1 c))).trans_lt ih

theorem evalOnDivisor_pow {f : F} {D : HDiv k F} {a : k}
    (hf : ∀ V ∈ D.support, V.1.valuation f ≤ 1) (h : IsValueOnDivisor f D a) (n : ℕ) :
    IsValueOnDivisor (f ^ n) D (a ^ n) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨fun V => c V ^ n, fun V hV =>
    ⟨isValue_pow (hf V hV) (hc V hV).1 n, pow_ne_zero _ (hc V hV).2⟩, ?_⟩
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun V _ => ?_
  dsimp only
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem evalOnDivisor_nsmul {f : F} {D : HDiv k F} {a : k} (h : IsValueOnDivisor f D a) (n : ℕ) :
    IsValueOnDivisor f (n • D) (a ^ n) := by
  obtain ⟨c, hc, rfl⟩ := h
  refine ⟨c, fun V hV => hc V (Finsupp.support_smul hV), ?_⟩
  rw [Finsupp.prod_of_support_subset (n • D) Finsupp.support_smul (fun V m => c V ^ m)
    (fun _ _ => zpow_zero _)]
  unfold Finsupp.prod
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun V _ => ?_
  dsimp only
  rw [Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem isDivOf_pow₁₃ {f : F} {D : HDiv k F} (h : IsDivOf k F f D) (n : ℕ) :
    IsDivOf k F (f ^ n) (n • D) := by
  intro V t ht
  rw [map_pow, h V t ht, Finsupp.smul_apply, nsmul_eq_mul, ← zpow_natCast, ← zpow_mul, mul_comm]

theorem valuation_eq_one_of_isDivOf_of_isUnif {f : F} {D : HDiv k F} (h : IsDivOf k F f D) {V : HPlace k F} {t : F}
    (ht : IsUnif V t) (hV : D V = 0) : V.1.valuation f = 1 := by
  rw [h V t ht, hV, zpow_zero]

theorem exists_evalOnDivisor_of_disjoint_support (hU : ∀ V : HPlace k F, ∃ t : F, IsUnif V t)
    (hD1 : ∀ V : HPlace k F, V.deg = 1) {f : F} {D D' : HDiv k F} (h : IsDivOf k F f D)
    (hdis : Disjoint D.support D'.support) : ∃ a : k, IsValueOnDivisor f D' a := by
  classical
  have hex : ∀ V : HPlace k F, ∃ c : k, V ∈ D'.support → IsValueAtPlace V f c ∧ c ≠ 0 := by
    intro V
    by_cases hV : V ∈ D'.support
    · obtain ⟨t, ht⟩ := hU V
      have h1 : V.1.valuation f = 1 := valuation_eq_one_of_isDivOf_of_isUnif h ht
        (Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hdis hV))
      obtain ⟨c, hc⟩ := PadicSections.K.RiemannRochSubspace₂.resid V (hD1 V) f ((V.1.valuation_le_one_iff f).1 h1.le)
      refine ⟨c, fun _ => ⟨hc, ?_⟩⟩
      rintro rfl
      rw [map_zero, sub_zero, h1] at hc
      exact lt_irrefl _ hc
    · exact ⟨1, fun h' => absurd h' hV⟩
  choose c hc using hex
  exact ⟨_, c, fun V hV => hc V hV, rfl⟩

theorem zpow_finset_sum_eq_prod {ι : Type*} (c : k) (hc : c ≠ 0) (s : Finset ι) (g : ι → ℤ) :
    c ^ (∑ i ∈ s, g i) = ∏ i ∈ s, c ^ g i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro i s hi ih
  rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hc, ih]

theorem CPLev_degreePrincipal [IsAlgClosed k] (hFF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hD1 : ∀ V : HPlace k F, V.deg = 1) {h : F} {E : HDiv k F} (hh : h ≠ 0)
    (hE : IsDivOf k F h E) : HDiv.deg E = 0 := by
  classical
  have hc : ∀ c : k, c ≠ 0 → c ^ HDiv.deg E = 1 := by
    intro c hc0
    refine hWR k F hFF (algebraMap k F c) h 0 E (by simpa using hc0) hh
      (fun V t _ => by rw [PadicSections.K.HyperellipticPrincipalDivisors.const_val V hc0, Finsupp.zero_apply, zpow_zero]) hE
      (by simp) (c ^ HDiv.deg E) 1 ?_ ?_
    · refine ⟨fun _ => c, fun V _ => ⟨by simp [IsValueAtPlace], hc0⟩, ?_⟩
      unfold HDiv.deg Finsupp.sum Finsupp.prod
      simp only [hD1, Nat.cast_one, mul_one]
      exact zpow_finset_sum_eq_prod c hc0 _ _
    · exact ⟨fun _ => 1, fun V hV => by simp at hV, by simp⟩
  by_contra hn
  have hm : 0 < (HDiv.deg E).natAbs := Int.natAbs_pos.2 hn
  obtain ⟨c, hcm⟩ := Infinite.exists_notMem_finset
    ((Polynomial.nthRoots (HDiv.deg E).natAbs (1 : k)).toFinset ∪ {0})
  rw [Finset.mem_union, not_or, Finset.mem_singleton, Multiset.mem_toFinset] at hcm
  have h1 := hc c hcm.2
  apply hcm.1
  rw [Polynomial.mem_nthRoots hm]
  rcases Int.natAbs_eq (HDiv.deg E) with h2 | h2
  · rw [h2, zpow_natCast] at h1; exact h1
  · rw [h2, zpow_neg, zpow_natCast, inv_eq_one] at h1; exact h1

theorem exists_isDivOf_nsmul_of_torsion {D : DegreeZeroDivisors k F} {n : ℕ} (h : n • (D : PicardZero k F) = 0) :
    ∃ f : F, f ≠ 0 ∧ IsDivOf k F f (n • (D : HDiv k F)) := by
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff,
    AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨f, hf, hfD⟩ := h
  simp only [AddSubmonoidClass.coe_nsmul] at hfD
  exact ⟨f, hf, hfD⟩

theorem exists_representative_disjoint_support [IsAlgClosed k] (hFF : IsFunField k F) (hWR : WeilReciprocity₂.{u})
    (hMove : DivisorMovingLemma₂.{u}) (hD1 : ∀ V : HPlace k F, V.deg = 1) (D : HDiv k F) (y : PicardZero k F) :
    ∃ D' : DegreeZeroDivisors k F, (D' : PicardZero k F) = y ∧ Disjoint D.support (D' : HDiv k F).support := by
  obtain ⟨D0, rfl⟩ := QuotientAddGroup.mk_surjective y
  obtain ⟨h, E, hh, hE, hS⟩ := hMove k F hFF (D0 : HDiv k F) D.support
  have hE0 : E ∈ DegreeZeroDivisors k F := by
    rw [DegreeZeroDivisors, AddMonoidHom.mem_ker]
    exact CPLev_degreePrincipal hFF hWR hD1 hh hE
  have hz : ((⟨E, hE0⟩ : DegreeZeroDivisors k F) : PicardZero k F) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).2 (by rw [AddSubgroup.mem_addSubgroupOf]; exact ⟨h, hh, hE⟩)
  refine ⟨D0 + ⟨E, hE0⟩, ?_, ?_⟩
  · rw [QuotientAddGroup.mk_add, hz, add_zero]
  · rw [Finset.disjoint_left]
    intro V hV hV'
    rw [Finsupp.mem_support_iff] at hV'
    exact hV' (by simpa using hS V hV)

end H

theorem weilPairing_level_compatibility : WeilPairingLevelOfReciprocity.{u} := by
  intro hBase hWR hMove k F _ _ _ _ hFF N N₁ hN hN₁ hNk e e₁ he he₁ x y hx hy
  obtain ⟨-, hU, -, -, -, hD1, -⟩ := hBase k F hFF
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨D', rfl, hdis⟩ := exists_representative_disjoint_support hFF hWR hMove hD1 (D : HDiv k F) y
  obtain ⟨f, hf0, hf⟩ := exists_isDivOf_nsmul_of_torsion hx
  obtain ⟨f'', hf''0, hf''⟩ := exists_isDivOf_nsmul_of_torsion hy
  have hdis1 : Disjoint (N • (D : HDiv k F)).support (D' : HDiv k F).support :=
    Finset.disjoint_of_subset_left Finsupp.support_smul hdis
  have hdis2 : Disjoint ((N * N₁) • (D' : HDiv k F)).support (D : HDiv k F).support :=
    Finset.disjoint_of_subset_left Finsupp.support_smul hdis.symm
  obtain ⟨a, ha⟩ := exists_evalOnDivisor_of_disjoint_support hU hD1 hf hdis1
  obtain ⟨b, hb⟩ := exists_evalOnDivisor_of_disjoint_support hU hD1 hf'' hdis2
  have hfunit : ∀ V ∈ (D' : HDiv k F).support, V.1.valuation f ≤ 1 := by
    intro V hV
    obtain ⟨t, ht⟩ := hU V
    exact (valuation_eq_one_of_isDivOf_of_isUnif hf ht
      (Finsupp.notMem_support_iff.1 (Finset.disjoint_right.1 hdis1 hV))).le
  have h1 : e₁ (D : PicardZero k F) (D' : PicardZero k F) = a ^ N₁ / b := by
    refine he₁ D D' (f ^ N₁) f'' (a ^ N₁) b (pow_ne_zero _ hf0) hf''0 ?_ hf'' hdis
      (evalOnDivisor_pow hfunit ha N₁) hb
    have := isDivOf_pow₁₃ hf N₁
    rwa [smul_smul, mul_comm N₁ N] at this
  have h2 : e (D : PicardZero k F) (N₁ • (D' : PicardZero k F)) = a ^ N₁ / b := by
    rw [← QuotientAddGroup.mk_nsmul]
    refine he D (N₁ • D') f f'' (a ^ N₁) b hf0 hf''0 hf ?_ ?_ ?_ hb
    · simp only [AddSubmonoidClass.coe_nsmul]
      rwa [smul_smul]
    · simp only [AddSubmonoidClass.coe_nsmul]
      exact Finset.disjoint_of_subset_right Finsupp.support_smul hdis
    · simp only [AddSubmonoidClass.coe_nsmul]
      exact evalOnDivisor_nsmul ha N₁
  rw [h1, h2]

theorem weilPairing_level_compatibility_universe_zero : WeilPairingLevelOfReciprocity.{0} := weilPairing_level_compatibility

end V
end PadicSections
