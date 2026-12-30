import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupPTorsion
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.Statement
import Gln.AnabelianGeometry.Foundations.Curves.Curves.PicardTorsionFiniteField.OrderOfFiniteAbelianGroup

namespace PadicSections
namespace K
open AbsoluteGrothendieck.ClassGroupPTorsion

noncomputable def DegreeZeroClassInclusion (X : Type) (Pr : AddSubgroup (X →₀ ℤ)) :
    AbstractPicZero X Pr →+ (X →₀ ℤ) ⧸ Pr :=
  QuotientAddGroup.map _ Pr (AbstractDivisorDegree X).ker.subtype fun E hE => by
    rw [AddSubgroup.mem_comap]; exact AddSubgroup.mem_addSubgroupOf.1 hE

theorem degreeZeroClassInclusion_mk (X : Type) (Pr : AddSubgroup (X →₀ ℤ)) (E : (AbstractDivisorDegree X).ker) :
    DegreeZeroClassInclusion X Pr (QuotientAddGroup.mk' _ E) = QuotientAddGroup.mk' Pr (E : X →₀ ℤ) := rfl

theorem degreeZeroClassInclusion_inj (X : Type) (Pr : AddSubgroup (X →₀ ℤ)) :
    Function.Injective (DegreeZeroClassInclusion X Pr) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨E, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  rw [degreeZeroClassInclusion_mk, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff] at ha
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.mem_addSubgroupOf.2 ha

theorem exists_degreeZeroClassInclusion_eq (X : Type) (σ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ)) (y : InvariantDegreeZeroClasses σ Pr) :
    ∃ a : AbstractPicZero X Pr, DegreeZeroClassInclusion X Pr a = y := by
  obtain ⟨_, E, hE, rfl⟩ := y
  exact ⟨QuotientAddGroup.mk' _ ⟨E, AddMonoidHom.mem_ker.2 hE.2⟩, rfl⟩

theorem degreeZeroClassInclusion_mem (X : Type) (σ : Equiv.Perm X) (Pr : AddSubgroup (X →₀ ℤ))
    (E : (AbstractDivisorDegree X).ker) (hE : Inv σ (E : X →₀ ℤ)) :
    DegreeZeroClassInclusion X Pr (QuotientAddGroup.mk' _ E) ∈ InvariantDegreeZeroClasses σ Pr :=
  ⟨E, ⟨hE, AddMonoidHom.mem_ker.1 E.2⟩, rfl⟩

theorem abstractNormSurjectiveKernel_of_invariant (hF : TorsionClassesInvariantUnderSomePower) : AbstractNormSurjectiveKernel := by
  classical
  intro X τ P0 Pr Q g hax l hl h1 h2 M hM
  obtain ⟨m, hm1, hMm, hrep⟩ := hF X τ P0 Pr Q g hax _ h2 M hM
  refine ⟨m, hm1, hMm, ?_⟩
  have hl1 : 1 ≤ l := hl.one_lt.le
  have hPr : ∀ E ∈ Pr, Finsupp.equivMapDomain (τ ^ m) E ∈ Pr :=
    equivMapDomain_pow_mem (fun E hE => (hax.principalIffMapPrincipal E).1 hE) m
  have hfix : ∀ k : ℕ, 1 ≤ k → {x : X | ((τ ^ m) ^ k) x = x}.Finite := fun k hk => by
    rw [← pow_mul]; exact hax.fin _ (Nat.mul_pos hm1 hk)
  have hQ : ∀ r : ℕ, 1 ≤ r → 2 ≤ Q ^ r := fun r hr =>
    le_trans hax.two_le (Nat.le_self_pow (by omega) Q)
  have h0 : ∀ r : ℕ, (τ ^ r) P0 = P0 := fun r =>
    Equiv.Perm.pow_apply_eq_self_of_apply_eq_self hax.fix0 r
  have honto := invariantClassNorm_surjective newton_eulerProductLogDeriv_holds classesOnLine_holds₂ l hl1 (τ ^ m) P0 Pr (Q ^ m) g (hQ m hm1) (h0 m)
    hax.degree_principal hPr hfix (hax.cnt m hm1)
  rw [pow_mul]
  have hfinL : Finite (InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr) := by
    have hfx : ∀ k : ℕ, 1 ≤ k → {x : X | (((τ ^ m) ^ l) ^ k) x = x}.Finite := fun k hk => by
      rw [← pow_mul, ← pow_mul]; exact hax.fin _ (Nat.mul_pos hm1 (Nat.mul_pos hl1 hk))
    have hc : Cnt ((τ ^ m) ^ l) Pr (Q ^ (m * l)) g := by
      rw [← pow_mul]; exact hax.cnt _ (Nat.mul_pos hm1 hl1)
    exact (classesOnLine_holds₂ X _ P0 Pr _ g (hQ _ (Nat.mul_pos hm1 hl1))
      (Equiv.Perm.pow_apply_eq_self_of_apply_eq_self (h0 m) l) hax.degree_principal
      (mul_ncard_effective_eq_sum newton_eulerProductLogDeriv_holds _ ℂ hfx).1 hc).1
  have hNfix : ∀ (E : (AbstractDivisorDegree X).ker), Inv (τ ^ m) (E : X →₀ ℤ) → ∀ y : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr,
      (y : (X →₀ ℤ) ⧸ Pr) = QuotientAddGroup.mk' Pr (E : X →₀ ℤ) →
      (invariantClassNorm (τ ^ m) Pr hPr l y : (X →₀ ℤ) ⧸ Pr) = l • (y : (X →₀ ℤ) ⧸ Pr) := by
    intro E hE y hy
    rw [N_mk _ _ hPr l y _ hy, divisorNorm_of_invariant l hE, map_nsmul, hy]
  let j : (invariantClassNorm (τ ^ m) Pr hPr l).ker → (X →₀ ℤ) ⧸ Pr := fun y => ((y : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr) : _)
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  have hjs : ∀ (n : ℕ) (y : (invariantClassNorm (τ ^ m) Pr hPr l).ker), j (n • y) = n • j y := fun n y => by
    simp only [j, AddSubgroup.coe_nsmul]
  have hco : ∀ (n : ℕ) (y : (invariantClassNorm (τ ^ m) Pr hPr l).ker), n • y = 0 ↔ n • j y = 0 := fun n y => by
    rw [← hjs]
    exact ⟨fun h => by rw [h]; rfl, fun h => hj (h.trans rfl)⟩
  have hkey : ∀ (k : ℕ) (y : (invariantClassNorm (τ ^ m) Pr hPr l).ker), l ^ (k + 2) • y = 0 → l ^ (k + 1) • y = 0 := by
    intro k y hy
    rw [hco] at hy ⊢
    obtain ⟨a, ha⟩ := exists_degreeZeroClassInclusion_eq X ((τ ^ m) ^ l) Pr (y : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr)
    have hz : l ^ 2 • (l ^ k • a) = 0 := by
      apply degreeZeroClassInclusion_inj X Pr
      rw [map_zero, map_nsmul, map_nsmul, ha, smul_smul, ← pow_add, show 2 + k = k + 2 by omega]
      exact hy
    obtain ⟨E, hE, hEz⟩ := hrep (l ^ k • a) hz
    have hyk : ((l ^ k • (y : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr) : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr) : (X →₀ ℤ) ⧸ Pr) =
        QuotientAddGroup.mk' Pr (E : X →₀ ℤ) := by
      rw [AddSubgroup.coe_nsmul, ← ha, ← map_nsmul, ← hEz, degreeZeroClassInclusion_mk]
    have hN0 : invariantClassNorm (τ ^ m) Pr hPr l (l ^ k • (y : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr)) = 0 := by
      rw [map_nsmul, AddMonoidHom.mem_ker.1 y.2, smul_zero]
    have h3 := hNfix E hE _ hyk
    rw [hN0, AddSubgroup.coe_nsmul, smul_smul, ← pow_succ'] at h3
    exact h3.symm
  have hdesc0 : ∀ (n : ℕ) (y : (invariantClassNorm (τ ^ m) Pr hPr l).ker), l ^ (n + 1) • y = 0 → l • y = 0 := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih => intro y hy; exact ih y (hkey n y hy)
  have hdesc : ∀ (n : ℕ) (y : (invariantClassNorm (τ ^ m) Pr hPr l).ker), l ^ n • y = 0 → l • y = 0 := by
    intro n y hy
    cases n with
    | zero => rw [pow_zero, one_smul] at hy; rw [hy, smul_zero]
    | succ n => exact hdesc0 n y hy
  have hcard : Nat.card {y : (invariantClassNorm (τ ^ m) Pr hPr l).ker | l • y = 0} =
      Nat.card {x : AbstractPicZero X Pr | l • x = 0} := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_image_of_injective _ hj,
      ← Set.ncard_image_of_injective _ (degreeZeroClassInclusion_inj X Pr)]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨a, ha⟩ := exists_degreeZeroClassInclusion_eq X ((τ ^ m) ^ l) Pr (y : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr)
      refine ⟨a, ?_, ha⟩
      apply degreeZeroClassInclusion_inj X Pr
      rw [map_nsmul, ha, map_zero]
      exact (hco l y).1 hy
    · rintro ⟨x, hx, rfl⟩
      have hx2 : x ∈ {x : AbstractPicZero X Pr | (l ^ 2) • x = 0} := by
        show l ^ 2 • x = 0
        rw [pow_two, mul_smul, hx, smul_zero]
      obtain ⟨E, hE, hEx⟩ := hrep x hx2
      have hmem : DegreeZeroClassInclusion X Pr x ∈ InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr := by
        rw [← hEx]; exact degreeZeroClassInclusion_mem X _ Pr E (invariant_perm_pow hE l)
      have hlx : l • DegreeZeroClassInclusion X Pr x = 0 := by rw [← map_nsmul, hx, map_zero]
      have hker : (⟨DegreeZeroClassInclusion X Pr x, hmem⟩ : InvariantDegreeZeroClasses ((τ ^ m) ^ l) Pr) ∈
          (invariantClassNorm (τ ^ m) Pr hPr l).ker := by
        rw [AddMonoidHom.mem_ker]
        apply Subtype.ext
        rw [hNfix E hE ⟨DegreeZeroClassInclusion X Pr x, hmem⟩
          (show DegreeZeroClassInclusion X Pr x = _ by rw [← hEx]; rfl)]
        exact hlx
      refine ⟨⟨⟨DegreeZeroClassInclusion X Pr x, hmem⟩, hker⟩, ?_, rfl⟩
      rw [hco]
      exact hlx
  have : Finite (invariantClassNorm (τ ^ m) Pr hPr l).ker := inferInstance
  obtain ⟨c, hc, hK⟩ := card_eq_card_torsion_mul_not_dvd (K := (invariantClassNorm (τ ^ m) Pr hPr l).ker) l hl hdesc
  refine ⟨c, hc, ?_⟩
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (invariantClassNorm (τ ^ m) Pr hPr l).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective _ honto).toEquiv, hK, hcard,
    mul_assoc]

end K
end PadicSections
