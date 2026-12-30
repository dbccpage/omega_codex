import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeRelations.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerSums.LowDegree
import Gln.AnabelianGeometry.Foundations.LFunctions.HeckeFunctionalEquation.RiemannRochSpaces

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

open FunctionFieldLFunctionRoots

theorem finsum_cond_eq_sum_of_iff_mem {α M : Type} [AddCommMonoid M] (P : α → Prop) (s : Finset α) (hs : ∀ x, P x ↔ x ∈ s) (f : α → M) :
    ∑ᶠ (x : α) (_ : P x), f x = ∑ x ∈ s, f x := by
  rw [← finsum_mem_coe_finset]
  exact finsum_congr fun x => by simp only [Finset.mem_coe, hs]

theorem isDivOf_dvF {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hB : FunctionFieldBasicProperties ka K) {a : K} (ha : a ≠ 0) :
    B.IsDivOf ka K a (dvF ka a) := by
  have h : ∃ D, B.IsDivOf ka K a D := hB.2.2.2.2.1 a ha
  unfold dvF; rw [dif_pos h]; exact h.choose_spec

theorem mem_riemannRochSpace_iff_nonneg_of_ne_zero {ka K : Type} [Field ka] [Field K] [Algebra ka K] (hB : FunctionFieldBasicProperties ka K) {a : K} (ha : a ≠ 0)
    (E : B.HDiv ka K) : a ∈ B.LSp E ↔ 0 ≤ dvF ka a + E := by
  rw [mem_riemannRochSpace_iff_inL₄]
  have hd := isDivOf_dvF hB ha
  constructor
  · intro h
    refine Finsupp.le_def.2 fun V => ?_
    obtain ⟨t, ht⟩ := hB.1 V
    have h1 := h V t ht
    rw [hd V t ht, valuation_unif_zpow_le_iff₅ ht] at h1
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply]
    omega
  · intro h V t ht
    rw [hd V t ht, valuation_unif_zpow_le_iff₅ ht]
    have := Finsupp.le_def.1 h V
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply] at this
    omega

theorem divisorCoeffOffPlaces_mul_eq_sum {ka K : Type} [Field ka] [Field K] [Algebra ka K] {R : Type} [CommRing R] (hLa : HeckeEigenvalueRelations)
    (Z : Finset (B.HPlace ka K)) (t : B.HPlace ka K → R) (E F : B.HDiv ka K) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hEZ : ∀ v ∈ Z, E v = 0) :
    divisorCoeffOffPlaces Z t E * divisorCoeffOffPlaces Z t F = ∑ A ∈ (Finset.Icc 0 E).filter (· ≤ F),
      (Nat.card ka : R) ^ A.deg.toNat * divisorCoeffOffPlaces Z t (E + F - 2 • A) := by
  have hAZ : ∀ A ∈ (Finset.Icc 0 E).filter (· ≤ F), ∀ v ∈ Z, A v = 0 := by
    intro A hA v hv
    obtain ⟨⟨h0, h1⟩, -⟩ := Finset.mem_filter.1 hA |>.imp_left Finset.mem_Icc.1
    have a1 := Finsupp.le_def.1 h0 v
    have a2 := Finsupp.le_def.1 h1 v
    simp only [Finsupp.coe_zero, Pi.zero_apply] at a1
    rw [hEZ v hv] at a2
    omega
  by_cases hFZ : ∀ v ∈ Z, F v = 0
  · have e1 : divisorCoeffOffPlaces Z t E = laW 1 t E := if_pos hEZ
    have e2 : divisorCoeffOffPlaces Z t F = laW 1 t F := if_pos hFZ
    rw [e1, e2, hLa ka K R t E F hE hF,
      finsum_cond_eq_sum_of_iff_mem _ ((Finset.Icc 0 E).filter (· ≤ F)) (fun A => by simp [Finset.mem_filter, Finset.mem_Icc, and_assoc])]
    refine Finset.sum_congr rfl fun A hA => ?_
    have : ∀ v ∈ Z, (E + F - 2 • A) v = 0 := fun v hv => by
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, hEZ v hv, hFZ v hv, hAZ A hA v hv]; simp
    unfold divisorCoeffOffPlaces; rw [if_pos this]
  · push Not at hFZ
    obtain ⟨v, hv, hne⟩ := hFZ
    have e2 : divisorCoeffOffPlaces Z t F = 0 := if_neg fun h => hne (h v hv)
    rw [e2, mul_zero]
    refine (Finset.sum_eq_zero fun A hA => ?_).symm
    have : ¬ ∀ v ∈ Z, (E + F - 2 • A) v = 0 := fun h => by
      have := h v hv
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, hEZ v hv, hAZ A hA v hv] at this
      simp at this
      exact hne this
    unfold divisorCoeffOffPlaces; rw [if_neg this, mul_zero]

theorem heckeIdentityReduction_holds : HeckeIdentityReduction := by
  intro hLa hDim hChr l _ ka K _ _ _ d Z t hOk E₀ D ξ R hE0 hE0Z hξ hR
  obtain ⟨hp, hlp, -, hfin, hcp, hEnv, -, -, -, -, hla⟩ := hOk
  have _ := hfin
  have hB : FunctionFieldBasicProperties ka K := base_holds ka K hEnv.1
  have hW := hEnv.2.1
  have hψ := hEnv.2.2.1
  have hq0 : (Nat.card ka : EllAdicAlgClosure l) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have hS : ∀ D' : B.HDiv ka K, {a : K | a ∈ B.LSp (d.K0 - D') ∧ a ≠ 0}.Finite := fun D' => by
    haveI := hB.2.1 (d.K0 - D')
    have : Finite (B.LSp (d.K0 - D')) := Module.finite_of_finite ka
    exact (Set.finite_coe_iff.1 (show Finite ((B.LSp (d.K0 - D') : Set K)) from this)).subset fun a ha => ha.1
  have hPh : ∀ D' ξ', WhittakerSum d D' ξ' = (Nat.card ka : EllAdicAlgClosure l) ^ (-(2 * d.g - 2 - D'.deg)) *
      ∑ a ∈ (hS D').toFinset, d.la (dvF ka a + d.K0 - D') * d.ψ (d.om (a • ξ')) := fun D' ξ' => by
    unfold WhittakerSum; congr 1; exact finsum_mem_eq_finite_toFinset_sum _ (hS D')
  have hmemS : ∀ D' a, a ∈ (hS D').toFinset ↔ a ≠ 0 ∧ 0 ≤ dvF ka a + (d.K0 - D') := fun D' a => by
    rw [Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, (mem_riemannRochSpace_iff_nonneg_of_ne_zero hB h2 _).1 h1⟩
    · rintro ⟨h2, h1⟩; exact ⟨(mem_riemannRochSpace_iff_nonneg_of_ne_zero hB h2 _).2 h1, h2⟩
  rw [finsum_cond_eq_sum_of_iff_mem _ (Finset.Icc 0 E₀) (fun A => Finset.mem_Icc.symm)]
  have hin : ∀ A ∈ Finset.Icc 0 E₀, ∑ r ∈ R A, WhittakerSum d (D + A - (E₀ - A)) (ξ + r) =
      (Nat.card ka : EllAdicAlgClosure l) ^ (-(2 * d.g - 2 - D.deg)) * ∑ a ∈ (hS D).toFinset.filter (fun a => A ≤ dvF ka a + d.K0 - D),
        (Nat.card ka : EllAdicAlgClosure l) ^ A.deg.toNat * (d.la (dvF ka a + d.K0 - D + E₀ - 2 • A) * d.ψ (d.om (a • ξ))) := by
    intro A hA
    obtain ⟨hA0, hAE⟩ := Finset.mem_Icc.1 hA
    obtain ⟨hR1, hR2⟩ := hR A hA0 hAE
    have hEA : 0 ≤ E₀ - A := sub_nonneg.2 hAE
    have hchr := hChr ka K l d.g d.K0 d.om d.ψ hW hψ (D + A) (E₀ - A) (R A) hEA hR1 hR2
    have hcard := hDim ka K hEnv.1 hB.1 (D + A) (E₀ - A) (R A) hEA hR1 hR2
    simp_rw [hPh]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have h1 : ∀ a ∈ (hS (D + A - (E₀ - A))).toFinset, ∑ r ∈ R A, d.la (dvF ka a + d.K0 - (D + A - (E₀ - A))) *
        d.ψ (d.om (a • (ξ + r))) = if a ∈ B.LSp (d.K0 - (D + A)) then
          (Nat.card ka : EllAdicAlgClosure l) ^ (E₀ - A).deg.toNat * (d.la (dvF ka a + d.K0 - (D + A - (E₀ - A))) * d.ψ (d.om (a • ξ)))
          else 0 := by
      intro a ha
      have haL : a ∈ B.LSp (d.K0 - (D + A - (E₀ - A))) := ((Set.Finite.mem_toFinset _).1 ha).1
      have e1 : ∀ r, d.la (dvF ka a + d.K0 - (D + A - (E₀ - A))) * d.ψ (d.om (a • (ξ + r))) =
          d.la (dvF ka a + d.K0 - (D + A - (E₀ - A))) * d.ψ (d.om (a • ξ)) * d.ψ (d.om (a • r)) := fun r => by
        rw [smul_add, map_add, AddChar.map_add_eq_mul, mul_assoc]
      rw [Finset.sum_congr rfl fun r _ => e1 r, ← Finset.mul_sum, hchr a haL]
      split_ifs
      · rw [hcard]; push_cast; ring
      · rw [mul_zero]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
    have hset : (hS (D + A - (E₀ - A))).toFinset.filter (fun a => a ∈ B.LSp (d.K0 - (D + A))) =
        (hS D).toFinset.filter (fun a => A ≤ dvF ka a + d.K0 - D) := by
      ext a
      simp only [Finset.mem_filter, hmemS]
      constructor
      · rintro ⟨⟨ha, -⟩, hL⟩
        have h2 := (mem_riemannRochSpace_iff_nonneg_of_ne_zero hB ha _).1 hL
        refine ⟨⟨ha, Finsupp.le_def.2 fun v => ?_⟩, Finsupp.le_def.2 fun v => ?_⟩
        · have a1 := Finsupp.le_def.1 h2 v
          have a2 := Finsupp.le_def.1 hA0 v
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 a2 ⊢
          omega
        · have a1 := Finsupp.le_def.1 h2 v
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 ⊢
          omega
      · rintro ⟨⟨ha, h0⟩, hA'⟩
        refine ⟨⟨ha, Finsupp.le_def.2 fun v => ?_⟩, (mem_riemannRochSpace_iff_nonneg_of_ne_zero hB ha _).2 (Finsupp.le_def.2 fun v => ?_)⟩
        · have a1 := Finsupp.le_def.1 hA' v
          have a2 := Finsupp.le_def.1 hAE v
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 a2 ⊢
          omega
        · have a1 := Finsupp.le_def.1 hA' v
          simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.add_apply, Finsupp.sub_apply] at a1 ⊢
          omega
    rw [hset, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have harg : dvF ka a + d.K0 - (D + A - (E₀ - A)) = dvF ka a + d.K0 - D + E₀ - 2 • A := by abel
    have hd1 : ((E₀ - A).deg.toNat : ℤ) = (E₀ - A).deg := Int.toNat_of_nonneg (deg_nonneg_of_effective₃ hEA)
    have hd2 : (A.deg.toNat : ℤ) = A.deg := Int.toNat_of_nonneg (deg_nonneg_of_effective₃ hA0)
    have hexp : (Nat.card ka : EllAdicAlgClosure l) ^ (-(2 * d.g - 2 - (D + A - (E₀ - A)).deg)) * (Nat.card ka : EllAdicAlgClosure l) ^ (E₀ - A).deg.toNat =
        (Nat.card ka : EllAdicAlgClosure l) ^ (-(2 * d.g - 2 - D.deg)) * (Nat.card ka : EllAdicAlgClosure l) ^ A.deg.toNat := by
      rw [← zpow_natCast, ← zpow_natCast, hd1, hd2, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      rw [deg_sub_eq_deg_sub_deg, hDiv_deg_add₂, deg_sub_eq_deg_sub_deg]
      ring
    rw [harg]
    linear_combination (d.la (dvF ka a + d.K0 - D + E₀ - 2 • A) * d.ψ (d.om (a • ξ))) * hexp
  rw [Finset.sum_congr rfl hin, ← Finset.mul_sum, hPh, ← mul_assoc, mul_comm (d.la E₀), mul_assoc, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm' (t' := (hS D).toFinset)
    (s' := fun a => (Finset.Icc 0 E₀).filter (fun A => A ≤ dvF ka a + d.K0 - D))
    (fun A a => by simp only [Finset.mem_filter]; tauto)]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hF : 0 ≤ dvF ka a + d.K0 - D := by
    have := ((hmemS D a).1 ha).2
    rwa [add_sub_assoc]
  rw [hla, ← mul_assoc, divisorCoeffOffPlaces_mul_eq_sum hLa Z t E₀ _ hE0 hF hE0Z, Finset.sum_mul]
  refine Finset.sum_congr rfl fun A _ => ?_
  have : E₀ + (dvF ka a + d.K0 - D) - 2 • A = dvF ka a + d.K0 - D + E₀ - 2 • A := by abel
  rw [this, mul_assoc]

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
