import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.RankOneStatements

noncomputable section

namespace PadicSections
namespace K
namespace GaussRingReduction₂

open PadicSections.B PadicSections.V

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

theorem red_zero (G : GoodRed E O F Fb) : G.red 0 = 0 := by
  rw [Defs_red_mem G G.A.zero_mem]
  show G.res 0 = 0
  exact map_zero _

theorem red_one (G : GoodRed E O F Fb) : G.red 1 = 1 := by
  rw [Defs_red_mem G G.A.one_mem]
  show G.res 1 = 1
  exact map_one _

theorem red_add (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a + b) = G.red a + G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.add_mem _ _ ha hb), ← map_add]
  rfl

theorem red_mul (G : GoodRed E O F Fb) {a b : F} (ha : a ∈ G.A) (hb : b ∈ G.A) :
    G.red (a * b) = G.red a * G.red b := by
  rw [Defs_red_mem G ha, Defs_red_mem G hb, Defs_red_mem G (G.A.mul_mem _ _ ha hb), ← map_mul]
  rfl

theorem red_sum (G : GoodRed E O F Fb) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ∈ G.A) :
    (∑ i ∈ s, f i) ∈ G.A ∧ G.red (∑ i ∈ s, f i) = ∑ i ∈ s, G.red (f i) := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp only [Finset.sum_empty]
    exact ⟨G.A.zero_mem, red_zero G⟩
  · intro a s ha ih hf
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    obtain ⟨h2, h3⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact ⟨G.A.add_mem _ _ h1 h2, by rw [red_add G h1 h2, h3]⟩

theorem red_const (G : GoodRed E O F Fb) (c : E) (hc : c ∈ O) :
    G.red (algebraMap E F c) =
      algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O ⟨c, hc⟩) := by
  rw [Defs_red_mem G ((G.int_iff c).2 hc)]
  exact G.res_const c hc

theorem red_eq_zero_iff (G : GoodRed E O F Fb) {a : F} (ha : a ∈ G.A) :
    G.red a = 0 ↔ G.A.valuation a < 1 := by
  rw [Defs_red_mem G ha]
  exact G.res_eq_zero ⟨a, ha⟩

theorem genus_unique {K L : Type} [Field K] [Field L] [Algebra K L] {g1 g2 : ℤ}
    (h1 : IsGenus K L g1) (h2 : IsGenus K L g2) : g1 = g2 := by
  obtain ⟨D1, e1⟩ := h1.2
  obtain ⟨D2, e2⟩ := h2.2
  have a1 := (h2.1 D1).2
  have a2 := (h1.1 D2).2
  omega

theorem kaehlerD_ne_zero_of_red (G : GoodRed E O F Fb)
    (hwd : ∀ ω ωb ωb', G.FormRedTo ω ωb → G.FormRedTo ω ωb' → ωb = ωb')
    {t : F} (ht : t ∈ G.A)
    (hdt : KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t) ≠ 0) :
    KaehlerDifferential.D E F t ≠ 0 := by
  intro h0
  have e := hwd (KaehlerDifferential.D E F t) _ _
    ⟨1, t, G.A.one_mem, ht, hdt, (one_smul _ _).symm, rfl⟩
    ⟨0, t, G.A.zero_mem, ht, hdt, by rw [zero_smul, h0], rfl⟩
  rw [red_one, red_zero, one_smul, zero_smul] at e
  exact hdt e


theorem rep (G : GoodRed E O F Fb) (hF1 : Module.finrank F (KaehlerDifferential E F) = 1)
    (hwd : ∀ ω ωb ωb', G.FormRedTo ω ωb → G.FormRedTo ω ωb' → ωb = ωb')
    {t : F} (ht : t ∈ G.A)
    (hdt : KaehlerDifferential.D (IsLocalRing.ResidueField O) Fb (G.red t) ≠ 0)
    {ω : KaehlerDifferential E F} (hω : G.IsIntForm ω) :
    ∃ h : F, h ∈ G.A ∧ ω = h • KaehlerDifferential.D E F t := by
  obtain ⟨ωb, h0, t', hh0, ht', hdt', rfl, -⟩ := hω
  have hne := kaehlerD_ne_zero_of_red G hwd ht hdt
  obtain ⟨u, hu⟩ := (finrank_eq_one_iff_of_nonzero' (KaehlerDifferential.D E F t) hne).mp hF1
    (KaehlerDifferential.D E F t')
  have huA : u ∈ G.A := by
    by_contra hnot
    have h1 : 1 < G.A.valuation u := by
      rw [← not_le, ValuationSubring.valuation_le_one_iff]
      exact hnot
    obtain ⟨c, hc⟩ := G.val_surj u
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hnot G.A.zero_mem
    have hvne : G.A.valuation u ≠ 0 := (Valuation.ne_zero_iff _).2 hu0
    have hvw : G.A.valuation (algebraMap E F c)⁻¹ = (G.A.valuation u)⁻¹ := by
      rw [map_inv₀, ← hc]
    have hwlt : G.A.valuation (algebraMap E F c)⁻¹ < 1 := by
      rw [hvw]
      exact inv_lt_one_of_one_lt₀ h1
    have hwA : (algebraMap E F c)⁻¹ ∈ G.A := (G.A.valuation_le_one_iff _).1 hwlt.le
    have hvu0 : G.A.valuation (u * (algebraMap E F c)⁻¹) = 1 := by
      rw [map_mul, hvw, mul_inv_cancel₀ hvne]
    have hu0A : u * (algebraMap E F c)⁻¹ ∈ G.A := (G.A.valuation_le_one_iff _).1 hvu0.le
    have hred0 : G.red (u * (algebraMap E F c)⁻¹) ≠ 0 := by
      rw [Ne, red_eq_zero_iff G hu0A, hvu0]
      exact lt_irrefl 1
    have hredw : G.red (algebraMap E F c)⁻¹ = 0 := (red_eq_zero_iff G hwA).2 hwlt
    have heq : (algebraMap E F c)⁻¹ • KaehlerDifferential.D E F t' =
        (u * (algebraMap E F c)⁻¹) • KaehlerDifferential.D E F t := by
      rw [← hu, smul_smul, mul_comm]
    have e := hwd _ _ _ ⟨(algebraMap E F c)⁻¹, t', hwA, ht', hdt', rfl, rfl⟩
      ⟨u * (algebraMap E F c)⁻¹, t, hu0A, ht, hdt, heq, rfl⟩
    rw [hredw, zero_smul] at e
    exact (smul_ne_zero hred0 hdt) e.symm
  exact ⟨h0 * u, G.A.mul_mem _ _ hh0 huA, by rw [← hu, smul_smul]⟩

end GaussRingReduction₂
end K
end PadicSections
