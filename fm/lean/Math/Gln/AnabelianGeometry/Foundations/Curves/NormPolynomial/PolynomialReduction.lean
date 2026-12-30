import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.GoodReduction.Defs

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V Polynomial

variable {E : Type} [Field E] {O : ValuationSubring E} {F : Type} [Field F] [Algebra E F]
  {Fb : Type} [Field Fb] [Algebra (IsLocalRing.ResidueField O) Fb]

def GoodRedConstHom (G : GoodRed E O F Fb) : O →+* G.A where
  toFun c := ⟨algebraMap E F c, (G.int_iff c).2 c.2⟩
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

theorem res_goodRedConstHom (G : GoodRed E O F Fb) (c : O) :
    G.res (GoodRedConstHom G c) = algebraMap (IsLocalRing.ResidueField O) Fb (IsLocalRing.residue O c) :=
  G.res_const c c.2

theorem subtype_comp_goodRedConstHom (G : GoodRed E O F Fb) :
    G.A.subtype.comp (GoodRedConstHom G) = (algebraMap E F).comp O.subtype := by
  ext c; rfl

theorem coe_eval_goodRedConstHom (G : GoodRed E O F Fb) (p : O[X]) (tA : G.A) :
    ((p.eval₂ (GoodRedConstHom G) tA : G.A) : F) = p.eval₂ ((algebraMap E F).comp O.subtype) (tA : F) := by
  have := Polynomial.hom_eval₂ p (GoodRedConstHom G) G.A.subtype tA
  rw [subtype_comp_goodRedConstHom] at this
  exact this

theorem res_eval_goodRedConstHom (G : GoodRed E O F Fb) (p : O[X]) (tA : G.A) :
    G.res (p.eval₂ (GoodRedConstHom G) tA) =
      (p.map (IsLocalRing.residue O)).eval₂ (algebraMap (IsLocalRing.ResidueField O) Fb) (G.res tA) := by
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map]
  congr 1
  ext c
  exact res_goodRedConstHom G c


section T
variable (G : GoodRed E O F Fb) {t : F}

theorem transcendental_of_transcendental_red (hE : IsAlgClosed E) (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) : Transcendental E t := by
  intro halg
  have hint : IsIntegral E t := halg.isIntegral
  have hdeg : (minpoly E t).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E t hdeg
  have hcO : c ∈ O := (G.int_iff c).1 (hc ▸ ht)
  apply htr
  rw [← hc, Defs_red_mem G ((G.int_iff c).2 hcO), G.res_const c hcO]
  exact isAlgebraic_algebraMap _

theorem exists_coeff_max_valuation (p : E[X]) (hp : p ≠ 0) :
    ∃ i, p.coeff i ≠ 0 ∧ ∀ j, O.valuation (p.coeff j) ≤ O.valuation (p.coeff i) := by
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image p.support (fun j => O.valuation (p.coeff j))
    (Polynomial.support_nonempty.2 hp)
  refine ⟨i, Polynomial.mem_support_iff.1 hi, fun j => ?_⟩
  by_cases hj : j ∈ p.support
  · exact hmax j hj
  · rw [Polynomial.notMem_support_iff.1 hj, map_zero]; exact zero_le

theorem res_eval_ne_zero_of_coeff_eq_one (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) (q : O[X]) (i : ℕ)
    (hi : q.coeff i = 1) : G.res (q.eval₂ (GoodRedConstHom G) ⟨t, ht⟩) ≠ 0 := by
  rw [res_eval_goodRedConstHom, ← Polynomial.aeval_def]
  have hrt : G.res ⟨t, ht⟩ = G.red t := (Defs_red_mem G ht).symm
  rw [hrt]
  intro h0
  have := (transcendental_iff.1 htr) _ h0
  have h1 := congrArg (fun r => r.coeff i) this
  simp [Polynomial.coeff_map, hi] at h1

end T


section C
variable (G : GoodRed E O F Fb) {t : F}

theorem inv_mul_mem_of_valuation_le (d c : E) (hd : O.valuation d ≠ 0) (h : O.valuation c ≤ O.valuation d) :
    d⁻¹ * c ∈ O := by
  rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀]
  rw [inv_mul_le_iff₀ (zero_lt_iff.2 hd), mul_one]
  exact h

theorem coeff_mem_of_aeval_mem (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) (p : E[X])
    (hpA : aeval t p ∈ G.A) : ∀ i, p.coeff i ∈ O := by
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0⟩ := hne
  have hp : p ≠ 0 := by rintro rfl; simp at hi0
  obtain ⟨i, hi, hmax⟩ := exists_coeff_max_valuation (O := O) p hp
  have hdO : p.coeff i ∉ O := fun h => hi0 ((ValuationSubring.valuation_le_one_iff _ _).1
    ((hmax i0).trans ((ValuationSubring.valuation_le_one_iff _ _).2 h)))
  have hvd : 1 < O.valuation (p.coeff i) := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hdO
  have hvd0 : O.valuation (p.coeff i) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact hi
  have hdinvO : (p.coeff i)⁻¹ ∈ O := by
    rw [← ValuationSubring.valuation_le_one_iff, map_inv₀]
    exact (inv_lt_one_of_one_lt₀ hvd).le
  have hdinv : O.valuation (p.coeff i)⁻¹ < 1 := by
    rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hvd
  set q := C (p.coeff i)⁻¹ * p with hqdef
  have hq : ∀ n, q.coeff n ∈ O := fun n => by
    rw [hqdef, Polynomial.coeff_C_mul]
    exact inv_mul_mem_of_valuation_le _ _ hvd0 (hmax n)
  obtain ⟨qO, hqO⟩ := (Polynomial.lifts_iff_coeff_lifts (f := O.subtype) q).2
    (fun n => ⟨⟨_, hq n⟩, rfl⟩)
  have hqO' : qO.map O.subtype = q := by simpa using hqO
  have hqi : qO.coeff i = 1 := by
    apply Subtype.ext
    have := congrArg (fun r => r.coeff i) hqO'
    simp only [Polynomial.coeff_map] at this
    rw [show ((qO.coeff i : O) : E) = O.subtype (qO.coeff i) from rfl, this, hqdef,
      Polynomial.coeff_C_mul, inv_mul_cancel₀ hi]
    rfl
  have hne := res_eval_ne_zero_of_coeff_eq_one G ht htr qO i hqi
  apply hne
  have heq : qO.eval₂ (GoodRedConstHom G) ⟨t, ht⟩ =
      GoodRedConstHom G ⟨_, hdinvO⟩ * ⟨aeval t p, hpA⟩ := by
    apply Subtype.ext
    rw [coe_eval_goodRedConstHom]
    change _ = ((GoodRedConstHom G ⟨_, hdinvO⟩ : G.A) : F) * aeval t p
    rw [← Polynomial.eval₂_map, hqO', hqdef, ← Polynomial.aeval_def, map_mul, Polynomial.aeval_C]
    rfl
  rw [heq, map_mul, res_goodRedConstHom]
  have h0 : IsLocalRing.residue O ⟨_, hdinvO⟩ = 0 := by
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    exact hdinv
  rw [h0, map_zero, zero_mul]

end C


section K
variable (G : GoodRed E O F Fb) {t : F}

theorem aeval_mem_adjoin_simple₃ {K L : Type} [Field K] [Field L] [Algebra K L] (x : L) (p : K[X]) :
    aeval x p ∈ IntermediateField.adjoin K ({x} : Set L) := by
  have : aeval x p ∈ Algebra.adjoin K ({x} : Set L) := by
    rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨p, rfl⟩
  exact IntermediateField.algebra_adjoin_le_adjoin K _ this

theorem red_mem_adjoin_red (ht : t ∈ G.A)
    (htr : Transcendental (IsLocalRing.ResidueField O) (G.red t)) (x : F)
    (hx : x ∈ IntermediateField.adjoin E ({t} : Set F)) (hxA : x ∈ G.A) :
    G.red x ∈ IntermediateField.adjoin (IsLocalRing.ResidueField O) ({G.red t} : Set Fb) := by
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := E) x).1 hx
  by_cases hs0 : aeval t s = 0
  · have h0 : aeval t r / aeval t s = 0 := by rw [hs0, div_zero]
    rw [h0, Defs_red_mem G G.A.zero_mem]
    have : G.res ⟨0, G.A.zero_mem⟩ = 0 := map_zero G.res
    rw [this]; exact zero_mem _
  have hs : s ≠ 0 := by rintro rfl; simp at hs0
  obtain ⟨i, hi, hmax⟩ := exists_coeff_max_valuation (O := O) s hs
  have hvd0 : O.valuation (s.coeff i) ≠ 0 := by rw [Valuation.ne_zero_iff]; exact hi
  set d := s.coeff i with hd
  have hdF : algebraMap E F d⁻¹ ≠ 0 := by
    rw [_root_.map_ne_zero]; exact inv_ne_zero hi
  have hq : ∀ n, (C d⁻¹ * s).coeff n ∈ O := fun n => by
    rw [Polynomial.coeff_C_mul]
    exact inv_mul_mem_of_valuation_le _ _ hvd0 (hmax n)
  obtain ⟨sO, hsO⟩ := (Polynomial.lifts_iff_coeff_lifts (f := O.subtype) (C d⁻¹ * s)).2
    (fun n => ⟨⟨_, hq n⟩, rfl⟩)
  have hsO' : sO.map O.subtype = C d⁻¹ * s := by simpa using hsO
  have hsi : sO.coeff i = 1 := by
    apply Subtype.ext
    have := congrArg (fun r => r.coeff i) hsO'
    simp only [Polynomial.coeff_map] at this
    rw [show ((sO.coeff i : O) : E) = O.subtype (sO.coeff i) from rfl, this,
      Polynomial.coeff_C_mul, ← hd, inv_mul_cancel₀ hi]
    rfl
  set Q := sO.eval₂ (GoodRedConstHom G) ⟨t, ht⟩ with hQ
  have hQF : (Q : F) = algebraMap E F d⁻¹ * aeval t s := by
    rw [hQ, coe_eval_goodRedConstHom, ← Polynomial.eval₂_map, hsO', ← Polynomial.aeval_def, map_mul,
      Polynomial.aeval_C]
  have hQ0 : (Q : F) ≠ 0 := by rw [hQF]; exact mul_ne_zero hdF hs0
  have hPF : aeval t r / aeval t s * (Q : F) = aeval t (C d⁻¹ * r) := by
    rw [hQF, map_mul, Polynomial.aeval_C]
    field_simp
  have hPA : aeval t (C d⁻¹ * r) ∈ G.A := hPF ▸ G.A.mul_mem _ _ hxA Q.2
  have hr := coeff_mem_of_aeval_mem G ht htr _ hPA
  obtain ⟨rO, hrO⟩ := (Polynomial.lifts_iff_coeff_lifts (f := O.subtype) (C d⁻¹ * r)).2
    (fun n => ⟨⟨_, hr n⟩, rfl⟩)
  have hrO' : rO.map O.subtype = C d⁻¹ * r := by simpa using hrO
  set P := rO.eval₂ (GoodRedConstHom G) ⟨t, ht⟩ with hP
  have hyp248 : (P : F) = aeval t (C d⁻¹ * r) := by
    rw [hP, coe_eval_goodRedConstHom, ← Polynomial.eval₂_map, hrO', ← Polynomial.aeval_def]
  have hmulA : (⟨_, hxA⟩ : G.A) * Q = P := by
    apply Subtype.ext
    change aeval t r / aeval t s * (Q : F) = (P : F)
    rw [hPF, hyp248]
  have hresQ : G.res Q ≠ 0 := res_eval_ne_zero_of_coeff_eq_one G ht htr sO i hsi
  have hres : G.res ⟨_, hxA⟩ = G.res P / G.res Q := by
    rw [← hmulA, map_mul, mul_div_cancel_right₀ _ hresQ]
  rw [Defs_red_mem G hxA, hres, hP, hQ, res_eval_goodRedConstHom, res_eval_goodRedConstHom,
    ← Polynomial.aeval_def, ← Polynomial.aeval_def, ← Defs_red_mem G ht]
  exact div_mem (aeval_mem_adjoin_simple₃ _ _) (aeval_mem_adjoin_simple₃ _ _)

end K

end G
end PadicSections
