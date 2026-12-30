import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.TraceDerivation

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

theorem reg_resInfty_eq_zero (g : RatFunc k)
    (h : (RatFunc.X ^ 2 * g).num.natDegree ≤ (RatFunc.X ^ 2 * g).denom.natDegree) :
    resInfty g = 0 := by
  by_cases hg : g = 0
  · subst hg
    simp [resInfty]
  have hdeg : RatFunc.intDegree (RatFunc.X ^ 2 * g) ≤ 0 := by
    unfold RatFunc.intDegree
    omega
  rw [pow_two, mul_assoc, RatFunc.intDegree_mul RatFunc.X_ne_zero (mul_ne_zero RatFunc.X_ne_zero hg),
    RatFunc.intDegree_mul RatFunc.X_ne_zero hg, RatFunc.intDegree_X] at hdeg
  have h2 : g.num.natDegree + 2 ≤ g.denom.natDegree := by
    unfold RatFunc.intDegree at hdeg
    omega
  have hlt : g.num.degree < g.denom.degree := by
    rw [degree_eq_natDegree (RatFunc.num_ne_zero hg), degree_eq_natDegree g.denom_ne_zero]
    exact_mod_cast (by omega : g.num.natDegree < g.denom.natDegree)
  unfold resInfty
  rw [(modByMonic_eq_self_iff (RatFunc.monic_denom g)).2 hlt,
    coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]

end RatFun

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem reg_inv_mem (V : Place k F) {a : F} (ha : ¬ V.1.valuation a < 1) : a⁻¹ ∈ V.1 := by
  have ha1 : 1 ≤ V.1.valuation a := not_lt.1 ha
  rw [← V.1.valuation_le_one_iff, map_inv₀]
  exact inv_le_one_of_one_le₀ ha1

theorem reg_inv_not_mem (W : Place k F) {a : F} (ha0 : a ≠ 0) (hlt : W.1.valuation a < 1) :
    a⁻¹ ∉ W.1 := by
  intro h
  have h1 : W.1.valuation a * W.1.valuation a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha0, map_one]
  have h2 : W.1.valuation a * W.1.valuation a⁻¹ ≤ W.1.valuation a :=
    mul_le_of_le_one_right' ((W.1.valuation_le_one_iff _).mpr h)
  rw [h1] at h2
  exact absurd (lt_of_le_of_lt h2 hlt) (lt_irrefl 1)

theorem reg_phi_ne_zero {q : k[X]} (hq : q ≠ 0) :
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) q) ≠ 0 := by
  rw [_root_.map_ne_zero]
  exact RatFunc.algebraMap_ne_zero hq

theorem reg_comap_eq (V W : Place k F)
    (hle : V.1.comap (algebraMap (RatFunc k) F) ≤ W.1.comap (algebraMap (RatFunc k) F)) :
    W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) := by
  have key : ∀ q : k[X], q ≠ 0 → ¬ LiesOver V q → ¬ LiesOver W q := by
    intro q hq0 hV hW
    have hmem : (algebraMap k[X] (RatFunc k) q)⁻¹ ∈ V.1.comap (algebraMap (RatFunc k) F) := by
      rw [ValuationSubring.mem_comap, map_inv₀]
      exact reg_inv_mem V hV
    have hmemW := hle hmem
    rw [ValuationSubring.mem_comap, map_inv₀] at hmemW
    exact reg_inv_not_mem W (reg_phi_ne_zero hq0) hW hmemW
  by_cases hWi : LiesOverInfty W
  · by_cases hVi : LiesOverInfty V
    · exact comap_eq_of_liesOverInfty hWi hVi
    · exfalso
      have hx : RatFunc.X ∈ V.1.comap (algebraMap (RatFunc k) F) := by
        rw [ValuationSubring.mem_comap, ← RatFunc.algebraMap_X]
        exact mem_of_not_liesOverInfty V hVi Polynomial.X
      have hxW := hle hx
      rw [ValuationSubring.mem_comap, ← W.1.valuation_le_one_iff] at hxW
      exact absurd hWi (not_lt.2 hxW)
  · obtain ⟨q, hq, hqi, hWq⟩ := places_exists_lt W hWi
    by_cases hVi : LiesOverInfty V
    · exact absurd hWq (key q hqi.ne_zero (places_not_liesOver_of_infty V hVi hq hqi))
    · obtain ⟨p, hp, hpi, hVp⟩ := places_exists_lt V hVi
      have hdvd : p ∣ q := by
        by_contra hnd
        exact key q hqi.ne_zero
          (fun h => hnd ((places_lt_iff_dvd V hpi hVp hVi q).1 h)) hWq
      have hpq : p = q := eq_of_monic_of_associated hp hq (hpi.associated_of_dvd hqi hdvd)
      subst hpq
      exact comap_eq_of_liesOver hp hpi hWq hVp

theorem reg_isPlace (V : Place k F) (W : ValuationSubring F)
    (hW : ∀ a ∈ V.1.comap (algebraMap (RatFunc k) F), algebraMap (RatFunc k) F a ∈ W)
    (hne : W ≠ ⊤) : (∀ c : k, algebraMap k F c ∈ W) ∧ W ≠ ⊤ := by
  refine ⟨fun c => ?_, hne⟩
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) F]
  apply hW
  rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply]
  exact V.2.1 c

theorem reg_intAt (V : Place k F) {z : F} (hV : z ∈ V.1)
    (hW : ∀ W : Place k F, W ≠ V →
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) → z ∈ W.1) :
    char_IntAt (V.1.comap (algebraMap (RatFunc k) F)) z := by
  intro W hWA
  by_cases htop : W = ⊤
  · rw [htop]; exact ValuationSubring.mem_top z
  let W' : Place k F := ⟨W, reg_isPlace V W hWA htop⟩
  have hle : V.1.comap (algebraMap (RatFunc k) F) ≤ W'.1.comap (algebraMap (RatFunc k) F) :=
    fun a ha => by rw [ValuationSubring.mem_comap]; exact hWA a ha
  have hc := reg_comap_eq V W' hle
  by_cases hWV : W' = V
  · have : W = V.1 := congrArg Subtype.val hWV
    rw [this]; exact hV
  · exact hW W' hWV hc

theorem reg_baseRes_of_liesOver (V : Place k F) {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (g : RatFunc k) : baseRes V g = res p g := by
  have h : ∃ q : k[X], q.Monic ∧ Irreducible q ∧ LiesOver V q := ⟨p, hp, hirr, hV⟩
  unfold baseRes
  rw [dif_pos h]
  obtain ⟨hq, hqi, hVq⟩ := h.choose_spec
  rw [liesOver_unique_thm V hq hqi hp hirr hVq hV]

theorem reg_baseRes_of_infty (V : Place k F) (hV : LiesOverInfty V) (g : RatFunc k) :
    baseRes V g = resInfty g := by
  unfold baseRes
  rw [dif_neg ((liesOverInfty_iff_thm V).1 hV)]

theorem reg_baseRes_trace_eq_zero (V : Place k F) {f e : F} (hc : IsCut V f e) (hf : f ∈ V.1)
    (hf2 : algebraMap (RatFunc k) F RatFunc.X ^ 2 * f ∈ V.1) :
    baseRes V (Algebra.trace (RatFunc k) F (e * f)) = 0 := by
  obtain ⟨⟨h1, h2⟩, jumpPattern_of_ne⟩ := hc
  have hef : e * f ∈ V.1 := by
    have : e * f = (e - 1) * f + f := by ring
    rw [this]; exact add_mem h1 hf
  by_cases hVi : LiesOverInfty V
  · set x2 := algebraMap (RatFunc k) F RatFunc.X ^ 2
    have hef2 : x2 * (e * f) ∈ V.1 := by
      have : x2 * (e * f) = x2 * ((e - 1) * f) + x2 * f := by ring
      rw [this]; exact add_mem h2 hf2
    have hI := reg_intAt V hef2 (fun W hWV hWc => (jumpPattern_of_ne W hWV hWc).2)
    have htr := char_trace_mem hI
    have hx2 : x2 = algebraMap (RatFunc k) F (RatFunc.X ^ 2) := by rw [map_pow]
    rw [hx2, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul] at htr
    rw [ValuationSubring.mem_comap, places_mem_iff_infty hVi] at htr
    rw [reg_baseRes_of_infty V hVi]
    exact reg_resInfty_eq_zero _ htr
  · obtain ⟨p, hp, hpi, hVp⟩ := places_exists_lt V hVi
    have hI := reg_intAt V hef (fun W hWV hWc => (jumpPattern_of_ne W hWV hWc).1)
    have htr := char_trace_mem hI
    rw [ValuationSubring.mem_comap, places_mem_iff_liesOver hp hpi hVp] at htr
    rw [reg_baseRes_of_liesOver V hp hpi hVp]
    exact res_eq_zero_of_not_dvd_thm hp hpi _ htr

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
