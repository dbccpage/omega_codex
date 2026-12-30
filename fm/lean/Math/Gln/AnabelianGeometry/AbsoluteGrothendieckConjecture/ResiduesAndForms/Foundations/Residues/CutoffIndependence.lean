import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section Base

variable {k : Type*} [Field k]

def cutFin (p : k[X]) (hp : Prime p) : ValuationSubring (RatFunc k) where
  carrier := {g | ¬ p ∣ g.denom}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro h
    rcases hp.dvd_or_dvd (h.trans (RatFunc.denom_mul_dvd a b)) with h1 | h1
    · exact ha h1
    · exact hb h1
  one_mem' := by simp only [Set.mem_ofPred_eq, RatFunc.denom_one]; exact hp.not_dvd_one
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    intro h
    rcases hp.dvd_or_dvd (h.trans (RatFunc.denom_add_dvd a b)) with h1 | h1
    · exact ha h1
    · exact hb h1
  zero_mem' := by simp only [Set.mem_ofPred_eq, RatFunc.denom_zero]; exact hp.not_dvd_one
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    intro h
    have e : -a = RatFunc.C (-1) * a := by simp
    rw [e] at h
    have h2 := h.trans (RatFunc.denom_mul_dvd _ a)
    rw [RatFunc.denom_C, one_mul] at h2
    exact ha h2
  mem_or_inv_mem' x := by
    by_cases h : p ∣ x.denom
    · right
      show ¬ p ∣ (x⁻¹).denom
      intro h'
      have e : x⁻¹ = algebraMap k[X] (RatFunc k) x.denom / algebraMap k[X] (RatFunc k) x.num := by
        conv_lhs => rw [← RatFunc.num_div_denom x]
        rw [inv_div]
      rw [e] at h'
      have h3 := h'.trans (RatFunc.denom_div_dvd _ _)
      exact hp.not_isUnit ((RatFunc.isCoprime_num_denom x).isUnit_of_dvd' h3 h)
    · left
      exact h

theorem cutFin_mem_iff {p : k[X]} (hp : Prime p) (g : RatFunc k) :
    g ∈ cutFin p hp ↔ ¬ p ∣ g.denom := Iff.rfl

theorem cutFin_algebraMap {p : k[X]} (hp : Prime p) (f : k[X]) :
    algebraMap k[X] (RatFunc k) f ∈ cutFin p hp := by
  rw [cutFin_mem_iff, RatFunc.denom_algebraMap]
  exact hp.not_dvd_one

theorem cutFin_const {p : k[X]} (hp : Prime p) (c : k) :
    algebraMap k (RatFunc k) c ∈ cutFin p hp := by
  rw [cutFin_mem_iff, RatFunc.algebraMap_eq_C, RatFunc.denom_C]
  exact hp.not_dvd_one

theorem cutFin_exists_pow {p : k[X]} (hp : Prime p) (g : RatFunc k) :
    ∃ n : ℕ, algebraMap k[X] (RatFunc k) (p ^ n) * g ∈ cutFin p hp := by
  obtain ⟨n, c, hc, he⟩ := WfDvdMonoid.max_power_factor g.denom_ne_zero hp.irreducible
  refine ⟨n, ?_⟩
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc (dvd_zero p)
  have hp0 : p ≠ 0 := hp.ne_zero
  have e : algebraMap k[X] (RatFunc k) (p ^ n) * g =
      algebraMap k[X] (RatFunc k) g.num / algebraMap k[X] (RatFunc k) c := by
    conv_lhs => rw [← RatFunc.num_div_denom g]
    rw [he]
    have h1 : algebraMap k[X] (RatFunc k) c ≠ 0 := by simpa using hc0
    have h2 : algebraMap k[X] (RatFunc k) p ≠ 0 := by simpa using hp0
    simp only [map_mul, map_pow]
    field_simp
  rw [e, cutFin_mem_iff]
  intro h
  exact hc (h.trans (RatFunc.denom_div_dvd _ _))

def cutInf : ValuationSubring (RatFunc k) := (RatFunc.inftyValuation k).valuationSubring

theorem cutInf_mem_iff (g : RatFunc k) : g ∈ (cutInf : ValuationSubring (RatFunc k)) ↔
    g = 0 ∨ g.intDegree ≤ 0 := by
  unfold cutInf
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  by_cases hg : g = 0
  · simp [hg, RatFunc.InftyValuation.map_zero']
  · rw [RatFunc.inftyValuation_of_nonzero (F := k) hg, ← WithZero.exp_zero, WithZero.exp_le_exp]
    simp [hg]


theorem cutInf_exists_pow (g : RatFunc k) :
    ∃ n : ℕ, (RatFunc.X⁻¹) ^ n * g ∈ (cutInf : ValuationSubring (RatFunc k)) := by
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, mul_zero]; exact (cutInf : ValuationSubring (RatFunc k)).zero_mem⟩
  refine ⟨g.intDegree.toNat, ?_⟩
  rw [cutInf_mem_iff]
  right
  have hX : (RatFunc.X : RatFunc k) ^ g.intDegree.toNat ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have e1 : (RatFunc.X⁻¹ : RatFunc k) ^ g.intDegree.toNat = ((RatFunc.X : RatFunc k) ^ g.intDegree.toNat)⁻¹ :=
    inv_pow _ _
  have e2 : ((RatFunc.X : RatFunc k) ^ g.intDegree.toNat).intDegree = g.intDegree.toNat := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
  rw [e1, RatFunc.intDegree_mul (inv_ne_zero hX) hg, RatFunc.intDegree_inv, e2]
  omega

theorem cutInf_resInfty (g : RatFunc k) (h : RatFunc.X ^ 2 * g ∈ (cutInf : ValuationSubring (RatFunc k))) :
    resInfty g = 0 := by
  by_cases hg : g = 0
  · simp [hg, resInfty]
  rw [cutInf_mem_iff] at h
  rcases h with h | h
  · exact absurd h (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) hg)
  have e2 : ((RatFunc.X : RatFunc k) ^ 2).intDegree = 2 := by
    rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, Polynomial.natDegree_X_pow]
    rfl
  rw [RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) hg, e2] at h
  have hd : (g.num.natDegree : ℤ) - g.denom.natDegree ≤ -2 := by
    have := h; unfold RatFunc.intDegree at this; omega
  have hlt : g.num.natDegree < g.denom.natDegree := by omega
  have hnum : g.num ≠ 0 := by rwa [Ne, RatFunc.num_eq_zero_iff]
  have hmod : g.num %ₘ g.denom = g.num := by
    rw [Polynomial.modByMonic_eq_self_iff (RatFunc.monic_denom g)]
    exact Polynomial.degree_lt_degree hlt
  unfold resInfty
  rw [hmod, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), neg_zero]

end Base

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem cut_eq_top (W : ValuationSubring F)
    (hW : ∀ g : RatFunc k, algebraMap (RatFunc k) F g ∈ W) : W = ⊤ := by
  rw [eq_top_iff]
  intro a _
  obtain ⟨m, hm, hma⟩ := (Algebra.IsIntegral.isIntegral (R := RatFunc k) a)
  have hc : ((m.map (algebraMap (RatFunc k) F)).coeffs : Set F) ⊆ W.toSubring := by
    intro c hc
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    rw [Polynomial.coeff_map]
    exact hW _
  have hint : IsIntegral W a := by
    refine ⟨(m.map (algebraMap (RatFunc k) F)).toSubring W.toSubring hc,
      (Polynomial.monic_toSubring _ _ _).mpr (hm.map _), ?_⟩
    have h1 := Polynomial.map_toSubring (m.map (algebraMap (RatFunc k) F)) W.toSubring hc
    have h2 : Polynomial.eval₂ (RingHom.id F) a
        (((m.map (algebraMap (RatFunc k) F)).toSubring W.toSubring hc).map W.toSubring.subtype) = 0 := by
      rw [h1, Polynomial.eval₂_map]
      simpa [Polynomial.aeval_def] using hma
    rw [Polynomial.eval₂_map] at h2
    exact h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]
  exact y.2

theorem cut_trace_mem (A : ValuationSubring (RatFunc k)) (h : F)
    (hh : ∀ W : ValuationSubring F, (∀ a ∈ A, algebraMap (RatFunc k) F a ∈ W) → h ∈ W) :
    Algebra.trace (RatFunc k) F h ∈ A := by
  let _ : Algebra A F := ((algebraMap (RatFunc k) F).comp A.subtype).toAlgebra
  have _ : IsScalarTower A (RatFunc k) F := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A h := by
    by_contra hni
    have hnot : h ∉ (integralClosure A F).toSubring := hni
    obtain ⟨W, hRW, hW⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hnot
    apply hW
    apply hh W
    intro a ha
    exact hRW (isIntegral_algebraMap (R := A) (x := (⟨a, ha⟩ : A)))
  have htr : IsIntegral A (Algebra.trace (RatFunc k) F h) := Algebra.isIntegral_trace hint
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  rw [← hy]
  exact y.2


theorem cut_place_of_fin {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (W : ValuationSubring F)
    (hW : ∀ a ∈ cutFin p hirr.prime, algebraMap (RatFunc k) F a ∈ W) (hne : W ≠ ⊤) :
    ∃ V : Place k F, V.1 = W ∧ LiesOver V p := by
  have hk : ∀ c : k, algebraMap k F c ∈ W := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) F]
    exact hW _ (cutFin_const _ c)
  refine ⟨⟨W, hk, hne⟩, rfl, ?_⟩
  unfold LiesOver
  have hle : W.valuation (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p)) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (hW _ (cutFin_algebraMap _ p))
  refine lt_of_le_of_ne hle ?_
  intro h1
  apply hne
  apply cut_eq_top (k := k) W
  intro g
  obtain ⟨n, hn⟩ := cutFin_exists_pow hirr.prime g
  have hinv : (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p))⁻¹ ∈ W := by
    rw [← W.valuation_le_one_iff, map_inv₀, h1, inv_one]
  have e : algebraMap (RatFunc k) F g =
      (algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p))⁻¹ ^ n *
        algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (p ^ n) * g) := by
    have hp0 : algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) ≠ 0 := by
      simpa using hirr.ne_zero
    simp only [map_mul, map_pow]
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hp0, one_pow, one_mul]
  rw [e]
  exact mul_mem (pow_mem hinv n) (hW _ hn)

theorem cut_place_of_inf (W : ValuationSubring F)
    (hW : ∀ a ∈ (cutInf : ValuationSubring (RatFunc k)), algebraMap (RatFunc k) F a ∈ W)
    (hne : W ≠ ⊤) : ∃ V : Place k F, V.1 = W ∧ LiesOverInfty V := by
  have hk : ∀ c : k, algebraMap k F c ∈ W := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) F]
    refine hW _ ?_
    rw [cutInf_mem_iff, RatFunc.algebraMap_eq_C, RatFunc.intDegree_C]
    right; exact le_rfl
  refine ⟨⟨W, hk, hne⟩, rfl, ?_⟩
  unfold LiesOverInfty
  have hXinv : (RatFunc.X⁻¹ : RatFunc k) ∈ (cutInf : ValuationSubring (RatFunc k)) := by
    rw [cutInf_mem_iff, RatFunc.intDegree_inv, RatFunc.intDegree_X]
    right; norm_num
  have hle : W.valuation (algebraMap (RatFunc k) F RatFunc.X⁻¹) ≤ 1 :=
    (W.valuation_le_one_iff _).mpr (hW _ hXinv)
  rw [map_inv₀, map_inv₀] at hle
  by_contra hcon
  push Not at hcon
  have h1 : W.valuation (algebraMap (RatFunc k) F RatFunc.X) = 1 := by
    refine le_antisymm hcon ?_
    by_contra h2
    push Not at h2
    have h3 := one_lt_inv_iff₀.mpr ⟨?_, h2⟩
    · exact absurd hle (not_le.mpr h3)
    · rw [zero_lt_iff, Ne, map_eq_zero, map_eq_zero]
      exact RatFunc.X_ne_zero
  apply hne
  apply cut_eq_top (k := k) W
  intro g
  obtain ⟨n, hn⟩ := cutInf_exists_pow g
  have hX : algebraMap (RatFunc k) F RatFunc.X ∈ W := by
    rw [← W.valuation_le_one_iff, h1]
  have e : algebraMap (RatFunc k) F g =
      (algebraMap (RatFunc k) F RatFunc.X) ^ n *
        algebraMap (RatFunc k) F ((RatFunc.X⁻¹) ^ n * g) := by
    have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
    rw [← map_pow, ← map_mul, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hX0, one_pow, one_mul]
  rw [e]
  exact mul_mem (pow_mem hX n) (hW _ hn)

theorem res_trace_eq_zero_of_forall_mem {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) {h : F}
    (hh : ∀ W : Place k F, LiesOver W p → h ∈ W.1) :
    res p (Algebra.trace (RatFunc k) F h) = 0 := by
  have hmem := cut_trace_mem (cutFin p hirr.prime) h (fun W hW => by
    by_cases hne : W = ⊤
    · rw [hne]; trivial
    · obtain ⟨V, rfl, hV⟩ := cut_place_of_fin hp hirr W hW hne
      exact hh V hV)
  exact res_eq_zero_of_not_dvd_thm hp hirr _ hmem

theorem resInfty_trace_eq_zero_of_forall_mem {h : F}
    (hh : ∀ W : Place k F, LiesOverInfty W →
      h ∈ W.1 ∧ algebraMap (RatFunc k) F RatFunc.X ^ 2 * h ∈ W.1) :
    resInfty (Algebra.trace (RatFunc k) F h) = 0 := by
  have hmem := cut_trace_mem (cutInf : ValuationSubring (RatFunc k)) (algebraMap (RatFunc k) F RatFunc.X ^ 2 * h) (fun W hW => by
    by_cases hne : W = ⊤
    · rw [hne]; trivial
    · obtain ⟨V, rfl, hV⟩ := cut_place_of_inf W hW hne
      exact (hh V hV).2)
  have e : Algebra.trace (RatFunc k) F (algebraMap (RatFunc k) F RatFunc.X ^ 2 * h) =
      RatFunc.X ^ 2 * Algebra.trace (RatFunc k) F h := by
    rw [← map_pow, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul]
  rw [e] at hmem
  exact cutInf_resInfty _ hmem

theorem baseRes_of_liesOver {V : Place k F} {p : k[X]} (hp : p.Monic) (hirr : Irreducible p)
    (hV : LiesOver V p) (g : RatFunc k) : baseRes V g = res p g := by
  have hex : ∃ q : k[X], q.Monic ∧ Irreducible q ∧ LiesOver V q := ⟨p, hp, hirr, hV⟩
  unfold baseRes
  rw [dif_pos hex]
  obtain ⟨h1, h2, h3⟩ := hex.choose_spec
  rw [liesOver_unique_thm V h1 h2 hp hirr h3 hV]

theorem baseRes_of_liesOverInfty {V : Place k F} (hV : LiesOverInfty V) (g : RatFunc k) :
    baseRes V g = resInfty g := by
  unfold baseRes
  rw [dif_neg ((liesOverInfty_iff_thm V).mp hV)]

theorem resF_eq_baseRes_trace_of_isCut (V : Place k F) {f e : F} (h : IsCut V f e) :
    placeResidue V f = baseRes V (Algebra.trace (RatFunc k) F (e * f)) := by
  have hex : ∃ e : F, IsCut V f e := ⟨e, h⟩
  unfold placeResidue
  rw [dif_pos hex]
  have h1 : IsCut V f hex.choose := hex.choose_spec
  have key : ∀ W : Place k F,
      W.1.comap (algebraMap (RatFunc k) F) = V.1.comap (algebraMap (RatFunc k) F) →
        (hex.choose - e) * f ∈ W.1 ∧
          algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((hex.choose - e) * f) ∈ W.1 := by
    intro W hW
    by_cases hWV : W = V
    · subst hWV
      have e1 : (hex.choose - e) * f = (hex.choose - 1) * f - (e - 1) * f := by ring
      rw [e1, mul_sub]
      exact ⟨sub_mem h1.1.1 h.1.1, sub_mem h1.1.2 h.1.2⟩
    · have a1 := h1.2 W hWV hW
      have a2 := h.2 W hWV hW
      rw [sub_mul, mul_sub]
      exact ⟨sub_mem a1.1 a2.1, sub_mem a1.2 a2.2⟩
  have htr : Algebra.trace (RatFunc k) F (hex.choose * f) =
      Algebra.trace (RatFunc k) F (e * f) + Algebra.trace (RatFunc k) F ((hex.choose - e) * f) := by
    rw [← map_add]; congr 1; ring
  rw [htr]
  by_cases hinf : LiesOverInfty V
  · rw [baseRes_of_liesOverInfty hinf, baseRes_of_liesOverInfty hinf, principal_resInfty_add,
      resInfty_trace_eq_zero_of_forall_mem
        (fun W hW => key W (comap_eq_of_liesOverInfty hW hinf)), add_zero]
  · have hex2 := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hinf)
    obtain ⟨p, hp, hirr, hV⟩ := hex2
    rw [baseRes_of_liesOver hp hirr hV, baseRes_of_liesOver hp hirr hV, principal_res_add hp hirr,
      res_trace_eq_zero_of_forall_mem hp hirr
        (fun W hW => (key W (comap_eq_of_liesOver hp hirr hW hV)).1), add_zero]

theorem cut_isCut_smul (V : Place k F) {f e : F} (h : IsCut V f e) (c : k) :
    IsCut V (c • f) e := by
  have hc : ∀ W : Place k F, algebraMap k F c ∈ W.1 := fun W => W.2.1 c
  rw [Algebra.smul_def]
  have e1 : ∀ a : F, a * (algebraMap k F c * f) = algebraMap k F c * (a * f) := fun a => by ring
  have e2 : ∀ a : F, algebraMap (RatFunc k) F RatFunc.X ^ 2 * (a * (algebraMap k F c * f)) =
      algebraMap k F c * (algebraMap (RatFunc k) F RatFunc.X ^ 2 * (a * f)) := fun a => by ring
  refine ⟨⟨?_, ?_⟩, fun W hWV hW => ⟨?_, ?_⟩⟩
  · rw [e1]; exact mul_mem (hc V) h.1.1
  · rw [e2]; exact mul_mem (hc V) h.1.2
  · rw [e1]; exact mul_mem (hc W) (h.2 W hWV hW).1
  · rw [e2]; exact mul_mem (hc W) (h.2 W hWV hW).2

theorem baseRes_smul (V : Place k F) (c : k) (g : RatFunc k) :
    baseRes V (c • g) = c * baseRes V g := by
  by_cases hinf : LiesOverInfty V
  · rw [baseRes_of_liesOverInfty hinf, baseRes_of_liesOverInfty hinf, principal_resInfty_smul]
  · obtain ⟨p, hp, hirr, hV⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hinf)
    rw [baseRes_of_liesOver hp hirr hV, baseRes_of_liesOver hp hirr hV, principal_res_smul hp hirr]

theorem resF_smul_eq (V : Place k F) (c : k) (f : F) : placeResidue V (c • f) = c * placeResidue V f := by
  by_cases hc : c = 0
  · have hcut : IsCut V (c • f) 0 := by
      rw [hc, zero_smul]
      refine ⟨⟨?_, ?_⟩, fun W _ _ => ⟨?_, ?_⟩⟩ <;> simp
    rw [resF_eq_baseRes_trace_of_isCut V hcut, hc, zero_mul, zero_mul, map_zero]
    have := baseRes_smul V 0 (0 : RatFunc k)
    rwa [zero_smul, zero_mul] at this
  by_cases hex : ∃ e : F, IsCut V f e
  · obtain ⟨e, he⟩ := hex
    rw [resF_eq_baseRes_trace_of_isCut V (cut_isCut_smul V he c), resF_eq_baseRes_trace_of_isCut V he, mul_smul_comm,
      LinearMap.map_smul_of_tower, baseRes_smul]
  · have hex' : ¬ ∃ e : F, IsCut V (c • f) e := by
      rintro ⟨e, he⟩
      apply hex
      refine ⟨e, ?_⟩
      have := cut_isCut_smul V he c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    unfold placeResidue
    rw [dif_neg hex, dif_neg hex', mul_zero]

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
