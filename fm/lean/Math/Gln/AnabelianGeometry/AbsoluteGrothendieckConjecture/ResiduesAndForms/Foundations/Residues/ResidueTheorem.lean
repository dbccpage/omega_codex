import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Places
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ProjectiveLine
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.CutoffIndependence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.DiscretePlaces

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section FunField

variable {k : Type*} [Field k] [CharZero k] {F : Type*} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem sum_placeResidue_liesOver {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (f : F) :
    ∑ V ∈ (finite_liesOver_thm (F := F) hp hirr).toFinset, placeResidue V f =
      res p (Algebra.trace (RatFunc k) F f) := by
  set S := (finite_liesOver_thm (F := F) hp hirr).toFinset with hS
  choose e he using fun V : Place k F => exists_isCut_thm V f
  have memS : ∀ V, V ∈ S ↔ LiesOver V p := fun V => by
    rw [hS, Set.Finite.mem_toFinset]; rfl
  have h1 : ∀ V ∈ S, placeResidue V f = res p (Algebra.trace (RatFunc k) F (e V * f)) := fun V hV => by
    rw [resF_eq_baseRes_trace_of_isCut V (he V),
      baseRes_of_liesOver hp hirr ((memS V).mp hV)]
  rw [Finset.sum_congr rfl h1]
  have hadd : ∀ T : Finset (Place k F), ∑ V ∈ T, res p (Algebra.trace (RatFunc k) F (e V * f)) =
      res p (Algebra.trace (RatFunc k) F ((∑ V ∈ T, e V) * f)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [principal_res_zero hp hirr]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_mul, map_add,
        principal_res_add hp hirr]
  rw [hadd]
  have hd : res p (Algebra.trace (RatFunc k) F f) =
      res p (Algebra.trace (RatFunc k) F ((∑ V ∈ S, e V) * f)) +
        res p (Algebra.trace (RatFunc k) F ((1 - ∑ V ∈ S, e V) * f)) := by
    rw [← principal_res_add hp hirr, ← map_add]
    congr 2
    ring
  rw [hd]
  have hz : res p (Algebra.trace (RatFunc k) F ((1 - ∑ V ∈ S, e V) * f)) = 0 := by
    refine res_trace_eq_zero_of_forall_mem hp hirr ?_
    intro W hW
    have hWS : W ∈ S := (memS W).mpr hW
    rw [← Finset.add_sum_erase S e hWS]
    have e1 : (1 - (e W + ∑ V ∈ S.erase W, e V)) * f =
        -((e W - 1) * f) - ∑ V ∈ S.erase W, e V * f := by
      linear_combination (-1 : F) * (Finset.sum_mul (S.erase W) e f)
    rw [e1]
    refine sub_mem (neg_mem (he W).1.1) (sum_mem fun V hV => ?_)
    have hVW : V ≠ W := Finset.ne_of_mem_erase hV
    have hVp : LiesOver V p := (memS V).mp (Finset.mem_of_mem_erase hV)
    exact ((he V).2 W (Ne.symm hVW) (comap_eq_of_liesOver hp hirr hW hVp)).1
  rw [hz, add_zero]


theorem sum_placeResidue_liesOverInfty (f : F) :
    ∑ V ∈ (finite_liesOverInfty_thm (k := k) (F := F)).toFinset, placeResidue V f =
      resInfty (Algebra.trace (RatFunc k) F f) := by
  set S := (finite_liesOverInfty_thm (k := k) (F := F)).toFinset with hS
  choose e he using fun V : Place k F => exists_isCut_thm V f
  have memS : ∀ V, V ∈ S ↔ LiesOverInfty V := fun V => by
    rw [hS, Set.Finite.mem_toFinset]; rfl
  have h1 : ∀ V ∈ S, placeResidue V f = resInfty (Algebra.trace (RatFunc k) F (e V * f)) := fun V hV => by
    rw [resF_eq_baseRes_trace_of_isCut V (he V), baseRes_of_liesOverInfty ((memS V).mp hV)]
  rw [Finset.sum_congr rfl h1]
  have hadd : ∀ T : Finset (Place k F), ∑ V ∈ T, resInfty (Algebra.trace (RatFunc k) F (e V * f)) =
      resInfty (Algebra.trace (RatFunc k) F ((∑ V ∈ T, e V) * f)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [principal_resInfty_zero]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_mul, map_add, principal_resInfty_add]
  rw [hadd]
  have hd : resInfty (Algebra.trace (RatFunc k) F f) =
      resInfty (Algebra.trace (RatFunc k) F ((∑ V ∈ S, e V) * f)) +
        resInfty (Algebra.trace (RatFunc k) F ((1 - ∑ V ∈ S, e V) * f)) := by
    rw [← principal_resInfty_add, ← map_add]
    congr 2
    ring
  rw [hd]
  have hz : resInfty (Algebra.trace (RatFunc k) F ((1 - ∑ V ∈ S, e V) * f)) = 0 := by
    refine resInfty_trace_eq_zero_of_forall_mem ?_
    intro W hW
    have hWS : W ∈ S := (memS W).mpr hW
    rw [← Finset.add_sum_erase S e hWS]
    have jumpPattern_of_ne : ∀ V ∈ S.erase W, e V * f ∈ W.1 ∧
        algebraMap (RatFunc k) F RatFunc.X ^ 2 * (e V * f) ∈ W.1 := fun V hV => by
      have hVW : V ≠ W := Finset.ne_of_mem_erase hV
      have hVp : LiesOverInfty V := (memS V).mp (Finset.mem_of_mem_erase hV)
      exact (he V).2 W (Ne.symm hVW) (comap_eq_of_liesOverInfty hW hVp)
    have e1 : (1 - (e W + ∑ V ∈ S.erase W, e V)) * f =
        -((e W - 1) * f) - ∑ V ∈ S.erase W, e V * f := by
      linear_combination (-1 : F) * (Finset.sum_mul (S.erase W) e f)
    have e2 : algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((1 - (e W + ∑ V ∈ S.erase W, e V)) * f) =
        -(algebraMap (RatFunc k) F RatFunc.X ^ 2 * ((e W - 1) * f)) -
          ∑ V ∈ S.erase W, algebraMap (RatFunc k) F RatFunc.X ^ 2 * (e V * f) := by
      rw [e1, mul_sub, mul_neg, Finset.mul_sum]
    refine ⟨?_, ?_⟩
    · rw [e1]
      exact sub_mem (neg_mem (he W).1.1) (sum_mem fun V hV => (jumpPattern_of_ne V hV).1)
    · rw [e2]
      exact sub_mem (neg_mem (he W).1.2) (sum_mem fun V hV => (jumpPattern_of_ne V hV).2)
  rw [hz, add_zero]

theorem thm_mem_normalizedFactors {p B : k[X]} (hp : p.Monic) (hirr : Irreducible p) (hB : B ≠ 0)
    (h : p ∣ B) : p ∈ UniqueFactorizationMonoid.normalizedFactors B := by
  obtain ⟨q, hq, hpq⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd hB hirr h
  rwa [Polynomial.eq_of_monic_of_associated hp (p1_monic_of_mem hq) hpq]

variable (k) in
def thmDen (f : F) : k[X] :=
  ∏ i ∈ Finset.range (minpoly (RatFunc k) f).natDegree, ((minpoly (RatFunc k) f).coeff i).denom

theorem thmDen_ne_zero (f : F) : thmDen k f ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => RatFunc.denom_ne_zero _

theorem thm_mem_of_not_dvd {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (f : F)
    (hd : ¬ p ∣ thmDen k f) (W : Place k F) (hW : LiesOver W p) : f ∈ W.1 := by
  set m := minpoly (RatFunc k) f with hm
  have hmon : m.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral f)
  set T := (cutFin p hirr.prime).toSubring
  have hc : (m.coeffs : Set (RatFunc k)) ⊆ T := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := Polynomial.mem_coeffs_iff.mp hc
    show ¬ p ∣ (m.coeff n).denom
    rcases lt_or_eq_of_le (Polynomial.le_natDegree_of_mem_supp n hn) with hlt | heq
    · intro hpd
      exact hd (hpd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt)))
    · rw [heq, hmon.coeff_natDegree, RatFunc.denom_one]
      exact hirr.not_isUnit ∘ isUnit_of_dvd_one
  refine places_mem_of_isIntegral W.1 ((algebraMap (RatFunc k) F).comp T.subtype)
    (fun r => mem_of_liesOver hp hirr hW r.2) ?_
  refine ⟨m.toSubring T hc, (Polynomial.monic_toSubring _ _ _).mpr hmon, ?_⟩
  rw [← Polynomial.eval₂_map, Polynomial.map_toSubring]
  simpa [Polynomial.aeval_def] using minpoly.aeval (RatFunc k) f

theorem placeResidue_eq_zero_of_forall_liesOver_mem {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (f : F) (V : Place k F)
    (hV : LiesOver V p) (hgood : ∀ W : Place k F, LiesOver W p → f ∈ W.1) : placeResidue V f = 0 := by
  have hcut : IsCut V f 1 := by
    refine ⟨⟨by simp, by simp⟩, fun W _ hW => ?_⟩
    have hWp : LiesOver W p := liesOver_of_comap_eq hV hW
    have hfW := hgood W hWp
    have hX : algebraMap (RatFunc k) F RatFunc.X ∈ W.1 := by
      have := mem_of_not_liesOverInfty W (places_not_infty_of_liesOver W hp hirr hWp) Polynomial.X
      rwa [RatFunc.algebraMap_X] at this
    rw [one_mul]
    exact ⟨hfW, mul_mem (pow_mem hX 2) hfW⟩
  rw [resF_eq_baseRes_trace_of_isCut V hcut, baseRes_of_liesOver hp hirr hV, one_mul]
  exact res_trace_eq_zero_of_forall_mem hp hirr hgood

theorem liesOver_of_placeResidue_ne_zero (f : F) (V : Place k F) (hV : placeResidue V f ≠ 0) :
    LiesOverInfty V ∨ ∃ p ∈ (UniqueFactorizationMonoid.normalizedFactors (thmDen k f)).toFinset,
      LiesOver V p := by
  by_cases hinf : LiesOverInfty V
  · exact Or.inl hinf
  right
  obtain ⟨p, hp, hirr, hVp⟩ := not_not.mp ((not_congr (liesOverInfty_iff_thm V)).mp hinf)
  refine ⟨p, ?_, hVp⟩
  rw [Multiset.mem_toFinset]
  by_contra hnot
  apply hV
  refine placeResidue_eq_zero_of_forall_liesOver_mem hp hirr f V hVp (thm_mem_of_not_dvd hp hirr f ?_)
  intro hd
  exact hnot (thm_mem_normalizedFactors hp hirr (thmDen_ne_zero f) hd)

variable (F) in
def thmOver (p : k[X]) : Finset (Place k F) :=
  if h : p.Monic ∧ Irreducible p then (finite_liesOver_thm (F := F) h.1 h.2).toFinset else ∅

theorem thm_mem_over {p : k[X]} (hp : p.Monic) (hirr : Irreducible p) (V : Place k F) :
    V ∈ thmOver F p ↔ LiesOver V p := by
  unfold thmOver
  rw [dif_pos ⟨hp, hirr⟩, Set.Finite.mem_toFinset]
  rfl

theorem thm_support_subset (f : F) :
    Function.support (fun V : Place k F => placeResidue V f) ⊆
      ↑((finite_liesOverInfty_thm (k := k) (F := F)).toFinset ∪
        ((UniqueFactorizationMonoid.normalizedFactors (thmDen k f)).toFinset ∪
          (UniqueFactorizationMonoid.normalizedFactors
            (Algebra.trace (RatFunc k) F f).denom).toFinset).biUnion (thmOver F)) := by
  intro V hV
  rcases liesOver_of_placeResidue_ne_zero f V hV with h | ⟨p, hp, hVp⟩
  · exact Finset.mem_coe.mpr (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr h))
  · have hpm := Multiset.mem_toFinset.mp hp
    refine Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨p, Finset.mem_union_left _ hp, ?_⟩))
    exact (thm_mem_over (p1_monic_of_mem hpm)
      (UniqueFactorizationMonoid.irreducible_of_normalized_factor p hpm) V).mpr hVp

theorem finite_support_placeResidue (f : F) :
    (Function.support fun V : Place k F => placeResidue V f).Finite :=
  (Finset.finite_toSet _).subset (thm_support_subset f)

theorem finsum_placeResidue_eq_zero (f : F) : ∑ᶠ V : Place k F, placeResidue V f = 0 := by
  set T := (UniqueFactorizationMonoid.normalizedFactors (thmDen k f)).toFinset ∪
    (UniqueFactorizationMonoid.normalizedFactors (Algebra.trace (RatFunc k) F f).denom).toFinset
    with hT
  have hTmi : ∀ p ∈ T, p.Monic ∧ Irreducible p := by
    intro p hp
    rcases Finset.mem_union.mp hp with h | h <;>
      exact ⟨p1_monic_of_mem (Multiset.mem_toFinset.mp h),
        UniqueFactorizationMonoid.irreducible_of_normalized_factor p (Multiset.mem_toFinset.mp h)⟩
  set Sinf := (finite_liesOverInfty_thm (k := k) (F := F)).toFinset with hSinf
  rw [finsum_eq_sum_of_support_subset _ (thm_support_subset f)]
  have hdisj : Disjoint Sinf (T.biUnion (thmOver F)) := by
    rw [Finset.disjoint_left]
    intro V hV1 hV2
    obtain ⟨p, hpT, hVp⟩ := Finset.mem_biUnion.mp hV2
    have hinf : LiesOverInfty V := by
      rw [hSinf, Set.Finite.mem_toFinset] at hV1
      exact hV1
    have hp' := (thm_mem_over (hTmi p hpT).1 (hTmi p hpT).2 V).mp hVp
    exact (liesOverInfty_iff_thm V).mp hinf ⟨p, (hTmi p hpT).1, (hTmi p hpT).2, hp'⟩
  have hpair : Set.PairwiseDisjoint (T : Set k[X]) (thmOver F) := by
    intro p hp q hq hpq
    rw [Function.onFun, Finset.disjoint_left]
    intro V h1 h2
    exact hpq (liesOver_unique_thm V (hTmi p hp).1 (hTmi p hp).2 (hTmi q hq).1 (hTmi q hq).2
      ((thm_mem_over (hTmi p hp).1 (hTmi p hp).2 V).mp h1)
      ((thm_mem_over (hTmi q hq).1 (hTmi q hq).2 V).mp h2))
  rw [Finset.sum_union hdisj, Finset.sum_biUnion hpair, sum_placeResidue_liesOverInfty]
  have hin : ∀ p ∈ T, ∑ V ∈ thmOver F p, placeResidue V f = res p (Algebra.trace (RatFunc k) F f) := by
    intro p hp
    unfold thmOver
    rw [dif_pos (hTmi p hp)]
    exact sum_placeResidue_liesOver (hTmi p hp).1 (hTmi p hp).2 f
  rw [Finset.sum_congr rfl hin]
  have hsub : (UniqueFactorizationMonoid.normalizedFactors
      (Algebra.trace (RatFunc k) F f).denom).toFinset ⊆ T := Finset.subset_union_right
  rw [← Finset.sum_subset hsub (fun p hpT hpN => res_eq_zero_of_not_dvd_thm (hTmi p hpT).1
    (hTmi p hpT).2 _ (fun hd => hpN (Multiset.mem_toFinset.mpr
      (thm_mem_normalizedFactors (hTmi p hpT).1 (hTmi p hpT).2 (RatFunc.denom_ne_zero _) hd))))]
  rw [add_comm]
  exact sum_res_add_resInfty_thm _

end FunField

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
