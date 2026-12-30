import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.PrincipalParts
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ProjectiveLine

noncomputable section

open Polynomial
open scoped Classical

namespace AbsoluteGrothendieck.ResiduesAndForms.C.Res

section RatFun

variable {k : Type*} [Field k] [CharZero k]

theorem nonZeroDivisors_le_comap_mapRingHom (L : Type*) [Field L] [Algebra k L] :
    nonZeroDivisors k[X] ≤ (nonZeroDivisors L[X]).comap (Polynomial.mapRingHom (algebraMap k L)) := by
  intro a ha
  rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, coe_mapRingHom]
  exact (Polynomial.map_ne_zero_iff (algebraMap k L).injective).2
    (mem_nonZeroDivisors_iff_ne_zero.1 ha)

def roots_ext (L : Type*) [Field L] [Algebra k L] : RatFunc k →+* RatFunc L :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap k L)) (nonZeroDivisors_le_comap_mapRingHom L)

theorem roots_ext_div (L : Type*) [Field L] [Algebra k L] (a b : k[X]) :
    roots_ext L (algebraMap k[X] (RatFunc k) a / algebraMap k[X] (RatFunc k) b) =
      algebraMap L[X] (RatFunc L) (a.map (algebraMap k L)) /
        algebraMap L[X] (RatFunc L) (b.map (algebraMap k L)) := by
  show RatFunc.map (Polynomial.mapRingHom (algebraMap k L)) (nonZeroDivisors_le_comap_mapRingHom L) _ = _
  rw [RatFunc.map_apply_div]
  rfl

theorem roots_ext_alg (L : Type*) [Field L] [Algebra k L] (a : k[X]) :
    roots_ext L (algebraMap k[X] (RatFunc k) a) =
      algebraMap L[X] (RatFunc L) (a.map (algebraMap k L)) := by
  have h := roots_ext_div L a 1
  simpa using h

theorem roots_ratMap_eq (L : Type*) [Field L] [Algebra k L] (g : RatFunc k) :
    ratMap L g = roots_ext L g := by
  conv_rhs => rw [← RatFunc.num_div_denom g]
  rw [roots_ext_div]
  rfl

theorem roots_ratMap_split (L : Type*) [Field L] [Algebra k L] {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (g : RatFunc k) :
    ∃ S : k[X], ratMap L g =
      algebraMap L[X] (RatFunc L) ((principalNum p g).map (algebraMap k L)) /
          algebraMap L[X] (RatFunc L) ((p.map (algebraMap k L)) ^ poleOrd p g) +
        algebraMap L[X] (RatFunc L) (S.map (algebraMap k L)) /
          algebraMap L[X] (RatFunc L) ((poleCofactor p g).map (algebraMap k L)) := by
  obtain ⟨S, hS⟩ := eq_principal_add_thm hp hirr g
  refine ⟨S, ?_⟩
  rw [roots_ratMap_eq]
  conv_lhs => rw [hS]
  rw [map_add, map_div₀, map_div₀, roots_ext_alg, roots_ext_alg,
    roots_ext_alg, roots_ext_alg, Polynomial.map_pow]

theorem roots_not_dvd_cofactor (L : Type*) [Field L] [Algebra k L] {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (g : RatFunc k) {α : L} (hα : α ∈ (p.map (algebraMap k L)).roots) :
    ¬ (X - C α) ∣ (poleCofactor p g).map (algebraMap k L) := by
  have hC := principal_not_dvd_cofactor hp hirr g
  have hcop : IsCoprime p (poleCofactor p g) := (hirr.coprime_iff_not_dvd).2 hC
  have hcop' := hcop.map (Polynomial.mapRingHom (algebraMap k L))
  rw [coe_mapRingHom] at hcop'
  intro hd
  have h1 : X - C α ∣ p.map (algebraMap k L) := dvd_iff_isRoot.2 (isRoot_of_mem_roots hα)
  exact (irreducible_X_sub_C α).not_isUnit (hcop'.isUnit_of_dvd' h1 hd)

theorem roots_res_prime (a : k) (S C' : k[X]) (hnd : ¬ (X - C a) ∣ C') :
    res (X - C a) (algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) C') = 0 := by
  have h := principal_res_eq (monic_X_sub_C a) (irreducible_X_sub_C a)
    (algebraMap k[X] (RatFunc k) S / algebraMap k[X] (RatFunc k) C') 0 0 S C' hnd
    (by rw [pow_zero, degree_one, degree_zero]; exact WithBot.bot_lt_coe 0) (by simp)
  simpa using h

theorem roots_monic_of_mem {B q : k[X]}
    (hq : q ∈ UniqueFactorizationMonoid.normalizedFactors B) : q.Monic := by
  have hq0 : q ≠ 0 := (UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq).ne_zero
  have h := monic_normalize hq0
  rwa [UniqueFactorizationMonoid.normalize_normalized_factor q hq] at h

theorem roots_sum_res_eq (T : Finset k) (R B : k[X]) (hB : B.Monic) (hR : R.degree < B.degree)
    (hT : ∀ q : k[X], q.Monic → Irreducible q → q ∣ B → ∃ a ∈ T, q = X - C a) :
    ∑ a ∈ T, res (X - C a) (algebraMap k[X] (RatFunc k) R / algebraMap k[X] (RatFunc k) B) =
      R.coeff (B.natDegree - 1) := by
  set h := algebraMap k[X] (RatFunc k) R / algebraMap k[X] (RatFunc k) B with hdef
  have hsum := sum_res_add_resInfty_thm h
  have hinf : resInfty h = -(R.coeff (B.natDegree - 1)) :=
    principal_resInfty_eq h 0 R B hB hR (by simp [hdef])
  have hinj : Set.InjOn (fun a : k => X - C a) (T : Set k) := by
    intro a _ b _ hab
    simpa using hab
  rw [← Finset.sum_image (f := fun q => res q h) hinj]
  have hsub : (UniqueFactorizationMonoid.normalizedFactors h.denom).toFinset ⊆
      T.image (fun a : k => X - C a) := by
    intro q hq
    rw [Multiset.mem_toFinset] at hq
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor q hq
    have hdvd : q ∣ B :=
      (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hq).trans (RatFunc.denom_div_dvd R B)
    obtain ⟨a, ha, rfl⟩ := hT q (roots_monic_of_mem hq) hirr hdvd
    exact Finset.mem_image_of_mem _ ha
  have hzero : ∀ q ∈ T.image (fun a : k => X - C a),
      q ∉ (UniqueFactorizationMonoid.normalizedFactors h.denom).toFinset → res q h = 0 := by
    intro q hq hnot
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hq
    refine res_eq_zero_of_not_dvd_thm (monic_X_sub_C a) (irreducible_X_sub_C a) h ?_
    intro hd
    obtain ⟨q', hq', hassoc⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors_of_dvd
      h.denom_ne_zero (irreducible_X_sub_C a) hd
    have he := eq_of_monic_of_associated (monic_X_sub_C a) (roots_monic_of_mem hq') hassoc
    exact hnot (Multiset.mem_toFinset.2 (he ▸ hq'))
  rw [← Finset.sum_subset hsub hzero]
  rw [hinf] at hsum
  linear_combination hsum

theorem res_eq_sum_roots_thm (L : Type*) [Field L] [Algebra k L] {p : k[X]} (hp : p.Monic)
    (hirr : Irreducible p) (hs : (p.map (algebraMap k L)).Splits)
    (g : RatFunc k) :
    algebraMap k L (res p g) =
      ∑ α ∈ (p.map (algebraMap k L)).roots.toFinset, res (X - C α) (ratMap L g) := by
  have : CharZero L := Algebra.charZero_of_charZero k L
  obtain ⟨S, hS⟩ := roots_ratMap_split L hp hirr g
  set P := p.map (algebraMap k L) with hPdef
  set m := poleOrd p g
  set R := principalNum p g
  have step : ∀ α ∈ P.roots.toFinset, res (X - C α) (ratMap L g) =
      res (X - C α) (algebraMap L[X] (RatFunc L) (R.map (algebraMap k L)) /
        algebraMap L[X] (RatFunc L) (P ^ m)) := by
    intro α hα
    rw [hS, principal_res_add (monic_X_sub_C α) (irreducible_X_sub_C α),
      roots_res_prime α _ _ (roots_not_dvd_cofactor L hp hirr g (Multiset.mem_toFinset.1 hα)),
      add_zero]
  have hPm : P ^ m = (p ^ m).map (algebraMap k L) := by rw [hPdef, Polynomial.map_pow]
  have hR : (R.map (algebraMap k L)).degree < (P ^ m).degree := by
    rw [hPm, degree_map, degree_map]
    exact (principalNum_spec_thm hp hirr g).1
  have hT : ∀ q : L[X], q.Monic → Irreducible q → q ∣ P ^ m →
      ∃ a ∈ P.roots.toFinset, q = X - C a := by
    intro q hqm hqi hqd
    have hqP : q ∣ P := hqi.prime.dvd_of_dvd_pow hqd
    rw [hs.eq_prod_roots_of_monic (hp.map _)] at hqP
    obtain ⟨a, ha, hqa⟩ := hqi.prime.exists_mem_multiset_map_dvd hqP
    refine ⟨a, Multiset.mem_toFinset.2 ha, ?_⟩
    exact eq_of_monic_of_associated hqm (monic_X_sub_C a)
      (hqi.associated_of_dvd (irreducible_X_sub_C a) hqa)
  rw [Finset.sum_congr rfl step, roots_sum_res_eq _ _ _ ((hp.map _).pow m) hR hT, hPm,
    natDegree_map]
  show algebraMap k L (R.coeff ((p ^ m).natDegree - 1)) = _
  rw [coeff_map]

theorem roots_hyps_witness (L : Type*) [Field L] [Algebra k L] (a : k) :
    (X - C a).Monic ∧ Irreducible (X - C a) ∧ ((X - C a).map (algebraMap k L)).Splits := by
  refine ⟨monic_X_sub_C a, irreducible_X_sub_C a, ?_⟩
  rw [Polynomial.map_sub, map_X, map_C]
  exact Splits.X_sub_C _

end RatFun

end AbsoluteGrothendieck.ResiduesAndForms.C.Res
