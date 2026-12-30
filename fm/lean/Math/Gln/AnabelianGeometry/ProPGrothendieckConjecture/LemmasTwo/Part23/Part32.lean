import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.SectionOne.Part07
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.FiniteOrderExponent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.OrbifoldSurfaceGroups.Main
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.ShapiroIsomorphism
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.OpenImage.GroupsAndFields
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.MaximalProcyclicSubgroups

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.W
open Multiplicative Filter Topology Function AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions
open ProPGrothendieck.MeasureValuedCocycles (Pf)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
variable {p : ℕ} [Fact p.Prime]
theorem isOpenMap_of_isOpen_range_compact {E G : Type} [Group E] [TopologicalSpace E] [Pf E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] (h : E →* G) (c : Continuous h)
    (o : IsOpen (h.range : Set G)) : IsOpenMap h := by
  have : CompactSpace h.range := isCompact_iff_compactSpace.1 (by simpa using isCompact_range c)
  exact o.isOpenMap_subtype_val.comp (h.rangeRestrict.isOpenMap_of_sigmaCompact h.rangeRestrict_surjective (c.subtype_mk _))
theorem padicInt_exists_mul_eq_prime_pow {a : ℤ_[p]} (h : a ≠ 0) : ∃ (m : ℕ) (b : ℤ_[p]), a * b = p ^ m := by
  have e := PadicInt.unitCoeff_spec h
  generalize PadicInt.unitCoeff h = u at e
  refine ⟨a.valuation, (u⁻¹ : ℤ_[p]ˣ), ?_⟩
  nth_rewrite 1 [e]
  rw [mul_right_comm, Units.mul_inv, one_mul]
theorem eventually_prime_pow_dvd_sub_one (m : ℕ) : ∀ᶠ u : ℤ_[p] in 𝓝 1, (p : ℤ_[p]) ^ m ∣ u - 1 := by
  filter_upwards [(MeasureValuedCocycles.isLocallyConstant_toZModPow₉ (p := p) m).eventually_eq 1] with u h
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, h, sub_self]
theorem padicInt_hom_mul_eq_one_of_eq_one₂ {D : Type} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D] (h : Multiplicative ℤ_[p] →ₜ* D) {a : ℤ_[p]} (e : h (ofAdd a) = 1) (z : ℤ_[p]) :
    h (ofAdd (a * z)) = 1 := by
  have := MeasureValuedCocycles.map_apply_ofAdd_eq_conj_of_one (ContinuousMonoidHom.id (Multiplicative ℤ_[p])) h 1 continuous_const a 1 (by simp [e]) z
  simpa using this.symm
def padicIntMulHom₂ (u : ℤ_[p]) : Multiplicative ℤ_[p] →ₜ* Multiplicative ℤ_[p] :=
  ⟨AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft u), show Continuous fun t : Multiplicative ℤ_[p] => ofAdd (u * toAdd t) by fun_prop⟩
theorem mem_procyclic_conj_iff_exists_padicInt {Q : Type} [Group Q] [TopologicalSpace Q] [Pf Q] (c : Multiplicative ℤ_[p] →ₜ* Q) (q : Q) (s : Multiplicative ℤ_[p]) (x : Q) :
    x ∈ Cyc (q * c s * q⁻¹) ↔ ∃ z : ℤ_[p], x = q * c (ofAdd (toAdd s * z)) * q⁻¹ := by
  have e := Set.ext_iff.1 (range_conj_eq_cyc_conj (c.comp (padicIntMulHom₂ (toAdd s))) q) x
  have k : (c.comp (padicIntMulHom₂ (toAdd s))) (ofAdd 1) = c s := congrArg c (show ofAdd (toAdd s * 1) = s by simp)
  rw [k] at e
  exact e.symm.trans ⟨fun ⟨t, h⟩ => ⟨toAdd t, h.symm⟩, fun ⟨z, h⟩ => ⟨ofAdd z, h.symm⟩⟩
section
variable {g n : ℕ} {F : Type} [Group F] [TopologicalSpace F] [Pf F] (S : CuspidalExtension.ProPSurfaceGroup p g n F) (hy : 2 < 2 * g + n)
include S hy
theorem eq_one_of_isOfFinOrder_torsionFree (d : F) (o : IsOfFinOrder d) : d = 1 := by
  by_contra k
  obtain ⟨x, xi, xc, -⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p g n F S d hy k
  obtain ⟨t, rfl⟩ := (xc d).1 (Commute.refl d)
  obtain ⟨m, m0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 o
  rw [← map_pow] at e
  have a : m • toAdd t = 0 := congrArg toAdd (xi (e.trans (map_one x).symm))
  rw [nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero] at a
  exact k ((congrArg x (show t = 1 from a.resolve_left m0.ne')).trans (map_one x))
theorem padicInt_hom_eq_one_of_nontrivial (c : Multiplicative ℤ_[p] →ₜ* F) {s' : Multiplicative ℤ_[p]} (o : c s' ≠ 1) {t : Multiplicative ℤ_[p]} (e : c t = 1) : t = 1 := by
  by_contra k
  obtain ⟨m, b, eb⟩ := padicInt_exists_mul_eq_prime_pow (a := toAdd t) k
  have h1 : c (ofAdd ((p : ℤ_[p]) ^ m)) = 1 := eb ▸ padicInt_hom_mul_eq_one_of_eq_one₂ c e b
  have h2 : c (ofAdd 1) = 1 := eq_one_of_isOfFinOrder_torsionFree S hy _ (isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ m, pow_pos (Fact.out : p.Prime).pos m, by
    rw [← OrbifoldSurfaceGroup.sh_nat]; simpa using h1⟩)
  exact o (by simpa using padicInt_hom_mul_eq_one_of_eq_one₂ c h2 (toAdd s'))
end
def closedSurfaceGroupNoCusps (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : CuspidalExtension.ProPSurfaceGroup p Y.g 0 Y.Q := ⟨Y.a, Y.b, Fin.elim0, Y.pro, by simpa [CuspidalExtension.rel, rel] using Y.sf.2.1, fun D _ _ o x y z r => by
  simpa [funext_iff] using Y.sf.2.2 D o x y (by simpa [CuspidalExtension.rel, rel] using r)⟩
theorem Nv_surface_group (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) : OrbifoldSurfaceGroup.NotVirtuallyCommutative Y.Q := fun U => by
  have : Pf Y.Q := {}
  by_contra hc
  push Not at hc
  have g2 := Y.sf.1
  have hg : 2 < 2 * Y.g + 0 := by omega
  have pg : IsPGroup p (Multiplicative (ZMod p)) := IsPGroup.of_card (n := 1) (by simp)
  obtain ⟨t, ⟨-, ta, -⟩, -⟩ := (closedSurfaceGroupNoCusps Y).univ (Multiplicative (ZMod p)) pg (fun _ => ofAdd 1) 1 Fin.elim0 ((OrbifoldSurfaceGroup.map_rel_eq_prod_of_commGroup (.id _) _ _ _).trans (by simp))
  have d0 : Y.a ⟨0, by omega⟩ ≠ 1 := fun z => by
    have := ta ⟨0, by omega⟩
    rw [show (closedSurfaceGroupNoCusps Y).a = Y.a from rfl, z, map_one] at this
    exact one_ne_zero (congrArg toAdd this).symm
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  have := Subgroup.finiteIndex_of_finite_quotient (H := U.toSubgroup)
  obtain ⟨m, m0, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := U.toSubgroup.normalCore)) (Y.a ⟨0, by omega⟩)
  have d1 : Y.a ⟨0, by omega⟩ ^ m ≠ 1 := fun z => d0 (eq_one_of_isOfFinOrder_torsionFree (closedSurfaceGroupNoCusps Y) hg _ (isOfFinOrder_iff_pow_eq_one.2 ⟨m, m0, z⟩))
  obtain ⟨x, xi, xc, xn⟩ := CuspidalExtension.finiteOrderExponent_CZ_holds p Y.g 0 Y.Q (closedSurfaceGroupNoCusps Y) _ hg d1
  obtain ⟨s, hs⟩ := (xc _).1 (Commute.refl _)
  have rg : ∀ y, ∃ t, y = x t := fun y => by
    obtain ⟨t, ht⟩ := (xc _).1 (hc _ (Subgroup.normalCore_le _ ((Subgroup.normalCore_normal _).conj_mem _ hm y)) _ (Subgroup.normalCore_le _ hm))
    exact xn y s t (fun z => d1 (by rw [hs, z, map_one])) (hs ▸ ht)
  refine d0 (NodalSurfaceGroup.as_center (SurfaceActionWeightCriterion.proP_su_group Y) (isProPSurfaceGroup_surfaceSystem_top Y.sf) fun s => ?_)
  obtain ⟨u, hu⟩ := rg s
  obtain ⟨v, hv⟩ := rg (Y.a ⟨0, by omega⟩)
  rw [hu, hv, ← map_mul, ← map_mul, mul_comm]
end ProPGrothendieck.MotivicMarkedExtensions.W
