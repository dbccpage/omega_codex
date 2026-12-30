import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.HeckeSeries
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical Pointwise
open NumberField Filter Topology WithZero
namespace ArtinAllFields.Zeta.ZetaKatzMeasure
open ArtinAllFields.Cx Lc RankOneMeasure
open Kron (IsTest IsDist)
open Kron.KroneckerKatzMeasure (dot val_dot ev_dot testOf IsUnitFn padicEmbeddingNorm int1)
open ArtinSoluble.Z.K (Witt CMTypeData)
open ArtinSoluble.Z.K.Ad (val val_eq val_alg ev_idem ev_ext)
open ArtinSoluble.C.Zeta (UnitsAt ord)
open ArtinSoluble.C.Zeta.MixedLevelCochains (Setup IsFund GlobalUnits)
open ArtinSoluble.Z Kron.KroneckerKatzMeasure in
theorem pow_dvd_iff {p : ℕ} [Fact p.Prime] {n : ℕ} {x : Witt p} : (p : Witt p) ^ n ∣ x ↔ ‖x.1‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  refine ⟨fun h => (WittSubring.norm_le_of_dvd h).trans (norm_pow (p : ℂ_[p]) n).le, fun h => ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨y, rfl⟩ := ih (h.trans (pow_le_pow_of_le_one (norm_nonneg _) norm_p_lt.le n.le_succ))
    refine mul_dvd_mul_left _ (WittSubring.dvd_iff.2 (lt_of_le_of_lt ?_ (norm_p_lt (p := p))))
    exact le_of_mul_le_mul_left (by simpa [pow_succ] using h) (pow_pos (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p]))) n)

variable {E K R : Type} [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] [CommRing R] {p r : ℕ} [hp : Fact p.Prime]

scoped instance wittAlg : Algebra ℤ_[p] (Witt p) := (((algebraMap ℚ_[p] ℂ_[p]).comp PadicInt.Coe.ringHom).codRestrict (Witt p) ArtinSoluble.Z.algebraMap_mem_wittSubring).toAlgebra
scoped instance wittDVR : IsDiscreteValuationRing (Witt p) := inferInstanceAs (IsDiscreteValuationRing (ArtinSoluble.Z.WittSubring p))

theorem witt_irr : Irreducible (p : Witt p) := ArtinSoluble.Z.WittSubring.irreducible

theorem norm_unit {a : Witt p} (u : IsUnit a) : ‖a.1‖ = 1 := (ArtinSoluble.Z.K.Witt.norm_le a).antisymm (not_lt.1 fun l => ArtinSoluble.Z.WittSubring.not_isUnit (a := a) l u)

theorem hom_unique (nil : IsNilpotent (p : R)) (f g : ℤ_[p] →+* R) (a) : f a = g a := by
  obtain ⟨n, z⟩ := nil
  obtain ⟨b, e⟩ := Ideal.mem_span_singleton.1 (a.appr_spec n)
  rw [eq_add_of_sub_eq e]; simp [z]

variable (p) in
abbrev TruncatedWitt (n : ℕ) : Type := Witt p ⧸ Ideal.span {(p : Witt p) ^ n}

theorem truncatedWitt_coe_eq_iff_dvd {n} {a b : Witt p} : (a : TruncatedWitt p n) = b ↔ (p : Witt p) ^ n ∣ a - b := Ideal.Quotient.eq.trans Ideal.mem_span_singleton

theorem isNilpotent_p_truncatedWitt (n) : IsNilpotent (p : TruncatedWitt p n) := ⟨n, Ideal.Quotient.mk_singleton_self _⟩

theorem exists_int {Θ : Set (Af K) → Witt p} (d : IsDist .univ Θ) {g : Af K → Witt p} (s : HasCompactSupport g) (lc : ∀ n, IsLocallyConstant fun y => (g y : TruncatedWitt p n)) :
    ∃ I : Witt p, int1 Θ (g ·) = I ∧ ∀ n, integ (fun U => (Θ U : TruncatedWitt p n)) (fun y => (g y : TruncatedWitt p n)) = I := by
  let i := Homeomorph.funUnique Unit (Af K)
  have D := Kron.KroneckerKatzMeasure.isDist_integ fun U => Θ (i '' U)
  have c : Continuous fun y => (g y).1 := Metric.continuous_iff'.2 fun y ε pos => by
    obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one pos (Kron.KroneckerKatzMeasure.norm_p_lt (p := p))
    exact ((lc n).eventually_eq y).mono fun z e => (dist_eq_norm _ _).trans_lt ((pow_dvd_iff.1 (truncatedWitt_coe_eq_iff_dvd.1 e)).trans_lt lt)
  have s' := s.comp_left (g := Subtype.val) rfl
  obtain ⟨I, e⟩ : ∃ I : Witt p, int1 Θ (g ·) = I := ⟨⟨_, D.witt _ (c.comp i.continuous) (s'.comp_homeomorph i) fun _ => (g _).2⟩, rfl⟩
  refine ⟨I, e, fun n => ?_⟩
  obtain ⟨f, h, k⟩ : ∃ f : Af K → Witt p, IsSch .univ f ∧ ∀ y, (f y : TruncatedWitt p n) = g y :=
    ⟨_, IsSch.comp ⟨lc n, s.comp_left (map_zero (Ideal.Quotient.mk _)), Set.subset_univ _⟩ (fun a => if a = 0 then 0 else a.out) (if_pos rfl),
      fun y => by split_ifs with z <;> simp [z]⟩
  have eq : int1 Θ (f ·) = (integ Θ f).1 := by
    rw [h.integ_eq d.empty, show (fun y => (f y).1) = ∑ w ∈ h.finite.toFinset, w.1 • (f ⁻¹' {w}).indicator 1 by ext; simp [Set.indicator_apply],
      map_sum, AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    obtain rfl | w0 := eq_or_ne w 0
    · simp
    have t := h.fibre w0
    exact (map_smul ..).trans (congrArg (w.1 * ·) ((Kron.KroneckerKatzMeasure.integ_one (U := i ⁻¹' (f ⁻¹' {w})) (d.image i (Set.mapsTo_univ _ .univ))
      ⟨i.isCompact_preimage.2 t.1, t.2.preimage i.continuous, Set.subset_univ _⟩).trans (by rw [i.image_preimage]))) |>.trans (mul_comm _ (Θ (f ⁻¹' {w})).1)
  simp only [← k]
  refine (integ_mapₛₗ d h (Ideal.Quotient.mk (.span {(p : Witt p) ^ n})).toSemilinearMap).trans (truncatedWitt_coe_eq_iff_dvd.2 (pow_dvd_iff.2 ?_))
  rw [AddSubgroupClass.coe_sub, ← e, ← eq, ← map_sub]
  exact D.bound _ ((h.1.continuous.subtype_val.sub c).comp i.continuous) (((h.2.comp_left (g := Subtype.val) rfl).sub s').comp_homeomorph i) _
    fun y => pow_dvd_iff.1 (truncatedWitt_coe_eq_iff_dvd.1 (k (i y)))

variable {X : CMTypeData E p} {χ : Eˣ →* Witt p} {Y : Side p K} {Mx : Set (Pl K)} (q : Kron.IsQuad X χ) (hP : Y.P = Kron.above K X.conn)
include q hP

open ArtinSoluble.Z.K (Induces) in
theorem mem_side {τ : K →+* ℂ} {w} (ind : Induces X.ι τ w) : w ∈ Y.P ↔ τ.comp (algebraMap E K) ∈ X.Φ := by
  have un : Induces X.ι (τ.comp (algebraMap E K)) (w.under (𝓞 E)) := fun x => ind (algebraMap _ _ x)
  rw [hP, Kron.KroneckerKatzMeasure.mem_above_iff]
  exact ⟨fun m => by_contra fun n => q.split.subset ⟨m, _, n, un⟩, fun m => ⟨_, m, un⟩⟩

open ArtinSoluble.Z.K.Ad in
theorem eps_nrm (S : Setup X r Y.P Mx) (x) : (eps p Y.P (Witt p) x).1.1 = padicEmbeddingNorm S x.val * EpsilonCharacter.ideleAbsoluteValue (part Y.P x) := by
  have := Y.totallyComplex
  refine (congrArg (algebraMap ℚ_[p] ℂ_[p]) (EpsilonCharacter.eps_eq Y.P x)).trans ?_
  have e (τ : K →+* ℂ) : ArtinSoluble.Z.K.padicEmb X.ι τ (part Y.P x).val = if τ.comp (algebraMap E K) ∈ X.Φ then ArtinSoluble.Z.K.padicEmb X.ι τ x.val else 1 := by
    obtain ⟨w, ind, -⟩ := existsUnique_induces X.ι τ
    obtain ⟨e, -, -, -, (eq : ∀ x, _ = e (Cx.ev w x))⟩ := padicEmb_spec ind
    simp only [eq, ev_part, mem_side q hP ind, apply_ite e, map_one]
  rw [map_mul, map_ratCast, EpsilonCharacter.algebraMap_nm_eq_prod_padicEmb X.ι, ← S.bij.prod_comp, Fintype.prod_sum_type]
  exact congrArg (· * _) ((congrArg₂ (· * ·) (Fintype.prod_congr _ _ fun i => (e _).trans (if_pos (S.mem i)))
    (Finset.prod_eq_one fun i _ => (e _).trans (if_neg fun m => (X.type _).1 m (S.mem i)))).trans (mul_one _))

theorem eps_norm : χ.comp (Units.map (Algebra.norm E)) = (Units.coeHom _).comp ((eps p Y.P (Witt p)).comp princ) := by
  obtain ⟨r, e⟩ := Nat.exists_eq_add_one.2 (Module.finrank_pos (R := E) (M := K))
  obtain ⟨S⟩ := Kron.KroneckerKatzMeasure.exists_setup (V := Y.P) q (hP ▸ Kron.KroneckerKatzMeasure.mem_above_iff _) e
  refine MonoidHom.ext fun a => Subtype.ext ?_
  obtain ⟨n, e1⟩ := q.eps _ (Kron.KroneckerKatzMeasure.auxElement_mem X) (a.map (Algebra.norm E))
  obtain ⟨m, e⟩ : ∃ m : ℤ, EpsilonCharacter.ideleAbsoluteValue (part Y.P (princ a)) = p ^ m := by
    refine finprod_induction (fun z : ℚ => ∃ m : ℤ, z = p ^ m) ⟨0, rfl⟩ (fun _ _ ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, by rw [x, y, zpow_add₀ (NeZero.ne _)]⟩) fun v => ?_
    by_cases m : v ∈ Y.P
    · obtain ⟨k, e⟩ := EpsilonCharacter.absNorm_wild (Y.nonempty.2.1 m)
      exact ⟨_, by rw [e, Nat.cast_pow, ← zpow_natCast, ← zpow_mul]⟩
    · exact ⟨0, by simp [valuation_part, m]⟩
  have e2 := eps_nrm q hP S (princ a)
  rw [e, show (princ a).val = dot Y.P a.val a.val by rw [dot, ← add_mul, Cx.idem_add_compl, one_mul]; rfl, (Kron.KroneckerKatzMeasure.padicEmbeddingNorm_spec S hP).2.1, ← map_prod,
    ← (Kron.KroneckerKatzMeasure.trace_norm S q _).2, Rat.cast_zpow, Rat.cast_natCast] at e2
  have n1 := norm_unit ((Group.isUnit (a.map (Algebra.norm E))).map χ)
  have n2 := norm_unit (eps p Y.P (Witt p) (princ a)).isUnit
  rw [e1, norm_mul, norm_zpow] at n1
  rw [e2, norm_mul, norm_zpow] at n2
  obtain rfl : n = m := zpow_right_injective₀ (norm_pos_iff.2 (NeZero.ne (p : ℂ_[p]))) Kron.KroneckerKatzMeasure.norm_p_lt.ne (inv_unique n1 n2)
  exact e1.trans e2.symm

end ArtinAllFields.Zeta.ZetaKatzMeasure
