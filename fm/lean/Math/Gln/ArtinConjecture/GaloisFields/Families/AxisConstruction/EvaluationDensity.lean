import Mathlib
import Gln.ArtinConjecture.GaloisFields.Families.AxisConstruction.Statements
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.RootPairing
import Gln.ArtinConjecture.GaloisFields.Families.InertPlaces.FiniteOrderCharacters
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.F10_one
open ArtinGalois.Fam ArtinGalois.Fam.F10_one Filter Topology
open scoped Classical
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal)

variable {B : Base} {D : Datum B}

theorem norm_p : ‖(B.p : Ql B.p)‖ = (B.p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_p

theorem pcomp (hO : CoefficientRingProperties) (c : Coef B) : ArtinSoluble.PComplete B.p c.O := by
  obtain ⟨_, _, hc, -, hu, -⟩ := hO B c |>.1
  have hm : (B.p : c.O) ∈ IsLocalRing.maximalIdeal c.O := by
    refine (IsLocalRing.mem_maximalIdeal _).2 fun h => ?_
    have h1 := (hu _).1 h
    have h2 : ((B.p : c.O) : Ql B.p) = (B.p : Ql B.p) := map_natCast (Oof B c.Ep).subtype _
    rw [h2, norm_p, inv_eq_one] at h1
    exact B.fp.out.ne_one (by exact_mod_cast h1)
  exact ArtinSoluble.PComplete.of_mem _ hm

theorem norm_coe_integer_le_one₃ {Ep : IntermediateField ℚ_[B.p] (Ql B.p)} (o : Oof B Ep) : ‖(o : Ql B.p)‖ ≤ 1 := by
  have h := o.2.2
  exact (Valuation.mem_valuationSubring_iff _ _).1 h

variable {A : F0 D} {c : Coef B} {η : A.Wax →* (Ql B.p)ˣ} {e : A.AxisIwasawaAlgebra c →+* Ql B.p}

theorem fin_norm (hf : IsOfFinOrder η) (g : A.Wax) : ‖(η g : Ql B.p)‖ = 1 := by
  obtain ⟨m, hm, h⟩ := hf.exists_pow_eq_one
  refine IsOfFinOrder.norm_eq_one (isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, ?_⟩)
  rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, h]; rfl

theorem ker_open (hf : IsOfFinOrder η) : ∃ U : OpenSubgroup A.Wax, ∀ g ∈ U, η g = 1 := by
  obtain ⟨m, hm, hη⟩ := hf.exists_pow_eq_one
  have hc := ArtinGaloisProofs.FiniteOrderCharacterContinuity.cont_fin η hf
  let R : Finset (Ql B.p) := (Polynomial.nthRoots m (1 : Ql B.p)).toFinset.erase 1
  have : ((η.ker : Subgroup A.Wax) : Set A.Wax) = (fun g => (η g : Ql B.p)) ⁻¹' (↑R : Set (Ql B.p))ᶜ := by
    ext g
    have hg : (η g : Ql B.p) ^ m = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, hη]; rfl
    simp [R, Polynomial.mem_nthRoots hm, hg, MonoidHom.mem_ker, ← Units.val_eq_one]
  have ho : IsOpen ((η.ker : Subgroup A.Wax) : Set A.Wax) := by
    rw [this]; exact R.finite_toSet.isClosed.isOpen_compl.preimage hc
  exact ⟨⟨η.ker, ho⟩, fun g hg => hg⟩

theorem evaluation_eq_evalLevel (hO : CoefficientRingProperties) (he : A.EvI η e) (U : OpenSubgroup A.Wax) (hU : ∀ g ∈ U, η g = 1) (x : A.AxisIwasawaAlgebra c) :
    e x = ArtinSoluble.Iwasawa.evalLevel (Oof B c.Ep).subtype η U hU (ArtinSoluble.Iwasawa.proj U x) := by
  have := pcomp hO c
  have aug : ∀ z ∈ ArtinSoluble.Iwasawa.augIdeal c.O (U : Set A.Wax), e z = 0 := fun z hz => by
    refine Submodule.span_induction (fun y hy => ?_) (map_zero e) (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h1 => by rw [smul_eq_mul, map_mul, h1, mul_zero]) hz
    obtain ⟨g, hg, rfl⟩ := hy
    rw [map_sub, map_one, he.2, hU g hg, Units.val_one, sub_self]
  have lift : ∀ z, ∃ x0, ArtinSoluble.Iwasawa.proj U x0 = z ∧
      e x0 = ArtinSoluble.Iwasawa.evalLevel (Oof B c.Ep).subtype η U hU z := fun z => by
    induction z using ArtinSoluble.Iwasawa.Level.induction with
    | single g a =>
      refine ⟨algebraMap c.O _ a * ArtinSoluble.Iwasawa.of c.O g, ?_, ?_⟩
      · rw [map_mul, ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.proj_of, MonoidAlgebra.single_mul_single, mul_one,
          QuotientGroup.mk_one, one_mul]
      · rw [map_mul, he.1, he.2, ArtinSoluble.Iwasawa.evalLevel_single]; rfl
    | add x y hx hy =>
      obtain ⟨a, ha, ha'⟩ := hx; obtain ⟨b, hb, hb'⟩ := hy
      exact ⟨a + b, by rw [map_add, ha, hb], by rw [map_add, map_add, ha', hb']⟩
  obtain ⟨x0, h1, h2⟩ := lift (ArtinSoluble.Iwasawa.proj U x)
  rw [← h2, ← sub_eq_zero, ← map_sub]
  refine aug _ ?_
  rw [← ArtinSoluble.Iwasawa.ker_proj, RingHom.mem_ker, map_sub, h1, sub_self]

theorem exists_evaluation_of_isOfFinOrder₂ (hf : IsOfFinOrder η) : ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI η e :=
  ArtinGaloisProofs.DescentMatchAlmostAll.exists_evaluation_of_isOfFinOrder A c (ArtinGaloisProofs.FiniteOrderCharacterContinuity.cont_fin η hf) hf

theorem level_bdd (hf : IsOfFinOrder η) (U : OpenSubgroup A.Wax) (hU : ∀ g ∈ U, η g = 1)
    (z : ArtinSoluble.Iwasawa.Level c.O U) : ‖ArtinSoluble.Iwasawa.evalLevel (Oof B c.Ep).subtype η U hU z‖ ≤ 1 := by
  induction z using ArtinSoluble.Iwasawa.Level.induction with
  | single g a =>
    rw [ArtinSoluble.Iwasawa.evalLevel_single, norm_mul, fin_norm hf, mul_one]
    exact norm_coe_integer_le_one₃ a
  | add x y hx hy =>
    rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

theorem tendsto_evaluation_of_ultralimit (hO : CoefficientRingProperties) (hf : IsOfFinOrder η) (he : A.EvI η e) {x : ℕ → A.AxisIwasawaAlgebra c} {y : A.AxisIwasawaAlgebra c}
    (h : IsIwasawaUltralimit B.p x y) : Tendsto (fun n => e (x n)) NatHyperfilter₂ (𝓝 (e y)) := by
  obtain ⟨U, hU⟩ := ker_open hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (show (1 : ℝ) < B.p by exact_mod_cast B.fp.out.one_lt))
  filter_upwards [h U k] with n hn
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton.1 hn
  rw [dist_eq_norm, ← map_sub, evaluation_eq_evalLevel hO he U hU, hz, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  refine lt_of_le_of_lt (le_trans (mul_le_of_le_one_right (by positivity) (level_bdd hf U hU z)) (le_of_eq ?_)) hk
  congr 1
  exact norm_p

theorem exists_evaluation_ne_zero (h : A.AxisIwasawaAlgebra c) (hh : h ≠ 0) :
    ∃ η : A.Wax →* (Ql B.p)ˣ, IsOfFinOrder η ∧ ∃ e : A.AxisIwasawaAlgebra c →+* Ql B.p, A.EvI η e ∧ e h ≠ 0 := by
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup A.Wax, ArtinSoluble.Iwasawa.proj U h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  set Q := A.Wax ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : Ql B.p) := NeZero.charZero
  let f : c.O →+* Ql B.p := (Oof B c.Ep).subtype
  let v : Q → ((Q →* (Ql B.p)ˣ) →* Ql B.p) := fun q => (Units.coeHom _).comp (MonoidHom.eval q)
  have hv : Function.Injective v := by
    intro q r hqr
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q (Ql B.p)
      (a := q / r) (by simpa [div_eq_one] using hne)
    refine hφ ?_
    rw [map_div, div_eq_one]
    exact Units.ext (DFunLike.congr_fun hqr φ)
  have li := (linearIndependent_monoidHom (Q →* (Ql B.p)ˣ) (Ql B.p)).comp v hv
  set x := ArtinSoluble.Iwasawa.proj U h with hx
  obtain ⟨φ, hφ⟩ : ∃ φ : Q →* (Ql B.p)ˣ, (x.coeff.sum fun q a => f a * v q φ) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h0 : x.coeff.mapRange f f.map_zero = 0 := by
      refine linearIndependent_iff.1 li _ ?_
      rw [Finsupp.linearCombination_apply, Finsupp.sum_mapRange_index (by simp)]
      funext φ
      simpa [Finsupp.sum, Finset.sum_apply] using hc φ
    exact hU (by
      apply MonoidAlgebra.coeff_injective
      ext q
      simpa [f] using DFunLike.congr_fun h0 q)
  let χ : A.Wax →* (Ql B.p)ˣ := φ.comp (QuotientGroup.mk' U.toSubgroup)
  have hχ : ∀ g ∈ U, χ g = 1 := fun g hg => by
    show φ (g : Q) = 1
    rw [(QuotientGroup.eq_one_iff g).2 hg, map_one]
  obtain ⟨m, hm, hm'⟩ : ∃ m, 0 < m ∧ ∀ q : Q, q ^ m = 1 :=
    ⟨Monoid.exponent Q, Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite, Monoid.pow_exponent_eq_one⟩
  refine ⟨χ, isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, MonoidHom.ext fun g => ?_⟩,
    (ArtinSoluble.Iwasawa.evalLevel f χ U hχ).comp (ArtinSoluble.Iwasawa.proj U).toRingHom, ⟨fun a => ?_, fun g => ?_⟩, ?_⟩
  · rw [MonoidHom.pow_apply, MonoidHom.comp_apply, ← map_pow, QuotientGroup.mk'_apply, hm', map_one]; rfl
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U (algebraMap c.O _ a)) = (a : Ql B.p)
    rw [ArtinSoluble.Iwasawa.proj_algebraMap, ArtinSoluble.Iwasawa.evalLevel_single]; simp [f]
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U (ArtinSoluble.Iwasawa.of c.O g)) = _
    rw [ArtinSoluble.Iwasawa.proj_of, ArtinSoluble.Iwasawa.evalLevel_single, map_one, one_mul]
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ x ≠ 0
    refine fun he => hφ (Eq.trans ?_ he)
    have : x = x.coeff.sum fun q a => MonoidAlgebra.single q a := (MonoidAlgebra.sum_coeff_single x).symm
    conv_rhs => rw [this]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl

theorem eq_of_forall_evaluation_eq {x y : A.AxisIwasawaAlgebra c} (h : ∀ η : A.Wax →* (Ql B.p)ˣ, IsOfFinOrder η → ∀ e, A.EvI η e → e x = e y) :
    x = y := by
  by_contra hne
  obtain ⟨η, hη, e, he, hne'⟩ := exists_evaluation_ne_zero (x - y) (sub_ne_zero.2 hne)
  exact hne' (by rw [map_sub, h η hη e he, sub_self])

end ArtinGaloisProofs.F10_one
