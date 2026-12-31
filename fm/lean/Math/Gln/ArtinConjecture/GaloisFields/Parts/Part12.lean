import Gln.ArtinConjecture.GaloisFields.Statements.Families.GoodPointImplications
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.LimitBase
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.OccurrenceFieldMaps
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.IntegralityCongruence
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.HeckePolynomial
import Gln.ArtinConjecture.GaloisFields.Families.InvariantFamily.InvariantCuspForm
set_option autoImplicit false
open Filter Topology NumberField
open scoped Classical nonZeroDivisors
noncomputable section
namespace ArtinGaloisProofs.f2_22
open ArtinGalois.Fam
open DworkFamily.St (Ql Qb Zb Gal)

variable {B : Base} {D : Datum B} {c : Coef B} {H : Type}

set_option maxHeartbeats 800000 in
theorem occ_point_of_occ_generic (C : Cx D c H) (hP : OccurringPointsClosed) (hC : C.FamilyComplexHypotheses) (Z : Cmp D c) {i : ℕ}
    (h : C.OccursInDegree i ((algebraMap Z.A (FractionRing Z.A)).comp Z.π)) {L : Type} [Field L] (x : Z.A →+* L) :
    C.OccursInDegree i (x.comp Z.π) := by
  let P : PrimeSpectrum (bT D c) := ⟨RingHom.ker Z.π, RingHom.ker_isPrime _⟩
  let q : PrimeSpectrum (bT D c) := ⟨RingHom.ker (x.comp Z.π), RingHom.ker_isPrime _⟩
  haveI i1 : (RingHom.ker Z.π).IsPrime := RingHom.ker_isPrime _
  haveI i2 : P.asIdeal.IsPrime := i1
  haveI i3 : q.asIdeal.IsPrime := RingHom.ker_isPrime _
  let k : Z.A →+* P.asIdeal.ResidueField := RingHom.liftOfSurjective Z.π Z.surj
    ⟨algebraMap (bT D c) P.asIdeal.ResidueField, fun t ht => Ideal.algebraMap_residueField_eq_zero.2 ht⟩
  have hk : ∀ t, k (Z.π t) = algebraMap (bT D c) P.asIdeal.ResidueField t := fun t =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ t
  have hinj : Function.Injective k := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨t, rfl⟩ := Z.surj a
    rw [hk] at ha
    exact Ideal.algebraMap_residueField_eq_zero.1 ha
  have h1 : C.OccursInDegree i (algebraMap (bT D c) P.asIdeal.ResidueField) := by
    have e := occ_comp_of_occ C (IsFractionRing.lift (A := Z.A) (K := FractionRing Z.A) hinj) _ h
    refine Eq.subst (motive := fun z => C.OccursInDegree i z) (RingHom.ext fun t => ?_) e
    rw [RingHom.comp_apply, RingHom.comp_apply, IsFractionRing.lift_algebraMap hinj, hk]
  have h2 : C.OccursInDegree i (algebraMap (bT D c) q.asIdeal.ResidueField) :=
    ((PrimeSpectrum.le_iff_specializes P q).1 fun t ht => by
      simp only [P, q, RingHom.mem_ker, RingHom.comp_apply] at ht ⊢
      rw [ht, map_zero]).mem_closed (hP B D c H C hC i) h1
  have hu : q.asIdeal.primeCompl ≤ (IsUnit.submonoid L).comap (x.comp Z.π) := fun t ht => isUnit_iff_ne_zero.2 ht
  have e := occ_comp_of_occ C (Ideal.ResidueField.lift (I := q.asIdeal) (x.comp Z.π) le_rfl hu) _ h2
  exact Eq.subst (motive := fun z => C.OccursInDegree i z) (RingHom.ext fun t => Ideal.ResidueField.lift_algebraMap q.asIdeal (x.comp Z.π) le_rfl hu t) e

theorem exists_hom (n : ℕ) {R : Type} [CommRing R] (g : LevelWeightDiamondAlgebra D c n →+* R) (v : RamanujanSelberg.Pl D.K → ℕ → R) (vI : RamanujanSelberg.Pl D.K → R)
    (hv : ∀ w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w → v w D.N * vI w = 1) :
    ∃ f : AbstractLevelHeckeAlgebra D c n →+* R, f.comp (algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)) = g ∧
      ∀ (w : PlaceOutsideLevel D n) (j : ℕ), 0 < j → j ≤ D.N → f (T D c n w j) = v w.1 j := by
  let e : MvPolynomial (Gen D n) (LevelWeightDiamondAlgebra D c n) →+* R :=
    MvPolynomial.eval₂Hom g (Sum.elim (fun p => v p.1.1 (p.2.val + 1)) fun w => vI w.1)
  have hN : 0 < D.N := by have : D.N = 2 * B.b + 1 := B.hp; omega
  have he : heckeRelationIdeal D c n ≤ RingHom.ker e := by
    rw [Ideal.span_le]
    rintro _ ⟨w, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, e, map_sub, map_mul, map_one, MvPolynomial.eval₂Hom_X', Sum.elim_inl,
      Sum.elim_inr, lastIndex₂]
    rw [Nat.sub_add_cancel hN, hv _ w.2, sub_self]
  have he' : ∀ a ∈ heckeRelationIdeal D c n, e a = 0 := fun a ha => he ha
  refine ⟨Ideal.Quotient.lift (heckeRelationIdeal D c n) e he', RingHom.ext fun a => ?_, fun w j h0 h1 => ?_⟩
  · exact (Ideal.Quotient.lift_mk (heckeRelationIdeal D c n) e he').trans (MvPolynomial.eval₂Hom_C _ _ a)
  · rw [T, dif_pos (And.intro h0 h1)]
    refine (Ideal.Quotient.lift_mk (heckeRelationIdeal D c n) e he').trans ((MvPolynomial.eval₂Hom_X' _ _ _).trans ?_)
    simp [Nat.sub_add_cancel h0]

theorem exists_f0 (Z : Cmp D c) {χ : Arith D} (hδ : χ.δ = 1) {φ : RamanujanSelberg.G D.K D.N → ℂ} (x : Z.A →+* Ql B.p)
    (h : LimOf χ (x.comp Z.π) fun _ => φ) :
    ∃ f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p, EvF 0 χ φ f ∧ ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N →
      f (T D c 0 w j) = x (Z.π (heckeOperatorFamily w.1 j)) := by
  obtain ⟨fn, hfn, hl⟩ := h
  obtain ⟨n, -, hn⟩ := hfn.exists
  obtain ⟨g, h1, h2⟩ := exists_lift (M := DiamondGroupModPow D 0) ((fn n).comp ((algebraMap (LevelWeightDiamondAlgebra D c n) (AbstractLevelHeckeAlgebra D c n)).comp
    (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c n))))
  have hE : EvS χ 0 (show LevelWeightDiamondAlgebra D c 0 →+* Ql B.p from g) := by
    refine ⟨?_, fun d => (h2 d).trans (by rw [hδ]; simp)⟩
    have := hn.1.1
    rw [RingHom.comp_assoc, ← h1] at this
    exact this
  have hs0 : ∀ w : PlaceOutsideLevel D 0, ¬ D.LiesAbovePlaceSet₂ (↑D.S0) w.1 := fun w ⟨v, hv, ho⟩ => w.2 ⟨v, Or.inl hv, ho⟩
  obtain ⟨f, hf1, hf2⟩ := exists_hom 0 (show LevelWeightDiamondAlgebra D c 0 →+* Ql B.p from g) (fun w j => x (Z.π (heckeOperatorFamily w j)))
    (fun w => x (Z.π (centralHeckeOperatorInv D c w))) (fun w hw => by
      rw [← map_mul, pi_sysT_mul_centralHeckeOperatorInv Z (fun ⟨v, hv, ho⟩ => hw ⟨v, Or.inl hv, ho⟩), map_one])
  refine ⟨f, ⟨by rw [hf1]; exact hE, fun w j a h0 h1' ha => ?_⟩, hf2⟩
  rw [hf2 w j h0 h1']
  refine tendsto_nhds_unique (hl (heckeOperatorFamily w.1 j)) (Tendsto.congr' ?_ tendsto_const_nhds)
  filter_upwards [hfn, hyperfilter_le_cofinite (ev_good (hs0 w))] with m hm hw
  exact (((congrArg (fn m) (dif_pos hw)).trans (hm.2.2 ⟨w.1, hw⟩ j a h0 h1' ha))).symm

theorem exists_fs {χ : Arith D} (hδ : χ.δ = 1) {φ : RamanujanSelberg.G D.K D.N → ℂ} {fS : WeightDiamondIwasawaAlgebra D c →+* Ql B.p} (hS : EvSr χ fS)
    {f : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (hf : EvF 0 χ φ f) : ∃ fs : ∀ n, AbstractLevelHeckeAlgebra D c n →+* Ql B.p, ∀ n, EvF n χ φ (fs n) := by
  have hN : 0 < D.N := by have : D.N = 2 * B.b + 1 := B.hp; omega
  choose g hg using fun n => exists_evS (c := c) hδ hS n
  have hv : ∀ n w, ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w →
      f ((heckeOperatorFamily (c := c) w D.N).at 0) * f (AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator 0 w)) = 1 := fun n w hw => by
    rw [← map_mul, mk_XI 0 (gn0 fun ⟨v, hv, ho⟩ => hw ⟨v, Or.inl hv, ho⟩), map_one]
  choose fs h1 h2 using fun n => exists_hom n (g n) (fun w j => f ((heckeOperatorFamily (c := c) w j).at 0))
    (fun w => f (AbstractLevelHeckeAlgebra.mk D c (InverseCentralHeckeGenerator 0 w))) (hv n)
  refine ⟨fs, fun n => ⟨by rw [h1 n]; exact hg n, fun w i a h0 h1' ha => ?_⟩⟩
  rw [h2 n w i h0 h1']
  have hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ 0) w.1 := gn0 fun ⟨v, hv, ho⟩ => w.2 ⟨v, Or.inl hv, ho⟩
  exact (congrArg f (dif_pos hw)).trans (hf.2 ⟨w.1, hw⟩ i a h0 h1' ha)

theorem isOld_of_congruent (C : Cx D c H) (hC : C.FamilyComplexHypotheses) (Z : Cmp D c) (x x0 : Z.A →+* Ql B.p)
    (hc : ∀ a, ‖x a - x0 a‖ < 1) {χ χ0 : Arith D} {φ φ0 : RamanujanSelberg.G D.K D.N → ℂ} (hμ : IsOfFinOrder χ.μ)
    (hμ0 : IsOfFinOrder χ0.μ) (h : IsForm 0 χ φ) (hs : ArtinGalois.Aut.Sph φ) (h0 : IsOld χ0 φ0) (hs0 : ArtinGalois.Aut.Sph φ0)
    {f f0 : AbstractLevelHeckeAlgebra D c 0 →+* Ql B.p} (hf : EvF 0 χ φ f) (hf0 : EvF 0 χ0 φ0 f0) {E0 : Set (RamanujanSelberg.Pl D.K)} (hE : E0.Finite)
    (he : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), w.1 ∉ E0 → f (T D c 0 w j) = x (Z.π (heckeOperatorFamily w.1 j)))
    (he0 : ∀ (w : PlaceOutsideLevel D 0) (j : ℕ), 0 < j → j ≤ D.N → f0 (T D c 0 w j) = x0 (Z.π (heckeOperatorFamily w.1 j))) : IsOld χ φ := by
  rw [hC.old χ φ f hμ h hs hf]
  have hE' : ∀ᶠ n in (Filter.hyperfilter ℕ : Filter ℕ), ∀ w ∈ E0, ¬ D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w :=
    (eventually_all_finite hE).2 fun w _ => hyperfilter_le_cofinite rn_finite.compl_mem_cofinite
  filter_upwards [hE', (hC.old χ0 φ0 f0 hμ0 h0.1 hs0 hf0).1 h0] with n hn hn0
  intro w hw k
  have hk := hn0 w hw k
  rw [hn_map_eq_sys Z x f w fun j _ _ => he w j fun hwE => hn w.1 hwE hw]
  rw [hn_map_eq_sys Z x0 f0 w (he0 w)] at hk
  simp only [Cmp.sys, Polynomial.coeff_map] at hk ⊢
  refine lt_of_le_of_lt ?_ (max_lt (hc (((LimitHeckePolynomial₂ D c fun _ => w.1).map Z.π).coeff k)) hk)
  refine le_trans ?_ (IsUltrametricDist.norm_add_le_max _ _)
  simp only [Cmp.H]
  rw [sub_add_sub_cancel]

end ArtinGaloisProofs.f2_22
