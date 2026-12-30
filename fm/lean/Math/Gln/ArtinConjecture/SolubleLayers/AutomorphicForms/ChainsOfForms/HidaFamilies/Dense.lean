import Gln.ArtinConjecture.GaloisFields.Statements.HidaSlices.HidaFactors
import Gln.ArtinConjecture.GaloisFields.LocalFields.CoefficientRings.Main
import Gln.ArtinConjecture.GaloisFields.Families.IwasawaAlgebra.Main
import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryFamilies.Density
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
noncomputable section
namespace ArtinSoluble.X.ZV.Hida
open NumberField Filter ArtinGalois.Fam
open DworkFamily.St (Ql)
open ArtinGalois.ZW (Reached)
open scoped TensorProduct
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {b : ArtinGalois.Fam.FiniteOrderDiamondBase D c}

namespace FiniteOrderPointsDense₃
open Function Polynomial

theorem key {A K L G : Type} [CommRing A] [Field K] [IsAlgClosed K] [CharZero K] [Field L]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    (f : A →+* L) (hf : Function.Injective f) (ι : K →+* L) (h : ArtinSoluble.Iwasawa A G) (hh : h ≠ 0) :
    ∃ (U : OpenSubgroup G) (χ : G →* Lˣ) (hχ : _), ArtinSoluble.Iwasawa.evalLevel f χ U hχ (ArtinSoluble.Iwasawa.proj U h) ≠ 0 := by
  classical
  obtain ⟨U, hU⟩ : ∃ U : OpenSubgroup G, ArtinSoluble.Iwasawa.proj U h ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hh (ArtinSoluble.Iwasawa.ext fun U => by rw [hc U, map_zero])
  set Q := G ⧸ U.toSubgroup
  have : Finite Q := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen'
  have : NeZero (Monoid.exponent Q) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : NeZero ((Monoid.exponent Q : ℕ) : K) := NeZero.charZero
  let D := Q →* Kˣ
  let v : Q → (D →* L) := fun q => (ι.toMonoidHom.comp (Units.coeHom K)).comp (MonoidHom.eval q)
  have hv : Function.Injective v := by
    intro q r hqr
    by_contra hne
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Q K
      (a := q / r) (by simpa [div_eq_one] using hne)
    refine hφ ?_
    have := ι.injective (DFunLike.congr_fun hqr φ)
    rw [_root_.map_div, div_eq_one]
    exact Units.ext this
  have li := (linearIndependent_monoidHom D L).comp v hv
  set x := ArtinSoluble.Iwasawa.proj U h with hx
  obtain ⟨φ, hφ⟩ : ∃ φ : D, (x.coeff.sum fun q a => f a * v q φ) ≠ 0 := by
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
      refine hf ?_
      simpa using DFunLike.congr_fun h0 q)
  let χ : G →* Lˣ := ((Units.map ι.toMonoidHom).comp φ).comp (QuotientGroup.mk' U.toSubgroup)
  have hχ : ∀ g ∈ U, χ g = 1 := fun g hg => by
    have : (g : Q) = 1 := (QuotientGroup.eq_one_iff g).2 hg
    show Units.map (ι : K →* L) (φ (g : Q)) = 1
    rw [this, map_one, map_one]
  refine ⟨U, χ, hχ, ?_⟩
  · change ArtinSoluble.Iwasawa.evalLevel f χ U hχ x ≠ 0
    refine fun he => hφ (Eq.trans ?_ he)
    have : x = x.coeff.sum fun q a => MonoidAlgebra.single q a := (MonoidAlgebra.sum_coeff_single x).symm
    conv_rhs => rw [this]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun q _ => ?_
    induction q using QuotientGroup.induction_on with
    | _ g => rw [ArtinSoluble.Iwasawa.evalLevel_single]; rfl


theorem normal (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (n) : IsIntegrallyClosed (MvPolynomial (Fin n) A) := by
  induction n with
  | zero => exact .of_equiv (MvPolynomial.isEmptyRingEquiv A _).symm
  | succ n _ => exact .of_equiv (MvPolynomial.finSuccEquiv A n).symm.toRingEquiv

variable {A B S K : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] [Algebra.IsIntegral A B] [CommRing S] [Algebra A S] [Field K] [IsAlgClosed K]

theorem lift (inj : Injective (algebraMap A B)) (f : A →+* K) {z : B} {r} (h : (minpoly A z).eval₂ f r = 0) : ∃ g : B →+* K, g z = r ∧ ∀ a, g (algebraMap A B a) = f a := by
  have := (faithfulSMul_iff_algebraMap_injective A B).2 inj
  let := (AdjoinRoot.lift (algebraMap A B) z (minpoly.aeval A z)).toAlgebra
  have : IsScalarTower A (AdjoinRoot (minpoly A z)) B := .of_algebraMap_eq fun _ => (AdjoinRoot.lift_of (minpoly.aeval A z)).symm
  have : Algebra.IsIntegral (AdjoinRoot (minpoly A z)) B := .tower_top A
  obtain ⟨g, e⟩ := ArtinSoluble.G.exists_extend (R' := B) ((injective_iff_map_eq_zero _).2 (AdjoinRoot.mk_surjective.forall.2 fun P h =>
    AdjoinRoot.mk_eq_zero.2 (minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := A) z) (p := P) h))) (AdjoinRoot.lift f r h)
  exact ⟨g, (congrArg g (AdjoinRoot.lift_root (minpoly.aeval A z))).symm.trans ((e _).trans (AdjoinRoot.lift_root h)),
    fun a => (congrArg g (AdjoinRoot.lift_of (minpoly.aeval A z))).symm.trans ((e _).trans (AdjoinRoot.lift_of h))⟩

variable (K) in
theorem isOpen (inj : Injective (algebraMap A B)) {e : B ⊗[A] S} (he : ¬ IsNilpotent e) :
    ∃ s ≠ 0, ∀ f : S →+* K, f s ≠ 0 → ∃ Y : B ⊗[A] S →+* K, Y e ≠ 0 ∧ ∀ s, Y (1 ⊗ₜ s) = f s := by
  obtain ⟨n, z, s, rfl⟩ := TensorProduct.exists_sum_tmul_eq e
  let := MvPolynomial.algebraMvPolynomial (σ := Fin n) (R := A) (S := B)
  have := normal A n
  let x : MvPolynomial (Fin n) B := ∑ i, .C (z i) * .X i
  let P := (minpoly (MvPolynomial (Fin n) A) x).map (MvPolynomial.eval₂Hom (algebraMap A S) s)
  have mo : P.Monic := (minpoly.monic (Algebra.IsIntegral.isIntegral x)).map _
  have rt : P.eval₂ Algebra.TensorProduct.includeRight.toRingHom (∑ i, z i ⊗ₜ[A] s i) = 0 := by
    have := congrArg (MvPolynomial.eval₂Hom (algebraMap B (B ⊗[A] S)) (1 ⊗ₜ s ·)) (minpoly.aeval (MvPolynomial (Fin n) A) x)
    rw [aeval_def, hom_eval₂, map_zero] at this
    rw [eval₂_map, ← this]
    exact congrArg₂ (eval₂ · · _) (MvPolynomial.ringHom_ext (by simp [Algebra.TensorProduct.tmul_one_eq_one_tmul]) (by simp)) (by simp [x])
  refine ⟨(P - .X ^ P.natDegree).leadingCoeff, fun h => he ⟨P.natDegree, ?_⟩, fun f ne => ?_⟩
  · rwa [sub_eq_zero.1 (leadingCoeff_eq_zero.1 h), eval₂_X_pow] at rt
  obtain ⟨r, m, r0⟩ : ∃ r ∈ (P.map f).roots, r ≠ 0 := by
    by_contra! h
    have e := (IsAlgClosed.splits _).eq_prod_roots_of_monic (mo.map f)
    rw [Multiset.eq_replicate_card.2 h, IsAlgClosed.card_roots_eq_natDegree, mo.natDegree_map] at e
    exact ne (by rw [leadingCoeff, ← coeff_map, Polynomial.map_sub, e]; simp)
  replace m := isRoot_of_mem_roots m
  rw [IsRoot, eval_map, eval₂_map] at m
  obtain ⟨g, rfl, hg⟩ := lift (MvPolynomial.map_injective _ inj) _ m
  let := (f.comp (algebraMap A S)).toAlgebra
  have gx (i) : g (.X i) = f (s i) := by simpa using hg (.X i)
  exact ⟨(Algebra.TensorProduct.productMap (R := A) ⟨g.comp MvPolynomial.C, fun a => show _ = f (algebraMap A S a) by simpa using hg (.C a)⟩ ⟨f, fun _ => rfl⟩).toRingHom,
    by simpa [x, gx] using r0, by simp⟩

variable (K) in
theorem via {B S : Type} [CommRing B] [IsDomain B] [CommRing S] [IsDomain S] {i : A →+* B} {j : A →+* S} (int : i.IsIntegral) (hi : Injective i) (hj : Injective j)
    {e : Via i ⊗[A] Via j} (he : ¬ IsNilpotent e) {h : B} (hh : h ≠ 0) (k : Type) [Field k] [IsAlgClosed k] [Algebra k K] :
    ∃ s ≠ 0, ∀ f : S →+* K, f s ≠ 0 → (∀ a, IsIntegral k (f (j a))) → ∃ (Y : Via i ⊗[A] Via j →+* K) (y : B →+* k),
      Y.comp Algebra.TensorProduct.includeLeftRingHom = (algebraMap k K).comp y ∧ (∀ s, Y (1 ⊗ₜ s) = f s) ∧ (∀ a, algebraMap k K (y (i a)) = f (j a)) ∧ Y e ≠ 0 ∧ y h ≠ 0 := by
  have : IsDomain (Via i) := ‹IsDomain B›
  have : Algebra.IsIntegral A (Via i) := ⟨int⟩
  obtain ⟨s, s0, H⟩ := isOpen K hi he
  obtain ⟨a, a0, dv⟩ : ∃ a ≠ 0, h ∣ i a := letI := i.toAlgebra; (IsIntegral.isAlgebraic (R := A) (int h)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hh)
  refine ⟨_, mul_ne_zero (M₀ := S) s0 ((map_ne_zero_iff j hj).2 a0), fun f ne al => ?_⟩
  replace ne := (f.map_mul _ _).symm.trans_ne ne
  obtain ⟨Y, Ye, hY⟩ := H f (left_ne_zero_of_mul ne)
  let g : B →+* K := (Y.comp (Algebra.TensorProduct.includeLeftRingHom (A := Via i)) :)
  have hg (a) : g (i a) = f (j a) := (congrArg Y (Algebra.TensorProduct.tmul_one_eq_one_tmul a)).trans (hY _)
  have fac {R : Type} [CommRing R] (g : R →+* K) (h : ∀ a, IsIntegral k (g a)) : ∃ y, g = (algebraMap k K).comp y :=
    let E := RingEquiv.ofBijective _ (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := integralClosure k K))
    ⟨E.symm.toRingHom.comp (g.codRestrict _ h), RingHom.ext fun a => (congrArg Subtype.val (E.apply_symm_apply ⟨_, h a⟩)).symm⟩
  obtain ⟨y₀, e₀⟩ := fac (g.comp i) fun a => by rw [RingHom.comp_apply, hg]; exact al a
  obtain ⟨y, ey⟩ := fac g fun z => (int z).elim fun P h => ⟨P.map y₀, h.1.map _, by rw [eval₂_map, ← e₀, ← hom_eval₂, h.2, map_zero]⟩
  rw [ey] at hg
  exact ⟨Y, y, ey, hY, hg, Ye, ne_zero_of_dvd_ne_zero (ne_zero_of_map (f := algebraMap k K) ((hg a).trans_ne (right_ne_zero_of_mul ne))) (_root_.map_dvd y dv)⟩

theorem chars {O O' G k : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Field k] [Algebra k K] [CharZero K]
    (j : O →+* O') (i : O' →+* K) (inj : Injective i) (al : ∀ o, IsIntegral k (i (j o))) {s : Iwasawa O' G} (ne : s ≠ 0) : ∃ f : Iwasawa O' G →+* K, f s ≠ 0 ∧
    (∀ a, IsIntegral k (f (Iwasawa.mapCoeff G j a))) ∧ (∀ o, f (algebraMap _ _ o) = i o) ∧ ∃ n, 0 < n ∧ ∀ g, f (Iwasawa.of O' g) ^ n = 1 := by
  obtain ⟨U, χ, hχ, n⟩ := key i inj (.id K) s ne
  have pos : 0 < U.toSubgroup.index := Nat.card_pos
  have pw (g) : (χ g).1 ^ U.toSubgroup.index = 1 := by rw [← Units.val_pow_eq_pow_val, ← map_pow, hχ _ (U.toSubgroup.pow_index_mem g)]; rfl
  refine ⟨(Iwasawa.evalLevel i χ U hχ).comp (Iwasawa.proj U).toRingHom, n, fun a => ?_, by simp [Iwasawa.evalLevel], _, pos, by simpa using pw⟩
  change IsIntegral k (Iwasawa.evalLevel i χ U hχ (MonoidAlgebra.mapRingHom _ j (Iwasawa.proj U a)))
  induction Iwasawa.proj U a using MonoidAlgebra.induction_linear with
  | zero => simpa only [map_zero] using isIntegral_zero
  | add a b x y => simpa only [map_add] using x.add y
  | single g a =>
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
    rw [MonoidAlgebra.mapRingHom_single, Iwasawa.evalLevel_single]
    exact (al a).mul (.of_pow pos (pw g ▸ isIntegral_one))

open IsLocalRing in
theorem rings' {p m : ℕ} [Fact p.Prime] {O O' G : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [IsMulTorsionFree G] (E : G ≃ₜ* Multiplicative (Fin m → ℤ_[p]))
    (j : O →+* O') (i : O →+* Ql p) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : IsAdicComplete (maximalIdeal O) O) (_ : IsDomain O') (_ : IsDiscreteValuationRing O')
    (_ : IsAdicComplete (maximalIdeal O') O') (u : ∀ o, IsUnit o ↔ ‖i o‖ = 1) (mx : (maximalIdeal O).map j = maximalIdeal O') :
    CompactSpace G ∧ IsDomain (Iwasawa O G) ∧ IsIntegrallyClosed (Iwasawa O G) ∧ IsDomain (Iwasawa O' G) := by
  have m : (p : O) ∈ maximalIdeal _ := fun h => (Padic.norm_p_lt_one (p := p)).ne (by rw [← PadicAlgCl.norm_extends, map_natCast, ← (u _).1 h, map_natCast])
  have : PComplete p O := .of_mem _ m
  have : PComplete p O' := .of_mem (maximalIdeal _) (map_natCast j _ ▸ mx.le (Ideal.mem_map_of_mem _ m))
  have : IsFiniteZpModule p G := .of_equiv E
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

set_option maxHeartbeats 1600000 in
theorem rings : CompactSpace (WeightGroup D) ∧ IsDomain (Iwasawa b.c'.O (WeightGroup D)) ∧ IsIntegrallyClosed (Iwasawa b.c'.O (WeightGroup D)) ∧ IsDomain (Iwasawa b.c'.Br (WeightGroup D)) :=
  have a := (coefficientRingProperties_holds J b.c').1
  have r := a.2.2.2.2.2.1
  rings' (@weightRingImplication_holds ⟨by intros; exact True⟩ coefficientRingProperties_holds J D c).1.choose_spec.some (integersToCompletedUnramified b.c') (Subring.subtype _) a.1 a.2.1 a.2.2.1 r.1 r.2.1 r.2.2.1 a.2.2.2.2.1 r.2.2.2.1

theorem main {O O' G k : Type} [CommRing O] [CommRing O'] [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [Field k] [IsAlgClosed k] [Algebra k K] [CharZero K]
    (r : CompactSpace G ∧ IsDomain (Iwasawa O G) ∧ IsIntegrallyClosed (Iwasawa O G) ∧ IsDomain (Iwasawa O' G)) (j : O →+* O') (u : O →+* k) (u' : O' →+* K)
    (hu : Injective u) (hu' : Injective u') (cm : ∀ o, u' (j o) = algebraMap k K (u o)) (i : Iwasawa O G →+* B) (int : i.IsIntegral) (hi : Injective i)
    (e : Via i ⊗[Iwasawa O G] Via (Iwasawa.mapCoeff G j)) (he : ¬ IsNilpotent e) {h : B} (hh : h ≠ 0) :
    ∃ (Y : Via i ⊗[Iwasawa O G] Via (Iwasawa.mapCoeff G j) →+* K) (y : B →+* k), Y.comp Algebra.TensorProduct.includeLeftRingHom = (algebraMap k K).comp y ∧
      (∀ o, Y ((Algebra.TensorProduct.includeRight (R := Iwasawa O G) (A := Via i) (B := Via (Iwasawa.mapCoeff G j))).toRingHom (algebraMap O' (Iwasawa O' G) o)) = u' o) ∧ (∀ o, y (i (algebraMap O _ o)) = u o) ∧
      (∃ n, 0 < n ∧ ∀ g, y (i (Iwasawa.of O g)) ^ n = 1) ∧ Y e ≠ 0 ∧ y h ≠ 0 := by
  obtain ⟨_, _, _, _⟩ := r
  obtain ⟨s, s0, H⟩ := via K int hi (Iwasawa.mapCoeff_injective (f := j) fun _ _ e => hu ((algebraMap k K).injective (by rw [← cm, e, cm]))) he hh k
  obtain ⟨f, ne, al, co, n, pos, pw⟩ := chars (k := k) j u' hu' (fun o => cm o ▸ isIntegral_algebraMap) s0
  obtain ⟨Y, y, ey, hY, hy, ne⟩ := H f ne al
  refine ⟨Y, y, ey, fun o => (hY _).trans (co o), fun o => ?_, ⟨n, pos, fun g => ?_⟩, ne⟩ <;> apply (algebraMap k K).injective
  · rw [hy, Iwasawa.mapCoeff_algebraMap, co, cm]
  · rw [map_pow, hy, Iwasawa.mapCoeff_of, pw, map_one]

theorem bar {Z : Type} [CommRing Z] [IsDomain Z] {A : Type} [CommRing A] [Algebra A Z] (_ : Module.Finite A Z) (inj : Injective (algebraMap A Z)) :
    let i := (algebraMap Z (integralClosure Z (FractionRing Z))).comp (algebraMap A Z); i.IsIntegral ∧ Injective i :=
  ⟨.trans _ _ (algebraMap_isIntegral_iff.2 inferInstance) (algebraMap_isIntegral_iff.2 inferInstance),
    fun _ _ e => inj (IsFractionRing.injective Z (FractionRing Z) (congrArg Subtype.val e))⟩

end FiniteOrderPointsDense₃

set_option maxHeartbeats 1600000 in
theorem dense {T : Type} [CommRing T] (Z : ArtinGalois.Fam.Over b T) {e : Z.ext (integersToCompletedUnramified b.c')} (he : ¬ IsNilpotent e) {h : Z.bar}
    (hh : h ≠ 0) : ∃ (Y : Z.ext (integersToCompletedUnramified b.c') →+* ℂ_[J.p]) (y : Z.bar →+* Ql J.p),
      Y.comp (Z.eL _) = (algebraMap (Ql J.p) ℂ_[J.p]).comp y ∧ (∀ o : b.c'.Br, Y (Z.eR _ (algebraMap b.c'.Br _ o)) = o.1) ∧
      (∀ o : b.c'.O, y (Z.bB (algebraMap b.c'.O _ o)) = o) ∧
      (∃ k, 0 < k ∧ ∀ g : WeightGroup D, y (Z.bB (ArtinSoluble.Iwasawa.of b.c'.O g)) ^ k = 1) ∧ Y e ≠ 0 ∧ y h ≠ 0 :=
  (FiniteOrderPointsDense₃.main (K := ℂ_[J.p]) (k := Ql J.p) (FiniteOrderPointsDense₃.rings (b := b)) (integersToCompletedUnramified b.c') (Subring.subtype _) (Subring.subtype _) Subtype.val_injective Subtype.val_injective (fun _ => rfl)
    Z.bB (FiniteOrderPointsDense₃.bar Z.fin Z.inj).1 (FiniteOrderPointsDense₃.bar Z.fin Z.inj).2 :) e he hh

end ArtinSoluble.X.ZV.Hida
