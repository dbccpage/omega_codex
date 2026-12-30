import Mathlib
import Gln.AlgebraicGeometry.Resolution.Blowup.AffineBlowup
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupBasic
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupCartier
import Gln.AlgebraicGeometry.Resolution.Blowup.BlowupUnique
import Gln.AlgebraicGeometry.Resolution.Blowup.ReesGrading
import Gln.AlgebraicGeometry.Resolution.Statement

open CategoryTheory AlgebraicGeometry TopologicalSpace

noncomputable section

namespace Hironaka

universe u

section CongrRing

variable {B A : Type u} [CommRing B] [CommRing A]

def congrSet (f g : B →+* A) (J : Ideal A) : Set B := {b | f b - g b ∈ J}

theorem mem_congrSet_iff (f g : B →+* A) (J : Ideal A) (b : B) :
    b ∈ congrSet f g J ↔ f b - g b ∈ J := Iff.rfl

private theorem congrSet_one_mem (f g : B →+* A) (J : Ideal A) :
    (1 : B) ∈ congrSet f g J := by
  show f 1 - g 1 ∈ J
  rw [map_one, map_one, sub_self]
  exact J.zero_mem

private theorem congrSet_zero_mem (f g : B →+* A) (J : Ideal A) :
    (0 : B) ∈ congrSet f g J := by
  show f 0 - g 0 ∈ J
  rw [map_zero, map_zero, sub_self]
  exact J.zero_mem

private theorem congrSet_add_mem (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ congrSet f g J) (hy : y ∈ congrSet f g J) : x + y ∈ congrSet f g J := by
  show f (x + y) - g (x + y) ∈ J
  rw [map_add, map_add]
  have hrw : f x + f y - (g x + g y) = (f x - g x) + (f y - g y) := by ring
  rw [hrw]
  exact J.add_mem hx hy

private theorem congrSet_neg_mem (f g : B →+* A) (J : Ideal A) {x : B}
    (hx : x ∈ congrSet f g J) : -x ∈ congrSet f g J := by
  show f (-x) - g (-x) ∈ J
  rw [map_neg, map_neg]
  have hrw : -f x - -g x = -(f x - g x) := by ring
  rw [hrw]
  exact J.neg_mem hx

private theorem congrSet_mul_mem (f g : B →+* A) (J : Ideal A) {x y : B}
    (hx : x ∈ congrSet f g J) (hy : y ∈ congrSet f g J) : x * y ∈ congrSet f g J := by
  show f (x * y) - g (x * y) ∈ J
  rw [map_mul, map_mul]
  have hrw : f x * f y - g x * g y = f x * (f y - g y) + (f x - g x) * g y := by ring
  rw [hrw]
  exact J.add_mem (J.mul_mem_left _ hy) (J.mul_mem_right _ hx)

def congrSubring (f g : B →+* A) (J : Ideal A) : Subring B where
  carrier := congrSet f g J
  one_mem' := congrSet_one_mem f g J
  zero_mem' := congrSet_zero_mem f g J
  add_mem' := congrSet_add_mem f g J
  neg_mem' := congrSet_neg_mem f g J
  mul_mem' := congrSet_mul_mem f g J

theorem sub_mem_of_closure_eq_top (f g : B →+* A) (J : Ideal A) (S : Set B)
    (hS : Subring.closure S = ⊤) (hmem : ∀ b ∈ S, f b - g b ∈ J) (b : B) :
    f b - g b ∈ J := by
  have hsub : Subring.closure S ≤ congrSubring f g J :=
    Subring.closure_le.mpr (fun x hx => hmem x hx)
  rw [hS] at hsub
  exact hsub (Subring.mem_top b)

end CongrRing

private theorem eq_mul_pow_zero {M : Type u} [CommRing M] (x c : M) : x = x * c ^ 0 := by ring

private theorem mul_add_mul_eq_add_mul {M : Type u} [CommRing M] (x y c : M) :
    x * c + y * c = (x + y) * c := by ring

private theorem self_sub_self_eq_zero {M : Type u} [CommRing M] (x : M) : x - x = 0 := by ring

private theorem localization_mk_eq_mk_one {M : Type u} [CommMonoid M] {S : Submonoid M}
    (x y d : M) (hd : d ∈ S) (h : x = d * y) :
    Localization.mk x ⟨d, hd⟩ = Localization.mk y (1 : ↥S) := by
  rw [Localization.mk_eq_mk_iff]
  refine Localization.r_of_eq ?_
  simp [h]

section ChartRing

variable {R : Type u} [CommRing R]

private theorem val_chartRingHom (I : Ideal R) (a : I) (t : R) :
    HomogeneousLocalization.val (chartRingHom I a t)
      = Localization.mk (↑(reesDegZeroEquiv I t) : ↥(reesAlgebra I))
          (1 : ↥(Submonoid.powers (reesGen I a))) := by
  rw [chartRingHom_apply]
  rfl

private theorem exists_pow_mul_eq (I : Ideal R) (a : I)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :
    ∃ (n : ℕ) (r : R), r ∈ I ^ n ∧
      z * chartRingHom I a (a : R) ^ n = chartRingHom I a r := by
  obtain ⟨m, hm⟩ := HomogeneousLocalization.den_mem z
  have hden : HomogeneousLocalization.den z = reesGen I a ^ m := hm.symm
  have hdencoe : ((HomogeneousLocalization.den z : ↥(reesAlgebra I)) : Polynomial R)
      = Polynomial.monomial m ((a : R) ^ m) := by
    rw [hden, SubmonoidClass.coe_pow, reesGen_coe, Polynomial.monomial_pow, one_mul]
  have hpow : (chartRingHom I a) ((a : R) ^ m) = (chartRingHom I a) (a : R) ^ m :=
    map_pow (chartRingHom I a) (a : R) m
  by_cases hdeg : HomogeneousLocalization.deg z = m
  · have hnum : HomogeneousLocalization.num z ∈ reesGrading I m := by
      rw [← hdeg]
      exact HomogeneousLocalization.num_mem_deg z
    obtain ⟨s, hs, hseq⟩ :=
      (mem_reesGrading_iff_monomial I m (HomogeneousLocalization.num z)).mp hnum
    refine ⟨m, s, hs, ?_⟩
    have key : (HomogeneousLocalization.num z)
          * (↑(reesDegZeroEquiv I ((a : R) ^ m)) : ↥(reesAlgebra I))
        = (HomogeneousLocalization.den z) * (↑(reesDegZeroEquiv I s) : ↥(reesAlgebra I)) := by
      apply Subtype.ext
      simp only [MulMemClass.coe_mul, hseq, hdencoe, reesDegZeroEquiv_coe_coe]
      rw [mul_comm (Polynomial.monomial m s) (Polynomial.C ((a : R) ^ m)),
        Polynomial.C_mul_monomial,
        mul_comm (Polynomial.monomial m ((a : R) ^ m)) (Polynomial.C s),
        Polynomial.C_mul_monomial, mul_comm ((a : R) ^ m) s]
    rw [← hpow]
    apply HomogeneousLocalization.val_injective (Submonoid.powers (reesGen I a))
    rw [HomogeneousLocalization.val_mul, val_chartRingHom, val_chartRingHom,
      HomogeneousLocalization.eq_num_div_den z, Localization.mk_mul, mul_one]
    exact localization_mk_eq_mk_one _ _ _ _ key
  · have hzero : (a : R) ^ m = 0 := by
      have h1 := (mem_reesGrading_iff_coeff I (HomogeneousLocalization.deg z)
        (HomogeneousLocalization.den z)).mp (HomogeneousLocalization.den_mem_deg z) m
        (fun h => hdeg h.symm)
      rw [hdencoe] at h1
      simpa using h1
    refine ⟨m, 0, Ideal.zero_mem _, ?_⟩
    rw [← hpow, hzero, map_zero]
    exact mul_zero z

private theorem exists_mem_closure (I : Ideal R) (a : I) (n : ℕ) :
    ∀ r ∈ I ^ n, ∃ w ∈ Subring.closure
        (Set.range ⇑(chartRingHom I a) ∪ Set.range (chartFrac I a)),
      chartRingHom I a r = w * chartRingHom I a (a : R) ^ n := by
  induction n with
  | zero =>
    intro r _
    refine ⟨chartRingHom I a r, Subring.subset_closure (Or.inl ⟨r, rfl⟩), ?_⟩
    exact eq_mul_pow_zero (M := HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _ _
  | succ n ih =>
    intro r hr
    rw [pow_succ] at hr
    refine Submodule.mul_induction_on hr ?_ ?_
    · intro s hs b hb
      obtain ⟨w, hw, hweq⟩ := ih s hs
      have hbb : chartRingHom I a b
          = chartFrac I a ⟨b, hb⟩ * chartRingHom I a (a : R) :=
        chartRingHom_coe_eq_chartFrac_mul I a ⟨b, hb⟩
      refine ⟨w * chartFrac I a ⟨b, hb⟩,
        Subring.mul_mem _ hw (Subring.subset_closure (Or.inr ⟨⟨b, hb⟩, rfl⟩)), ?_⟩
      rw [map_mul, hweq, hbb]
      ring
    · rintro x y ⟨wx, hwx, hx⟩ ⟨wy, hwy, hy⟩
      refine ⟨wx + wy, Subring.add_mem _ hwx hwy, ?_⟩
      rw [map_add, hx, hy]
      exact mul_add_mul_eq_add_mul wx wy _

theorem chartRing_closure_eq_top (I : Ideal R) (a : I) :
    Subring.closure
        (Set.range ⇑(chartRingHom I a) ∪ Set.range (chartFrac I a)) = ⊤ := by
  rw [Subring.eq_top_iff']
  intro z
  obtain ⟨n, r, hr, hz⟩ := exists_pow_mul_eq I a z
  obtain ⟨w, hw, hweq⟩ := exists_mem_closure I a n r hr
  have e1 : (z - w) * chartRingHom I a (a : R) ^ n
      = z * chartRingHom I a (a : R) ^ n - w * chartRingHom I a (a : R) ^ n :=
    sub_mul z w _
  have h0 : (z - w) * chartRingHom I a (a : R) ^ n = 0 := by
    rw [e1, hz, ← hweq]
    exact self_sub_self_eq_zero
      (M := HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) _
  have hnzd : chartRingHom I a (a : R) ^ n
      ∈ nonZeroDivisors (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :=
    pow_mem (chartRingHom_mem_nonZeroDivisors I a) n
  have hzw : z - w = 0 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hzeq : z = w := sub_eq_zero.mp hzw
  rw [hzeq]
  exact hw

theorem chartFrac_sub_mem_of_congr {A : Type u} [CommRing A] (I : Ideal R) (a : I)
    (φ φ' : HomogeneousLocalization.Away (reesGrading I) (reesGen I a) →+* A)
    (σ σ' : R →+* A) (𝔟 : Ideal A)
    (hφ : ∀ r : R, φ (chartRingHom I a r) = σ r)
    (hφ' : ∀ r : R, φ' (chartRingHom I a r) = σ' r)
    (hcongr : ∀ r : R, σ r - σ' r ∈ Ideal.span {σ (a : R)} * 𝔟)
    (hnzd : σ (a : R) ∈ nonZeroDivisors A)
    (u : A) (hu : σ' (a : R) = u * σ (a : R)) (b : I) :
    φ (chartFrac I a b) - φ' (chartFrac I a b) ∈ 𝔟 := by
  obtain ⟨c, hc, hcEq⟩ := Ideal.mem_span_singleton_mul.mp (hcongr (a : R))
  obtain ⟨d, hd, hdEq⟩ := Ideal.mem_span_singleton_mul.mp (hcongr (b : R))
  have hone : (1 : A) - u ∈ 𝔟 := by
    have h1 : σ (a : R) - σ' (a : R) = σ (a : R) * c := hcEq.symm
    rw [hu] at h1
    have h0 : ((1 : A) - u - c) * σ (a : R) = 0 := by linear_combination h1
    have h2 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
    have h3 : (1 : A) - u = c := by linear_combination h2
    rw [h3]
    exact hc
  have hb1 : σ (b : R) = φ (chartFrac I a b) * σ (a : R) := by
    rw [← hφ (b : R), ← hφ (a : R), ← map_mul, chartRingHom_coe_eq_chartFrac_mul I a b]
  have hb2 : σ' (b : R) = φ' (chartFrac I a b) * σ' (a : R) := by
    rw [← hφ' (b : R), ← hφ' (a : R), ← map_mul, chartRingHom_coe_eq_chartFrac_mul I a b]
  have h2 : σ (b : R) - σ' (b : R) = σ (a : R) * d := hdEq.symm
  rw [hb1, hb2, hu] at h2
  have h0 : (φ (chartFrac I a b) - u * φ' (chartFrac I a b) - d) * σ (a : R) = 0 := by
    linear_combination h2
  have h3 := (mem_nonZeroDivisors_iff.mp hnzd).2 _ h0
  have hfin : φ (chartFrac I a b) - φ' (chartFrac I a b)
      = d - (1 - u) * φ' (chartFrac I a b) := by linear_combination h3
  rw [hfin]
  exact 𝔟.sub_mem hd (𝔟.mul_mem_right _ hone)

end ChartRing

section Geometry

variable {R : Type u} [CommRing R]

private theorem specSectionHom_comp {A : Type u} [CommRing A] {Z W : Scheme.{u}} (p : Z ⟶ W)
    (ρ : W ⟶ Spec (CommRingCat.of A)) (V : W.Opens) (V' : Z.Opens)
    (hle : V' ≤ (Opens.map p.base).obj V) (r : A) :
    specSectionHom (p ≫ ρ) V' r
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V V' hle)) (specSectionHom ρ V r) := by
  rw [specSectionHom_apply, specSectionHom_apply]
  conv_rhs => rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem mem_ideal_of_app_eq {W : Scheme.{u}} (𝔞 : W.IdealSheafData) (V : W.affineOpens)
    (x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hx : (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0) :
    x ∈ 𝔞.ideal V := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply] at hx
  have h2 := congrArg (CommRingCat.Hom.hom (𝔞.subschemeObjIso V).hom) hx
  rw [← CommRingCat.comp_apply, Iso.inv_hom_id] at h2
  simpa [Ideal.Quotient.eq_zero_iff_mem] using h2

private theorem app_eq_zero_of_mem_ideal {W : Scheme.{u}} (𝔞 : W.IdealSheafData)
    (V : W.affineOpens) {x : ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))}
    (hx : x ∈ 𝔞.ideal V) :
    (CommRingCat.Hom.hom (Scheme.Hom.app 𝔞.subschemeι (V : W.Opens))) x = 0 := by
  rw [Scheme.IdealSheafData.subschemeι_app 𝔞 V, CommRingCat.comp_apply]
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]

private theorem appLE_top_top {X Y : Scheme.{u}} (f : X ⟶ Y)
    (e : (⊤ : X.Opens) ≤ (Opens.map f.base).obj ⊤) :
    Scheme.Hom.appLE f ⊤ ⊤ e = Scheme.Hom.appTop f :=
  Scheme.Hom.appLE_eq_app (f := f)

private theorem appLE_congr_hom {X Y : Scheme.{u}} {f g : X ⟶ Y} (hfg : f = g)
    (U : Y.Opens) (V : X.Opens) (e : V ≤ (Opens.map f.base).obj U)
    (e' : V ≤ (Opens.map g.base).obj U) :
    Scheme.Hom.appLE f U V e = Scheme.Hom.appLE g U V e' := by
  subst hfg
  rfl

theorem specSectionHom_sub_mem_ideal {A : Type u} [CommRing A] {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of A)) (𝔞 : W.IdealSheafData)
    (hagree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (V : W.affineOpens) (r : A) :
    specSectionHom ρ (V : W.Opens) r - specSectionHom ρ' (V : W.Opens) r ∈ 𝔞.ideal V := by
  apply mem_ideal_of_app_eq
  have h1 : specSectionHom (𝔞.subschemeι ≫ ρ)
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r
      = specSectionHom (𝔞.subschemeι ≫ ρ')
        ((Opens.map 𝔞.subschemeι.base).obj (V : W.Opens)) r := by
    rw [hagree]
  rw [specSectionHom_comp 𝔞.subschemeι ρ (V : W.Opens) _ le_rfl r,
    specSectionHom_comp 𝔞.subschemeι ρ' (V : W.Opens) _ le_rfl r] at h1
  rw [Scheme.Hom.app_eq_appLE, map_sub, h1]
  exact sub_self _

private theorem lift_appTop_eq (I : Ideal R) {W : Scheme.{u}} (k : W ⟶ affineBlowup I) (a : I)
    {T : Scheme.{u}} (p : T ⟶ W) (V : W.Opens)
    (hk : V ≤ (Opens.map k.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hψ : (⊤ : T.Opens) ≤ (Opens.map p.base).obj V)
    (hrange : Set.range ⇑(p ≫ k).base ⊆ Set.range ⇑(affineBlowupChart I a).base)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :
    (CommRingCat.Hom.hom (Scheme.Hom.appTop
        (IsOpenImmersion.lift (affineBlowupChart I a) (p ≫ k) hrange)))
      ((CommRingCat.Hom.hom (Scheme.ΓSpecIso
        (CommRingCat.of (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).inv) z)
      = (CommRingCat.Hom.hom (Scheme.Hom.appLE p V ⊤ hψ))
          (chartPullback I k a V hk z) := by
  have hchartle : (⊤ : (Spec (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).Opens)
      ≤ (Opens.map (affineBlowupChart I a).base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) :=
    fun x _ => ⟨x, trivial, rfl⟩
  have hsec : (CommRingCat.Hom.hom (Scheme.Hom.appLE (affineBlowupChart I a)
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ⊤ hchartle))
        ((CommRingCat.Hom.hom (chartSectionsIso I a).hom) z)
      = (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).inv) z := by
    rw [chartSectionsIso_hom_apply, ← CommRingCat.comp_apply,
      show Scheme.Hom.appLE (affineBlowupChart I a)
          ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ⊤ hchartle
        = (Scheme.Hom.appIso (affineBlowupChart I a) ⊤).hom from
          (Scheme.Hom.appIso_hom' (affineBlowupChart I a) ⊤).symm,
      Iso.inv_hom_id, CommRingCat.id_apply]
  have hlift := IsOpenImmersion.lift_fac (affineBlowupChart I a) (p ≫ k) hrange
  have etop : (⊤ : T.Opens)
      ≤ (Opens.map (IsOpenImmersion.lift (affineBlowupChart I a) (p ≫ k) hrange).base).obj ⊤ := by
    simp
  have hmain : Scheme.Hom.appLE (affineBlowupChart I a)
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ⊤ hchartle
        ≫ Scheme.Hom.appLE (IsOpenImmersion.lift (affineBlowupChart I a) (p ≫ k) hrange) ⊤ ⊤ etop
      = Scheme.Hom.appLE k ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) V hk
        ≫ Scheme.Hom.appLE p V ⊤ hψ := by
    rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact appLE_congr_hom hlift _ _ _ _
  rw [appLE_top_top _ etop] at hmain
  have happ := congrArg (fun m : _ ⟶ _ =>
      (CommRingCat.Hom.hom m) ((CommRingCat.Hom.hom (chartSectionsIso I a).hom) z)) hmain
  simp only [CommRingCat.comp_apply] at happ
  rw [hsec, ← chartPullback_apply] at happ
  exact happ

theorem comp_eq_of_chartPullback_congr (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (a : I) (𝔟 : W.IdealSheafData) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hcongr : ∀ z : HomogeneousLocalization.Away (reesGrading I) (reesGen I a),
      chartPullback I h a (V : W.Opens) hV z - chartPullback I h' a (V : W.Opens) hV' z
        ∈ 𝔟.ideal V) :
    Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι ≫ h' := by
  rw [← Category.assoc, ← Category.assoc]
  have hψ : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
            ≫ 𝔟.subschemeι).base).obj (V : W.Opens) := by
    intro x _
    simp
  have hι : (⊤ : (Scheme.Opens.toScheme
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).Opens)
      ≤ (Opens.map (Scheme.Opens.ι
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))).base).obj
        ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) := by
    intro x _
    simp
  have hrange : ∀ (k : W ⟶ affineBlowup I),
      (V : W.Opens) ≤ (Opens.map k.base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) →
      Set.range ⇑((Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
          ≫ 𝔟.subschemeι) ≫ k).base ⊆ Set.range ⇑(affineBlowupChart I a).base := by
    intro k hk
    rintro y ⟨x, rfl⟩
    have h3 : k.base (𝔟.subschemeι.base x.1)
        ∈ Scheme.Hom.opensRange (affineBlowupChart I a) := by
      rw [← Scheme.Hom.image_top_eq_opensRange]
      exact hk x.2
    obtain ⟨q, hq⟩ := h3
    exact ⟨q, hq⟩
  have hkill : ∀ x ∈ 𝔟.ideal V,
      (CommRingCat.Hom.hom (Scheme.Hom.appLE
        (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
        (V : W.Opens) ⊤ hψ)) x = 0 := by
    intro x hx
    have hcomp : Scheme.Hom.appLE 𝔟.subschemeι (V : W.Opens)
          ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) le_rfl
        ≫ Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)))
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ⊤ hι
        = Scheme.Hom.appLE (Scheme.Opens.ι
            ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟.subschemeι)
            (V : W.Opens) ⊤ hψ := by
      rw [Scheme.Hom.appLE_comp_appLE]
    have h2 := congrArg (fun m : _ ⟶ _ => (CommRingCat.Hom.hom m) x) hcomp
    simp only [CommRingCat.comp_apply] at h2
    rw [Scheme.Hom.appLE_eq_app, app_eq_zero_of_mem_ideal 𝔟 V hx, map_zero] at h2
    exact h2.symm
  have happ : Scheme.Hom.appTop (IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h hV))
      = Scheme.Hom.appTop (IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h' hV')) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro y
    have hy : (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).inv)
        ((CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
          (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).hom) y) = y := by
      rw [← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
    obtain ⟨z, rfl⟩ : ∃ z, (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of
        (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).inv) z = y :=
      ⟨_, hy⟩
    rw [lift_appTop_eq I h a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV hψ (hrange h hV) z,
      lift_appTop_eq I h' a (Scheme.Opens.ι ((Opens.map 𝔟.subschemeι.base).obj (V : W.Opens))
        ≫ 𝔟.subschemeι) (V : W.Opens) hV' hψ (hrange h' hV') z]
    have hz := hkill _ (hcongr z)
    rw [map_sub] at hz
    exact sub_eq_zero.mp hz
  have hfin : IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h hV)
      = IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h' hV') := by
    have hcomp : IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h hV)
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).toSpecΓ
        = IsOpenImmersion.lift (affineBlowupChart I a) _ (hrange h' hV')
          ≫ (Spec (CommRingCat.of
              (HomogeneousLocalization.Away (reesGrading I) (reesGen I a)))).toSpecΓ := by
      rw [Scheme.toSpecΓ_naturality, Scheme.toSpecΓ_naturality, happ]
    exact (cancel_mono _).mp hcomp
  rw [← IsOpenImmersion.lift_fac (affineBlowupChart I a) _ (hrange h hV),
    ← IsOpenImmersion.lift_fac (affineBlowupChart I a) _ (hrange h' hV'), hfin]

private theorem congr_section (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 𝔟₁ : W.IdealSheafData) (V : W.affineOpens)
    (hagree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hfac : (specIdealSheaf I).comap ρ * 𝔟₁ = 𝔞)
    (s : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hspan : ((specIdealSheaf I).comap ρ).ideal V = Ideal.span {s})
    (r : R) :
    specSectionHom ρ (V : W.Opens) r - specSectionHom ρ' (V : W.Opens) r
      ∈ Ideal.span {s} * 𝔟₁.ideal V := by
  have h1 := specSectionHom_sub_mem_ideal ρ ρ' 𝔞 hagree V r
  rw [← hfac] at h1
  rw [← hspan]
  exact h1

private theorem chartPullback_sub_mem (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (𝔟₁ : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hnzd : specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (u : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hu : specSectionHom (h' ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)
      = u * specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R))
    (hcongr : ∀ r : R, specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) r
        - specSectionHom (h' ≫ AffineBlowup.toSpec I) (V : W.Opens) r
      ∈ Ideal.span {specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)}
          * 𝔟₁.ideal V)
    (z : HomogeneousLocalization.Away (reesGrading I) (reesGen I a)) :
    chartPullback I h a (V : W.Opens) hV z - chartPullback I h' a (V : W.Opens) hV' z
      ∈ 𝔟₁.ideal V := by
  refine sub_mem_of_closure_eq_top (chartPullback I h a (V : W.Opens) hV)
    (chartPullback I h' a (V : W.Opens) hV') (𝔟₁.ideal V)
    (Set.range ⇑(chartRingHom I a) ∪ Set.range (chartFrac I a))
    (chartRing_closure_eq_top I a) ?_ z
  rintro b (⟨r, rfl⟩ | ⟨b0, rfl⟩)
  · rw [chartPullback_chartRingHom, chartPullback_chartRingHom]
    exact (Ideal.mem_inf.mp (Ideal.mul_le_inf (hcongr r))).2
  · exact chartFrac_sub_mem_of_congr I a (chartPullback I h a (V : W.Opens) hV)
      (chartPullback I h' a (V : W.Opens) hV')
      (specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens))
      (specSectionHom (h' ≫ AffineBlowup.toSpec I) (V : W.Opens)) (𝔟₁.ideal V)
      (chartPullback_chartRingHom I h a (V : W.Opens) hV)
      (chartPullback_chartRingHom I h' a (V : W.Opens) hV')
      hcongr hnzd u hu b0

theorem comp_eq_of_chart_local (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (𝔞 𝔟₁ : W.IdealSheafData) (a : I) (V : W.affineOpens)
    (hagree : 𝔞.subschemeι ≫ (h ≫ AffineBlowup.toSpec I)
      = 𝔞.subschemeι ≫ (h' ≫ AffineBlowup.toSpec I))
    (hpull : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)
      = (specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpec I))
    (hfac : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I) * 𝔟₁ = 𝔞)
    (hV : (V : W.Opens) ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hV' : (V : W.Opens) ≤ (Opens.map h'.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤))
    (hnzd : specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V : W.Opens))))
    (hspan : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal V
      = Ideal.span {specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)}) :
    Scheme.Opens.ι ((Opens.map 𝔟₁.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟₁.subschemeι ≫ h
      = Scheme.Opens.ι ((Opens.map 𝔟₁.subschemeι.base).obj (V : W.Opens)) ≫ 𝔟₁.subschemeι ≫ h' := by
  have hmem : specSectionHom (h' ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)
      ∈ Ideal.span {specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)} := by
    rw [← hspan, hpull, comap_specIdealSheaf_ideal_eq_span I h' a V hV']
    exact Ideal.mem_span_singleton_self _
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp hmem
  refine comp_eq_of_chartPullback_congr I h h' a 𝔟₁ V hV hV' (fun z => ?_)
  refine chartPullback_sub_mem I h h' 𝔟₁ a V hV hV' hnzd u hu.symm (fun r => ?_) z
  exact congr_section I (h ≫ AffineBlowup.toSpec I) (h' ≫ AffineBlowup.toSpec I) 𝔞 𝔟₁ V
    hagree hfac (specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)) hspan r

theorem exists_common_chart_affineOpen (I : Ideal R) {W : Scheme.{u}}
    (h h' : W ⟶ affineBlowup I) (𝔞 𝔟₁ : W.IdealSheafData)
    (hagree : 𝔞.subschemeι ≫ (h ≫ AffineBlowup.toSpec I)
      = 𝔞.subschemeι ≫ (h' ≫ AffineBlowup.toSpec I))
    (hpull : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)
      = (specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpec I))
    (hcart : IsEffectiveCartier ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)))
    (hfac : (specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I) * 𝔟₁ = 𝔞)
    (w : ↥W) :
    ∃ (a : I) (V V' : W.affineOpens),
      w ∈ (V : W.Opens) ∧
      (Opens.map 𝔟₁.subschemeι.base).obj (V' : W.Opens)
        = (Opens.map 𝔟₁.subschemeι.base).obj (V : W.Opens) ∧
      (V' : W.Opens) ≤ (Opens.map h.base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ∧
      (V' : W.Opens) ≤ (Opens.map h'.base).obj
        ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) ∧
      specSectionHom (h ≫ AffineBlowup.toSpec I) (V' : W.Opens) (a : R)
        ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (V' : W.Opens))) ∧
      ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal V'
        = Ideal.span {specSectionHom (h ≫ AffineBlowup.toSpec I) (V' : W.Opens) (a : R)} := by
  obtain ⟨a, V, hwV, open_chart_condition, hnzdV⟩ := exists_chart_affineOpen_nonZeroDivisor I h hcart w
  have hspanV : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal V
      = Ideal.span {specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)} :=
    comap_specIdealSheaf_ideal_eq_span I h a V open_chart_condition
  have hsub := specSectionHom_sub_mem_ideal (h ≫ AffineBlowup.toSpec I)
    (h' ≫ AffineBlowup.toSpec I) 𝔞 hagree V (a : R)
  have hmul : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I) * 𝔟₁).ideal V
      = ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal V * 𝔟₁.ideal V := rfl
  rw [← hfac, hmul, hspanV] at hsub
  obtain ⟨c, hc, hceq⟩ := Ideal.mem_span_singleton_mul.mp hsub
  set f : ↥(W.presheaf.obj (Opposite.op (V : W.Opens))) := 1 - c with hfdef
  have hf'' : specSectionHom (h' ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)
      = specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R) * f := by
    rw [hfdef]
    linear_combination hceq
  have hle : W.basicOpen f ≤ (V : W.Opens) := W.basicOpen_le f
  have isAffineOpen_coverInter : IsAffineOpen (W.basicOpen f) := V.2.basicOpen f
  have hlechart : W.basicOpen f ≤ (Opens.map h.base).obj
      ((Scheme.Hom.opensFunctor (affineBlowupChart I a)).obj ⊤) := le_trans hle open_chart_condition
  have hsp : ((specIdealSheaf I).comap (h ≫ AffineBlowup.toSpec I)).ideal
        ⟨W.basicOpen f, isAffineOpen_coverInter⟩
      = Ideal.span {specSectionHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen f) (a : R)} :=
    comap_specIdealSheaf_ideal_eq_span I h a ⟨W.basicOpen f, isAffineOpen_coverInter⟩ hlechart
  have hresσ : specSectionHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)) :=
    specSectionHom_restrict (h ≫ AffineBlowup.toSpec I) hle (a : R)
  have hresσ' : specSectionHom (h' ≫ AffineBlowup.toSpec I) (W.basicOpen f) (a : R)
      = (CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op))
          (specSectionHom (h' ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R)) :=
    specSectionHom_restrict (h' ≫ AffineBlowup.toSpec I) hle (a : R)
  have hloc : IsLocalization.Away f ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) :=
    V.2.isLocalization_basicOpen f
  have hunit : IsUnit ((CommRingCat.Hom.hom (W.presheaf.map (homOfLE hle).op)) f) :=
    IsLocalization.map_units
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
      (M := Submonoid.powers f) ⟨f, Submonoid.mem_powers f⟩
  have hnzdres : algebraMap ↥(W.presheaf.obj (Opposite.op (V : W.Opens)))
        ↥(W.presheaf.obj (Opposite.op (W.basicOpen f)))
        (specSectionHom (h ≫ AffineBlowup.toSpec I) (V : W.Opens) (a : R))
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    have hcomap := IsLocalization.nonZeroDivisors_le_comap (M := Submonoid.powers f)
      (S := ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))))
    exact hcomap hnzdV
  have hnzdfinal : specSectionHom (h ≫ AffineBlowup.toSpec I) (W.basicOpen f) (a : R)
      ∈ nonZeroDivisors ↥(W.presheaf.obj (Opposite.op (W.basicOpen f))) := by
    rw [hresσ]
    exact hnzdres
  have hcart' : IsEffectiveCartier
      ((specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpec I)) := by
    rw [← hpull]
    exact hcart
  have hspanbo' : ((specIdealSheaf I).comap (h' ≫ AffineBlowup.toSpec I)).ideal
        ⟨W.basicOpen f, isAffineOpen_coverInter⟩
      = Ideal.span {specSectionHom (h' ≫ AffineBlowup.toSpec I) (W.basicOpen f) (a : R)} := by
    rw [← hpull, hsp, hresσ, hresσ', hf'', map_mul]
    exact (Ideal.span_singleton_mul_right_unit hunit _).symm
  have hpre : (Opens.map 𝔟₁.subschemeι.base).obj (W.basicOpen f)
      = (Opens.map 𝔟₁.subschemeι.base).obj (V : W.Opens) := by
    rw [Scheme.preimage_basicOpen]
    have happ : (CategoryTheory.ConcreteCategory.hom
        (Scheme.Hom.app 𝔟₁.subschemeι (V : W.Opens))) f = 1 := by
      show (CommRingCat.Hom.hom (Scheme.Hom.app 𝔟₁.subschemeι (V : W.Opens))) f = 1
      rw [hfdef, map_sub, map_one, app_eq_zero_of_mem_ideal 𝔟₁ V hc, sub_zero]
    rw [happ, Scheme.basicOpen_one]
  refine ⟨a, V, ⟨W.basicOpen f, isAffineOpen_coverInter⟩, hwV, hpre, hlechart, ?_, hnzdfinal, hsp⟩
  intro x hx
  have hmemrange := mem_opensRange_affineBlowupChart_of_ideal_eq_span I h' hcart' x a
    ⟨⟨W.basicOpen f, isAffineOpen_coverInter⟩, hx, hspanbo'⟩
  rw [← Scheme.Hom.image_top_eq_opensRange] at hmemrange
  exact hmemrange

theorem subschemeι_comp_eq_of_lifts (I : Ideal R) {W : Scheme.{u}}
    (ρ ρ' : W ⟶ Spec (CommRingCat.of R)) (𝔞 𝔟₁ : W.IdealSheafData)
    (h h' : W ⟶ affineBlowup I)
    (hagree : 𝔞.subschemeι ≫ ρ = 𝔞.subschemeι ≫ ρ')
    (hpull : (specIdealSheaf I).comap ρ = (specIdealSheaf I).comap ρ')
    (hcart : IsEffectiveCartier ((specIdealSheaf I).comap ρ))
    (hfac : (specIdealSheaf I).comap ρ * 𝔟₁ = 𝔞)
    (hh : h ≫ AffineBlowup.toSpec I = ρ)
    (hh' : h' ≫ AffineBlowup.toSpec I = ρ') :
    𝔟₁.subschemeι ≫ h = 𝔟₁.subschemeι ≫ h' := by
  subst hh
  subst hh'
  choose a V V' hw hpre hVh hVh' hn hs using
    exists_common_chart_affineOpen I h h' 𝔞 𝔟₁ hagree hpull hcart hfac
  have hcov : ∀ z : ↥(𝔟₁.subscheme), ∃ (w : ↥W)
      (y : ↥((Opens.map 𝔟₁.subschemeι.base).obj ((V w : W.Opens)))),
      (Scheme.Opens.ι ((Opens.map 𝔟₁.subschemeι.base).obj ((V w : W.Opens)))).base y = z := by
    intro z
    exact ⟨𝔟₁.subschemeι.base z, ⟨z, hw (𝔟₁.subschemeι.base z)⟩, rfl⟩
  refine Scheme.Cover.hom_ext
    (Scheme.Cover.mkOfCovers (↥W)
      (fun w => Scheme.Opens.toScheme
        ((Opens.map 𝔟₁.subschemeι.base).obj ((V w : W.Opens))))
      (fun w => Scheme.Opens.ι
        ((Opens.map 𝔟₁.subschemeι.base).obj ((V w : W.Opens)))) hcov) _ _ ?_
  intro w
  show Scheme.Opens.ι ((Opens.map 𝔟₁.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (𝔟₁.subschemeι ≫ h)
      = Scheme.Opens.ι ((Opens.map 𝔟₁.subschemeι.base).obj ((V w : W.Opens)))
        ≫ (𝔟₁.subschemeι ≫ h')
  rw [← hpre w]
  exact comp_eq_of_chart_local I h h' 𝔞 𝔟₁ (a w) (V' w) hagree hpull hfac
    (hVh w) (hVh' w) (hn w) (hs w)

end Geometry

end Hironaka
