import Mathlib
section
open CategoryTheory
open scoped TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
namespace SL
variable (R Ω : Type) [CommRing R] [Field Ω] [Algebra R Ω]

structure PointedEtaleAlgebra where
  n : ℕ
  I : Ideal (MvPolynomial (Fin n) R)
  et : Algebra.Etale R (MvPolynomial (Fin n) R ⧸ I)
  pt : (MvPolynomial (Fin n) R ⧸ I) →ₐ[R] Ω

variable {R Ω}
abbrev PointedEtaleAlgebra.Q (a : PointedEtaleAlgebra R Ω) : Type := MvPolynomial (Fin a.n) R ⧸ a.I
instance (a : PointedEtaleAlgebra R Ω) : Algebra.Etale R a.Q := a.et

instance : Category (PointedEtaleAlgebra R Ω) where
  Hom a b := {g : a.Q →ₐ[R] b.Q // b.pt.comp g = a.pt}
  id a := ⟨AlgHom.id R a.Q, AlgHom.comp_id _⟩
  comp f g := ⟨g.1.comp f.1, by rw [← AlgHom.comp_assoc, g.2, f.2]⟩

theorem PointedEtaleAlgebra.hom_ext {a b : PointedEtaleAlgebra R Ω} {f g : a ⟶ b} (h : f.1 = g.1) : f = g := Subtype.ext h
@[simp] theorem PointedEtaleAlgebra.comp_val {a b c : PointedEtaleAlgebra R Ω} (f : a ⟶ b) (g : b ⟶ c) : (f ≫ g).1 = g.1.comp f.1 := rfl
@[simp] theorem PointedEtaleAlgebra.id_val (a : PointedEtaleAlgebra R Ω) : (𝟙 a : a ⟶ a).1 = AlgHom.id R a.Q := rfl
theorem PointedEtaleAlgebra.w {a b : PointedEtaleAlgebra R Ω} (f : a ⟶ b) (x : a.Q) : b.pt (f.1 x) = a.pt x := congrArg (· x) f.2

theorem exists_obj (B : Type) [CommRing B] [Algebra R B] [Algebra.Etale R B] (φ : B →ₐ[R] Ω) :
    ∃ (o : PointedEtaleAlgebra R Ω) (e : o.Q ≃ₐ[R] B), φ.comp e.toAlgHom = o.pt := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1
    (inferInstance : Algebra.FiniteType R B)
  let e := Ideal.quotientKerAlgEquivOfSurjective hf
  exact ⟨⟨n, RingHom.ker f, Algebra.Etale.of_equiv e.symm, φ.comp e.toAlgHom⟩, e, rfl⟩

theorem exists_hom (a : PointedEtaleAlgebra R Ω) (B : Type) [CommRing B] [Algebra R B] [Algebra.Etale R B] (φ : B →ₐ[R] Ω)
    (g : a.Q →ₐ[R] B) (hg : φ.comp g = a.pt) :
    ∃ (o : PointedEtaleAlgebra R Ω) (e : o.Q ≃ₐ[R] B) (h : a ⟶ o), φ.comp e.toAlgHom = o.pt ∧ e.toAlgHom.comp h.1 = g := by
  obtain ⟨o, e, he⟩ := exists_obj B φ
  refine ⟨o, e, ⟨e.symm.toAlgHom.comp g, ?_⟩, he, ?_⟩
  · rw [← he, ← hg]; ext x; simp
  · ext x; simp

instance : IsFiltered (PointedEtaleAlgebra R Ω) where
  cocone_objs a b := by
    have : Algebra.Etale R (a.Q ⊗[R] b.Q) := Algebra.Etale.comp R a.Q _
    obtain ⟨o, e, he⟩ := exists_obj (a.Q ⊗[R] b.Q) (Algebra.TensorProduct.productMap a.pt b.pt)
    refine ⟨o, ⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft, ?_⟩,
      ⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight, ?_⟩, trivial⟩
    · rw [← he]; ext x; simp
    · rw [← he]; ext x; simp
  cocone_maps a b f g := by
    obtain ⟨t, ht1, ht2⟩ := (Algebra.FormallyUnramified.iff_exists_tensorProduct (R := R) (S := a.Q)).1
      inferInstance
    let t' := Algebra.TensorProduct.productMap f.1 g.1 t
    have hpt : b.pt.comp (Algebra.TensorProduct.productMap f.1 g.1) = a.pt.comp (Algebra.TensorProduct.lmul' R) := by
      apply Algebra.TensorProduct.ext'
      intro x y
      simp [PointedEtaleAlgebra.w]
    have hu : b.pt t' = 1 := by
      have := congrArg (· t) hpt
      simp only [AlgHom.comp_apply] at this
      rw [this, ht2, map_one]
    have hz : ∀ s, (g.1 s - f.1 s) * t' = 0 := by
      intro s
      have := congrArg (Algebra.TensorProduct.productMap f.1 g.1) (ht1 s)
      simpa [t', sub_mul] using this
    have hunit : ∀ y : Submonoid.powers t', IsUnit (b.pt y) := by
      rintro ⟨y, n, rfl⟩; simp [hu]
    let φ : Localization.Away t' →ₐ[R] Ω :=
      IsLocalization.liftAlgHom (M := Submonoid.powers t') (f := b.pt) hunit
    obtain ⟨o, e, h, -, heh⟩ := exists_hom b (Localization.Away t') φ (IsScalarTower.toAlgHom R b.Q _)
      (by ext x; simp [φ])
    refine ⟨o, h, PointedEtaleAlgebra.hom_ext ?_⟩
    apply AlgHom.ext; intro s
    apply e.injective
    have h1 := congrArg (· (f.1 s)) heh
    have h2 := congrArg (· (g.1 s)) heh
    simp only [AlgHom.comp_apply, IsScalarTower.coe_toAlgHom'] at h1 h2
    simp only [PointedEtaleAlgebra.comp_val, AlgHom.comp_apply]
    refine (Eq.trans h1 ?_).trans h2.symm
    have h3 := congrArg (algebraMap b.Q (Localization.Away t')) (hz s)
    rw [map_mul, map_zero] at h3
    have h4 := (IsLocalization.Away.algebraMap_isUnit t' (S := Localization.Away t')).mul_left_eq_zero.1 h3
    rw [map_sub, sub_eq_zero] at h4
    exact h4.symm
  nonempty := ⟨(exists_obj R (Algebra.ofId R Ω)).choose⟩
end SL
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits
open scoped TensorProduct
noncomputable section
namespace EtaleCohomologyTheory
namespace SL
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

variable (R Ω) in
def D : PointedEtaleAlgebra R Ω ⥤ CommRingCat.{0} where
  obj a := CommRingCat.of a.Q
  map f := CommRingCat.ofHom f.1.toRingHom

variable (R Ω) in
abbrev A : CommRingCat.{0} := colimit (D R Ω)

abbrev ι (a : PointedEtaleAlgebra R Ω) : a.Q →+* A R Ω := (colimit.ι (D R Ω) a).hom

theorem ι_map {a b : PointedEtaleAlgebra R Ω} (f : a ⟶ b) (y : a.Q) : ι b (f.1 y) = ι a y :=
  congrArg (fun g => g.hom y) (colimit.w (D R Ω) f)

variable (R Ω) in
def ptCocone : Cocone (D R Ω) where
  pt := CommRingCat.of Ω
  ι := { app a := CommRingCat.ofHom a.pt.toRingHom
         naturality a b f := by ext y; exact PointedEtaleAlgebra.w f y }

variable (R Ω) in
abbrev r0 : A R Ω →+* Ω := (colimit.desc (D R Ω) (ptCocone R Ω)).hom

theorem r0_ι (a : PointedEtaleAlgebra R Ω) (y : a.Q) : r0 R Ω (ι a y) = a.pt y :=
  congrArg (fun g => g.hom y) (colimit.ι_desc (ptCocone R Ω) a)

theorem exists_rep (x : A R Ω) : ∃ (a : PointedEtaleAlgebra R Ω) (y : a.Q), ι a y = x := by
  obtain ⟨a, y, h⟩ := Concrete.colimit_exists_rep (D R Ω) x
  exact ⟨a, y, h⟩


theorem exists_rep_fam {ι' : Type} [Fintype ι'] (x : ι' → A R Ω) :
    ∃ (a : PointedEtaleAlgebra R Ω) (y : ι' → a.Q), ∀ i, ι a (y i) = x i := by
  classical
  choose a y hy using fun i => exists_rep (x i)
  refine ⟨IsFiltered.sup (Finset.univ.image a) ∅,
    fun i => (IsFiltered.toSup (Finset.univ.image a) ∅ (X := a i) (by simp)).1 (y i), fun i => ?_⟩
  rw [ι_map, hy]

theorem isUnit_ι (a : PointedEtaleAlgebra R Ω) (y : a.Q) (hy : a.pt y ≠ 0) : IsUnit (ι a y) := by
  have hunit : ∀ z : Submonoid.powers y, IsUnit (a.pt z) := by
    rintro ⟨z, n, rfl⟩; simp [hy]
  let φ : Localization.Away y →ₐ[R] Ω := IsLocalization.liftAlgHom (M := Submonoid.powers y) (f := a.pt) hunit
  obtain ⟨o, e, h, -, heh⟩ := exists_hom a (Localization.Away y) φ (IsScalarTower.toAlgHom R a.Q _)
    (by ext x; simp [φ])
  rw [← ι_map h]
  apply IsUnit.map
  have h1 : e (h.1 y) = algebraMap a.Q (Localization.Away y) y := congrArg (· y) heh
  have hu : IsUnit (e (h.1 y)) := h1 ▸ IsLocalization.Away.algebraMap_isUnit y
  simpa using hu.map e.symm

theorem isUnit_iff (x : A R Ω) : IsUnit x ↔ r0 R Ω x ≠ 0 := by
  refine ⟨fun h => (h.map (r0 R Ω)).ne_zero, fun h => ?_⟩
  obtain ⟨a, y, rfl⟩ := exists_rep x
  rw [r0_ι] at h
  exact isUnit_ι a y h

instance : Nontrivial (A R Ω) := RingHom.domain_nontrivial (r0 R Ω)

instance : IsLocalRing (A R Ω) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
  rw [isUnit_iff, isUnit_iff, map_sub, map_one]
  by_cases h : r0 R Ω x = 0
  · right; rw [h, sub_zero]; exact one_ne_zero
  · left; exact h

theorem mem_max_iff (x : A R Ω) : x ∈ IsLocalRing.maximalIdeal (A R Ω) ↔ r0 R Ω x = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff, not_not]

instance : IsLocalHom (r0 R Ω) := ⟨fun x hx => (isUnit_iff x).2 hx.ne_zero⟩

end SL
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits Polynomial
noncomputable section
namespace EtaleCohomologyTheory
namespace SL
variable {R Ω : Type} [CommRing R] [Field Ω] [Algebra R Ω]

theorem eval_map_hom {S T : Type*} [CommRing S] [CommRing T] (g : S →+* T) (p : S[X]) (x : S) :
    (p.map g).eval (g x) = g (p.eval x) := by rw [Polynomial.eval_map, eval₂_at_apply]

theorem exists_root_lift (a : PointedEtaleAlgebra R Ω) (f₀ : (a.Q)[X]) (hf : f₀.Monic) (ω : Ω)
    (h1 : (f₀.map a.pt.toRingHom).eval ω = 0) (h2 : (f₀.derivative.map a.pt.toRingHom).eval ω ≠ 0) :
    ∃ z : A R Ω, (f₀.map (ι a)).eval z = 0 ∧ r0 R Ω z = ω := by
  let _ : Algebra a.Q Ω := a.pt.toRingHom.toAlgebra
  let P : StandardEtalePair a.Q := ⟨f₀, hf, derivative f₀, ⟨1, 0, 1, by ring⟩⟩
  let T := (a.Q[X])[X] ⧸ Ideal.span {Polynomial.C P.f, Polynomial.X * Polynomial.C P.g - 1}
  have : Algebra.Etale a.Q T := inferInstanceAs (Algebra.Etale a.Q P.Ring)
  have : Algebra.Etale R T := Algebra.Etale.comp R a.Q T
  have hmap : P.HasMap ω := ⟨by rw [aeval_def, eval₂_eq_eval_map]; exact h1,
    by rw [aeval_def, eval₂_eq_eval_map]; exact h2.isUnit⟩
  let l : T →ₐ[a.Q] Ω := P.lift ω hmap
  let φ : T →ₐ[R] Ω := { l.toRingHom with
    commutes' := fun r => by
      rw [IsScalarTower.algebraMap_apply R a.Q T]
      exact (l.commutes _).trans (a.pt.commutes r) }
  obtain ⟨o, e, h, he, heh⟩ := exists_hom a T φ (IsScalarTower.toAlgHom R a.Q T)
    (by ext y; exact l.commutes y)
  let xT : T := P.X
  refine ⟨ι o (e.symm xT), ?_, ?_⟩
  · have hι : ι a = (ι o).comp h.1.toRingHom := RingHom.ext fun y => (ι_map h y).symm
    have hq : f₀.map h.1.toRingHom = (f₀.map (algebraMap a.Q T)).map e.symm.toRingEquiv.toRingHom := by
      rw [Polynomial.map_map]; congr 1; refine RingHom.ext fun y => ?_
      have := congrArg (· y) heh
      simp only [AlgHom.comp_apply] at this
      show h.1 y = e.symm (algebraMap a.Q T y)
      rw [← IsScalarTower.toAlgHom_apply R, ← this]; simp
    rw [hι, ← Polynomial.map_map, eval_map_hom, hq]
    rw [show e.symm xT = e.symm.toRingEquiv.toRingHom xT from rfl, eval_map_hom]
    have h0 : (f₀.map (algebraMap a.Q T)).eval xT = 0 := by
      rw [Polynomial.eval_map, ← aeval_def]; exact P.hasMap_X.1
    rw [h0, map_zero, map_zero]
  · rw [r0_ι, ← he]
    simp only [AlgHom.comp_apply]
    erw [AlgEquiv.apply_symm_apply]
    exact P.lift_X ω hmap
end SL
end EtaleCohomologyTheory
end
end
