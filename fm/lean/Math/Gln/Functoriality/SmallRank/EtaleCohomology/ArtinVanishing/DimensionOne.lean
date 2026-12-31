import Gln.Functoriality.SmallRank.EtaleCohomology.ProperBaseChange.ProjectiveSpace
import Gln.Functoriality.SmallRank.EtaleCohomology.CupProduct.TensorProduct
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.UniversalHomeomorphism
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.StalkBounds
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.CurveStatement
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.SumsOfSheaves
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Generators
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.Stalks
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.NoetherNormalization
import Gln.Functoriality.SmallRank.EtaleCohomology.ArtinVanishing.RationalPointStalks
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {κ : Type} [Field κ] {A : SmallScheme₂}

theorem IsAff.iso' {S A B : SmallScheme₂} {ι : Type} {a : A ⟶ S} {b : B ⟶ S} {t : ι → Γ(A, ⊤)}
    {s : ι → Γ(B, ⊤)} (ha : IsAff a t) (hb : IsAff b s) :
    ∃ φ : B ⟶ A, IsIso φ ∧ φ ≫ a = b ∧ ∀ i, fn φ (t i) = s i := by
  obtain ⟨φ, ⟨hφ1, hφ2⟩, -⟩ := ha B b s
  obtain ⟨ψ, ⟨hψ1, hψ2⟩, -⟩ := hb A a t
  have e1 : ψ ≫ φ = 𝟙 A := by
    obtain ⟨u, -, hu⟩ := ha A a t
    rw [hu (ψ ≫ φ) ⟨by rw [Category.assoc, hφ1, hψ1], fun i => by
      simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]; show fn ψ (fn φ (t i)) = t i; rw [hφ2, hψ2]⟩,
      hu (𝟙 A) ⟨Category.id_comp _, fun i => by simp [fn]⟩]
  have e2 : φ ≫ ψ = 𝟙 B := by
    obtain ⟨u, -, hu⟩ := hb B b s
    rw [hu (φ ≫ ψ) ⟨by rw [Category.assoc, hψ1, hφ1], fun i => by
      simp only [fn, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]; show fn φ (fn ψ (s i)) = s i; rw [hψ2, hφ2]⟩,
      hu (𝟙 B) ⟨Category.id_comp _, fun i => by simp [fn]⟩]
  exact ⟨φ, ⟨ψ, e2, e1⟩, hφ1, hφ2⟩

theorem IsAffineLineOver.fin {S : SmallScheme₂} {a : A ⟶ S} {t : Γ(A, ⊤)} (h : IsAffineLineOver a t) : IsAff a fun _ : Fin 1 => t := by
  intro T g s
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := h T g fun _ => s 0
  exact ⟨b, ⟨h1, fun i => by rw [Subsingleton.elim i 0]; exact h2 ()⟩, fun c hc => h3 c ⟨hc.1, fun _ => hc.2 0⟩⟩

theorem IsAffineLineOver.exists_iso_spec_polynomial_fn_eq_X {a : A ⟶ Sp κ} {t : Γ(A, ⊤)} (h : IsAffineLineOver a t) : ∃ φ : Sp (Polynomial κ) ⟶ A, IsIso φ ∧
    fn φ t = (Scheme.ΓSpecIso (.of (Polynomial κ))).inv Polynomial.X := by
  obtain ⟨φ, h1, -, h2⟩ := IsAff.iso' h (isA1_spec κ)
  exact ⟨φ, h1, h2 ()⟩

theorem IsAffineLineOver.isAffine {a : A ⟶ Sp κ} {t : Γ(A, ⊤)} (h : IsAffineLineOver a t) : IsAffine A := by
  obtain ⟨φ, _, -⟩ := h.exists_iso_spec_polynomial_fn_eq_X
  exact IsAffine.of_isIso (inv φ)

theorem IsAffineLineOver.irr {a : A ⟶ Sp κ} {t : Γ(A, ⊤)} (h : IsAffineLineOver a t) : IrreducibleSpace A := by
  obtain ⟨φ, _, -⟩ := h.exists_iso_spec_polynomial_fn_eq_X
  exact Function.Surjective.irreducibleSpace φ.continuous φ.surjective

theorem IsAffineLineOver.basicOpen_ne {a : A ⟶ Sp κ} {t : Γ(A, ⊤)} (h : IsAffineLineOver a t) : ∃ x, x ∈ A.basicOpen t := by
  obtain ⟨b, ⟨-, hb⟩, -⟩ := h (Sp κ) (𝟙 _) fun _ => 1
  refine ⟨b (IsLocalRing.closedPoint κ), ?_⟩
  show _ ∈ b ⁻¹ᵁ A.basicOpen t
  rw [Scheme.preimage_basicOpen_top]
  have : b.appTop t = 1 := hb ()
  rw [this, Scheme.basicOpen_one]; trivial

theorem IsAffineLineOver.exists_fin {a : A ⟶ Sp κ} {t : Γ(A, ⊤)} (h : IsAffineLineOver a t) (S : Set A) (hS : IsClosed S) (hne : S ≠ Set.univ) :
    ∃ (V : SmallScheme₂) (v : V ⟶ A) (f : V ⟶ Sp κ), IsClosedImmersion v ∧ IsFinite f ∧ S ⊆ Set.range v := by
  obtain ⟨φ, _, -⟩ := h.exists_iso_spec_polynomial_fn_eq_X
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (R := Polynomial κ) (φ ⁻¹' S)).1
    (hS.preimage φ.continuous)
  have hI0 : I ≠ ⊥ := by
    rintro rfl
    apply hne
    rw [PrimeSpectrum.zeroLocus_bot] at hI
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := φ.surjective x
    exact (Set.eq_univ_iff_forall.1 hI y :)
  obtain ⟨g, hgI, hg⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI0
  have hv : IsClosedImmersion (specMapOfRingHom₂ (AdjoinRoot.mk g)) :=
    IsClosedImmersion.spec_of_surjective _ AdjoinRoot.mk_surjective
  have hfin : Module.Finite κ (AdjoinRoot g) := (AdjoinRoot.powerBasis hg).finite
  refine ⟨Sp (AdjoinRoot g), specMapOfRingHom₂ (AdjoinRoot.mk g) ≫ φ, specMapOfRingHom₂ (algebraMap κ (AdjoinRoot g)), inferInstance, ?_, ?_⟩
  · rw [IsFinite.SpecMap_iff]; exact RingHom.finite_algebraMap.2 hfin
  · intro x hx
    obtain ⟨y, rfl⟩ := φ.surjective x
    have hy : y ∈ PrimeSpectrum.zeroLocus (I : Set (Polynomial κ)) := hI ▸ hx
    have : y ∈ Set.range (PrimeSpectrum.comap (AdjoinRoot.mk g)) := by
      rw [range_comap_of_surjective _ _ AdjoinRoot.mk_surjective]
      intro z hz
      have hz' : AdjoinRoot.mk g z = 0 := hz
      obtain ⟨w, rfl⟩ := AdjoinRoot.mk_eq_zero.1 hz'
      exact Ideal.mul_mem_right _ _ (hy hgI)
    obtain ⟨z, rfl⟩ := this
    exact ⟨z, rfl⟩

theorem P1.smooth (Q : P1 (Sp κ)) : SmoothOfRelativeDimension 1 Q.p := by
  have := Q.op; have := Q.op'
  have h1 := Q.a1.fin.smooth
  have h2 := Q.a1'.fin.smooth
  let 𝒰 : Q.P.OpenCover := Scheme.Cover.mkOfCovers Bool (fun b => Bool.rec Q.A Q.A' b)
    (fun b => Bool.rec (motive := fun b => (Bool.rec Q.A Q.A' b : SmallScheme₂) ⟶ Q.P) Q.j Q.j' b)
    (fun x => by
      rcases Q.cov x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨false, y, hy⟩
      · exact ⟨true, y, hy⟩)
    (fun b => by cases b <;> assumption)
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension.{0} 1)
  refine IsZariskiLocalAtSource.of_openCover (P := @SmoothOfRelativeDimension 1) 𝒰 fun b => ?_
  cases b
  · exact h1
  · exact h2

theorem P1.not_closed (Q : P1 (Sp κ)) : ¬ IsClosed (Set.range Q.j) := by
  have := Q.op; have := Q.a1'.irr
  intro hc
  have h1 : IsClopen (Q.j' ⁻¹' Set.range Q.j) :=
    ⟨hc.preimage Q.j'.continuous, Q.j.isOpenEmbedding.isOpen_range.preimage Q.j'.continuous⟩
  obtain ⟨x, hx⟩ := Q.a1'.basicOpen_ne
  have h2 := h1.eq_univ ⟨x, (Q.ov' x).2 hx⟩
  obtain ⟨i, -, -, hi⟩ := Q.exists_inf
  have h3 : i (IsLocalRing.closedPoint κ) ∈ (Set.range Q.j)ᶜ := by rw [← hi]; exact ⟨_, rfl⟩
  rcases Q.cov (i (IsLocalRing.closedPoint κ)) with h | ⟨y, hy⟩
  · exact h3 h
  · have : y ∈ Q.j' ⁻¹' Set.range Q.j := by rw [h2]; trivial
    exact h3 (hy ▸ this)

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem DerivedArrowOver.IsCartesianOfDegree.of_comp_left' {K J : D Λ X} {L : D Λ Y} {f fg : X ⟶ Y} {n : ℤ} {γ : DerivedArrowOver (𝟙 X) 0 J K}
    {α : DerivedArrowOver f n K L} (hγ : γ.IsCartesianOfDegree) (e : 𝟙 X ≫ f = fg) (h : (γ.comp α fg n e).IsCartesianOfDegree) : α.IsCartesianOfDegree := by
  have : fg = f := e.symm.trans (Category.id_comp f)
  subst this; exact hγ.of_comp_left h

theorem exists_triangle_vanOn_of_isExt0 {j : X ⟶ Y} [IsOpenImmersion j] {K₀ : D Λ X} {K : D Λ Y}
    {φ : DerivedArrowOver j 0 K₀ K} (hc : φ.IsCartesianOfDegree) {J : D Λ Y} {e : DerivedArrowOver j 0 K₀ J} (he : e.IsExt0) :
    ∃ (R : D Λ Y) (_ : Tri J K R), VanOn R (Set.range j) := by
  have sq : IsPullback j (𝟙 X) (𝟙 Y) j := IsPullback.of_vert_isIso ⟨by simp⟩
  obtain ⟨a, ha, -⟩ := he.bij sq φ hc 0 (DerivedArrowOver.id K₀)
  obtain ⟨γ, hγ⟩ := ((DerivedArrowOver.cart_isCartesianOfDegree j K).bij (𝟙 X) j (by simp) 0 0 (by simp) K₀).2 φ
  have hγ' : γ.comp (DerivedArrowOver.cartesianArrow j K) j 0 = φ := hγ
  have hγc : γ.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := j) (k := 0) (by simp) (by simp) (by rw [hγ']; exact hc)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  rw [← hγ', DerivedArrowOver.comp_assoc (ef := j) (fg := j) (efg := j ≫ 𝟙 Y) (a := 0) (b := 0) (c := 0) _ _ _
    (by simp) (by simp) rfl (by simp) (by simp) (by simp)] at ha
  have h1 : (γ.comp ((DerivedArrowOver.cartesianArrow j K).comp a j 0) (j ≫ 𝟙 Y) 0).IsCartesianOfDegree := by
    rw [ha]; exact (DerivedArrowOver.id_isCartesianOfDegree K₀).comp he.1 _ _
  have ha' : ((DerivedArrowOver.cartesianArrow j K).comp a j 0).IsCartesianOfDegree := hγc.of_comp_left' (by simp) h1
  obtain ⟨R, T, hT⟩ := Tri.exists_cone a
  refine ⟨R, T, ?_⟩
  obtain ⟨T', hA⟩ := Tri.exists_pull (T' := T) j (DerivedArrowOver.cartesianArrow j J) (DerivedArrowOver.cartesianArrow j K) (DerivedArrowOver.cartesianArrow j R)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have h2 : (T'.a.comp (DerivedArrowOver.cartesianArrow j J) j 0).IsCartesianOfDegree := by rw [hA.a, hT]; exact ha'
  have h3 : T'.a.IsCartesianOfDegree := DerivedArrowOver.IsCartesianOfDegree.of_comp (fg := j) (k := 0) (by simp) (by simp) h2 (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  exact vanOn_of_open ((Tri.isCartesianOfDegree_a_iff T').1 h3)

theorem inv_pow_spec_field₂ {κ : Type} [Field κ] {l : ℕ} (hl : (l : κ) ≠ 0) (k : ℕ) : Inv (l ^ k) (Sp κ) := by
  have : IsUnit ((l ^ k : ℕ) : κ) := by push_cast; exact (Ne.isUnit (pow_ne_zero k hl))
  have := this.map (Scheme.ΓSpecIso (CommRingCat.of κ)).inv.hom
  unfold Inv; simpa using this

section
variable {l k : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

def StalkSt (Λ : Type) [CommRing Λ] (Q : P1 (Sp κ)) : Prop :=
  ∀ (F : Sh Λ Q.A) (K : D Λ Q.P) (φ : DerivedArrowOver Q.j 0 ((singleTerm₂ Λ _).obj F) K), φ.IsPush → ∀ i : Sp κ ⟶ Q.P,
    Set.range i = (Set.range Q.j)ᶜ → ((derivedEtalePullback Λ i).obj K).IsLE 1

theorem affineLine_cohomology_subsingleton_of_two_lt [Coef Λ l k] (hl : (l : κ) ≠ 0) (Q : P1 (Sp κ)) (hd : SmoothOfRelativeDimension 1 Q.p) (hst : StalkSt Λ Q)
    (F : Sh Λ Q.A) (n : ℤ) (hn : 2 < n) : Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ _).obj F) n) := by
  have := Q.op; have := Q.pr
  obtain ⟨K, φ, -, hφ⟩ := DerivedArrowOver.exists_push Q.j ((singleTerm₂ Λ Q.A).obj F) 0
  obtain ⟨J, e, he, hJ1, hJ2⟩ := exists_isExt0 Q.j ((singleTerm₂ Λ Q.A).obj F)
  obtain ⟨R, T, hR⟩ := exists_triangle_vanOn_of_isExt0 (hφ.isCartesianOfDegree_open (bounded_single₂ F)) he
  obtain ⟨i, -, hic, hir⟩ := Q.exists_inf
  have hRp : (DerivedArrowOver.cartesianArrow i R).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i R).isPush_closed (by rw [hir, compl_compl]; exact hR)
  have hJi : IsZero ((derivedEtalePullback Λ i).obj J) := he.2 ⟨κ, i⟩ (by show i _ ∈ _; rw [← hir]; exact ⟨_, rfl⟩)
  obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) i (DerivedArrowOver.cartesianArrow i J) (DerivedArrowOver.cartesianArrow i K) (DerivedArrowOver.cartesianArrow i R)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have hb : T'.b.IsPush := (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((Tri.isCartesianOfDegree_b_iff T').2 hJi)
  have hiK := hst F K φ hφ i hir
  have hiR : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ i).obj R) n) := by
    have := (isLE_iff_hypercohomology _ 1).1 hiK n (by omega)
    exact (hb.acyc n n (by omega)).2.subsingleton
  have hRn : Subsingleton (EtaleHypercohomology R n) := (hRp.acyc n n (by omega)).1.subsingleton
  have : J.IsGE 0 := hJ1 0 inferInstance
  have : J.IsLE 0 := hJ2 0 inferInstance
  obtain ⟨G, a, ha⟩ := exists_single_isCartesianOfDegree J 0
  have hGn := Good.cd hl ⟨hd, Q.pr, properBaseChange_projLine (inv_pow_spec_field₂ hl k) Q⟩ G n (by omega)
  have hJn : Subsingleton (EtaleHypercohomology J n) :=
    (((DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ha).acyc n n (by omega)).2.subsingleton
  have hKn := subsingleton_cohomology_triangle_middle T n hJn hRn
  exact (hφ.acyc n n (by omega)).2.subsingleton
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {W X Y Z : SmallScheme₂}

theorem Tri.triangle_third_isLE_zero {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) [K₁.IsLE 0] [K₂.IsLE 0] : K₃.IsLE 0 := by
  refine isLE_of_small _ _ fun x _ => ?_
  obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x K₁) (DerivedArrowOver.cartesianArrow x.x K₂) (DerivedArrowOver.cartesianArrow x.x K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have s1 : ((derivedEtalePullback Λ x.x).obj K₁).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.x K₁) 0 0 (add_zero _)
  have s2 : ((derivedEtalePullback Λ x.x).obj K₂).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.x K₂) 0 0 (add_zero _)
  exact (isLE_iff_hypercohomology _ _).2 fun m hm =>
    subsingleton_cohomology_triangle_third T' m ((isLE_iff_hypercohomology _ _).1 s1 (m + 1) (by omega)) ((isLE_iff_hypercohomology _ _).1 s2 m hm)

theorem subsingleton_HH_of_isZero_complex {K : D Λ X} (h : IsZero K) (n : ℤ) : Subsingleton (EtaleHypercohomology K n) :=
  sub_of_all_zero fun c => ((shiftFunctor (D Λ X) n).map_isZero h).eq_of_tgt c.hom 0

theorem Tri.triangle_third_isGE_zero_of_vanOn {K₁ K₂ K₃ : D Λ X} (T : Tri K₁ K₂ K₃) [K₂.IsGE 0] (S : Set X) (h₁ : VanOn K₁ Sᶜ)
    (h₃ : VanOn K₃ S) : K₃.IsGE 0 := by
  refine isGE_of_small _ _ fun x _ => (isGE_iff_hypercohomology _ _).2 fun m hm => ?_
  by_cases hx : x.pt ∈ S
  · exact subsingleton_HH_of_isZero_complex (h₃ x hx) m
  obtain ⟨T', -⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x K₁) (DerivedArrowOver.cartesianArrow x.x K₂) (DerivedArrowOver.cartesianArrow x.x K₃)
    (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
  have s2 : ((derivedEtalePullback Λ x.x).obj K₂).IsGE 0 := IsCartesianOfDegree.isGE (DerivedArrowOver.cart_isCartesianOfDegree x.x K₂) 0 0 (add_zero _)
  exact subsingleton_cohomology_triangle_third T' m (subsingleton_HH_of_isZero_complex (h₁ x hx) _) (subsingleton_cohomology_of_isGE _ 0 m hm)

theorem subsingleton_cohomology_of_finite_support {κ : Type} [Field κ] [IsAlgClosed κ] (i : Z ⟶ X) [IsClosedImmersion i] (f : Z ⟶ Sp κ)
    [IsFinite f] (R : D Λ X) [R.IsLE 0] (hR : VanOn R (Set.range i)ᶜ) (n : ℤ) (hn : 0 < n) :
    Subsingleton (EtaleHypercohomology R n) := by
  have hp : (DerivedArrowOver.cartesianArrow i R).IsPush := (DerivedArrowOver.cart_isCartesianOfDegree i R).isPush_closed hR
  have s1 : ((derivedEtalePullback Λ i).obj R).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree i R) 0 0 (add_zero _)
  have : ∀ x : {x : Sp κ ⟶ Z // x ≫ f = 𝟙 _}, Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ x.1).obj ((derivedEtalePullback Λ i).obj R)) n) := fun x =>
    (isLE_iff_hypercohomology _ 0).1 (IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.1 _) 0 0 (add_zero _)) n hn
  have : Subsingleton (EtaleHypercohomology ((derivedEtalePullback Λ i).obj R) n) := (HH_finite_scheme_bijective_points f ((derivedEtalePullback Λ i).obj R) n).2.1.subsingleton
  exact (hp.acyc n n (by omega)).1.subsingleton

theorem DerivedArrowOver.zero_act {f : X ⟶ Y} {m n k : ℤ} {K : D Λ X} {L : D Λ Y} (c : EtaleHypercohomology L n) (h : m + n = k) :
    (0 : DerivedArrowOver f m K L).act c k = 0 := by
  have := DerivedArrowOver.smul_act (0 : Λ) (0 : DerivedArrowOver f m K L) c h
  rwa [zero_smul, zero_smul] at this

theorem subsingleton_H0_extensionByZero {j : X ⟶ Y} [IsOpenImmersion j] {J : D Λ Y} {e : DerivedArrowOver j 0 (done Λ X) J} (he : e.IsExt0)
    (htop : ∀ T : Set Y, IsClopen T → T ⊆ Set.range j → T = ∅) : Subsingleton (EtaleHypercohomology J 0) := by
  obtain ⟨R, T, hR⟩ := exists_triangle_vanOn_of_isExt0 (DerivedArrowOver.cst_isCartesianOfDegree (f := j) (ModuleCat.of Λ Λ)) he
  have hge : R.IsGE 0 := T.triangle_third_isGE_zero_of_vanOn _ he.2 hR
  refine sub_of_all_zero fun c => ?_
  have h0 : T.a.act c 0 = 0 := by
    set g := lcEquiv Y (ModuleCat.of Λ Λ) (T.a.act c 0) with hg
    have hv : ∀ y, y ∉ Set.range j → g y = 0 := by
      intro y hy
      obtain ⟨x, rfl, -⟩ := exists_small y
      have h1 := lcEquiv_act x.x (ModuleCat.of Λ Λ) (T.a.act c 0) (IsLocalRing.closedPoint x.Ω)
      rw [DerivedArrowOver.act_act (ef := x.x) (d := 0) _ _ _ (by simp) (by simp) (by simp) (by simp)] at h1
      have h2 : (DerivedArrowOver.cst x.x (ModuleCat.of Λ Λ)).comp T.a x.x 0 = 0 := (he.2 x hy).eq_of_src _ _
      rw [h2, DerivedArrowOver.zero_act _ (by simp), map_zero] at h1
      exact h1.symm
    have hT := htop {y | g y = 0}ᶜ (g.isLocallyConstant.isClopen_fiber 0).compl
      (fun y hy => by by_contra h; exact hy (hv y h))
    apply (lcEquiv Y (ModuleCat.of Λ Λ)).injective
    rw [map_zero]; ext y
    by_contra h
    have : y ∈ ({y | g y = 0}ᶜ : Set Y) := h
    rw [hT] at this; exact this
  rw [DerivedArrowOver.act_id_map _ _ (by simp)] at h0
  obtain ⟨y, hy⟩ := T.ex₁ (-1) 0 (by omega) _ c h0
  rw [← hy, cohomology_eq_zero_of_isGE R 0 (-1) (by omega) y]
  simp

section
variable {l k : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]
theorem h2_open_curve [Coef Λ l k] (hl : (l : κ) ≠ 0) (j : X ⟶ Y) [IsOpenImmersion j] (f : Y ⟶ Sp κ) [IsProper f]
    (hf : UniversalPushforwardBaseChange Λ f) [SmoothOfRelativeDimension 1 (j ≫ f)]
    (htop : ∀ T : Set Y, IsClopen T → T ⊆ Set.range j → T = ∅) : Subsingleton (EtaleHypercohomology (done Λ X) 2) := by
  obtain ⟨J, e, he, hJ1, hJ2⟩ := exists_isExt0 j (done Λ X)
  have : J.IsGE 0 := hJ1 0 inferInstance
  have : J.IsLE 0 := hJ2 0 inferInstance
  have h0 := subsingleton_H0_extensionByZero he htop
  obtain ⟨t, ht⟩ := poincare_open (d := 1) hl j f hf he
  have h2 : Subsingleton (DerivedArrowOver (𝟙 Y) 2 J J) := (ht J 0 0 he.2 0 2 (by simp)).1.subsingleton
  have sq : IsPullback j (𝟙 X) (𝟙 Y) j := IsPullback.of_vert_isIso ⟨by simp⟩
  refine sub_of_all_zero fun b => ?_
  obtain ⟨a, ha, -⟩ := he.bij sq e he.1 2 b
  rw [Subsingleton.elim a 0, DerivedArrowOver.comp_zero] at ha
  refine (he.1.bij (𝟙 X) (j ≫ 𝟙 Y) (by simp) 2 2 (by simp) _).1 ?_
  show b.comp e _ _ = (0 : EtaleHypercohomology (done Λ X) 2).comp e _ _
  rw [DerivedArrowOver.zero_comp]; exact ha.symm
end
end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ} {κ : Type} [Field κ] [IsAlgClosed κ]

theorem exists_generic {U C A : SmallScheme₂} [IrreducibleSpace A] (u : U ⟶ C) (hu : DenseRange u) (h : U ⟶ A) [Etale h]
    (W : Set C) (hW : IsOpen W) (hne : W.Nonempty) : ∃ y, u y ∈ W ∧ h y = genericPoint A := by
  have h1 : IsOpen (h '' (u ⁻¹' W)) := h.isOpenMap _ (hW.preimage u.continuous)
  obtain ⟨y, hy⟩ := hu.exists_mem_open hW hne
  exact ((genericPoint_spec A).mem_open_set_iff h1).2 ⟨h y, trivial, y, hy, rfl⟩

theorem boundary_ne {U C A : SmallScheme₂} [IrreducibleSpace A] (u : U ⟶ C) (hu : DenseRange u) (π : C ⟶ A) [IsFinite π]
    [Etale (u ≫ π)] : π '' (Set.range u)ᶜ ≠ Set.univ := by
  intro he
  obtain ⟨x, hx, hx'⟩ : genericPoint A ∈ π '' (Set.range u)ᶜ := by rw [he]; trivial
  obtain ⟨W, hW, hW'⟩ := isDiscrete_iff_forall_mem_exists_isOpen.1 (π.isDiscrete_preimage_singleton (genericPoint A)) x hx'
  have hxW : x ∈ W := by
    have : x ∈ W ∩ π ⁻¹' {genericPoint A} := by rw [hW']; rfl
    exact this.1
  obtain ⟨y, hy, hy'⟩ := exists_generic u hu (u ≫ π) W hW ⟨x, hxW⟩
  have : u y ∈ W ∩ π ⁻¹' {genericPoint A} := ⟨hy, by rw [← hy']; simp⟩
  rw [hW'] at this
  exact hx ⟨y, this⟩

theorem exists_isEtaleShriek_subsingleton_cohomology_two [Coef Λ l k] (hC : StCurve) (hl : (l : κ) ≠ 0) (Q : P1 (Sp κ)) (U : SmallScheme₂) [IsAffine U] (h : U ⟶ Q.A)
    [Etale h] : ∃ (L : D Λ Q.A) (η : done Λ U ⟶ (derivedEtalePullback Λ h).obj L), IsEtaleShriek η ∧ L.IsGE 0 ∧ L.IsLE 0 ∧
      Subsingleton (EtaleHypercohomology L 2) := by
  have := Q.op; have := Q.pr; have := Q.a1.irr; have := Q.a1.isAffine
  obtain ⟨C, π, u, hπ, hu, hw, hd, hsm⟩ := hC κ Q U h
  let j₀ := pullback.fst π Q.j
  let π₀ := pullback.snd π Q.j
  let u₀ : U ⟶ pullback π Q.j := pullback.lift u h hw
  have e1 : u₀ ≫ j₀ = u := pullback.lift_fst _ _ _
  have e2 : u₀ ≫ π₀ = h := pullback.lift_snd _ _ _
  have : IsOpenImmersion (u₀ ≫ j₀) := by rw [e1]; exact hu
  have : IsOpenImmersion u₀ := IsOpenImmersion.of_comp u₀ j₀
  have : Etale (u₀ ≫ π₀) := by rw [e2]; infer_instance
  have : IsAffine (pullback π Q.j) := isAffine_of_isAffineHom π₀
  have : IsQuasiCompactSeparated Q.A := IsQuasiCompactSeparated.of_isAffine
  have hd₀ : DenseRange u₀ := by
    have h1 : Dense (j₀ ⁻¹' Set.range u) := hd.preimage j₀.isOpenEmbedding.isOpenMap
    refine h1.mono ?_
    rintro x ⟨y, hy⟩
    exact ⟨y, j₀.isOpenEmbedding.injective (by rw [← hy, ← e1]; simp)⟩
  have : SmoothOfRelativeDimension 1 (j₀ ≫ π ≫ Q.p) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (j₀ ≫ π ≫ Q.p))
  have h2 : Subsingleton (EtaleHypercohomology (done Λ (pullback π Q.j)) 2) := by
    refine h2_open_curve hl j₀ (π ≫ Q.p) ((universalPushforwardBaseChange_integral π).comp (properBaseChange_projLine (inv_pow_spec_field₂ hl k) Q)) fun T hT hTs => ?_
    by_contra hne
    obtain ⟨y, hy, hy'⟩ := exists_generic u hd h T hT.isOpen (Set.nonempty_iff_ne_empty.2 hne)
    have hcl : IsClosed (π '' T) := π.isClosedMap _ hT.isClosed
    have hsub : π '' T ⊆ Set.range Q.j := by
      rintro _ ⟨x, hx, rfl⟩
      have := hTs hx
      rwa [Scheme.Pullback.range_fst] at this
    have hη : Q.j (genericPoint Q.A) ∈ π '' T := ⟨u y, hy, by
      rw [← hy', ← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]⟩
    apply Q.not_closed
    have : Set.range Q.j = π '' T := by
      refine Set.Subset.antisymm ?_ hsub
      rintro _ ⟨a, rfl⟩
      exact ((genericPoint_specializes a).map Q.j.continuous).mem_closed hcl hη
    rwa [this]
  obtain ⟨B, e, he, hB1, hB2⟩ := exists_isExt0 u₀ (done Λ U)
  have : B.IsGE 0 := hB1 0 inferInstance
  have : B.IsLE 0 := hB2 0 inferInstance
  obtain ⟨R, T, hR⟩ := exists_triangle_vanOn_of_isExt0 (DerivedArrowOver.cst_isCartesianOfDegree (f := u₀) (ModuleCat.of Λ Λ)) he
  have : R.IsLE 0 := T.triangle_third_isLE_zero
  obtain ⟨V, v, f, hv, hf, hS⟩ := Q.a1.exists_fin (π₀ '' (Set.range u₀)ᶜ)
    (π₀.isClosedMap _ u₀.isOpenEmbedding.isOpen_range.isClosed_compl) (boundary_ne u₀ hd₀ π₀)
  have h1 : Subsingleton (EtaleHypercohomology R 1) := by
    refine subsingleton_cohomology_of_finite_support (pullback.fst π₀ v) (pullback.snd π₀ v ≫ f) R (fun x hx => hR x ?_) 1 one_pos
    by_contra hx'
    apply hx
    rw [Scheme.Pullback.range_fst]
    exact hS ⟨_, hx', rfl⟩
  have hB : Subsingleton (EtaleHypercohomology B 2) := subsingleton_cohomology_triangle_first T 2 h1 h2
  obtain ⟨L, φ, hφ, hL1, hL2⟩ := exists_push_integral π₀ B
  obtain ⟨η, hη, -⟩ := isEtaleShriek_of_compactification (universalPushforwardBaseChange_integral π₀) (bounded_single₂ _) he hφ
  have key : ∀ (g : U ⟶ Q.A) (_ : u₀ ≫ π₀ = g), ∃ η : done Λ U ⟶ (derivedEtalePullback Λ g).obj L, IsEtaleShriek η := by
    intro g e; subst e; exact ⟨η, hη⟩
  obtain ⟨η', hη'⟩ := key h e2
  exact ⟨L, η', hη', hL1 0 inferInstance, hL2 0 inferInstance, (hφ.acyc 2 2 (by omega)).1.subsingleton⟩

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite Pretriangulated
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {X Y : SmallScheme₂} {l k : ℕ}

theorem subsingleton_cohomology_of_generators [IsAffine X] (d : ℤ) (hcd : ∀ (F : Sh Λ X) n, d < n → Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) n))
    (hgen : ∀ (U : SmallScheme₂) [IsAffine U] (h : U ⟶ X) [Etale h], ∃ (L : D Λ X) (η : done Λ U ⟶ (derivedEtalePullback Λ h).obj L),
      IsEtaleShriek η ∧ L.IsGE 0 ∧ L.IsLE 0 ∧ Subsingleton (EtaleHypercohomology L d)) (F : Sh Λ X) :
    Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj F) d) := by
  have : IsQuasiCompactSeparated X := IsQuasiCompactSeparated.of_isAffine
  have H : ∀ i : (Σ u : SmallModel.{0} X.AffineEtale, F.obj.obj (op (smallEt X u))), ∃ (S : Sh Λ X) (m : S ⟶ F),
      Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ X).obj S) d) ∧ ∀ (R : D Λ X) (q : (singleTerm₂ Λ X).obj F ⟶ R), (singleTerm₂ Λ X).map m ≫ q = 0 →
        (hpMap q (eh (smallEt X i.1))).act ((etSec F _).symm i.2) 0 = 0 := fun i => by
    obtain ⟨L, η, hη, _, _, hL⟩ := hgen _ (eh (smallEt X i.1))
    exact gen_one hη d hL F _
  choose S m hS hm using H
  obtain ⟨G, Φ, hG, hΦ⟩ := exists_sheaf_factor_subsingleton_cohomology S d hS m
  obtain ⟨R, q, c, hT⟩ := distinguished_cocone_triangle ((singleTerm₂ Λ X).map Φ)
  let T : Tri ((singleTerm₂ Λ X).obj G) ((singleTerm₂ Λ X).obj F) R := ⟨_, _, _, ⟨_, q, c, hT, rfl, rfl, rfl⟩⟩
  have hq : (singleTerm₂ Λ X).map Φ ≫ q = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hq' : ∀ i, (singleTerm₂ Λ X).map (m i) ≫ q = 0 := fun i => by
    obtain ⟨a, ha⟩ := hΦ i
    rw [← ha, Functor.map_comp, Category.assoc, hq, comp_zero]
  have h0 : R.IsLE 0 := T.triangle_third_isLE_zero
  have h1 : R.IsLE (-1) := by
    refine isLE_of_small _ _ fun x _ => (isLE_iff_hypercohomology _ _).2 fun n hn => ?_
    have s3 : ((derivedEtalePullback Λ x.x).obj R).IsLE 0 := IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.x R) 0 0 (add_zero _)
    rcases (show n = 0 ∨ 0 < n by omega) with rfl | hn'
    swap
    · exact (isLE_iff_hypercohomology _ _).1 s3 n hn'
    obtain ⟨T', hA⟩ := Tri.exists_pull (T' := T) x.x (DerivedArrowOver.cartesianArrow x.x _) (DerivedArrowOver.cartesianArrow x.x _) (DerivedArrowOver.cartesianArrow x.x _)
      (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _) (DerivedArrowOver.cart_isCartesianOfDegree _ _)
    have hb : T'.b = hpMap q x.x :=
      ((DerivedArrowOver.cart_isCartesianOfDegree x.x _).bij (𝟙 _) x.x (by simp) 0 0 (by simp) _).1 (hA.b.trans (hpMap_comp_cart q x.x).symm)
    have s1 : ((derivedEtalePullback Λ x.x).obj ((singleTerm₂ Λ X).obj G)).IsLE 0 :=
      IsCartesianOfDegree.isLE (DerivedArrowOver.cart_isCartesianOfDegree x.x _) 0 0 (add_zero _)
    have := (isLE_iff_hypercohomology _ _).1 s1 1 one_pos
    refine sub_of_all_zero fun z => ?_
    obtain ⟨w, hw⟩ := T'.ex₃ 0 1 (by simp) _ z (Subsingleton.elim _ _)
    obtain ⟨u, b, hb', y, rfl⟩ := stalk_from_small _ (bounded_single₂ F) x 0 w
    obtain ⟨s, rfl⟩ := (etSec F _).symm.surjective y
    rw [← hw, hb, ← DerivedArrowOver.act_id_map _ _ (by simp)]
    exact hpMap_res q _ b _ hb' _ (hm ⟨u, s⟩ R q (hq' _))
  exact subsingleton_cohomology_triangle_middle T d hG (subsingleton_HH_of_sheaf_vanishing d hcd R (T.bdd₃ (bounded_single₂ _) (bounded_single₂ _)) (-1) d (by omega))

theorem AV.one_of_stalk [Coef Λ l k] (hC : StCurve)
    (hst : ∀ (κ : Type) [Field κ] [IsAlgClosed κ], (l : κ) ≠ 0 → ∀ Q : P1 (Sp κ), StalkSt Λ Q) : AV Λ 1 :=
  AV.of_aff fun e he κ _ _ hl A a t ht F n hn => by
    have tr : ∀ {B : SmallScheme₂} (b : B ⟶ A) [IsIso b], Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ B).obj ((pb Λ b).obj F)) n) →
        Subsingleton (EtaleHypercohomology ((singleTerm₂ Λ A).obj F) n) := fun b _ h => by
      have c1 : (DerivedArrowOver.ofSh (𝟙 ((pb Λ b).obj F)) : DerivedArrowOver b 0 _ ((singleTerm₂ Λ A).obj F)).IsPush :=
        (DerivedArrowOver.isPush_iff_isCartesianOfDegree _).2 ((DerivedArrowOver.ofSh_isCartesianOfDegree _).2 inferInstance)
      exact (c1.acyc n n (by simp)).1.subsingleton
    rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl
    · obtain ⟨b, hb, hab⟩ := ht.isIso_zero
      have : IsIso b := ⟨⟨a, hb, hab⟩⟩
      exact tr b (subsingleton_cohomology_of_isSepClosed _ n (by simpa using hn))
    obtain ⟨Q⟩ := P1.nonempty (Sp κ)
    have := Q.a1.isAffine
    obtain ⟨φ, _, -⟩ := ht.iso' Q.a1.fin
    refine tr φ ?_
    have h1 := affineLine_cohomology_subsingleton_of_two_lt hl Q Q.smooth (hst κ hl Q)
    rcases (show n = 2 ∨ 2 < n by omega) with rfl | hn'
    · exact subsingleton_cohomology_of_generators 2 h1 (fun U _ h _ => exists_isEtaleShriek_subsingleton_cohomology_two hC hl Q U h) _
    · exact h1 _ n hn'

end EtaleCohomologyTheory
end
end
section
open CategoryTheory Limits AlgebraicGeometry Opposite
noncomputable section
namespace EtaleCohomologyTheory
variable {Λ : Type} [CommRing Λ] {l k : ℕ}

theorem stalkSt_of_loc (hA : AffSt) (hloc : LocSt Λ l 0) {κ : Type} [Field κ] [IsAlgClosed κ] (hl : (l : κ) ≠ 0)
    (Q : P1 (Sp κ)) : StalkSt Λ Q := by
  intro F K φ hφ i hi
  have := Q.op'
  have h1 : i (IsLocalRing.closedPoint κ) ∉ Set.range Q.j := by
    rw [← Set.mem_compl_iff, ← hi]; exact ⟨_, rfl⟩
  obtain ⟨w, hw⟩ := exists_lift_spec_field_of_isOpenImmersion Q.j' i ((Q.cov _).resolve_left h1)
  have h2 := isLE_stalk_at_infinity hA hloc hl (isAff_id_elim0 _) Q F hφ w (by subst hw; exact h1)
  exact (isLE_pullback_iff_of_cartesian w (DerivedArrowOver.cart_isCartesianOfDegree Q.j' K) i hw 1).2 h2

theorem AV.one_of_loc [Coef Λ l k] (hC : StCurve) (hA : AffSt) (hloc : LocSt Λ l 0) : AV Λ 1 :=
  AV.one_of_stalk hC fun _ _ _ hl Q => stalkSt_of_loc hA hloc hl Q

end EtaleCohomologyTheory
end
end
