import Gln.AlgebraicGeometry.BlowUps.Defs

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open HomogeneousLocalization FlatteningTheory.Chow

universe u

namespace BlowUps.StandardCharts

lemma map_mem {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) {s : Set A} {T : Subring B}
    {z : A} (hz : z ∈ Subring.closure s) (h : ∀ a ∈ s, f a ∈ T) : f z ∈ T :=
  (Subring.closure_le (t := T.comap f)).2 h hz

lemma gen_of {X Y S P B : Scheme.{u}} [IsAffine S] [IsAffine B] {f : Y ⟶ S} {g : Y ⟶ P} {a : S ⟶ B}
    {b : P ⟶ B} (h : IsPullback f g a b) [IsAffineHom g] (i : X ⟶ Y) [IsClosedImmersion i]
    (D : P.Opens) (hD : IsAffineOpen D) :
    Subring.closure (Set.range ((i ≫ f).appLE ⊤ ((i ≫ g) ⁻¹ᵁ D) le_top).hom ∪
      Set.range ((i ≫ g).app D).hom) = ⊤ := by
  have H := CommRingCat.closure_range_union_range_eq_top_of_isPushout
    ((isIso_pushoutSection_iff h (US := ⊤) (UT := D) (UX := ⊤) le_top le_top (UY := g ⁻¹ᵁ D)
      (by simp)).1
      (isIso_pushoutSection_of_isAffineOpen _ _ _ _ (isAffineOpen_top _) hD (isAffineOpen_top _)))
  refine top_le_iff.1 fun z _ => ?_
  obtain ⟨w, rfl⟩ := i.app_surjective _ (hD.preimage g) z
  refine map_mem (i.app _).hom (H.ge (Subring.mem_top w)) ?_
  rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
  · refine Subring.subset_closure (Or.inl ⟨r, ?_⟩)
    rw [Scheme.Hom.app_eq_appLE]
    exact congr($(Scheme.Hom.appLE_comp_appLE i f ⊤ (g ⁻¹ᵁ D) _ le_top le_rfl).hom r).symm
  · refine Subring.subset_closure (Or.inr ⟨r, ?_⟩)
    rw [Scheme.Hom.appLE_eq_app]
    rfl

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] {τ : Type u} (x : τ → A) (hx : ∀ a, x a ∈ 𝒜 1)

lemma basicOpen_frac (a c : τ) :
    (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 (x c) (frac 𝒜 x hx a c)) =
      Proj.basicOpen 𝒜 (x c) ⊓ Proj.basicOpen 𝒜 (x a) := by
  have e : frac 𝒜 x hx a c = Away.isLocalizationElem (hx c) (hx a) := by
    ext
    simp [frac]
  have h : (Proj.basicOpen 𝒜 (x c)).ι ⁻¹ᵁ
      (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 (x c) (frac 𝒜 x hx a c)) =
      (Proj.basicOpen 𝒜 (x c)).ι ⁻¹ᵁ Proj.basicOpen 𝒜 (x a) := by
    rw [← Scheme.Opens.toSpecΓ_preimage_basicOpen]
    change Proj.basicOpenToSpec 𝒜 (x c) ⁻¹ᵁ PrimeSpectrum.basicOpen (frac 𝒜 x hx a c) = _
    rw [e, ← Proj.awayι_preimage_basicOpen 𝒜 (hx c) one_pos (hx a) one_pos,
      ← Scheme.Hom.comp_preimage, Proj.awayι, ← Proj.basicOpenIsoSpec_hom 𝒜 _ (hx c) one_pos,
      Iso.hom_inv_id_assoc]
  refine le_antisymm (fun p hp => ?_) fun p hp => (SetLike.ext_iff.1 h ⟨p, hp.1⟩).2 hp.2
  have hc := (Proj 𝒜).basicOpen_le _ hp
  exact ⟨hc, (SetLike.ext_iff.1 h ⟨p, hc⟩).1 hp⟩

lemma closure_frac [Finite τ] (h1 : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤)
    (h0 : ∀ r : 𝒜 0, ∃ m : ℤ, r = m) (c : τ) (z : Away 𝒜 (x c)) :
    z ∈ Subring.closure (Set.range fun a => frac 𝒜 x hx a c) := by
  have := Fintype.ofFinite τ
  have hz := (Away.span_mk_prod_pow_eq_top (hx c) x h1 (fun _ => 1) hx).ge (Submodule.mem_top (x := z))
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n, d, hd, rfl⟩ := h
    have e : ∏ a, frac 𝒜 x hx a c ^ d a ∈ Subring.closure (Set.range fun a => frac 𝒜 x hx a c) :=
      prod_mem fun a _ => pow_mem (Subring.subset_closure (Set.mem_range_self a)) _
    convert e using 1
    ext
    rw [← HomogeneousLocalization.algebraMap_apply (∏ a, _), map_prod]
    simp only [map_pow, HomogeneousLocalization.algebraMap_apply, frac, Away.val_mk,
      Localization.mk_pow, Localization.mk_prod]
    congr 1
    obtain rfl : ∑ a, d a = n := by simpa using hd
    ext
    simp [Finset.prod_pow_eq_pow_sum]
  | zero => exact zero_mem _
  | add _ _ _ _ h h' => exact add_mem h h'
  | smul r _ _ h =>
    obtain ⟨m, rfl⟩ := h0 r
    rw [Int.cast_smul_eq_zsmul]
    exact zsmul_mem h m

lemma germ_awayMap {X : Scheme.{u}} (q : X ⟶ Proj 𝒜) {f g y : A} (hg : g ∈ 𝒜 1) (e : y = f * g)
    (p : X) (hp : p ∈ q ⁻¹ᵁ Proj.basicOpen 𝒜 y) (hp' : p ∈ q ⁻¹ᵁ Proj.basicOpen 𝒜 f)
    (s : Away 𝒜 f) :
    (Proj.awayToSection 𝒜 y ≫ q.app _ ≫ X.presheaf.germ _ p hp).hom (awayMap 𝒜 hg e s) =
      X.presheaf.germ _ p hp' (q.app _ (Proj.awayToSection 𝒜 f s)) := by
  have : CommRingCat.ofHom (awayMap 𝒜 hg e) ≫ Proj.awayToSection 𝒜 y ≫ q.app _ ≫
      X.presheaf.germ _ p hp = Proj.awayToSection 𝒜 f ≫ q.app _ ≫ X.presheaf.germ _ p hp' := by
    rw [Proj.awayMap_awayToSection_assoc, q.naturality_assoc]
    congr 2
    exact X.presheaf.germ_res _ p hp
  exact congr($(this).hom s)

include hx in
theorem strong [Finite τ] (h1 : Algebra.adjoin (𝒜 0) (Set.range x) = ⊤)
    (h0 : ∀ r : 𝒜 0, ∃ m : ℤ, r = m) {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (i : X ⟶ pullback (terminal.from (Spec (.of k))) (terminal.from (Proj 𝒜)))
    [IsClosedImmersion i] :
    ∃ (y : τ → X.functionField) (W : τ → X.affineOpens) (t : ∀ c, τ → Γ(X, (W c).1)),
      Strong (i ≫ pullback.fst _ _) y W t := by
  let q : X ⟶ Proj 𝒜 := i ≫ pullback.snd _ _
  have hD c := Proj.isAffineOpen_basicOpen 𝒜 (x c) (hx c) one_pos
  have hc (p : X) : ∃ c, q p ∈ Proj.basicOpen 𝒜 (x c) := Opens.mem_iSup.1
    ((Proj.iSup_basicOpen_eq_top' 𝒜 x (fun a => ⟨1, hx a⟩) h1).ge (Set.mem_univ (q p)))
  obtain ⟨o, ho⟩ : ∃ c, genericPoint X ∈ q ⁻¹ᵁ Proj.basicOpen 𝒜 (x c) := hc _
  have : IsAffineHom (pullback.snd (terminal.from (Spec (.of k))) (terminal.from (Proj 𝒜))) :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (.of_hasPullback _ _) inferInstance
  have : IsAffineHom q := by unfold q; infer_instance
  let t (c a : τ) : Γ(X, q ⁻¹ᵁ Proj.basicOpen 𝒜 (x c)) :=
    q.app _ (Proj.awayToSection 𝒜 (x c) (frac 𝒜 x hx a c))
  have h11 c : t c c = 1 := by simp only [t, frac_self, map_one]
  refine ⟨fun e => X.presheaf.germ _ _ ho (t o e), fun c => ⟨_, (hD c).preimage q⟩, t, hc,
    fun c a => ?_, fun c => ?_, fun c _ => ?_⟩
  · rw [← Scheme.preimage_basicOpen, basicOpen_frac]
    rfl
  · refine top_le_iff.1 ((gen_of (.of_hasPullback _ _) i _ (hD c)).ge.trans
      (Subring.closure_le.2 ?_))
    rintro _ (h | ⟨r, rfl⟩)
    · exact Subring.subset_closure (Or.inl h)
    obtain ⟨s, rfl⟩ :=
      (Proj.basicOpenIsoAway 𝒜 (x c) (hx c) one_pos).commRingCatIsoToRingEquiv.surjective r
    refine map_mem (Proj.awayToSection 𝒜 (x c) ≫ q.app _).hom (closure_frac 𝒜 x hx h1 h0 c s) ?_
    rintro _ ⟨a, rfl⟩
    exact Subring.subset_closure (Or.inr ⟨a, rfl⟩)
  · have key (hp : genericPoint X ∈ q ⁻¹ᵁ Proj.basicOpen 𝒜 (x c)) (e : τ) :
        X.presheaf.germ _ _ hp (t c e) * X.presheaf.germ _ _ ho (t o c) =
          X.presheaf.germ _ _ ho (t o e) := by
      have hm : genericPoint X ∈ q ⁻¹ᵁ Proj.basicOpen 𝒜 (x c * x o) := by
        rw [Proj.basicOpen_mul]
        exact ⟨hp, ho⟩
      have := congrArg (Proj.awayToSection 𝒜 _ ≫ q.app _ ≫ X.presheaf.germ _ _ hm).hom
        (frac_mul 𝒜 x hx e c c o)
      rwa [frac_self, map_one, one_mul, map_mul, germ_awayMap 𝒜 q _ _ _ _ hp,
        germ_awayMap 𝒜 q _ _ _ _ ho, germ_awayMap 𝒜 q _ _ _ _ ho] at this
    suffices H : _ from ⟨fun h => ?_, H⟩
    · have := H o
      rw [h, mul_zero] at this
      dsimp only at this
      rw [h11, map_one] at this
      exact zero_ne_one this
    exact key _

end BlowUps.StandardCharts

attribute [local instance] MvPolynomial.gradedAlgebra

open MvPolynomial in
theorem BlowUps.out : BlowUps.ChartsOfProjective.{u} := by
  rintro k _ Y _ _ ⟨n, i, hi, rfl⟩
  refine ⟨ULift (Fin (n + 1)), inferInstance,
    @BlowUps.StandardCharts.strong _ _ _ _ _ (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) _ _
      (fun a => X a.down) (fun a => isHomogeneous_X _ _) _ ?_ ?_ k _ Y _ i hi⟩
  · refine top_le_iff.1 fun p hp => ?_
    clear hp
    induction p using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ (⟨C a, isHomogeneous_C _ _⟩ :
        homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ) 0)
    | add p q hp hq => exact add_mem hp hq
    | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨⟨i⟩, rfl⟩)
  · rintro ⟨r, hr⟩
    obtain ⟨a, rfl⟩ : ∃ a, algebraMap (ULift.{u} ℤ) _ a = r := by
      rwa [homogeneousSubmodule_zero, Submodule.mem_one] at hr
    exact ⟨a.down, Subtype.ext (map_intCast (algebraMap (ULift.{u} ℤ) _) a.down)⟩
