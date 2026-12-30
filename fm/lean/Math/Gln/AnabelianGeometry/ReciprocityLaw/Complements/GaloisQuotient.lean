import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.GaloisQuotient
open CategoryTheory Limits AlgebraicGeometry

variable {K L : Type} [Field K] [Field L] [Algebra K L]

section rings
variable [FiniteDimensional K L] [IsGalois K L] {n : ℕ} (b : Module.Basis (Fin n) K L)

theorem sum_trace_smul (x : L) : ∑ i, Algebra.trace K L (b.traceDual i * x) • b i = x := by
  have := b.traceDual.traceDual.sum_repr x
  simp only [Module.Basis.traceDual_repr_apply] at this
  simpa [mul_comm] using this

open Classical in
theorem sum_apply_traceDual_mul (s : L ≃ₐ[K] L) :
    ∑ i, s (b.traceDual i) * b i = if s = 1 then 1 else 0 := by
  have h := (linearIndependent_monoidHom L L).comp (fun s : L ≃ₐ[K] L => (s : L →* L))
    fun s t h => AlgEquiv.ext fun x => congr($h x)
  refine Fintype.linearIndependent_iffₛ.1 h (fun s => ∑ i, s (b.traceDual i) * b i)
    (fun s => if s = 1 then 1 else 0) (funext fun x => ?_) s
  have := sum_trace_smul b x
  simp only [Algebra.smul_def, trace_eq_sum_automorphisms, Finset.sum_mul, map_mul] at this
  rw [Finset.sum_comm] at this
  simpa [Finset.sum_mul, mul_right_comm, ite_apply] using this

theorem isPushout_invariants {R : Type} [CommRing R] (B : Subring R) (k : K →+* B) (l : L →+* R)
    (hkl : ∀ x, (k x : R) = l (algebraMap K L x)) (a : (L ≃ₐ[K] L) → R →+* R) (one : ∀ r, a 1 r = r)
    (mul : ∀ s t r, a (s * t) r = a s (a t r)) (semilinear : ∀ s x, a s (l x) = l (s x))
    (hB : ∀ r, r ∈ B ↔ ∀ s, a s r = r) :
    IsPushout (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap K L))
      (CommRingCat.ofHom B.subtype) (CommRingCat.ofHom l) := by
  classical
  let := k.toAlgebra
  let := l.toAlgebra
  let := (l.comp (algebraMap K L)).toAlgebra
  have : IsScalarTower K L R := .of_algebraMap_eq' rfl
  have : IsScalarTower K B R := .of_algebraMap_eq fun x => (hkl x).symm
  let b := Module.finBasis K L
  let tr : R →+ B := .mk' (fun r => ⟨∑ s, a s r, (hB _).2 fun t => by
    simpa [mul] using Equiv.sum_comp (Equiv.mulLeft t) (a · r)⟩)
    fun _ _ => Subtype.ext (by simp [Finset.sum_add_distrib])
  have htr (r) : (tr r : R) = ∑ s, a s r := rfl
  let φ := (IsScalarTower.toAlgHom K L R).toLinearMap.liftBaseChange B
  have hφ (c : B) (x : L) : φ (c ⊗ₜ x) = c * l x := rfl
  have : Function.Bijective φ := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun r => ∑ i, tr (l (b.traceDual i) * r) ⊗ₜ b i, fun z => ?_, fun r => ?_⟩
    · have (c : B) (x y : L) : tr (l y * (c * l x)) = Algebra.trace K L (y * x) • c := by
        ext
        change _ = (k _ : R) * c
        rw [htr, hkl, trace_eq_sum_automorphisms, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        simp only [map_mul, semilinear, (hB c).1 c.2]
        ring
      obtain ⟨S, rfl⟩ := TensorProduct.exists_finset z
      simp only [map_sum, Finset.mul_sum, TensorProduct.sum_tmul]
      rw [Finset.sum_comm]
      simp only [hφ, this, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum, sum_trace_smul]
    · trans ∑ s : L ≃ₐ[K] L, l (∑ i, s (b.traceDual i) * b i) * a s r
      · simp only [map_sum, hφ, htr, map_mul, semilinear, Finset.sum_mul]
        rw [Finset.sum_comm]
        simp only [mul_right_comm]
      · simp [sum_apply_traceDual_mul, one]
  have : Algebra.IsPushout K B L R :=
    ⟨.of_equiv (.ofBijective φ this) fun x => (hφ 1 x).trans (one_mul _)⟩
  exact CommRingCat.isPushout_of_isPushout K B L R

end rings

theorem exists_glued_model {X S T : Scheme.{0}} (f : X ⟶ T) (π : T ⟶ S) [Surjective π] [Flat π]
    [QuasiCompact π] {P : X.Opens → Prop} (hP : ∀ U V, P U → P V → P (U ⊓ V))
    (hX : TopologicalSpace.IsOpenCover (Subtype.val : Subtype P → _)) (F : Subtype P ⥤ Scheme.{0})
    (q : ∀ U : Subtype P, U.1.toScheme ⟶ F.obj U) (g : ∀ U, F.obj U ⟶ S)
    (hq : ∀ {U V} (h : U ⟶ V), q U ≫ F.map h = X.homOfLE (leOfHom h) ≫ q V)
    (hg : ∀ {U V} (h : U ⟶ V), F.map h ≫ g V = g U) (H : ∀ U, IsPullback (q U) (U.1.ι ≫ f) (g U) π) :
    ∃ (Z : Scheme) (q' : X ⟶ Z) (g' : Z ⟶ S), IsPullback q' f g' π ∧
      ∀ U, ∃ e, U.1.ι ≫ q' = q U ≫ e := by
  have fpqc (U) : (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme) (q U) := by
    rw [← (H U).isoPullback_hom_fst]
    exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  have square {U V : Subtype P} (h : U ⟶ V) :
      IsPullback (X.homOfLE (leOfHom h)) (q U) (q V) (F.map h) :=
    .of_right (by simpa [hg] using (H U).flip) (hq h).symm (H V).flip
  have hopen {U V : Subtype P} (h : U ⟶ V) : IsOpenImmersion (F.map h) :=
    MorphismProperty.of_isPullback_of_descendsAlong (square h) (fpqc V) inferInstance
  have hmap {U V : Subtype P} (h : U ⟶ V) (x) :
      F.map h (q U x) = q V (X.homOfLE (leOfHom h) x) := by
    rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply]
  have hmem {U V : Subtype P} (h : U ⟶ V) (x y) (e : q V x = F.map h y) : V.1.ι x ∈ U.1 := by
    obtain ⟨z, rfl, -⟩ := Scheme.exists_preimage_of_isPullback (square h) x y e
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
    exact z.2
  have hinf (U V : Subtype P) : ∃ h : P (U.1 ⊓ V.1), ⟨_, h⟩ ≤ U ∧ ⟨_, h⟩ ≤ V :=
    ⟨hP _ _ U.2 V.2, inf_le_left (a := U.1), inf_le_right (a := U.1)⟩
  have : (F ⋙ Scheme.forget).IsLocallyDirected := by
    refine ⟨fun {U V W} i j (x : F.obj U) (y : F.obj V) (h : F.map i x = F.map j y) => ?_⟩
    obtain ⟨x, rfl⟩ := (fpqc U).1.1.surj x
    obtain ⟨hUV, hU, hV⟩ := hinf U V
    have hx := hmem j _ _ ((hmap i x).symm.trans h)
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι] at hx
    obtain ⟨z, hz⟩ : ∃ z, F.map (homOfLE hU) z = q U x :=
      ⟨_, (hmap (homOfLE hU) ⟨x.1, x.2, hx⟩).trans
        (congrArg _ (Subtype.ext (Scheme.homOfLE_apply _ _)))⟩
    refine ⟨_, homOfLE hU, homOfLE hV, z, hz, (F.map j).injective ?_⟩
    change F.map j (F.map _ z) = _
    rw [← h, ← hz, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, ← F.map_comp, ← F.map_comp]
    rfl
  obtain ⟨q', hq'⟩ : ∃ q' : X ⟶ colimit F, ∀ U, U.1.ι ≫ q' = q U ≫ colimit.ι F U := by
    have (U V : Subtype P) : pullback.fst U.1.ι V.1.ι ≫ q U ≫ colimit.ι F U =
        pullback.snd _ _ ≫ q V ≫ colimit.ι F V := by
      obtain ⟨hUV, hU, hV⟩ := hinf U V
      rw [← cancel_epi (isPullback_opens_inf U.1 V.1).isoPullback.hom,
        IsPullback.isoPullback_hom_fst_assoc, IsPullback.isoPullback_hom_snd_assoc,
        ← reassoc_of% hq (homOfLE hU), ← reassoc_of% hq (homOfLE hV), colimit.w, colimit.w]
    exact ⟨_, (X.openCoverOfIsOpenCover _ hX).ι_glueMorphisms (fun U => q U ≫ colimit.ι F U) this⟩
  obtain ⟨g', hg'⟩ : ∃ g' : colimit F ⟶ S, ∀ U, colimit.ι F U ≫ g' = g U :=
    ⟨_, colimit.ι_desc ⟨S, g, fun _ _ h => (hg h).trans (Category.comp_id _).symm⟩⟩
  have happly (U : Subtype P) (x : U.1.toScheme) : q' (U.1.ι x) = colimit.ι F U (q U x) := by
    rw [← Scheme.Hom.comp_apply, hq', Scheme.Hom.comp_apply]
  have (U : Subtype P) : IsPullback (pullback.snd q' (colimit.ι F U)) (pullback.fst _ _ ≫ f)
      (colimit.ι F U ≫ g') π := by
    have h : IsPullback (q U) U.1.ι (colimit.ι F U) q' := by
      refine IsOpenImmersion.isPullback _ _ _ _ (hq' U) (le_antisymm ?_ ?_)
      · rintro x ⟨y, hy⟩
        obtain ⟨V, hV⟩ := hX.exists_mem x
        obtain ⟨W, i, j, z, -, hz⟩ :=
          (Scheme.IsLocallyDirected.ι_eq_ι_iff F).1 (hy.trans (happly V ⟨x, hV⟩))
        exact ⟨⟨x, leOfHom i (hmem j _ _ hz.symm)⟩, rfl⟩
      · rintro _ ⟨x, rfl⟩
        exact ⟨_, (happly U x).symm⟩
    exact (H U).of_iso h.flip.isoPullback (.refl _) (.refl _) (.refl _) (by simp) (by simp)
      (by simp [hg']) (by simp)
  exact ⟨_, q', g', Scheme.isPullback_of_openCover _ _ _ _ (Scheme.IsLocallyDirected.openCover F) this,
    fun U => ⟨_, hq' U⟩⟩

variable (K) in
structure SemilinearAction {X : Scheme.{0}} (f : X ⟶ Spec (.of L)) where
  u : (L ≃ₐ[K] L) → (X ⟶ X)
  one : u 1 = 𝟙 X
  mul : ∀ s t, u (s * t) = u s ≫ u t
  semilinear : ∀ s, u s ≫ f = f ≫ Spec.map (CommRingCat.ofHom (s : L →+* L))

namespace SemilinearAction
variable {X : Scheme.{0}} {f : X ⟶ Spec (.of L)} (D : SemilinearAction K f)

abbrev Chart := {U : X.Opens // IsAffineOpen U ∧ ∀ s, U ≤ D.u s ⁻¹ᵁ U}

variable (U : D.Chart)

def act (s : L ≃ₐ[K] L) : Γ(X, U.1) ⟶ Γ(X, U.1) := (D.u s).appLE U.1 U.1 (U.2.2 s)

theorem act_one : D.act U 1 = 𝟙 _ := by
  have (g : X ⟶ X) (hg : g = 𝟙 X) (h) : g.appLE U.1 U.1 h = 𝟙 _ := by
    subst hg
    exact (Category.id_comp _).trans (X.presheaf.map_id _)
  exact this _ D.one _

theorem act_mul (s t) : D.act U (s * t) = D.act U t ≫ D.act U s := by
  simp only [act, Scheme.Hom.appLE_comp_appLE, D.mul]

def constant : .of L ⟶ Γ(X, U.1) := Spec.preimage (U.2.1.fromSpec ≫ f)

theorem constant_act (s) :
    D.constant U ≫ D.act U s = CommRingCat.ofHom (s : L →+* L) ≫ D.constant U := by
  apply Spec.map_injective
  simp only [Spec.map_comp, constant, Spec.map_preimage, act]
  rw [IsAffineOpen.SpecMap_appLE_fromSpec_assoc _ U.2.1 U.2.1, D.semilinear, Category.assoc]

def invariants : Subring Γ(X, U.1) := ⨅ s, (D.act U s).hom.eqLocus (.id _)

theorem mem_invariants (r) : r ∈ D.invariants U ↔ ∀ s, D.act U s r = r := Subring.mem_iInf

def toInvariants : K →+* D.invariants U :=
  ((D.constant U).hom.comp (algebraMap K L)).codRestrict _ fun x =>
    (D.mem_invariants U _).2 fun s =>
      congr($(D.constant_act U s) (algebraMap K L x)).trans (congrArg (D.constant U) (s.commutes x))

variable {U} in
def restrict {V : D.Chart} (h : U.1 ≤ V.1) : D.invariants V →+* D.invariants U :=
  (X.presheaf.map (homOfLE h).op).hom.restrict _ _ fun r hr => (D.mem_invariants U _).2 fun s => by
    have : X.presheaf.map (homOfLE h).op ≫ D.act U s = D.act V s ≫ X.presheaf.map (homOfLE h).op := by
      simp [act]
    exact congr($this r).trans (congrArg (X.presheaf.map _) ((D.mem_invariants V r).1 hr s))

abbrev quotients : D.Chart ⥤ Scheme.{0} where
  obj U := Spec (.of (D.invariants U))
  map h := Spec.map (CommRingCat.ofHom (D.restrict (leOfHom h)))
  map_id U := by
    rw [← Spec.map_id]
    congr 1
    ext r
    exact congr($(X.presheaf.map_id (.op U.1)) r.1)
  map_comp {U V W} i j := by
    rw [← Spec.map_comp]
    congr 1
    ext r
    exact congr($(X.presheaf.map_comp (homOfLE (show V.1 ≤ W.1 from leOfHom j)).op
      (homOfLE (show U.1 ≤ V.1 from leOfHom i)).op) r.1)

def inclusion : .of (D.invariants U) ⟶ Γ(X, U.1) := CommRingCat.ofHom (D.invariants U).subtype

variable [FiniteDimensional K L] [IsGalois K L]

theorem isPullback_chart : IsPullback (U.1.toSpecΓ ≫ Spec.map (D.inclusion U)) (U.1.ι ≫ f)
    (Spec.map (CommRingCat.ofHom (D.toInvariants U)))
    (Spec.map (CommRingCat.ofHom (algebraMap K L))) := by
  have h := isPullback_SpecMap_of_isPushout _ _ (D.inclusion U) (D.constant U) <|
    isPushout_invariants _ (D.toInvariants U) (D.constant U).hom (fun _ => rfl)
      (fun s => (D.act U s).hom) (fun r => congr($(D.act_one U) r))
      (fun s t r => congr($(D.act_mul U s t) r)) (fun s x => congr($(D.constant_act U s) x))
      (D.mem_invariants U)
  exact h.of_iso U.2.1.isoSpec.symm (.refl _) (.refl _) (.refl _) (by simp) (by simp [constant])
    (by simp) (by simp)

theorem exists_model [X.IsSeparated] (h : ∀ x : X, ∃ U : X.Opens, IsAffineOpen U ∧ ∀ s, D.u s x ∈ U) :
    ∃ (Z : Scheme) (q : X ⟶ Z) (g : Z ⟶ Spec (.of K)),
      IsPullback q f g (Spec.map (CommRingCat.ofHom (algebraMap K L))) ∧ ∀ s, D.u s ≫ q = q := by
  have hX : TopologicalSpace.IsOpenCover (Subtype.val : D.Chart → _) := by
    refine top_unique fun x _ => ?_
    obtain ⟨U, hU, hx⟩ := h x
    have (s : L ≃ₐ[K] L) : IsIso (D.u s) := ⟨D.u s⁻¹, by simp [← D.mul, D.one]⟩
    have hmem (y : X) : y ∈ ⨅ s, D.u s ⁻¹ᵁ U ↔ ∀ s, D.u s y ∈ U := by
      rw [← SetLike.mem_coe, TopologicalSpace.Opens.coe_iInf]
      exact Set.mem_iInter
    refine TopologicalSpace.Opens.mem_iSup.2 ⟨⟨⨅ s, D.u s ⁻¹ᵁ U, .iInf fun s => hU.preimage _,
      fun s y hy => (hmem _).2 fun t => ?_⟩, (hmem x).2 hx⟩
    simpa [D.mul] using (hmem y).1 hy (s * t)
  obtain ⟨Z, q, g, H, hq⟩ := exists_glued_model f (Spec.map (CommRingCat.ofHom (algebraMap K L)))
    (fun U V hU hV => ⟨hU.1.inf hV.1, fun s x hx => ⟨hU.2 s hx.1, hV.2 s hx.2⟩⟩) hX D.quotients
    (fun U => U.1.toSpecΓ ≫ Spec.map (D.inclusion U))
    (fun U => Spec.map (CommRingCat.ofHom (D.toInvariants U)))
    (fun {U V} h => by
      rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_assoc]
      simp only [Category.assoc, ← Spec.map_comp]
      rfl)
    (fun {U V} h => by
      have : D.constant V ≫ X.presheaf.map (homOfLE (show U.1 ≤ V.1 from leOfHom h)).op =
          D.constant U := Spec.map_injective (by
        simp only [Spec.map_comp, constant, Spec.map_preimage, V.2.1.map_fromSpec_assoc U.2.1])
      simp only [← Spec.map_comp]
      congr 1
      ext x
      exact congr($this (algebraMap K L x)))
    fun U => D.isPullback_chart U
  refine ⟨Z, q, g, H, fun s => (X.openCoverOfIsOpenCover _ hX).hom_ext _ _ fun (U : D.Chart) => ?_⟩
  obtain ⟨e, he⟩ := hq U
  have : D.inclusion U ≫ (D.u s).appLE U.1 U.1 (U.2.2 s) = D.inclusion U :=
    CommRingCat.hom_ext (RingHom.ext fun r => (D.mem_invariants U _).1 r.2 s)
  change U.1.ι ≫ D.u s ≫ q = U.1.ι ≫ q
  rw [← (D.u s).resLE_comp_ι_assoc (U.2.2 s), he, Category.assoc,
    ← Scheme.Opens.toSpecΓ_SpecMap_appLE_assoc, ← Spec.map_comp_assoc, this]

end SemilinearAction
end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Complements.GaloisQuotient
