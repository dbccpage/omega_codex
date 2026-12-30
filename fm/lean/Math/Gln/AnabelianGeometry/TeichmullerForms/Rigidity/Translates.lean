import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SmoothModel
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Twists

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms

variable {g k : ℕ} {P : ProfiniteGrp.{0}} {X Y : MarkedCurve g P} {e : X.F ≃+* Y.F} {α β : P ≃ₜ* P}
  {σ τ : Qbar ≃+* Qbar} {N : OpenNormalSubgroup P} {f f' f'' : Rule g P}

def Family.twist (𝒞 : Family g P) (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) : Family g P :=
  { 𝒞 with
    baseAlgebra := ((algebraMap Qbar 𝒞.A).comp σ.symm.toRingHom).toAlgebra
    baseSmooth := RingHom.Smooth.comp (.of_bijective (f := σ.symm.toRingHom) σ.symm.bijective)
      (RingHom.smooth_algebraMap.2 𝒞.baseSmooth)
    action := MulSemiringAction.compHom 𝒞.B α.symm.toMonoidHom
    commutes := SMul.comp.smulCommClass α.symm }

def Family.twistPoints (𝒞 : Family g P) (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) :
    (𝒞.A →ₐ[Qbar] Qbar) ≃ ((𝒞.twist α σ).A →ₐ[Qbar] Qbar) where
  toFun t := ⟨σ.toRingHom.comp t.toRingHom, fun c => σ.eq_symm_apply.1 (t.commutes (σ.symm c))⟩
  invFun t := ⟨σ.symm.toRingHom.comp t.toRingHom,
    σ.symm.surjective.forall.2 fun c => congrArg σ.symm (t.commutes c)⟩
  left_inv _ := AlgHom.ext fun _ => σ.symm_apply_apply _
  right_inv _ := AlgHom.ext fun _ => σ.apply_symm_apply _

theorem Family.HasFibre.twist {𝒞 : Family g P} {t : 𝒞.A →ₐ[Qbar] Qbar} {q : X.Frame}
    (hq : 𝒞.HasFibre N t X q) (h : X.Induces Y e α σ) {N' : OpenNormalSubgroup P}
    (hN : ∀ γ, α γ ∈ N' ↔ γ ∈ N) : (𝒞.twist α σ).HasFibre N' (𝒞.twistPoints α σ t) Y (q.map e) := by
  obtain ⟨j, hA, hker, hfield, hP, hx, hu⟩ := hq
  obtain ⟨he, ε, hε, hα⟩ := h
  refine ⟨(ε : X.E →+* Y.E).comp j, fun (a : 𝒞.A) => ?_, ?_, ε.surjective.forall.2 fun y => ?_,
    fun γ (b : 𝒞.B) => ?_, (congrArg ε hx).trans (hε _), fun i => (congrArg ε (hu i)).trans (hε _)⟩
  · exact (congrArg ε (hA a)).trans (by rw [hε, he]; rfl)
  · exact (RingHom.ker_equiv_comp j ε).trans <| hker.trans <|
      congrArg _ (RingHom.ker_equiv_comp t.toRingHom σ).symm
  · change _ ∈ Subfield.closure (Set.range ((ε : X.E →+* Y.E) ∘ j)) ↔ _
    rw [Set.range_comp, ← RingHom.map_field_closure, α.surjective.forall]
    simp [hfield, hN, ← hα]
  · change ε (j (α.symm γ • b)) = γ • ε (j b)
    rw [hP, hα, α.apply_symm_apply]

theorem Family.HasFibre.map {𝒞 : Family g P} {t : 𝒞.A →ₐ[Qbar] Qbar} {q : X.Frame}
    (hq : 𝒞.HasFibre N t X q) (h : X.Induces Y e α (.refl Qbar)) (hα : ∀ γ, γ⁻¹ * α γ ∈ N) :
    𝒞.HasFibre N t Y (q.map e) := by
  obtain ⟨j, hA, hker, hfield, hP, hu⟩ := hq.twist h (N' := N) fun γ => by
    rw [← mul_mem_cancel_right (y := γ) (hα γ), mul_inv_cancel_left]
  refine ⟨j, hA, hker, hfield, fun γ b => ?_, hu⟩
  have hb := (hfield (j b)).1 (Subfield.subset_closure ⟨b, rfl⟩) _ (hα γ)
  rw [mul_smul, inv_smul_eq_iff] at hb
  exact (congrArg (fun δ : P => j (δ • b : 𝒞.B)) (α.symm_apply_apply γ).symm).trans
    ((hP (α γ) b).trans hb)

open IntermediateField in
theorem MarkedCurve.exists_smooth_model (X : MarkedCurve g P) (N : OpenNormalSubgroup P) {s : Set X.F}
    (hs : s.Finite) : ∃ B : Subalgebra Qbar X.E, (∀ y ∈ s, algebraMap X.F X.E y ∈ B) ∧
      Subfield.closure B = (X.cover N.toSubgroup).toSubfield ∧ (∀ γ : P, ∀ y ∈ B, γ • y ∈ B) ∧
      Algebra.Smooth Qbar B := by
  obtain ⟨x, -, _⟩ := X.finite
  have : Algebra.EssFiniteType Qbar Qbar⟮x⟯ := essFiniteType_iff.2 (fg_adjoin_of_finite (by simp))
  have := Algebra.EssFiniteType.comp Qbar Qbar⟮x⟯ X.F
  let L := (X.cover N.toSubgroup).restrictScalars Qbar
  obtain ⟨r, hr⟩ : L.FG := essFiniteType_iff.1 (.comp Qbar X.F (X.cover N.toSubgroup))
  have hL (γ : P) (y) (hy : y ∈ L) : γ • y ∈ L := mem_cover.2 fun δ hδ => by
    simpa [mul_smul, inv_smul_eq_iff] using mem_cover.1 hy _ (N.isNormal'.conj_mem' δ hδ γ)
  obtain ⟨B, hsB, hBL, hB⟩ := Rigidity.exists_smooth_stable_subalgebra Qbar X.finite_orbit L hL
    (r.finite_toSet.union (hs.image (algebraMap X.F X.E)))
    (Set.union_subset (adjoin_le_iff.1 hr.le)
      (Set.image_subset_iff.2 fun y _ => (X.cover _).algebraMap_mem y))
  refine ⟨B, fun y hy => hsB (.inr ⟨y, hy, rfl⟩), le_antisymm (Subfield.closure_le.2 hBL) ?_, hB⟩
  exact fun y hy => Subfield.closure_mono
    (Set.union_subset B.range_subset (Set.subset_union_left.trans hsB)) (hr.ge hy)

theorem MarkedCurve.exists_family (X : MarkedCurve g P) (q : X.Frame) (N : OpenNormalSubgroup P) :
    ∃ 𝒞 : Family g P, Nonempty (𝒞.A →ₐ[Qbar] Qbar) ∧ ∀ t, 𝒞.HasFibre N t X q := by
  obtain ⟨B, hq, hB, hP, _⟩ := X.exists_smooth_model N ((Set.finite_range q.u).insert q.x)
  have : IsInvariantSubring P B.toSubring := ⟨fun γ => hP γ _⟩
  let : MulSemiringAction P B := IsInvariantSubring.toMulSemiringAction P B.toSubring
  have : SMulCommClass P Qbar B := ⟨fun γ c y => Subtype.ext (smul_comm γ c y.1)⟩
  refine ⟨{ A := Qbar, B, x := ⟨_, hq _ (.inl rfl)⟩, u i := ⟨_, hq _ (.inr ⟨i, rfl⟩)⟩ }, ⟨.id _ _⟩,
    fun (t : Qbar →ₐ[Qbar] Qbar) => ⟨B.val.toRingHom, fun a => ?_, ?_, fun y => ?_, fun _ _ => rfl,
      rfl, fun _ => rfl⟩⟩
  · exact congrArg (algebraMap Qbar X.E) (t.commutes a).symm
  · rw [(RingHom.injective_iff_ker_eq_bot t).1 t.injective, Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective
  · change y ∈ Subfield.closure (Set.range (Subtype.val (p := (· ∈ (B : Set X.E))))) ↔ _
    rw [Subtype.range_coe, hB]
    exact mem_cover

theorem IsRegularAtLevel.apply_map (hf : IsRegularAtLevel N f) (h : X.Induces Y e α (.refl Qbar))
    (hα : ∀ γ, γ⁻¹ * α γ ∈ N) (q : X.Frame) : f Y (q.map e) = f X q := by
  obtain ⟨𝒞, ⟨t⟩, h𝒞⟩ := X.exists_family q N
  obtain ⟨a, ha⟩ := hf 𝒞 fun t => ⟨X, q, h𝒞 t⟩
  rw [ha t X q (h𝒞 t), ha t Y _ ((h𝒞 t).map h hα)]

theorem isTranslate_iff : IsTranslate α σ f f' ↔
    ∀ (X Y : MarkedCurve g P) e (q : X.Frame), X.Induces Y e α σ → f' Y (q.map e) = σ (f X q) :=
  ⟨fun h X Y e q he => h X Y e q _ he rfl rfl,
    fun h X Y e q _ he hx hu => Curve.Frame.ext (q' := q.map e) hx hu ▸ h X Y e q he⟩

theorem MarkedCurve.exists_twist_eq (Y : MarkedCurve g P) (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) :
    ∃ (X : MarkedCurve g P) (e : X.F ≃+* Y.F), X.Induces Y e α σ :=
  let ⟨X, e, h⟩ := Y.exists_twist α.symm σ.symm
  ⟨X, e.symm, h.symm⟩

namespace IsTranslate

theorem apply_map (h : IsTranslate α σ f f') (he : X.Induces Y e α σ) (q : X.Frame) :
    f' Y (q.map e) = σ (f X q) := h X Y e q _ he rfl rfl

theorem zero : IsTranslate α σ (0 : Rule g P) 0 := by simp [IsTranslate]

theorem add {f₁ f₁' : Rule g P} (h : IsTranslate α σ f f') (h₁ : IsTranslate α σ f₁ f₁') :
    IsTranslate α σ (f + f₁) (f' + f₁') :=
  isTranslate_iff.2 fun _ _ _ _ he => by simp [h.apply_map he, h₁.apply_map he]

theorem smul (h : IsTranslate α σ f f') (c : Qbar) : IsTranslate α σ (c • f) (σ c • f') :=
  isTranslate_iff.2 fun _ _ _ _ he => by simp [h.apply_map he]

theorem unique (h : IsTranslate α σ f f') (h' : IsTranslate α σ f f'') : f' = f'' := by
  funext Y q
  obtain ⟨X, e, he⟩ := Y.exists_twist_eq α σ
  obtain ⟨q, rfl⟩ := q.map_surjective e
  rw [h.apply_map he, h'.apply_map he]

theorem symm (h : IsTranslate α σ f f') : IsTranslate α.symm σ.symm f' f :=
  isTranslate_iff.2 fun _ _ e q he => by simp [σ.eq_symm_apply, ← h.apply_map he.symm]

theorem trans (h : IsTranslate α σ f f') (h' : IsTranslate β τ f' f'') :
    IsTranslate (α.trans β) (σ.trans τ) f f'' := isTranslate_iff.2 fun X Z e q he => by
  obtain ⟨Y, e', he'⟩ := X.exists_twist α σ
  have : Y.Induces Z (e'.symm.trans e) β τ := by convert he'.symm.trans he <;> ext <;> simp
  rw [RingEquiv.trans_apply, ← h.apply_map he', ← h'.apply_map this]
  congr 1
  ext <;> simp

theorem of_conj (h : IsTranslate β σ f f') (hβ : ∃ δ : P, ∀ γ, β γ = δ * α γ * δ⁻¹) :
    IsTranslate α σ f f' :=
  isTranslate_iff.2 fun _ _ _ q he => h.apply_map (he.induces_iff.2 ⟨rfl, hβ⟩) q

theorem hasWeight (h : IsTranslate α σ f f') (hf : HasWeight k f) : HasWeight k f' := by
  intro Y q q' M hM
  obtain ⟨X, e, he⟩ := Y.exists_twist α.symm σ.symm
  have := hf X (q.map e) (q'.map e) (σ.symm.mapMatrix M) fun i => by
    simpa using congrArg (Rigidity.Transport.map he.1) (hM i)
  rw [h.symm.apply_map he, h.symm.apply_map he, ← RingEquiv.map_det] at this
  exact σ.symm.injective (by simpa using this)

theorem isRegularAtLevel (h : IsTranslate α σ f f') (hf : IsRegularAtLevel N f)
    {N' : OpenNormalSubgroup P} (hN : ∀ γ, α γ ∈ N' ↔ γ ∈ N) : IsRegularAtLevel N' f' := by
  intro 𝒞 h𝒞
  have hN' (γ : P) : α.symm γ ∈ N ↔ γ ∈ N' := by simp [← hN]
  choose X e he using fun Y : MarkedCurve g P => Y.exists_twist α.symm σ.symm
  obtain ⟨a, ha⟩ := hf _ <| (𝒞.twistPoints α.symm σ.symm).surjective.forall.2 fun t =>
    let ⟨Y, _, hq⟩ := h𝒞 t
    ⟨_, _, hq.twist (he Y) hN'⟩
  exact ⟨a, fun t Y q hq => σ.symm.injective <|
    (h.symm.apply_map (he Y) q).symm.trans (ha _ _ _ (hq.twist (he Y) hN'))⟩

theorem supNorm_eq (h : IsTranslate α σ f f') {𝕜 : Type} [NormedField 𝕜] (ι : Qbar →+* 𝕜) :
    supNorm ι f' = supNorm (ι.comp σ) f := by
  have key {X Y : MarkedCurve g P} {e} (he : X.Induces Y e α σ) :
      ⨅ (q : X.Frame) (_ : q.InUnitBall (ι.comp σ)), ‖ι (σ (f X q))‖ₑ =
        ⨅ (q : Y.Frame) (_ : q.InUnitBall ι), ‖ι (f' Y q)‖ₑ :=
    (Curve.Frame.map_surjective e).iInf_congr _ fun q => by rw [h.apply_map he, q.inUnitBall_map he.1]
  exact le_antisymm (iSup_mono' fun Y => (Y.exists_twist_eq α σ).imp fun _ ⟨_, he⟩ => (key he).ge)
    (iSup_mono' fun X => (X.exists_twist α σ).imp fun _ ⟨_, he⟩ => (key he).le)

theorem isCuspForm (h : IsTranslate α σ f f') (hf : IsCuspForm k f) : IsCuspForm k f' := by
  obtain ⟨hk, ⟨N, hN⟩, hι⟩ := hf
  refine ⟨h.hasWeight hk, ⟨⟨N.toOpenSubgroup.comap α.symm.toMonoidHom α.symm.continuous,
    N.isNormal'.comap _⟩, h.isRegularAtLevel hN fun γ => ?_⟩, fun ι => h.supNorm_eq ι ▸ hι _⟩
  exact (congrArg (· ∈ N) (α.symm_apply_apply γ)).to_iff

end IsTranslate

theorem exists_isTranslate (hf : IsTranslate (.refl P) (.refl Qbar) f f) (α : P ≃ₜ* P)
    (σ : Qbar ≃+* Qbar) : ∃ f', IsTranslate α σ f f' := by
  choose Z e' he' using fun Y : MarkedCurve g P => Y.exists_twist α.symm σ.symm
  exact ⟨fun Y q => σ (f (Z Y) (q.map (e' Y))), isTranslate_iff.2 fun X Y e q he =>
    congrArg σ (hf.apply_map (e := e.trans (e' Y)) (by simpa using he.trans (he' Y)) q)⟩

theorem hasWeight_of_mem_cuspForms (hf : f ∈ cuspForms g P k) : HasWeight k f := by
  intro X q q' M hM
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf.1 X q q' M hM
  | zero => simp
  | add f f' _ _ h h' => simp [h, h', mul_add]
  | smul c f _ h => simp [h, mul_left_comm]

theorem exists_level_of_mem_cuspForms (hf : f ∈ cuspForms g P k) :
    ∃ N : OpenNormalSubgroup P, ∀ α : P ≃ₜ* P, (∀ γ, γ⁻¹ * α γ ∈ N) → IsTranslate α (.refl Qbar) f f := by
  induction hf using Submodule.span_induction with
  | mem f hf => exact hf.2.1.imp fun N hN α hα => isTranslate_iff.2 fun _ _ _ q h => hN.apply_map h hα q
  | zero => exact ⟨⟨⊤, Subgroup.normal_of_characteristic ⊤⟩, fun _ _ => .zero⟩
  | add f f' _ _ h h' =>
    obtain ⟨⟨N, h⟩, N', h'⟩ := And.intro h h'
    exact ⟨N ⊓ N', fun α hα => (h α fun γ => (hα γ).1).add (h' α fun γ => (hα γ).2)⟩
  | smul c f _ h => exact h.imp fun N h α hα => (h α hα).smul c

theorem isTranslate_refl_of_mem_cuspForms (hf : f ∈ cuspForms g P k) :
    IsTranslate (.refl P) (.refl Qbar) f f :=
  let ⟨_, h⟩ := exists_level_of_mem_cuspForms hf
  h _ (by simp)

theorem existsUnique_isTranslate (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) (f : cuspForms g P k) :
    ∃! f' : cuspForms g P k, IsTranslate α σ f.1 f'.1 := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ h h' => Subtype.ext (h.unique h')
  obtain ⟨f, hf⟩ := f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨f', h⟩ := exists_isTranslate (isTranslate_refl_of_mem_cuspForms (Submodule.subset_span hf)) α σ
    exact ⟨⟨f', Submodule.subset_span (h.isCuspForm hf)⟩, h⟩
  | zero => exact ⟨0, .zero⟩
  | add _ _ _ _ h h' => exact ⟨h.choose + h'.choose, h.choose_spec.add h'.choose_spec⟩
  | smul c _ _ h => exact ⟨σ c • h.choose, h.choose_spec.smul c⟩

namespace Functional.TranslatesTo
variable {Λ Λ' Λ'' : Functional g P k}

theorem zero : (0 : Functional g P k).TranslatesTo α σ 0 := by simp [TranslatesTo]

theorem smul (h : Λ.TranslatesTo α σ Λ') (c : Qbar) : (c • Λ).TranslatesTo α σ (σ c • Λ') :=
  fun f f' hf => by simp [h f f' hf]

theorem sum {ι : Type*} {s : Finset ι} {Λ Λ' : ι → Functional g P k}
    (h : ∀ i ∈ s, (Λ i).TranslatesTo α σ (Λ' i)) : (∑ i ∈ s, Λ i).TranslatesTo α σ (∑ i ∈ s, Λ' i) :=
  fun f f' hf => by simpa using Finset.sum_congr rfl fun i hi => h i hi f f' hf

theorem symm (h : Λ.TranslatesTo α σ Λ') : Λ'.TranslatesTo α.symm σ.symm Λ :=
  fun f f' hf => σ.eq_symm_apply.2 (h f' f hf.symm).symm

theorem unique (h : Λ.TranslatesTo α σ Λ') (h' : Λ.TranslatesTo α σ Λ'') : Λ' = Λ'' :=
  LinearMap.ext fun f' => by
    obtain ⟨f, hf, -⟩ := existsUnique_isTranslate α.symm σ.symm f'
    rw [h f f' hf.symm, h' f f' hf.symm]

theorem trans (h : Λ.TranslatesTo α σ Λ') (h' : Λ'.TranslatesTo β τ Λ'') :
    Λ.TranslatesTo (α.trans β) (σ.trans τ) Λ'' := fun f f'' hf => by
  obtain ⟨f', hf', -⟩ := existsUnique_isTranslate α σ f
  rw [RingEquiv.trans_apply, ← h f f' hf']
  exact h' f' f'' (by convert hf'.symm.trans hf <;> ext <;> simp)

theorem conj (h : Λ.TranslatesTo α σ Λ') (hβ : ∃ δ : P, ∀ γ, β γ = δ * α γ * δ⁻¹) :
    Λ.TranslatesTo β σ Λ' := fun f f' hf => h f f' (hf.of_conj hβ)

end Functional.TranslatesTo

theorem Functional.existsUnique_translatesTo (Λ : Functional g P k) (α : P ≃ₜ* P) (σ : Qbar ≃+* Qbar) :
    ∃! Λ', Λ.TranslatesTo α σ Λ' := by
  refine existsUnique_of_exists_of_unique ?_ fun _ _ => TranslatesTo.unique
  choose T hT hu using existsUnique_isTranslate (g := g) (k := k) α.symm σ.symm
  exact ⟨{
    toFun f := σ (Λ (T f))
    map_add' f f' := by simp [← hu (f + f') (T f + T f') ((hT f).add (hT f'))]
    map_smul' c f := by simp [← hu (c • f) (σ.symm c • T f) ((hT f).smul c)] },
    fun f f' h => congrArg (fun f => σ (Λ f)) (hu f' f h.symm).symm⟩

theorem evaluation_translatesTo (h : X.Induces Y e α σ) (q : X.Frame) :
    (evaluation k X q).TranslatesTo α σ (evaluation k Y (q.map e)) := fun _ _ hf => hf.apply_map h q

theorem MarkedCurve.Isomorphic.evaluation_mem_span (h : X.Isomorphic Y) (q : X.Frame) (q' : Y.Frame) :
    evaluation k X q ∈ Qbar ∙ evaluation k Y q' := by
  obtain ⟨e, he⟩ := h
  choose M hM using fun i => (Submodule.mem_span_range_iff_exists_fun Qbar).1 <|
    (q'.span.trans (q.map e).span.symm).le (Submodule.subset_span ⟨i, rfl⟩)
  exact Submodule.mem_span_singleton.2 ⟨Matrix.det M ^ k, LinearMap.ext fun f =>
    (hasWeight_of_mem_cuspForms f.2 Y _ q' M fun i => (hM i).symm).symm.trans
      ((isTranslate_refl_of_mem_cuspForms f.2).apply_map he q)⟩

theorem MarkedCurve.Isomorphic.exists_evaluation_eq (h : X.Isomorphic Y) (q : X.Frame) (q' : Y.Frame) :
    ∃ c : Qbar, c ≠ 0 ∧ evaluation k X q = c • evaluation k Y q' := by
  obtain ⟨c, hc⟩ := Submodule.span_singleton_eq_span_singleton.1 <| le_antisymm
    ((Submodule.span_singleton_le_iff_mem _ _).2 ((equivalence.symm h).evaluation_mem_span (k := k) q' q))
    ((Submodule.span_singleton_le_iff_mem _ _).2 (h.evaluation_mem_span q q'))
  exact ⟨c, c.ne_zero, hc.symm⟩

end MainClauses.AnabelianReciprocity.Forms
