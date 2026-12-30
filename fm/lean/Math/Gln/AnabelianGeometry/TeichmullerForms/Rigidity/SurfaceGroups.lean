import Gln.AnabelianGeometry.TeichmullerForms.Defs
import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Profinite

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms
open Rigidity

variable {p g : ℕ} {P P' : ProfiniteGrp.{0}}

namespace Rigidity
variable {G Q : Type} [Group G] [Group Q]

theorem map_surfaceWord (f : G →* Q) (a b : Fin g → G) :
    f (AnabelianReciprocityLaw.surfaceWord a b ![]) = AnabelianReciprocityLaw.surfaceWord (f ∘ a) (f ∘ b) ![] := by
  simp [AnabelianReciprocityLaw.surfaceWord, map_list_prod, Function.comp_def]

theorem surfaceWord_comp_eq_one {a b : Fin g → G} (h : AnabelianReciprocityLaw.surfaceWord a b ![] = 1) (f : G →* Q) :
    AnabelianReciprocityLaw.surfaceWord (f ∘ a) (f ∘ b) ![] = 1 := by
  rw [← map_surfaceWord, h, map_one]

variable [TopologicalSpace G]

variable (p) in
structure IsProPresentation (a b : Fin g → G) : Prop where
  relation : AnabelianReciprocityLaw.surfaceWord a b ![] = 1
  existsUnique (Q : Type) [Group Q] [Finite Q] (a' b' : Fin g → Q) : IsPGroup p Q →
    AnabelianReciprocityLaw.surfaceWord a' b' ![] = 1 → ∃! f : G →* Q, IsLocallyConstant f ∧ f ∘ a = a' ∧ f ∘ b = b'

namespace IsProPresentation
variable {a b : Fin g → G}

variable (p) in
theorem of_isSurfacePresentation (h : AnabelianReciprocityLaw.IsSurfacePresentation a b ![]) :
    IsProPresentation p a b :=
  ⟨h.1, fun Q _ _ a' b' _ h' => by simpa [eq_iff_true_of_subsingleton] using h.2 Q a' b' ![] h'⟩

theorem hom_ext (h : IsProPresentation p a b) [Finite Q] (hQ : IsPGroup p Q) {f f' : G →* Q}
    (hf : IsLocallyConstant f) (hf' : IsLocallyConstant f') (ha : f ∘ a = f' ∘ a)
    (hb : f ∘ b = f' ∘ b) : f = f' :=
  (h.existsUnique Q _ _ hQ (surfaceWord_comp_eq_one h.1 f')).unique ⟨hf, ha, hb⟩ ⟨hf', rfl, rfl⟩

theorem mem_closure (h : IsProPresentation p a b) [Finite Q] (hQ : IsPGroup p Q) {f : G →* Q}
    (hf : IsLocallyConstant f) (x : G) :
    f x ∈ Subgroup.closure (Set.range (f ∘ a) ∪ Set.range (f ∘ b)) := by
  set H := Subgroup.closure (Set.range (f ∘ a) ∪ Set.range (f ∘ b))
  obtain ⟨f', ⟨hf', ha, hb⟩, -⟩ := h.existsUnique H
    (fun i => ⟨_, Subgroup.subset_closure (.inl ⟨i, rfl⟩)⟩)
    (fun i => ⟨_, Subgroup.subset_closure (.inr ⟨i, rfl⟩)⟩) (hQ.to_subgroup H)
    (Subtype.ext ((map_surfaceWord H.subtype ..).trans (surfaceWord_comp_eq_one h.1 f)))
  have : H.subtype.comp f' = f := h.hom_ext hQ (hf'.comp H.subtype) hf
    (congrArg (H.subtype ∘ ·) ha) (congrArg (H.subtype ∘ ·) hb)
  exact DFunLike.congr_fun this x ▸ (f' x).2

theorem dense {a b : Fin g → P} (h : IsProPresentation p a b) (hP : IsProPGroup p P) :
    Dense (Subgroup.closure (Set.range a ∪ Set.range b) : Set P) := by
  refine dense_of_forall_mk fun N x => ?_
  have := h.mem_closure (hP N) (isLocallyConstant_mk N) x
  rwa [Set.range_comp, Set.range_comp, ← Set.image_union, ← MonoidHom.map_closure] at this

variable [IsTopologicalGroup G]

theorem exists_lift (h : IsProPresentation p a b) (hP : IsProPGroup p P) {a' b' : Fin g → P}
    (h' : AnabelianReciprocityLaw.surfaceWord a' b' ![] = 1) : ∃ f : G →ₜ* P, f ∘ a = a' ∧ f ∘ b = b' := by
  choose f hf ha hb using fun N =>
    (h.existsUnique _ _ _ (hP N) (surfaceWord_comp_eq_one h' (QuotientGroup.mk' _))).exists
  obtain ⟨φ, hφ⟩ := exists_hom_of_compatible f hf fun {N N'} hN x y hy => by
    let q := QuotientGroup.map N.toSubgroup N'.toSubgroup (.id P) hN
    rw [← h.hom_ext (f := q.comp (f N)) (hP N') ((hf N).comp q) (hf N')
      ((congrArg (q ∘ ·) (ha N)).trans (ha N').symm) ((congrArg (q ∘ ·) (hb N)).trans (hb N').symm)]
    exact congrArg q hy
  exact ⟨φ, funext fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (ha N) i),
    funext fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hb N) i)⟩

theorem exists_maximalQuotient [CompactSpace G] (h : IsProPresentation p a b)
    (hP : IsProSurfaceGroup p g P) : ∃ π : G →ₜ* P, Function.Surjective π ∧
      ∀ Q : ProfiniteGrp.{0}, IsProPGroup p Q → ∀ f : G →ₜ* Q, ∃ f' : P →ₜ* Q, f'.comp π = f := by
  obtain ⟨hP, a', b', h₁, h₂⟩ := hP
  obtain ⟨π, rfl, rfl⟩ := h.exists_lift hP h₁
  refine ⟨π, fun x => ?_, fun Q hQ f => ?_⟩
  · refine closure_minimal ((Subgroup.closure_le π.toMonoidHom.range).2 ?_)
      (isCompact_range (map_continuous π)).isClosed (dense ⟨h₁, h₂⟩ hP x)
    exact Set.union_subset (Set.range_comp_subset_range ..) (Set.range_comp_subset_range ..)
  obtain ⟨f', ha, hb⟩ := exists_lift ⟨h₁, h₂⟩ hQ (surfaceWord_comp_eq_one h.1 f.toMonoidHom)
  refine ⟨f', DFunLike.ext _ _ fun x => eq_of_forall_mk_eq fun N => ?_⟩
  let q := QuotientGroup.mk' N.toSubgroup
  have hq (φ : G →ₜ* Q) : IsLocallyConstant (q.comp φ.toMonoidHom) :=
    (isLocallyConstant_mk N).comp_continuous (map_continuous φ)
  exact DFunLike.congr_fun
    (h.hom_ext (hQ N) (hq (f'.comp π)) (hq f) (congrArg (q ∘ ·) ha) (congrArg (q ∘ ·) hb)) x

end IsProPresentation
end Rigidity

variable (p g) in
theorem exists_isProSurfaceGroup : ∃ P, IsProSurfaceGroup p g P := by
  let r : FreeGroup (Fin g ⊕ Fin g) := AnabelianReciprocityLaw.surfaceWord (.of ∘ .inl) (.of ∘ .inr) ![]
  obtain ⟨P, η, hP, h⟩ := exists_proPCompletion p (PresentedGroup {r})
  refine ⟨P, hP, η ∘ .of ∘ .inl, η ∘ .of ∘ .inr, surfaceWord_comp_eq_one ?_ η,
    fun Q _ _ a b hQ hab => ?_⟩
  · exact (map_surfaceWord (PresentedGroup.mk {r}) ..).symm.trans (PresentedGroup.one_of_mem rfl)
  have hr : ∀ s ∈ ({r} : Set _), FreeGroup.lift (Sum.elim a b) s = 1 := by
    simpa [r, map_surfaceWord, Function.comp_def] using hab
  simpa [PresentedGroup.ext_iff, funext_iff] using h Q hQ (PresentedGroup.toGroup hr)

namespace IsProSurfaceGroup

theorem exists_presentation (hP : IsProSurfaceGroup p g P) :
    ∃ a b : Fin g → P, IsProPresentation p a b :=
  let ⟨_, a, b, h₁, h₂⟩ := hP; ⟨a, b, h₁, h₂⟩

theorem exists_generators (hP : IsProSurfaceGroup p g P) :
    ∃ a b : Fin g → P, Dense (Subgroup.closure (Set.range a ∪ Set.range b) : Set P) :=
  let ⟨a, b, h⟩ := hP.exists_presentation; ⟨a, b, h.dense hP.1⟩

theorem nonempty_equiv (hP : IsProSurfaceGroup p g P) (hP' : IsProSurfaceGroup p g P') :
    Nonempty (P ≃ₜ* P') := by
  obtain ⟨a, b, h⟩ := hP.exists_presentation
  obtain ⟨π, hπ, factor⟩ := h.exists_maximalQuotient hP'
  obtain ⟨f, hf⟩ := factor P hP.1 (.id P)
  have left : Function.LeftInverse f π := DFunLike.congr_fun hf
  exact ⟨⟨⟨π, f, left, left.rightInverse_of_surjective hπ⟩, map_mul π⟩, map_continuous π,
    map_continuous f⟩

theorem finite_hom (hP : IsProSurfaceGroup p g P) (Q : Type) [Group Q] [Finite Q] :
    {f : P →* Q | IsLocallyConstant f}.Finite := by
  obtain ⟨a, b, h⟩ := hP.exists_generators
  exact .of_finite_image (f := fun f : P →* Q => (f ∘ a, f ∘ b)) (Set.toFinite _)
    fun f hf f' hf' e => eq_of_eqOn_generators h hf hf' (by simpa [Set.eqOn_range] using e)

theorem injective_of_surjective (hP : IsProSurfaceGroup p g P) (hP' : IsProSurfaceGroup p g P')
    (f : P →ₜ* P') (hf : Function.Surjective f) : Function.Injective f := by
  obtain ⟨e⟩ := hP'.nonempty_equiv hP
  let φ : P →* P := e.toMonoidHom.comp f.toMonoidHom
  refine fun x y hxy => eq_of_forall_mk_eq fun N => ?_
  have := ((hP.finite_hom (P ⧸ N.toSubgroup)).injOn_iff_bijOn_of_mapsTo
    (f := fun q : P →* _ => q.comp φ)
    fun _ h => h.comp_continuous (e.continuous.comp (map_continuous f))).1
    fun _ _ _ _ => (MonoidHom.cancel_right (e.surjective.comp hf)).1
  obtain ⟨q, -, hq⟩ := this.surjOn (isLocallyConstant_mk N)
  rw [← QuotientGroup.coe_mk', ← hq]
  exact congrArg (q ∘ e) hxy

theorem exists_characteristic_le (hP : IsProSurfaceGroup p g P) (N : OpenNormalSubgroup P) :
    ∃ N' ≤ N, ∀ α : P ≃ₜ* P, ∀ γ ∈ N', α γ ∈ N' := by
  let S := {f : P →* P ⧸ N.toSubgroup | IsLocallyConstant f}
  have : Finite S := hP.finite_hom _
  have isOpen : IsOpen ((⨅ f : S, f.1.ker : Subgroup P) : Set P) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun f => f.2.isOpen_fiber 1
  exact ⟨⟨⟨_, isOpen⟩, Subgroup.normal_iInf_normal fun _ => inferInstance⟩,
    fun γ h => (QuotientGroup.eq_one_iff γ).1 (Subgroup.mem_iInf.1 h ⟨_, isLocallyConstant_mk N⟩),
    fun α γ h => Subgroup.mem_iInf.2 fun f =>
      Subgroup.mem_iInf.1 h ⟨f.1.comp α.toMonoidHom, f.2.comp_continuous α.continuous⟩⟩

theorem countable_openNormalSubgroup (hP : IsProSurfaceGroup p g P) :
    Countable (OpenNormalSubgroup P) := by
  refine Set.countable_univ_iff.1 <| ((Set.countable_iUnion fun n =>
    ((hP.finite_hom (Equiv.Perm (Fin n))).image MonoidHom.ker).countable).preimage
    OpenNormalSubgroup.toSubgroup_injective).mono fun N _ => ?_
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (P ⧸ N.toSubgroup)
  let i := e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom (P ⧸ N.toSubgroup) _)
  refine Set.mem_iUnion.2 ⟨n, i.comp (QuotientGroup.mk' _), (isLocallyConstant_mk N).comp i, ?_⟩
  rw [MonoidHom.ker_comp_of_injective _ i (e.permCongrHom.injective.comp MulAction.toPerm_injective),
    QuotientGroup.ker_mk']

theorem exists_homology [Fact p.Prime] (hP : IsProSurfaceGroup p g P) (n : ℕ) :
    ∃ f : P →* Multiplicative (Fin (2 * g) → ZMod (p ^ n)),
      IsLocallyConstant f ∧ Function.Surjective f := by
  obtain ⟨-, a, b, -, h⟩ := hP
  let e : Fin g ⊕ Fin g ≃ Fin (2 * g) := finSumFinEquiv.trans (finCongr (two_mul g).symm)
  let v (i) : Multiplicative (Fin (2 * g) → ZMod (p ^ n)) := .ofAdd (Pi.single i 1)
  obtain ⟨f, ⟨hf, ha, hb⟩, -⟩ := h _ (v ∘ e ∘ .inl) (v ∘ e ∘ .inr)
    (.of_card (n := n * (2 * g)) (by simp [pow_mul p n])) (by simp [AnabelianReciprocityLaw.surfaceWord])
  have hv : ∀ i, v i ∈ f.range := e.surjective.forall.2 <|
    Sum.forall.2 ⟨fun i => ⟨_, congrFun ha i⟩, fun i => ⟨_, congrFun hb i⟩⟩
  refine ⟨f, hf, fun x => ?_⟩
  have : ∏ i, v i ^ (x.toAdd i).val = x := by ext; simp [v, Pi.single_apply, -nsmul_eq_mul]
  exact this ▸ f.range.prod_mem fun i _ => pow_mem (hv i) _

end IsProSurfaceGroup
end MainClauses.AnabelianReciprocity.Forms
