import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SurfaceGroups
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Groups
import Gln.AnabelianGeometry.ProPReciprocityLaw.Cusps.Profinite

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Punctured
open Function Forms.Rigidity
open Descent (isPGroup_quotient_iff)
open AnabelianReciprocityLaw (IsSurfacePresentation surfaceWord)

variable {p g n : ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {a b : Fin g → G} {c : Fin n → G}

theorem mem_of_forall_openNormal [CompactSpace G] [TotallyDisconnectedSpace G] {H : Subgroup G} [H.Normal]
    (closed : IsClosed (H : Set G)) {x : G} (h : ∀ N : OpenNormalSubgroup G, H ≤ N.toSubgroup → x ∈ N) : x ∈ H := by
  refine (ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨H, closed⟩).ge
    (Subgroup.mem_sInf.2 fun U ⟨ho, hU⟩ => U.normalCore_le ?_)
  have := U.quotient_finite_of_isOpen ho
  have := U.finiteIndex_of_finite_quotient
  exact h ⟨⟨U.normalCore, U.normalCore.isOpen_of_isClosed_of_finiteIndex
    (U.normalCore_isClosed (U.isClosed_of_isOpen ho))⟩, U.normalCore_normal⟩
    ((Subgroup.normal_le_normalCore (N := H)).2 hU)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem surfaceWord_comp {Q : Type} [Group Q] (h : surfaceWord a b c = 1) (f : G →* Q) :
    surfaceWord (f ∘ a) (f ∘ b) (f ∘ c) = 1 := by
  rw [← AnabelianReciprocityLaw.Layers.Cusps.map_surfaceWord, h, map_one]

theorem exists_lift (h : IsSurfacePresentation a b c) {P : ProfiniteGrp.{0}} {a' b' : Fin g → P} {c' : Fin n → P}
    (word : surfaceWord a' b' c' = 1) : ∃ f : G →ₜ* P, f ∘ a = a' ∧ f ∘ b = b' ∧ f ∘ c = c' := by
  choose f hf unique using fun N : OpenNormalSubgroup P =>
    h.2 _ _ _ _ (surfaceWord_comp word (QuotientGroup.mk' N.toSubgroup))
  obtain ⟨φ, hφ⟩ := exists_hom_of_compatible f (fun N => (hf N).1) fun {N N'} le x y hy => by
    let q := QuotientGroup.map N.toSubgroup N'.toSubgroup (.id P) le
    obtain ⟨constant, ha, hb, hc⟩ := hf N
    rw [← unique N' (q.comp (f N))
      ⟨constant.comp q, congrArg (q ∘ ·) ha, congrArg (q ∘ ·) hb, congrArg (q ∘ ·) hc⟩]
    exact congrArg q hy
  exact ⟨φ, funext fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hf N).2.1 i),
    funext fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hf N).2.2.1 i),
    funext fun i => eq_of_forall_mk_eq fun N => (hφ N _).trans (congrFun (hf N).2.2.2 i)⟩

theorem exists_maximalQuotient [CompactSpace G] (h : IsSurfacePresentation a b c) {P : Type} [Group P]
    [TopologicalSpace P] [IsTopologicalGroup P] [CompactSpace P] [TotallyDisconnectedSpace P] {a' b' : Fin g → P}
    {c' : Fin n → P} (h' : IsProSurfacePresentation p a' b' c') : ∃ r : G →ₜ* P, Surjective r ∧ r ∘ c = c' ∧
      ∀ x, r x = 1 ↔ ∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup) → x ∈ N := by
  obtain ⟨r, rfl, rfl, rfl⟩ : ∃ r : G →ₜ* P, r ∘ a = a' ∧ r ∘ b = b' ∧ r ∘ c = c' := exists_lift (P := .of P) h h'.2.1
  refine ⟨r, fun y => ?_, rfl, fun x => ⟨fun one N hN => ?_, fun mem => by_contra fun ne => ?_⟩⟩
  · exact (isCompact_range (map_continuous r)).isClosed.closure_subset <|
      h'.dense_of_mem (H := r.toMonoidHom.range) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩) y
  · let q := QuotientGroup.mk' N.toSubgroup
    obtain ⟨f, ⟨hf, values⟩, -⟩ := h'.2.2 _ _ _ _ hN (surfaceWord_comp h.1 q)
    have e : q = f.comp r.toMonoidHom := (h.2 _ _ _ _ (surfaceWord_comp h.1 q)).unique
      ⟨(IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk, rfl, rfl, rfl⟩
      ⟨hf.comp_continuous r.continuous, values⟩
    exact (QuotientGroup.eq_one_iff x).1 ((DFunLike.congr_fun e x).trans ((congrArg f one).trans f.map_one))
  · obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := r x)) (Ne.symm ne)
    have : IsPGroup p (G ⧸ N.toSubgroup.comap r.toMonoidHom) := (isPGroup_quotient_iff _).2 fun y =>
      ((isPGroup_quotient_iff _).1 (h'.1 N) (r y)).imp fun m hm => by rwa [← map_pow] at hm
    exact hN (mem ⟨N.toOpenSubgroup.comap r.toMonoidHom r.continuous, N.isNormal'.comap _⟩ this) rfl

end MainClauses.AnabelianReciprocity.ProP.Punctured
