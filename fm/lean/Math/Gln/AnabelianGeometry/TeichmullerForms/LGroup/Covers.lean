import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Transfer
import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Covers.Classification

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
open Function SurfaceGroup

namespace Covers
variable {G H : Type} [Group G] [Group H] {g n : ℕ}

theorem closure_loops (i : Fin n) (t : SurfaceGroup g n) : closure (η '' loops i t) = inn (η t) '' inertia g i := by
  rw [inertia, Subgroup.topologicalClosure_coe,
    ← (map_continuous (inn (η t))).isClosedMap.closure_image_eq_of_continuous (map_continuous _)]
  simp [loops, Subgroup.coe_zpowers, ← Set.range_comp, comp_def]

theorem lGroup_lemma2 (u v : Completion G) (S : Set (Completion G)) : inn (u * v) '' S = inn u '' (inn v '' S) := by
  rw [Set.image_image, map_mul inn]; rfl

theorem Induces.image {R : Subgroup (G × H)} {β α} (h : Induces R β α) (S : Set (Completion G)) :
    image (completed R) (β '' S) = α '' image (completed R) S :=
  Set.ext <| (EquivLike.surjective α).forall.2 fun y => by simp [Covers.image, h _ _]

theorem exists_mul_η {U : Subgroup (Completion G)} (hU : IsOpen (U : Set (Completion G))) (γ : Completion G) :
    ∃ u ∈ U, ∃ t, γ = u * η t := by
  obtain ⟨t, ht⟩ := denseRange_η.exists_mem_open (hU.preimage (f := (γ * ·⁻¹)) (by fun_prop)) ⟨γ, by simp⟩
  exact ⟨_, ht, t, by simp⟩

theorem mul_comm_of_le (h : 2 * g + n ≤ 2) (x y : ProSurface g n) : x * y = y * x := by
  let s : _ → SurfaceGroup g n := Sum.elim a (Sum.elim b c)
  have central (u : ProSurface g n) (hu : ∀ i, Commute (η (s i)) u) : ∀ z, z * u = u * z := by
    simp only [commute_iff_eq, ← Subgroup.mem_centralizer_singleton_iff] at hu
    exact Completion.ext fun z => Subgroup.mem_centralizer_singleton_iff.1 <|
      mem_of_generators ((Subgroup.centralizer {u}).comap η) (hu <| .inl ·) (hu <| .inr <| .inl ·)
        (hu <| .inr <| .inr ·) z
  suffices ∀ i j, Commute (s i) (s j) from central y (fun j => (central _ (fun i => (this i j).map η) y).symm) x
  have r := relation (g := g) (n := n)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl | rfl⟩ : g = 1 ∧ n = 0 ∨ g = 0 ∧ (n = 0 ∨ n = 1 ∨ n = 2) := by omega
  · have : Commute (a 0 : SurfaceGroup 1 0) (b 0) := by
      simpa [AnabelianReciprocityLaw.surfaceWord, mul_inv_eq_iff_eq_mul, commute_iff_eq] using r
    simp [s, this, this.symm]
  · simp
  · simp
  · have : (c 0 : SurfaceGroup 0 2) = (c 1)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [AnabelianReciprocityLaw.surfaceWord] using r)
    simp [s, Fin.forall_fin_two, this]

theorem IsGraph.exists_equiv {R : Subgroup (G × H)} (hR : IsGraph R) {U : Subgroup (Completion G)}
    [CompactSpace U] (hU : dom (completed R) = U) {Δ : Type} [Group Δ] [TopologicalSpace Δ] [CompactSpace Δ]
    [T2Space Δ] (q : U →ₜ* Δ) (hq : Surjective q) (hker : ∀ u, q u = 1 ↔ (u.1, 1) ∈ completed R) :
    ∃ e : Δ ≃ₜ* Completion H, ∀ x y, (x, y) ∈ completed R ↔ ∃ hx : x ∈ U, e (q ⟨x, hx⟩) = y := by
  have key {u v : U} {y} (h : q u = q v) (hv : (v.1, y) ∈ completed R) : (u.1, y) ∈ completed R := by
    simpa using mul_mem ((hker (u * v⁻¹)).1 (by simp [h])) hv
  obtain ⟨f, hf⟩ := exists_continuousHom (fun d y => ∃ u, q u = d ∧ (u.1, y) ∈ completed R)
    (isClosed_exists (.and (isClosed_eq (by fun_prop) (by fun_prop)) isClosed_completed))
    (hq.forall.2 fun u => (mem_dom.1 (hU.ge u.2)).imp fun y hy =>
      ⟨⟨u, rfl, hy⟩, fun _ ⟨_, h, hv⟩ => hR.completion.unique hv (key h hy)⟩)
    fun _ _ _ _ ⟨u, e, h⟩ ⟨v, e', h'⟩ => ⟨u * v, by simp [e, e'], mul_mem h h'⟩
  have graph (x y) : (x, y) ∈ completed R ↔ ∃ hx : x ∈ U, f (q ⟨x, hx⟩) = y :=
    ⟨fun h => ⟨hU.le (mem_dom.2 ⟨y, h⟩), (hf _ _).1 ⟨_, rfl, h⟩⟩,
      fun ⟨_, e⟩ => ((hf _ _).2 e).elim fun _ h => key h.1.symm h.2⟩
  have bij : Bijective f :=
    ⟨(injective_iff_map_eq_one f).2 (hq.forall.2 fun u h => (hker u).2 ((graph _ _).2 ⟨u.2, h⟩)),
      fun y => (hR.completion.surjective y).elim fun _ h => ⟨_, ((graph _ _).1 h).2⟩⟩
  exact ⟨⟨.ofBijective f bij, f.continuous,
    Continuous.continuous_symm_of_equiv_compact_to_t2 (f := .ofBijective f bij) f.continuous⟩, graph⟩

end Covers
open Covers

theorem exists_marking_of_cover {s : ℕ} (hs : 3 ≤ s) (U : Subgroup (ProSurface 0 s))
    (hU : IsOpen (U : Set (ProSurface 0 s))) {Δ : Type} [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    [CompactSpace Δ] [TotallyDisconnectedSpace Δ] (hΔ : ∃ x y : Δ, x * y ≠ y * x) (q : U →ₜ* Δ)
    (hq : Surjective q) (J : Set (Set (ProSurface 0 s))) (hJ : J ⊆ cuspGroups 0 s)
    (hconj : ∀ I ∈ J, ∀ u ∈ U, inn u '' I ∈ J)
    (hker : q.ker = (Subgroup.closure {u : U | ∃ I ∈ J, u.1 ∈ I}).topologicalClosure) :
    ∃ (g n : ℕ) (e : Δ ≃ₜ* ProSurface g n), 2 < 2 * g + n ∧
      cuspGroups g n = (fun I => (fun u => e (q u)) '' {u : U | u.1 ∈ I}) '' (cuspGroups 0 s \ J) ∧
      ∀ (β : Aut (ProSurface 0 s)) (α : Aut (ProSurface g n)) φ, Extends β φ → (∀ x, β x ∈ U ↔ x ∈ U) →
        (∀ u v : U, β u = v → α (e (q u)) = e (q v)) → Extends α φ := by
  have := U.quotient_finite_of_isOpen hU
  have := U.finiteIndex_of_finite_quotient
  have := finiteIndex_comap η U
  have : CompactSpace U := isCompact_iff_compactSpace.1 (U.isClosed_of_isOpen hU).isCompact
  have stable {u} (hu : u ∈ U) (γ : ProSurface 0 s) (i : Fin s) :
      inn (u * γ) '' inertia 0 i ∈ J ↔ inn γ '' inertia 0 i ∈ J :=
    ⟨fun h => by simpa only [← lGroup_lemma2, inv_mul_cancel_left] using hconj _ h _ (inv_mem hu),
      fun h => lGroup_lemma2 u γ _ ▸ hconj _ h u hu⟩
  obtain ⟨g, n, R, hR, hd, hk, kept, cusps⟩ := exists_pointedCover (U.comap η)
    (fun i t => inn (η t) '' inertia 0 i ∈ J) fun i t h u hu k => by
      have : loops i (u * t * c i ^ k) = loops i (u * t) := congrArg Set.range (funext fun _ => by group)
      rwa [← closure_loops, this, closure_loops, map_mul η, stable hu]
  have hG := hR.isGraph_base
  have hD := dom_completed_eq hU hd.symm
  have image_eq {u v} (h : (u, v) ∈ completed (base R)) (i t) :
      image (completed (base R)) (inn (u * η t) '' inertia 0 i) = inn v '' closure (η '' image (base R) (loops i t)) := by
    rw [lGroup_lemma2, (induces_innerAut h).image, ← closure_loops, hG.image_closure]
  have killed (I) (hI : I ∈ J) (x) (hx : x ∈ U) (hxI : x ∈ I) : (x, 1) ∈ completed (base R) := by
    obtain ⟨i, γ, rfl⟩ := hJ hI
    obtain ⟨u, hu, t, rfl⟩ := exists_mul_η hU γ
    obtain ⟨v, hv⟩ := mem_dom.1 (hD.ge hu)
    obtain ⟨y, hy⟩ := mem_dom.1 (hD.ge hx)
    obtain ⟨z, hz, rfl⟩ := (image_eq hv i t).le ⟨x, hxI, hy⟩
    obtain rfl : z = 1 := closure_minimal (t := {1}) (by
      rintro _ ⟨y, ⟨x, hx, h⟩, rfl⟩
      simp [hG.unique h ((hk x).2 (Subgroup.subset_closure
        ⟨hd.le (mem_dom.2 ⟨y, h⟩), i, t, (stable hu _ _).1 hI, hx⟩))]) isClosed_singleton hz
    simpa using hy
  obtain ⟨e, he⟩ := hG.exists_equiv hD q hq fun u => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact Subgroup.topologicalClosure_minimal _
        (t := (completed (base R)).comap ((MonoidHom.inl _ (ProSurface g n)).comp U.subtype))
        ((Subgroup.closure_le _).2 (by rintro u ⟨I, hI, hu⟩; exact killed I hI u u.2 hu))
        (isClosed_completed (f := fun u : U => (u.1, 1))) (hker.le h)
    refine (Subgroup.mem_map_iff_mem (K := q.ker) U.subtype_injective).1 <|
      closure_minimal (Set.forall_mem_image.2 fun x hx => ?_)
        (continuous_subtype_val.isClosedMap _ (isClosed_singleton.preimage q.2)) (hG.mem_closure_kernel h)
    refine (Subgroup.closure_le ((q.ker.map U.subtype).comap η)).2 ?_ ((hk x).1 hx)
    rintro x ⟨hx, i, t, hI, hl⟩
    exact ⟨⟨η x, hx⟩, hker.ge (subset_closure (Subgroup.subset_closure
      ⟨_, hI, (closure_loops i t).le (subset_closure ⟨x, hl, rfl⟩)⟩)), rfl⟩
  have hn : 2 < 2 * g + n := by
    obtain ⟨x, y, h⟩ := hΔ
    exact not_le.1 fun le => h (e.injective (by simp only [map_mul]; exact mul_comm_of_le le _ _))
  refine ⟨g, n, e, hn, ?_, fun β α φ hβ hβU hα => ?_⟩
  · have (I : Set (ProSurface 0 s)) : (fun u => e (q u)) '' {u : U | u.1 ∈ I} = image (completed (base R)) I := by
      ext; simp [image, he]
    simp only [this]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨j, δ, rfl⟩
      obtain ⟨i, t, γ, hI, h⟩ := cusps j
      obtain ⟨u, hu⟩ := hG.completion.surjective (δ * (η γ)⁻¹)
      refine ⟨_, ⟨⟨i, u * η t, rfl⟩, mt (stable (hD.le (mem_dom.2 ⟨_, hu⟩)) _ _).1 hI⟩, ?_⟩
      simp only [image_eq hu, h, closure_loops, ← lGroup_lemma2, inv_mul_cancel_right]
    · rintro _ ⟨_, ⟨⟨i, δ, rfl⟩, hI⟩, rfl⟩
      obtain ⟨u, hu, t, rfl⟩ := exists_mul_η hU δ
      obtain ⟨v, hv⟩ := mem_dom.1 (hD.ge hu)
      obtain ⟨j, γ, h⟩ := kept i t (mt (stable hu _ _).2 hI)
      exact ⟨j, v * η γ, by simp only [image_eq hv, h, closure_loops, ← lGroup_lemma2]⟩
  · refine hR.extends_of_induces (by omega) hn (hG.induces (hD ▸ fun x => (hβU x).1) fun x y h => ?_) hβ
    obtain ⟨hx, rfl⟩ := (he x y).1 h
    exact (he _ _).2 ⟨(hβU x).2 hx, (hα _ _ rfl).symm⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup
