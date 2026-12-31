import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Places
import Gln.AnabelianGeometry.ReciprocityLaw.Layers.Cusps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.SecondHomology
open Function Layers.Cusps
open scoped Pointwise

section groups
variable {G : Type} [Group G] [TopologicalSpace G]

theorem totallyDisconnectedSpace_quotient [IsTopologicalGroup G] [CompactSpace G]
    [TotallyDisconnectedSpace G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TotallyDisconnectedSpace (G ⧸ N) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_one, Set.eq_singleton_iff_unique_mem]
  refine ⟨mem_connectedComponent, QuotientGroup.forall_mk.2 fun x hx =>
    (QuotientGroup.eq_one_iff x).2 ((ProfiniteGrp.closedSubgroup_eq_sInf_open ⟨N, hN⟩).ge
      (Subgroup.mem_sInf.2 fun U ⟨ho, hU⟩ => ?_))⟩
  let V : OpenSubgroup (G ⧸ N) := ⟨U.map (QuotientGroup.mk' N), QuotientGroup.isOpenMap_coe _ ho⟩
  exact (Subgroup.comap_map_eq_self ((QuotientGroup.ker_mk' N).trans_le hU)).le
    (V.isClopen.connectedComponent_subset V.one_mem hx)

theorem exists_mul_ne {g n : ℕ} {a b : Fin g → G} {c : Fin n → G} (h : IsSurfacePresentation a b c)
    (hg : 2 ≤ g) : ∃ x y : G, x * y ≠ y * x := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  obtain ⟨f, ⟨-, ha, -⟩, -⟩ := h.2 (Equiv.Perm (Fin 3))
    (Fin.cons (Equiv.swap 0 1) fun _ => Equiv.swap 1 2) (fun _ => 1) (fun _ => 1)
    (by simp [surfaceWord])
  refine ⟨a 0, a (.succ 0), ne_of_apply_ne f ?_⟩
  simp only [map_mul, ← comp_apply (f := f) (g := a), ha, Fin.cons_zero, Fin.cons_succ]
  decide

end groups

variable {K : Type} [Field K] {X' X : Extension K}

variable (X' X) in
structure Filling where
  map : X'.E →* X.E
  continuous : Continuous map
  surjective : Surjective map
  proj_map : ∀ e, X.proj (map e) = X'.proj e
  le_ker : ∀ I ∈ X'.cuspGroups, I ≤ map.ker
  ker_le : ∀ N : Subgroup X'.E, IsClosed (N : Set X'.E) → (∀ I ∈ X'.cuspGroups, I ≤ N) → map.ker ≤ N

namespace Filling
variable (φ : Filling X' X)

def geometric : X'.Δ →* X.Δ :=
  (φ.map.comp X'.Δ.subtype).codRestrict _ fun x => (φ.proj_map x).trans x.2

@[simp] theorem coe_geometric (x : X'.Δ) : (φ.geometric x : X.E) = φ.map x := rfl

theorem continuous_geometric : Continuous φ.geometric :=
  (φ.continuous.comp continuous_subtype_val).subtype_mk _

theorem geometric_surjective : Surjective φ.geometric := fun ⟨x, hx⟩ => by
  obtain ⟨e, rfl⟩ := φ.surjective x
  exact ⟨⟨e, (φ.proj_map e).symm.trans hx⟩, rfl⟩

variable {g n : ℕ} {a b : Fin g → X'.Δ} {c : Fin n → X'.Δ}
  (hc : X'.cuspGroups = {I | ∃ (i : Fin n) (d : X'.Δ),
    I = (Subgroup.zpowers ((d * c i * d⁻¹ : X'.Δ) : X'.E)).topologicalClosure})
include hc

theorem geometric_loop (i : Fin n) : φ.geometric (c i) = 1 :=
  Subtype.ext (φ.le_ker _ (hc.superset ⟨i, 1, by simp⟩) (mem_closure_zpowers (c i).1))

theorem isSurfacePresentation (h : IsSurfacePresentation a b c) :
    IsSurfacePresentation (φ.geometric ∘ a) (φ.geometric ∘ b) Fin.elim0 := by
  have hs := φ.geometric_surjective
  refine ⟨?_, fun Q _ _ a' b' c' hQ => ?_⟩
  · simpa [surfaceWord, map_list_prod, comp_def, φ.geometric_loop hc] using congrArg φ.geometric h.1
  obtain ⟨f, ⟨hf, fa, fb, fc⟩, unique⟩ := h.2 Q a' b' (fun _ => 1) (by simpa [surfaceWord] using hQ)
  have closed : IsClosed (f.ker.map X'.Δ.subtype : Set X'.E) :=
    X'.isClosed_Δ.isClosedMap_subtype_val _ (hf.isClosed_fiber 1)
  have hker : φ.geometric.ker ≤ f.ker := fun x hx => by
    refine (Subgroup.mem_map_iff_mem X'.Δ.subtype_injective).1
      (φ.ker_le _ closed (fun I hI => ?_) (congrArg Subtype.val hx))
    obtain ⟨i, d, rfl⟩ := hc.subset hI
    exact closure_zpowers_le closed ⟨d * c i * d⁻¹, by simpa using congrFun fc i, rfl⟩
  obtain ⟨f, rfl⟩ : ∃ f' : X.Δ →* Q, f'.comp φ.geometric = f :=
    ⟨φ.geometric.liftOfSurjective hs ⟨f, hker⟩, MonoidHom.liftOfRightInverse_comp ..⟩
  refine ⟨f, ⟨fun S => ?_, fa, fb, Subsingleton.elim _ _⟩, fun t ⟨ht, ta, tb, _⟩ => ?_⟩
  · exact (φ.continuous_geometric.isClosedMap.isQuotientMap φ.continuous_geometric
      hs).isOpen_preimage.1 (hf S)
  · exact (MonoidHom.cancel_right hs).1 (unique _ ⟨ht.comp_continuous φ.continuous_geometric, ta, tb,
      funext fun i => by simp [φ.geometric_loop hc]⟩)

end Filling

variable [CharZero K] (M : X.Model K)

theorem model_surjective : Surjective M.f := fun e => by
  obtain ⟨s, hs⟩ := M.C.exists_lift ⟨M.θ, M.θ_algebraMap⟩ (X.proj e)
  have : X.proj (M.f s) = X.proj e :=
    AlgEquiv.ext fun y => M.θ.injective ((M.proj_apply s y).trans (hs y).symm)
  obtain ⟨t, -, ht⟩ := M.map.ge (show (M.f s)⁻¹ * e ∈ X.Δ by simp [this])
  exact ⟨s * t, by simp [ht]⟩

omit [CharZero K] in
theorem model_mem_geometric {s : M.C.Ω ≃ₐ[M.C.F] M.C.Ω} (hs : X.proj (M.f s) = 1) :
    s ∈ M.C.geometric := (M.C.mem_geometric s).2 fun x hx => by
  obtain ⟨y, rfl⟩ := hx.isIntegral.mem_range_algHom_of_minpoly_splits (IsAlgClosed.splits _)
    (⟨M.θ, M.θ_algebraMap⟩ : AlgebraicClosure K →ₐ[K] M.C.Ω)
  exact (M.proj_apply s y).symm.trans (by rw [hs]; rfl)

include M in
theorem exists_filling (h : X.cuspGroups = ∅) : ∃ X' : Extension K, Nonempty (X'.Model K) ∧
    Nonempty (Filling X' X) ∧ X'.cuspGroups.Nonempty ∧
    ∀ e : X'.E, ∀ x ∈ X'.cuspidal, e * x * e⁻¹ ∈ X'.cuspidal := by
  obtain ⟨W, hW, -⟩ := M.C.exists_place_notMem Set.finite_empty
  let C : FieldCurve K :=
    { M.C with cusps := {W.comap (algebraMap M.C.F M.C.Ω)}, finite := Set.finite_singleton _ }
  have unramified (V) (hV : V ∈ M.C.places) (s) (hs : s ∈ M.C.inertia V) : M.f s = 1 :=
    (M.ker.ge (subset_closure (Subgroup.subset_closure ⟨V, hV, fun hv =>
      Set.eq_empty_iff_forall_notMem.1 h ((M.C.inertiaGroup V).map M.f)
        (M.cuspGroups.superset ⟨V, hV, hv, rfl⟩), hs⟩))).1
  have hle : C.kernel ≤ M.f.ker := Subgroup.topologicalClosure_minimal _
    ((Subgroup.closure_le _).2 fun s ⟨V, hV, _, hs⟩ => unramified V hV s hs)
    (isClosed_singleton.preimage M.continuous)
  have closed : IsClosed (C.kernel : Set (C.Ω ≃ₐ[C.F] C.Ω)) := isClosed_closure
  have := totallyDisconnectedSpace_quotient C.kernel closed
  let f := QuotientGroup.mk' C.kernel
  let φ := QuotientGroup.lift C.kernel M.f hle
  have hc : Continuous φ := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 M.continuous
  have hs : Surjective φ := QuotientGroup.lift_surjective_of_surjective _ _ (model_surjective M) _
  refine ⟨{
      E := (C.Ω ≃ₐ[C.F] C.Ω) ⧸ C.kernel
      proj := X.proj.comp φ
      continuous := X.continuous.comp hc
      surjective := X.surjective.comp hs
      cuspGroups := {I | ∃ V ∈ C.places, V.comap (algebraMap C.F C.Ω) ∈ C.cusps ∧
        SetLike.coe I = f '' C.inertia V} },
    ⟨{ C, f
       θ := M.θ
       θ_algebraMap := M.θ_algebraMap
       continuous := QuotientGroup.continuous_mk
       proj_apply := M.proj_apply
       ker := (congrArg (· ⊓ _) (QuotientGroup.ker_mk' _)).trans
         (inf_eq_left.2 C.kernel_le_geometric)
       map := le_antisymm (Subgroup.map_le_iff_le_comap.2 fun s hs => M.map.le ⟨s, hs, rfl⟩) ?_
       cuspGroups := rfl }⟩,
    ⟨φ, hc, hs, fun _ => rfl, ?_, ?_⟩, ⟨(C.inertiaGroup W).map f, W, hW, rfl, rfl⟩, ?_⟩
  · rintro ⟨s⟩ hs
    exact ⟨s, model_mem_geometric M hs, rfl⟩
  · rintro I ⟨V, hV, -, hI⟩ x hx
    obtain ⟨s, hs, rfl⟩ := hI.subset hx
    exact unramified V hV s hs
  · rintro N hN hI ⟨s⟩ (hs : M.f s = 1)
    refine Subgroup.topologicalClosure_minimal (t := N.comap f) _ ((Subgroup.closure_le _).2 ?_)
      (hN.preimage QuotientGroup.continuous_mk)
      (M.ker.le ⟨hs, model_mem_geometric M (by rw [hs, map_one])⟩)
    rintro t ⟨V, hV, -, ht⟩
    by_cases hv : V.comap (algebraMap C.F C.Ω) ∈ C.cusps
    · exact hI ((C.inertiaGroup V).map f) ⟨V, hV, hv, rfl⟩ ⟨t, ht, rfl⟩
    · exact Subgroup.ker_le_comap f N ((QuotientGroup.ker_mk' _).ge
        (subset_closure (Subgroup.subset_closure ⟨V, hV, hv, ht⟩)))
  · rintro e x ⟨I, ⟨V, hV, hv, hI⟩, hx⟩
    obtain ⟨s, rfl⟩ := QuotientGroup.mk'_surjective C.kernel e
    obtain ⟨t, ht, rfl⟩ := hI.subset hx
    exact ⟨(C.inertiaGroup (s • V)).map f,
      ⟨s • V, C.smul_mem_places hV s, by rwa [C.comap_smul], rfl⟩, s * t * s⁻¹,
      (C.mem_inertia_smul _ _).2 (by simpa [mul_assoc] using ht), rfl⟩

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.LObject.SecondHomology
