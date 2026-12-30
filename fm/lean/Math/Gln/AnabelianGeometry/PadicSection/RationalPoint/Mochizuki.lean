import Gln.AnabelianGeometry.PadicSection.RationalPoint.Defs
import Gln.AnabelianGeometry.PadicSection.Basic.Places
import Gln.AnabelianGeometry.SectionConjecture.HypothesisComparison.KrullTopology
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Point.MochizukiProPIsomorphism
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise IntermediateField

section Fields
variable {k L Ω : Type} [Field k] [Field L] [Field Ω] [Algebra k L] [Algebra L Ω] [Algebra k Ω]

theorem essFiniteType_of_isCurve (h : IsCurve k L) : Algebra.EssFiniteType k L := by
  obtain ⟨t, -, _⟩ := h.finite
  have : Algebra.EssFiniteType k k⟮t⟯ := IntermediateField.essFiniteType_iff.2
    (IntermediateField.fg_adjoin_of_finite (Set.finite_singleton t))
  exact .comp k k⟮t⟯ L

theorem trdeg_of_isCurve (h : IsCurve k L) : Algebra.trdeg k L = 1 := by
  obtain ⟨t, ht, _⟩ := h.finite
  have hi : AlgebraicIndependent k fun _ : Unit => t := algebraicIndependent_unique_type_iff.2 ht
  have hb := hi.isTranscendenceBasis_iff_isAlgebraic.2 (by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance)
  simpa using hb.cardinalMk_eq_trdeg.symm

theorem place_iff_isPlace {w : ValuationSubring Ω} : ProPGrothendieck.IsPlaceTrivialOnConstants k w ↔ IsPlace k w :=
  ⟨fun h => ⟨h.1, fun a => h.2 _ (isAlgebraic_algebraMap a)⟩,
    fun h => ⟨h.ne, fun _ => h.mem_of_isAlgebraic⟩⟩

theorem inertial_iff_valuation {w : ValuationSubring Ω} {σ : Ω ≃ₐ[L] Ω} :
    Inertial w σ ↔ ∀ x ∈ w, w.valuation (σ x - x) < 1 := by
  refine ⟨fun h => h.2, fun h => ⟨fun x => ⟨fun hx => by_contra fun hn => ?_, fun hx => ?_⟩, h⟩⟩
  · have hi : x⁻¹ ∈ w.nonunits := w.inv_mem_nonunits_iff.2 (.inr hn)
    have hs : (σ x)⁻¹ ∈ w.nonunits := by
      simpa using w.nonunits.add_mem (h _ (w.nonunits_subset hi)) hi
    rcases w.inv_mem_nonunits_iff.1 hs with h0 | h0
    · exact hn ((map_eq_zero σ).1 h0 ▸ w.zero_mem)
    · exact h0 hx
  · simpa using w.add_mem _ _ (w.nonunits_subset (h x hx)) hx

theorem nu_eq (K : IntermediateField k Ω) (C : Set (ValuationSubring K)) (p : ℕ) :
    ProPGrothendieck.MaxProPUnramifiedKernel K C p = proPKernel p {σ : ProPGrothendieck.Ge K |
      ∃ w : ValuationSubring Ω, w.comap (algebraMap K Ω) ∉ C ∧ IsPlace k w ∧ Inertial w σ.1} := by
  ext x
  rw [mem_proPKernel, ProPGrothendieck.MaxProPUnramifiedKernel, Subgroup.mem_sInf]
  constructor
  · intro h N hn ho hi hN
    exact h N ⟨hn, ho, hi, fun w hw hC σ hσ => hN ⟨w, hC, place_iff_isPlace.1 hw, inertial_iff_valuation.2 hσ⟩⟩
  · rintro h N ⟨hn, ho, hi, hN⟩
    refine h N hn ho hi ?_
    rintro σ ⟨w, hC, hw, hσ⟩
    exact hN w (place_iff_isPlace.2 hw) hC σ (inertial_iff_valuation.1 hσ)

variable (k L Ω) in
theorem exists_intermediateField [IsScalarTower k L Ω] [Algebra.IsAlgebraic L Ω] :
    ∃ (L' : IntermediateField k Ω) (u : L ≃ₐ[k] L') (q : (Ω ≃ₐ[L'] Ω) ≃* (Ω ≃ₐ[L] Ω)),
      Algebra.IsAlgebraic L' Ω ∧ Continuous q ∧ Continuous q.symm ∧
      (∀ a, (u a : Ω) = algebraMap L Ω a) ∧ ∀ s x, q s x = s x := by
  let L' := (IsScalarTower.toAlgHom k L Ω).fieldRange
  let u : L ≃ₐ[k] L' := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom k L Ω)
  have : Algebra.IsAlgebraic L' Ω := Algebra.IsAlgebraic.ringHom_of_comp_eq (u : L →+* L')
    (RingHom.id Ω) u.injective Function.surjective_id rfl
  let q : (Ω ≃ₐ[L'] Ω) ≃* (Ω ≃ₐ[L] Ω) :=
    { toFun s := { s.toRingEquiv with commutes' a := s.commutes (u a) }
      invFun s := { s.toRingEquiv with commutes' := u.surjective.forall.2 s.commutes }
      map_mul' _ _ := rfl }
  exact ⟨L', u, q, this,
    continuous_of_isOpen_stabilizer q.toMonoidHom (stabilizer_isOpen_of_isIntegral (K := L')),
    continuous_of_isOpen_stabilizer q.symm.toMonoidHom (stabilizer_isOpen_of_isIntegral (K := L)),
    fun _ => rfl, fun _ _ => rfl⟩

theorem exists_algebraMap_notMem [IsScalarTower k L Ω] [Algebra.IsAlgebraic L Ω]
    {w : ValuationSubring Ω} (hw : IsPlace k w) : ∃ a : L, algebraMap L Ω a ∉ w := by
  by_contra! h
  exact ((isPlace_comap_iff (F := L) w).2 hw).ne (eq_top_iff.2 fun a _ => h a)

end Fields

variable {p : ℕ} [Fact p.Prime] {X : Curve p}

theorem map_mem_map_proPKernel {G G' : Type} [Group G] [TopologicalSpace G] [Group G']
    [TopologicalSpace G'] {H : Subgroup G} {H' : Subgroup G'} {I : Set H} {I' : Set H'} (f : G →* G')
    (hf : Continuous f) (hH : ∀ x ∈ H, f x ∈ H') (hI : ∀ x ∈ I, ⟨f x, hH x x.2⟩ ∈ I') {x : G}
    (hx : x ∈ (proPKernel p I).map H.subtype) : f x ∈ (proPKernel p I').map H'.subtype := by
  obtain ⟨x, hx, rfl⟩ := hx
  exact ⟨_, map_mem_proPKernel ((f.comp H.subtype).codRestrict H' fun x => hH x x.2)
    ((hf.comp continuous_subtype_val).subtype_mk _) hI hx, rfl⟩

section Target
variable {L : IntermediateField X.k X.Ω} {q : (X.Ω ≃ₐ[L] X.Ω) ≃* X.Galois}

theorem mem_ge_iff (hq : ∀ s x, q s x = s x) (s : X.Ω ≃ₐ[L] X.Ω) :
    s ∈ ProPGrothendieck.Ge L ↔ q s ∈ X.geometric.fixingSubgroup := by
  simp only [mem_fixingSubgroup_geometric, hq]
  exact mem_fixingSubgroup_iff _

theorem mem_proKernel_iff (hq : ∀ s x, q s x = s x) (hc : Continuous q) (hc' : Continuous q.symm)
    {C : Set (ValuationSubring X.Ω)} {C' : Set (ValuationSubring L)}
    (hC : ∀ w : ValuationSubring X.Ω, w.comap (algebraMap L X.Ω) ∈ C' ↔ w ∈ C)
    (s : X.Ω ≃ₐ[L] X.Ω) : q s ∈ proKernel X C ↔ s ∈ (ProPGrothendieck.MaxProPUnramifiedKernel L C' p).map (ProPGrothendieck.Ge L).subtype := by
  have hI (σ : X.Ω ≃ₐ[L] X.Ω) :
      (∃ w : ValuationSubring X.Ω, w.comap (algebraMap L X.Ω) ∉ C' ∧ IsPlace X.k w ∧ Inertial w σ) ↔
        ∃ w ∉ C, IsPlace X.k w ∧ Inertial w (q σ) := by
    simp only [hC, Inertial, hq]
  rw [nu_eq]
  refine ⟨fun h => ?_,
    map_mem_map_proPKernel q.toMonoidHom hc (fun σ => (mem_ge_iff hq σ).1) fun σ => (hI σ.1).1⟩
  rw [← q.symm_apply_apply s]
  exact map_mem_map_proPKernel q.symm.toMonoidHom hc'
    (fun σ hσ => (mem_ge_iff hq (q.symm σ)).2 (by rwa [q.apply_symm_apply]))
    (fun σ hσ => (hI (q.symm σ.1)).2 (by rwa [q.apply_symm_apply])) h

theorem curve_of_algEquiv (u : X.F ≃ₐ[X.k] L) [Algebra.IsAlgebraic L X.Ω]
    {C : Set (ValuationSubring L)} (hC : C.Finite) : ProPGrothendieck.Cv L C := by
  refine ⟨IntermediateField.essFiniteType_iff.1
    ((Algebra.EssFiniteType.iff_of_algEquiv u).1 (essFiniteType_of_isCurve X.isCurve)),
    u.trdeg_eq.symm.trans (trdeg_of_isCurve X.isCurve), eq_bot_iff.2 fun a ha => ?_, ‹_›, hC⟩
  obtain ⟨c, hc⟩ := X.isCurve.const _ ((mem_algebraicClosure_iff.1 ha).algHom u.symm.toAlgHom)
  exact ⟨c, by simpa using congrArg u hc⟩

end Target

variable {L Ω E : Type} [Field L] [Field Ω] [Algebra L Ω] [Algebra X.k Ω] [Group E]

structure Induces (e : X.constants ≃ₐ[X.k] algebraicClosure X.k Ω) (φ : (Ω ≃ₐ[L] Ω) →* E)
    (j : X.Galois →* E) (θ : X.Ω →ₐ[X.k] Ω) : Prop where
  constants : ∀ a : X.constants, θ a = e a
  range : ∀ a : X.F, ∃ b : L, algebraMap L Ω b = θ (algebraMap X.F X.Ω a)
  eq : ∀ s t, (∀ x, θ (t x) = s (θ x)) → j t = φ s

theorem exists_induces [Algebra X.k L] [IsScalarTower X.k L Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic L Ω] [Algebra.EssFiniteType X.k L] [TopologicalSpace E]
    [IsTopologicalGroup E] [T2Space E] (hp : p ≠ 2)
    (e : X.constants ≃ₐ[X.k] algebraicClosure X.k Ω) {φ : (Ω ≃ₐ[L] Ω) →* E} {j : X.Galois →* E}
    {T : Set (ValuationSubring X.Ω)} (hT : T.Finite) (hjc : Continuous j)
    (hjs : Function.Surjective j) (hjk : j.ker = proKernel X (⋃ w ∈ T, X.fibre ⊥ w))
    (hj : ∃ σ ∈ X.geometric.fixingSubgroup, ∃ τ ∈ X.geometric.fixingSubgroup, j (σ * τ) ≠ j (τ * σ))
    (hφc : Continuous φ) (hφs : Function.Surjective φ) (a : L)
    (hφ : ∀ w s, IsPlace X.k w → algebraMap L Ω a ∈ w → Inertial w s → φ s = 1)
    (he : ∀ s t, φ s = j t → ∀ c, (e (X.restrictConstants t c) : Ω) = s (e c)) :
    ∃ θ, Induces e φ j θ ∧ ∀ θ', Induces e φ j θ' →
      ∀ z : X.F, θ' (algebraMap X.F X.Ω z) = θ (algebraMap X.F X.Ω z) := by
  classical
  obtain ⟨L₁, u, q, _, hqc, -, hu, hq⟩ := exists_intermediateField X.k L Ω
  obtain ⟨F₁, v, r, _, hrc, hrc', hv, hr⟩ := exists_intermediateField X.k X.F X.Ω
  obtain ⟨A, hA⟩ := IntermediateField.essFiniteType_iff.1
    ((Algebra.EssFiniteType.iff_of_algEquiv u).1 ‹_›)
  have hadj : L₁ = IntermediateField.adjoin X.k ((insert (u a).1 A : Finset Ω) : Set Ω) := by
    rw [Finset.coe_insert, ← IntermediateField.adjoin_insert_adjoin, hA,
      Set.insert_eq_of_mem (u a).2, IntermediateField.adjoin_self]
  let C := ValuationSubring.comap (f := algebraMap F₁ X.Ω) '' T
  have hC (w : ValuationSubring X.Ω) : w.comap (algebraMap F₁ X.Ω) ∈ C ↔ w ∈ ⋃ z ∈ T, X.fibre ⊥ z := by
    simp only [Set.mem_iUnion, exists_prop]
    refine exists_congr fun z => and_congr_right fun _ => ?_
    rw [eq_comm, SetLike.ext_iff, v.surjective.forall]
    simp [fibre, hv, IntermediateField.mem_bot]
  have hunr (w : ValuationSubring Ω) (hk : ∀ c, algebraMap X.k Ω c ∈ w)
      (hw : ((insert (u a).1 A : Finset Ω) : Set Ω) ⊆ w) (s : Ω ≃ₐ[L₁] Ω)
      (hs : ∀ x ∈ w, w.valuation (s x - x) < 1) : φ (q s) = 1 := by
    rcases eq_or_ne w ⊤ with rfl | hne
    · obtain rfl : s = 1 := AlgEquiv.ext fun x => sub_eq_zero.1
        (((ValuationSubring.mem_nonunits_iff_or _).1 (hs x trivial)).resolve_right fun h => h trivial)
      simp
    · exact hφ w _ ⟨hne, hk⟩ (hu a ▸ hw (by simp)) (by simpa only [inertial_iff_valuation, hq])
  obtain ⟨σ, hσ, τ, hτ, hστ⟩ := hj
  obtain ⟨σ, rfl⟩ := r.surjective σ
  obtain ⟨τ, rfl⟩ := r.surjective τ
  obtain ⟨f, ⟨θ, h₁, h₂, h₃⟩, huniq⟩ := ProPGrothendieck.hv_holds p X.k Ω X.Ω E L₁ F₁ C _ e (φ.comp q.toMonoidHom)
    (j.comp r.toMonoidHom) hp ⟨X.k, inferInstance, inferInstance,
      IntermediateField.fg_of_noetherian _, ⟨.id _⟩⟩ hadj (curve_of_algEquiv v (hT.image _))
    (hjc.comp hrc) (hjs.comp r.surjective)
    (Subgroup.ext fun s => by rw [← mem_proKernel_iff hr hrc hrc' hC, ← hjk]; rfl)
    ⟨σ, (mem_ge_iff hr σ).2 hσ, τ, (mem_ge_iff hr τ).2 hτ, by simpa using hστ⟩ (hφc.comp hqc)
    (by rw [(φ.comp q.toMonoidHom).range_eq_top.2 (hφs.comp q.surjective)]; exact isOpen_univ) hunr
    fun s t h x y hxy => by
      obtain rfl : y = X.restrictConstants (r t) x := Subtype.ext (by simp [hxy, hr])
      exact (he _ _ h x).trans (hq _ _)
  refine ⟨θ, ⟨h₁, fun z => ⟨u.symm (f (v z)), ?_⟩, q.surjective.forall.2 fun s =>
    r.surjective.forall.2 fun t h => h₃ s t (by simpa only [hq, hr] using h)⟩, fun θ' h z => ?_⟩
  · rw [← hu, ← hv, h₂, u.apply_symm_apply]
  · have hm : ∀ y : F₁, θ' y ∈ L₁ := v.surjective.forall.2 fun y => by
      obtain ⟨b, hb⟩ := h.range y
      rw [hv, ← hb, ← hu]
      exact (u b).2
    rw [← hv, h₂, ← huniq ((θ'.comp F₁.val).codRestrict L₁.toSubalgebra hm)
      ⟨θ', h.constants, fun _ => rfl, fun s t hst => h.eq (q s) (r t) (by simpa only [hq, hr])⟩]
    rfl

end MainClauses.AnabelianReciprocity.PadicSection.Point.MochizukiProPIsomorphism
