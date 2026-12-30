import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HomConjecture.ReductionPart03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Lifting

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck IntermediateField
section
variable {K L M Ω Ω' E : Type} [Field K] [Field L] [Field M] [Field Ω] [Field Ω'] [Algebra K L] [Algebra K M] [Algebra K Ω] [Algebra L Ω]
  [Algebra M Ω] [Algebra K Ω'] [Group E] [TopologicalSpace E] {L' : IntermediateField K Ω'} {A : Finset Ω}
  {e : algebraicClosure K Ω' →ₐ[K] Ω} {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E}

theorem exists_transport_existsUnique_fieldMap [Algebra.IsAlgebraic M Ω] (w : L ≃ₐ[K] M) (hw : ∀ x, algebraMap M Ω (w x) = algebraMap L Ω x) (h : VH A e φ j) :
    ∃ φ' : (Ω ≃ₐ[M] Ω) →* E, VH A e φ' j ∧ ((∃! f, FieldHomInducesGroupHom e φ' j f) → ∃! f, FieldHomInducesGroupHom e φ j f) := by
  let ψ : (Ω ≃ₐ[M] Ω) →* (Ω ≃ₐ[L] Ω) :=
    { toFun := fun s => AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun x => by rw [← hw]; exact s.commutes _
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hs : Function.Surjective ψ := fun s => ⟨AlgEquiv.ofRingEquiv (f := s.toRingEquiv) fun x => by
    obtain ⟨y, rfl⟩ := w.surjective x
    rw [hw]; exact s.commutes _, rfl⟩
  refine ⟨φ.comp ψ, ⟨?_, h.pc.comp (continuous_galois_monoidHom_of_apply_eq ψ fun _ _ => rfl), ?_, fun V a b s m => h.unr V a b (ψ s) m, fun s t a => h.cmp (ψ s) t a⟩, ?_⟩
  · rw [← h.gen, ← w.surjective.range_comp]; exact congrArg _ (funext hw)
  · rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 hs, ← MonoidHom.range_eq_map]; exact h.po
  · rintro ⟨f, ⟨θ, h1, h2, h3⟩, hu⟩
    refine ⟨w.symm.toAlgHom.comp f, ⟨θ, h1, fun z => ?_, fun s t a => ?_⟩, ?_⟩
    · rw [h2, ← hw]; simp
    · obtain ⟨s, rfl⟩ := hs s
      exact h3 s t a
    · rintro g ⟨θ', k1, k2, k3⟩
      rw [← hu (w.toAlgHom.comp g) ⟨θ', k1, fun z => (k2 z).trans (hw _).symm, fun s t a => k3 (ψ s) t a⟩]
      ext z; simp

omit [Algebra K L] in
theorem homHypothesis_false_of_isAlgebraic {p : ℕ} [Fact p.Prime] [CharZero K] [IsAlgClosed Ω'] [IsTopologicalGroup E] [Algebra.IsAlgebraic K Ω]
    {C' : Set (ValuationSubring L')} (t : HomConjectureTarget p C' j) (h : VH A e φ j) : False := by
  have := t.cv.2.2.2.1
  have := compactSpace_Ge L'
  have := t.inf
  have : IsAlgClosed (algebraicClosure K Ω') := IsAlgClosure.isAlgClosed K
  have : CompactSpace ((Ge L').map j) := (j.subgroupMap_surjective (Ge L')).compactSpace ((t.jc.comp continuous_subtype_val).subtype_mk _)
  have he : Function.Surjective e := by
    let _ : Algebra (algebraicClosure K Ω') Ω := e.toRingHom.toAlgebra
    have : IsScalarTower K (algebraicClosure K Ω') Ω := IsScalarTower.of_algebraMap_eq fun x => (e.commutes x).symm
    have : Algebra.IsAlgebraic (algebraicClosure K Ω') Ω := Algebra.IsAlgebraic.tower_top (K := K) _
    exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have : DiscreteTopology ((Ge L').map j) := by
    refine discreteTopology_of_isOpen_singleton_one ?_
    convert h.po.preimage (continuous_subtype_val (p := (· ∈ (Ge L').map j))) using 1
    ext ⟨_, u, hu, rfl⟩
    refine ⟨fun a => ⟨1, (map_one φ).trans (congrArg Subtype.val a).symm⟩, fun ⟨s, a⟩ => Subtype.ext ?_⟩
    have : s = 1 := AlgEquiv.ext fun y => by
      obtain ⟨x, rfl⟩ := he y
      exact (h.cmp s u a x x ((hm_mem u).1 hu _ (mem_algebraicClosure_iff.1 x.2)).symm).symm
    exact a.symm.trans (this ▸ map_one φ)
  have : Finite ((Ge L').map j) := finite_of_compact_of_discrete
  exact not_finite ((Ge L').map j)
end

theorem existsUnique_fieldMap_of_base_extension {K K1 Ω Ω' E : Type} [Field K] [Field K1] [CharZero K1] [Field Ω] [IsAlgClosed Ω] [Field Ω']
    [Algebra K K1] [Algebra K1 Ω] [Algebra K Ω] [IsScalarTower K K1 Ω] [Algebra K Ω'] [Group E]
    {L : IntermediateField K1 Ω} {L' : IntermediateField K Ω'} [Algebra.IsAlgebraic L' Ω'] [Algebra.IsAlgebraic L Ω]
    {e : algebraicClosure K Ω' →ₐ[K] Ω} {φ : (Ω ≃ₐ[L] Ω) →* E} {j : (Ω' ≃ₐ[L'] Ω') →* E} (hb : algebraicClosure K1 L = ⊥)
    {e1 : algebraicClosure K Ω' →ₐ[K] algebraicClosure K1 Ω} {φ1 : (algebraicClosure K1 Ω ≃ₐ[K1] algebraicClosure K1 Ω) →* E}
    (he : ∀ x, (e1 x : Ω) = e x) (hφ : ∀ s σ, (∀ c : algebraicClosure K1 Ω, s (c : Ω) = (σ c : Ω)) → φ1 σ = φ s)
    (ha : ∀ f, FieldHomInducesGroupHom e φ j f → ∀ z, IsAlgebraic K1 (f z)) (h : ∃! f, FieldHomInducesGroupHom e1 φ1 j f) : ∃! f, FieldHomInducesGroupHom e φ j f := by
  obtain ⟨f, ⟨θ, h1, h2, h3⟩, hu⟩ := h
  refine ⟨(IsScalarTower.toAlgHom K K1 L).comp f, ⟨((algebraicClosure K1 Ω).val.restrictScalars K).comp θ,
    fun x => (congrArg Subtype.val (h1 x)).trans (he x), fun z => congrArg Subtype.val (h2 z), fun s t a => ?_⟩, fun g hg => ?_⟩
  · exact (h3 (restrictToConstants L s) t fun x => Subtype.ext (a x)).trans (hφ s _ fun _ => rfl)
  · have a1 := ha g hg
    obtain ⟨θ', k1, k2, k3⟩ := hg
    obtain ⟨g0, hg0⟩ := exists_ringHom_factor_of_mem_range (algebraMap K1 L) g.toRingHom fun z => mem_bot.1 (hb ▸ mem_algebraicClosure_iff.2 (a1 z))
    have hg1 : ∀ z, algebraMap K1 L (g0 z) = g z := hg0
    have a2 : ∀ x, θ' x ∈ algebraicClosure K1 Ω := fun x => mem_algebraicClosure_iff'.2 <|
      (Algebra.IsAlgebraic.isAlgebraic (R := L') x).isIntegral.map_of_comp_eq g0 θ'.toRingHom (RingHom.ext fun z => by
        change algebraMap K1 Ω (g0 z) = θ' z
        rw [k2, ← hg1]; rfl)
    let g1 : L' →ₐ[K] K1 :=
      { toRingHom := g0
        commutes' := fun c => (algebraMap K1 L).injective <| (hg1 _).trans ((g.commutes c).trans (IsScalarTower.algebraMap_apply K K1 L c)) }
    let θ1 : Ω' →ₐ[K] algebraicClosure K1 Ω :=
      { toRingHom := θ'.toRingHom.codRestrict _ a2
        commutes' := fun c => Subtype.ext (θ'.commutes c) }
    rw [← hu g1 ⟨θ1, fun x => Subtype.ext ((k1 x).trans (he x).symm), fun z => Subtype.ext ((k2 z).trans (by rw [← hg1]; rfl)), fun σ t a => by
      obtain ⟨s, rfl⟩ := restrictToConstants_surjective₂ L hb σ
      exact (k3 s t fun x => congrArg Subtype.val (a x)).trans (hφ s _ fun _ => rfl).symm⟩]
    exact AlgHom.ext fun z => (hg1 z).symm

theorem existsUnique_fieldMap_of_trdeg_eq (d : GeometricImageTrivialOrOpen) (o : HomConjectureOpenCase) (a : TrivialCaseSourceDescends) (b : TrivialCaseMapsIntoConstants) (k : FinitelyGeneratedFieldIsCurve) (s : SubPadicOfFinitelyGenerated) {p : ℕ} [Fact p.Prime] {K Ω' E : Type} [Field K] [CharZero K]
    [Field Ω'] [IsAlgClosed Ω'] [Algebra K Ω'] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    {L' : IntermediateField K Ω'} {C' : Set (ValuationSubring L')} {j : (Ω' ≃ₐ[L'] Ω') →* E} (t : HomConjectureTarget p C' j) (n : ℕ) :
    ∀ (L Ω : Type) [Field L] [Field Ω] [IsAlgClosed Ω] [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
      [Algebra.IsAlgebraic L Ω] (A : Finset Ω) (e : algebraicClosure K Ω' →ₐ[K] Ω) (φ : (Ω ≃ₐ[L] Ω) →* E),
      (⊤ : IntermediateField K L).FG → Algebra.trdeg K L = n → VH A e φ j → ∃! f, FieldHomInducesGroupHom e φ j f := by
  induction n with
  | zero =>
    intro L Ω _ _ _ _ _ _ _ _ A e φ _ hn h
    have : Algebra.IsAlgebraic K L := trdeg_eq_zero_iff.1 (by simpa using hn)
    have : Algebra.IsAlgebraic K Ω := Algebra.IsAlgebraic.trans K L Ω
    exact (homHypothesis_false_of_isAlgebraic t h).elim
  | succ n ih =>
    intro L Ω _ _ _ _ _ _ _ _ A e φ fg hn h
    obtain ⟨K1, f1, t1, t2, hb⟩ := k K L n fg hn
    have f2 : (⊤ : IntermediateField K K1).FG := fg_top_iff.2 (essFiniteType_iff.2 f1)
    let M := (IsScalarTower.toAlgHom K1 L Ω).fieldRange
    let w : L ≃ₐ[K1] M := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K1 L Ω)
    have al : Algebra.IsAlgebraic M Ω := ⟨fun x =>
      ((Algebra.IsAlgebraic.isAlgebraic (R := L) x).isIntegral.map_of_comp_eq (w : L →+* M) (RingHom.id Ω) rfl).isAlgebraic⟩
    have hb' : algebraicClosure K1 M = ⊥ := by
      rw [← algebraicClosure.map_eq_of_algEquiv w, hb, IntermediateField.map_bot]
    have cv : Cv M ∅ := by
      refine ⟨?_, w.trdeg_eq ▸ t2, hb', al, Set.finite_empty⟩
      have : Algebra.EssFiniteType K L := fg_top_iff.1 fg
      have : Algebra.EssFiniteType K1 L := Algebra.EssFiniteType.of_comp K K1 L
      exact essFiniteType_iff.1 (Algebra.EssFiniteType.of_surjective w.toAlgHom w.surjective)
    obtain ⟨φ', h', hq⟩ := exists_transport_existsUnique_fieldMap (w.restrictScalars K) (fun _ => rfl) h
    refine hq ?_
    obtain ⟨hC, h0 | h0⟩ := d p K K1 Ω Ω' E M L' C' A e φ' j t h' cv
    · obtain ⟨A1, e1, φ1, h1, he, hφ⟩ := a p K K1 Ω Ω' E M L' C' A e φ' j t h' cv f2 h0
      have := t.cv.2.2.2.1
      have : IsAlgClosed (algebraicClosure K1 Ω) := IsAlgClosure.isAlgClosed K1
      exact existsUnique_fieldMap_of_base_extension hb' he hφ (b p K K1 Ω Ω' E M L' C' A e φ' j t h' cv h0) (ih K1 _ A1 e1 φ1 f2 t1 h1)
    · exact o p K K1 Ω Ω' E M L' C' A e φ' j t h' cv (s p K K1 f2 t.sp) hC h0

theorem hom_conjecture_of_open_and_trivial_cases (hb : allHomConjectureGroupProperty) (o : HomConjectureOpenCase) (a : TrivialCaseSourceDescends) (b : TrivialCaseMapsIntoConstants) (k : FinitelyGeneratedFieldIsCurve) (s : SubPadicOfFinitelyGenerated) : UnramifiedOnModelStatement := by
  intro p _ K Ω Ω' E _ _ _ _ _ _ _ _ L _ L' C' A e _ _ _ _ φ j p2 sp hL cv jc js jk ab pc po un cmp
  have : Algebra.EssFiniteType K L := essFiniteType_iff.2 ⟨A, hL.symm⟩
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 ((finTrdeg_iff_trdeg (K := K) (L := L)).1 inferInstance)
  exact existsUnique_fieldMap_of_trdeg_eq (geometricImageTrivialOrOpen_of_groupProperty hb) o a b k s ⟨p2, sp, cv, jc, js, jk, ab, (map_Ge_proP_big_infinite hb sp cv jc jk ab).2.2.2.2⟩ n L Ω A
    ((algebraicClosure K Ω).val.comp e.toAlgHom) φ (fg_top K L) hn ⟨hL ▸ Subtype.range_val, pc, po, un, cmp⟩
end ProPGrothendieck
