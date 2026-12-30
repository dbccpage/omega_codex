import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.QuotientsThroughProP
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.KernelField
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions CurvesBelowTowersStatements

section
variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}

theorem rep_cst (s : Ge L) (c : algebraicClosure K Ω) : s.1 (algebraMap _ Ω c) = algebraMap _ Ω c :=
  (mem_Ge_iff_fixes_algebraic L s.1).1 s.2 _ (mem_algebraicClosure_iff.1 c.2)

theorem rep_up {E : Type} [Field E] [Algebra (algebraicClosure K Ω) E] (e : E →ₐ[algebraicClosure K Ω] Ω)
    (O : Place (algebraicClosure K Ω) E) : ∃ V, IsPlaceTrivialOnConstants K V ∧ ∀ z, e z ∈ V ↔ z ∈ O.1 := by
  obtain ⟨V, hV⟩ := rep_ext e.toRingHom O.1
  refine ⟨V, ⟨fun h => O.2.2 (eq_top_iff.2 fun z _ => (hV z).1 (h ▸ trivial)), fun x hx => ?_⟩, hV⟩
  have := (hV _).2 (O.2.1 ⟨x, mem_algebraicClosure_iff.2 hx⟩)
  change e _ ∈ V at this
  rwa [e.commutes] at this

theorem rep_dn [Algebra.IsAlgebraic L Ω] {E : Type} [Field E] [Algebra (algebraicClosure K Ω) E]
    (e : E →ₐ[algebraicClosure K Ω] Ω) (hL : ∀ a : L, (a : Ω) ∈ Set.range e) {V : ValuationSubring Ω} (hV : IsPlaceTrivialOnConstants K V) :
    ∃ O : Place (algebraicClosure K Ω) E, ∀ z, e z ∈ V ↔ z ∈ O.1 := by
  refine ⟨⟨V.comap e.toRingHom, fun c => ?_, fun h => hV.1 (rep_top (F := L) V fun a => ?_)⟩, fun _ => Iff.rfl⟩
  · change e _ ∈ V
    rw [e.commutes]
    exact hV.2 _ (mem_algebraicClosure_iff.1 c.2)
  · obtain ⟨z, hz⟩ := hL a
    have : z ∈ V.comap e.toRingHom := h ▸ trivial
    change (a : Ω) ∈ V
    rw [← hz]
    exact this

variable [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω]

omit [CharZero K] [IsAlgClosed Ω] in
theorem rep_cl (H : Subgroup (Ge L)) (hH : IsClosed (H : Set (Ge L))) :
    IsClosed (H.map (Ge L).subtype : Set (Ω ≃ₐ[L] Ω)) :=
  (isClosed_Ge L).isClosedMap_subtype_val _ hH

theorem exists_mem_closedSubgroup_conj_valuationSubring (H : Subgroup (Ge L)) (hH : IsClosed (H : Set (Ge L))) (V W : ValuationSubring Ω)
    (h : ∀ x, (∀ s ∈ H, s.1 x = x) → (x ∈ V ↔ x ∈ W)) : ∃ s ∈ H, ∀ x, s.1 x ∈ W ↔ x ∈ V := by
  have := isGalois_of_isAlgClosed_of_charZero L
  obtain ⟨_, ⟨s, hs, rfl⟩, h'⟩ := rep_conj _ (rep_cl H hH) V W fun x hx => h x fun s hs => hx _ ⟨s, hs, rfl⟩
  exact ⟨s, hs, h'⟩

theorem rep_in (H : Subgroup (Ge L)) (hH : IsClosed (H : Set (Ge L))) (t : Ge L)
    (h : ∀ x, (∀ s ∈ H, s.1 x = x) → t.1 x = x) : t ∈ H := by
  have := isGalois_of_isAlgClosed_of_charZero L
  obtain ⟨s, hs, e⟩ := rep_fix _ (rep_cl H hH) t.1 fun x hx => h x fun s hs => hx _ ⟨s, hs, rfl⟩
  exact (Subtype.ext e : s = t) ▸ hs

variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G] {h : Ge L →* G}
  {E : Type} [Field E] [Algebra (algebraicClosure K Ω) E] {af : G →* RingAut E} {e : E →ₐ[algebraicClosure K Ω] Ω}

theorem rep_dec (hc : Continuous h) (hs : Function.Surjective h)
    (h1 : ∀ x, x ∈ Set.range e ↔ ∀ s ∈ h.ker, s.1 x = x) (h2 : ∀ s z, e (af (h s) z) = s.1 (e z))
    {O : Place (algebraicClosure K Ω) E} {d : G} (hd : ProfiniteSurfaceGroupLocal.MapsPlaceTo af d O O) {V : ValuationSubring Ω}
    (hV : ∀ z, e z ∈ V ↔ z ∈ O.1) : ∃ s : Ge L, h s = d ∧ ∀ z, z ∈ V ↔ s.1 z ∈ V := by
  obtain ⟨s, rfl⟩ := hs d
  obtain ⟨t, ht, h3⟩ := exists_mem_closedSubgroup_conj_valuationSubring h.ker (isClosed_singleton.preimage hc) V (V.comap (s.1 : Ω →+* Ω)) fun x hx => by
    obtain ⟨z, rfl⟩ := (h1 x).2 hx
    change _ ↔ s.1 (e z) ∈ V
    rw [← h2, hV, hV]
    exact hd z
  exact ⟨s * t, by rw [map_mul, MonoidHom.mem_ker.1 ht, mul_one], fun z => (h3 z).symm⟩

omit [CharZero K] [IsAlgClosed Ω] [Algebra.IsAlgebraic L Ω] [TopologicalSpace G] [T2Space G] in
theorem rep_map (hs : Function.Surjective h)
    (h1 : ∀ x, x ∈ Set.range e ↔ ∀ s ∈ h.ker, s.1 x = x) (h2 : ∀ s z, e (af (h s) z) = s.1 (e z))
    (hb : ∀ x, x ∈ GeometricFunctionField L ↔ ∀ s : Ge L, s.1 x = x) : (fx (algebraicClosure K Ω) af ⊤).map e = GeometricFunctionField L := by
  have hl : ∀ d (c : algebraicClosure K Ω), af d (algebraMap _ E c) = algebraMap _ E c := fun d c => by
    obtain ⟨s, rfl⟩ := hs d
    apply e.injective
    change e _ = e _
    rw [h2, e.commutes, rep_cst]
  ext x
  rw [hb]
  constructor
  · rintro ⟨z, hz, rfl⟩ s
    change s.1 (e z) = e z
    rw [← h2, (mem_fixedField_top_iff₂ af hl z).1 hz]
  · intro hx
    obtain ⟨z, rfl⟩ := (h1 x).2 fun s _ => hx s
    refine ⟨z, (mem_fixedField_top_iff₂ af hl z).2 fun d => ?_, rfl⟩
    obtain ⟨s, rfl⟩ := hs d
    apply e.injective
    change e _ = e _
    rw [h2, hx]
end

theorem geometricQuotientTower_of (hBRG : CurvesBelowTowersStatements.CurveTowerComparison) : CurvesBelowTowersStatements.QuotientHasTower := by
  intro p _ K Ω _ _ _ _ _ _ _ L C hC G _ _ _ _ h hq
  classical
  obtain ⟨⟨n, hn⟩, -, hb, hi, -, S, -, -, -, hS, -⟩ := hBRG p K Ω L C hC
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  have hN := exists_open_normal_prime_pow_index_subset_of_quotient L hq
  obtain ⟨hc, hs, hk, -⟩ := hq
  have hnu : ∀ (D : Set (ValuationSubring L)) V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ D → ∀ s : Ge L,
      (∀ z, z ∈ V ↔ s.1 z ∈ V) → s ∈ MaxProPUnramifiedKernel L D p := fun D V hV hD s hsV =>
    Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V hV hD s ((hi V hV s).1 hsV)
  refine ⟨?_, fun T e ⟨h1, h2⟩ => ⟨rep_map hs h1 h2 hb, fun H m hm => ?_, fun H O d hd => ?_⟩⟩
  · obtain ⟨E, af, h1, h2⟩ := rep_act (k := algebraicClosure K Ω) (Ω := Ω) (Γ := Ge L) (fun s c => rep_cst s c) h hs
    have h1' : ∀ x, x ∈ Set.range E.val ↔ ∀ s ∈ h.ker, s.1 x = x := fun x =>
      ⟨fun ⟨z, hz⟩ => hz ▸ (h1 _).1 z.2, fun hx => ⟨⟨x, (h1 x).2 hx⟩, rfl⟩⟩
    have h2' : ∀ s z, E.val (af (h s) z) = s.1 (E.val z) := h2
    have hL : ∀ a : L, (a : Ω) ∈ Set.range E.val := fun a => (h1' _).2 fun s _ => s.1.commutes a
    have hP : ∀ P : Place (algebraicClosure K Ω) (GeometricFunctionField L), ∃ (O : Place (algebraicClosure K Ω) E) (V : ValuationSubring Ω),
        (∀ z, (GeometricFunctionField L).val z ∈ V ↔ z ∈ P.1) ∧ ∀ z, E.val z ∈ V ↔ z ∈ O.1 := fun P => by
      obtain ⟨V, hV, h3⟩ := rep_up (GeometricFunctionField L).val P
      obtain ⟨O, hO⟩ := rep_dn E.val hL hV
      exact ⟨O, V, h3, hO⟩
    choose f hf using hP
    refine ⟨⟨E, af, ⟨fun d c => ?_, fun z => ?_⟩, (injective_iff_map_eq_one af).2 fun d hd => ?_, ⟨n, ?_⟩,
      S.image f, fun O d hd1 hd => ?_⟩, E.val, h1', h2'⟩
    · obtain ⟨s, rfl⟩ := hs d
      exact Subtype.ext ((h2 s _).trans (rep_cst s c))
    · rw [← (hc.isClosedMap.isQuotientMap hc hs).isOpen_preimage]
      convert (isOpen_stabilizer_algEquiv L (z : Ω)).preimage (continuous_subtype_val (p := (· ∈ Ge L))) using 1
      ext s
      exact Subtype.ext_iff.trans (by rw [h2]; rfl)
    · obtain ⟨s, rfl⟩ := hs d
      refine rep_in h.ker (isClosed_singleton.preimage hc) s fun x hx => ?_
      obtain ⟨z, rfl⟩ := (h1' x).2 hx
      rw [← h2', hd]
      rfl
    · let j := ((fx (algebraicClosure K Ω) af ⊤).equivMap E.val).trans (IntermediateField.equivOfEq (rep_map hs h1' h2' hb))
      exact ((genusBasicProperties_holds _ _ _ n hn).1 (RingEquiv.refl _) j.symm.toRingEquiv (fun c => j.symm.commutes c) n).2 rfl
    · obtain ⟨V, hV, hO⟩ := rep_up E.val O
      obtain ⟨s, rfl, hsV⟩ := rep_dec hc hs h1' h2' hd hO
      have hVC : V.comap (algebraMap L Ω) ∈ C := by
        by_contra hD
        exact hd1 (hk (hnu C V hV hD s hsV))
      obtain ⟨P, hP⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
      have hPS : P ∈ S := (hS P).2 (by
        convert hVC using 1
        ext a
        exact (hP (geometricFunctionFieldInclusion L a)).symm)
      obtain ⟨W, h3, h4⟩ := hf P
      obtain ⟨t, -, ht⟩ := exists_mem_closedSubgroup_conj_valuationSubring (⊤ : Subgroup (Ge L)) isClosed_univ W V fun x hx =>
        (h3 ⟨x, (hb x).2 fun s => hx s trivial⟩).trans (hP _).symm
      exact ⟨f P, Finset.mem_image_of_mem f hPS, h t, fun z => by rw [← h4, ← hO, h2', ht]⟩
  · by_contra hm1
    obtain ⟨N, n1, n2, n3, n4⟩ := hN {h m}ᶜ isOpen_compl_singleton fun e => hm1 e.symm
    refine n4 (Subgroup.mem_sInf.1 hm (N.comap h) ⟨n1.comap _, n2.preimage hc, ?_, fun V hV _ s hsV => ?_⟩) rfl
    · rwa [N.index_comap_of_surjective hs]
    · obtain ⟨O, hO⟩ := rep_dn (L := L) e (fun a => (h1 _).2 fun s _ => s.1.commutes a) hV
      have := H O (h s) fun z => by rw [← hO, ← hO, h2]; exact (hi V hV s).2 hsV _
      rw [Subgroup.mem_comap, this]
      exact N.one_mem
  · obtain ⟨V, hV, hO⟩ := rep_up e O
    obtain ⟨s, rfl, hsV⟩ := rep_dec hc hs h1 h2 hd hO
    exact H (hnu ∅ V hV id s hsV)
end ProPGrothendieck
