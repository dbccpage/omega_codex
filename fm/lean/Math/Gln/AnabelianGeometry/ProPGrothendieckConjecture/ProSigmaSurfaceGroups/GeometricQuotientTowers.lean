import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaSurfaceGroups.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.TowerOfQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesBelowTowers.GeometricGroupComparison
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaHomConjecture.LargestQuotientMain

noncomputable section
namespace ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions CurvesBelowTowersStatements Subgroup
section
variable {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {P : Set ℕ}

theorem res_open (h : Γ →* G) (hc : Continuous h) (hs : Function.Surjective h) {U : Subgroup Γ} (o : IsOpen (U : Set Γ)) :
    IsOpen (U.map h : Set G) :=
  (MonoidHom.isOpenQuotientMap_of_isQuotientMap (hc.isClosedMap.isQuotientMap hc hs)).isOpenMap _ o

theorem res_small {J : Set Γ} (h : Γ →* G) (hc : Continuous h) (hs : Function.Surjective h) (hk : primeSetResidualKernel P J ≤ h.ker)
    (W : Set G) (hW : IsOpen W) (hW1 : 1 ∈ W) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∀ q, q.Prime → q ∣ N.index → q ∈ P) ∧ (N : Set G) ⊆ W := by
  let A := {U : Subgroup Γ | U.Normal ∧ IsOpen (U : Set Γ) ∧ (∀ q, q.Prime → q ∣ U.index → q ∈ P) ∧ J ⊆ U}
  have : Nonempty A := ⟨⟨⊤, inferInstance, isOpen_univ, fun q u v => (u.not_dvd_one (by simpa using v)).elim, fun _ _ => trivial⟩⟩
  obtain ⟨⟨U, hn, ho, he, hR⟩, hU⟩ := CompatibilityTheory.IsCompact.elim_directed_family_closed ((hW.preimage hc).isClosed_compl.isCompact)
    (fun U : A => (U.1 : Set Γ)) (fun U => U.1.isClosed_of_isOpen U.2.2.1) (by
      refine Set.eq_empty_of_forall_notMem fun x hx => hx.1 ?_
      have : x ∈ h.ker := hk (Subgroup.mem_sInf.2 fun U hU => Set.mem_iInter.1 hx.2 ⟨U, hU⟩)
      rw [Set.mem_preimage, MonoidHom.mem_ker.1 this]
      exact hW1) fun ⟨U, _, u1, u2, u3⟩ ⟨V, _, v1, v2, v3⟩ =>
      ⟨⟨U ⊓ V, inferInstance, u1.inter v1, fun q u v => by
        rw [← relIndex_mul_index (inf_le_right (a := U)), inf_relIndex_right] at v
        exact (u.dvd_mul.1 v).elim (fun v => u2 q u (v.trans (relIndex_dvd_index_of_normal ..))) (v2 q u), Set.subset_inter u3 v3⟩,
        fun _ => And.left, fun _ => And.right⟩
  refine ⟨U.map h, hn.map h hs, res_open h hc hs ho, fun q u v => he q u (v.trans (U.index_map_dvd hs)), ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_contra hx'
  exact Set.eq_empty_iff_forall_notMem.1 hU x ⟨hx', hx⟩

theorem res_abs (H : ∀ W : Set G, IsOpen W → 1 ∈ W →
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (∀ q, q.Prime → q ∣ N.index → q ∈ P) ∧ (N : Set G) ⊆ W) :
    TotallyDisconnectedSpace G ∧ ∀ U : OpenNormalSubgroup G, ∀ q, q.Prime → q ∣ U.toSubgroup.index → q ∈ P := by
  refine ⟨?_, fun N q u v => ?_⟩
  · have : TotallySeparatedSpace G := totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => by
      obtain ⟨N, -, ho, -, hN⟩ := H {x⁻¹ * y}ᶜ isOpen_compl_singleton fun e => hxy (by
        rw [Set.mem_singleton_iff, eq_comm, inv_mul_eq_one] at e; exact e)
      refine ⟨(fun z => x⁻¹ * z) ⁻¹' N, IsClopen.preimage ⟨N.isClosed_of_isOpen ho, ho⟩ (by fun_prop), ?_, fun e => hN e rfl⟩
      simp
    infer_instance
  · obtain ⟨M, -, -, he, hM⟩ := H N.toSubgroup N.isOpen' N.toSubgroup.one_mem
    exact he q u (v.trans (Subgroup.index_dvd_of_le hM))
end

theorem res_main : ProSigmaQuotientTowers := by
  intro K Ω _ _ _ _ _ _ _ L C hC P G _ _ _ _ h hc hs hk
  classical
  obtain ⟨⟨n, hn⟩, -, hb, hi, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison 2 K Ω L C hC
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  have hN := res_small h hc hs (klE L C P ▸ hk)
  have hnu : ∀ (D : Set (ValuationSubring L)) V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ D → ∀ s : Ge L,
      (∀ z, z ∈ V ↔ s.1 z ∈ V) → s ∈ NuS L D P := fun D V hV hD s hsV =>
    Subgroup.mem_sInf.2 fun U hU => hU.2.2.2 V hV hD s ((hi V hV s).1 hsV)
  refine ⟨⟨hs.compactSpace hc, res_abs hN⟩, ?_, fun T e ⟨h1, h2⟩ => ⟨rep_map hs h1 h2 hb, fun H m hm => ?_, fun H O d hd => ?_⟩⟩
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
end ProPGrothendieck.ProSigmaSurfaceGroups
