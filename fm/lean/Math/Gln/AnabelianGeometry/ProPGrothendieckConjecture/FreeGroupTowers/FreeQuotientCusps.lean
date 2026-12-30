import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FreeGroupTowers.LargestFreeTower

noncomputable section
namespace ProPGrothendieck.FreeGroupTowers
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField ProPGrothendieck.CurvesBelowTowersStatements
open AbsoluteGrothendieck.L0 (Qb)
section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {r : ℕ}
  {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
  [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} {h : Ge L →* G}
theorem branch_count_le_iff_ker_eq_proP_key (hF : Fr p G r) (hC : Cv L C) (hQ : IsStableUnramifiedProPQuotient L C p h) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {T e} (hT : Rep L h T e) :
    ∃ (n : ℕ) (S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L))), (∀ m, IsFunctionFieldOfGenus (algebraicClosure K Ω) (fx (algebraicClosure K Ω) T.af ⊤) m ↔ m = n) ∧
      (∀ V, V ∈ S ↔ V.1.comap (geometricFunctionFieldInclusion L) ∈ C) ∧ (2 * n + (S.card - 1) ≤ r ↔ h.ker = MaxProPUnramifiedKernel L C p) := by
  obtain ⟨⟨n, hn⟩, hA, -, -, ψ, S, hψ, -, -, hS0, hN⟩ := geometricGroup_comparison p K Ω L C hC
  obtain ⟨hf, -⟩ := (rep_holds_curvesBelowTowers p K Ω L C hC G h hQ).2 T e hT
  obtain ⟨-, -, -, a, ha⟩ := hF
  let φ := ((equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (equivOfEq hf)).symm
  refine ⟨n, S, (gn_holds₂ _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes, hS0, ?_⟩
  rw [two_mul_genus_add_le_rank_iff_ker_le hA hι hn ha S (h.comp ψ.toMonoidHom) (hQ.1.comp hψ) (hQ.2.1.comp ψ.surjective) fun γ hγ => hQ.2.2.1 ((hN γ).2 hγ)]
  refine ⟨fun H => le_antisymm (fun s hs => ?_) hQ.2.2.1, fun H γ hγ => (hN γ).1 (H.le hγ)⟩
  obtain ⟨γ, rfl⟩ := ψ.surjective s
  exact (hN γ).2 (H γ hs)
theorem mem_maxProPUnramifiedKernel_of_stabilizes (hC : Cv L C) {V : ValuationSubring Ω} (hV : IsPlaceTrivialOnConstants K V) (hD : V.comap (algebraMap L Ω) ∉ C) (s : Ge L)
    (hs : ∀ z, z ∈ V ↔ s.1 z ∈ V) : s ∈ MaxProPUnramifiedKernel L C p :=
  Subgroup.mem_sInf.2 fun _ hU => hU.2.2.2 V hV hD s (((geometricGroup_comparison p K Ω L C hC).2.2.2.1 V hV s).1 hs)
theorem largestTower_of_ker_eq_maxProPUnramifiedKernel (hF : Fr p G r) (hC : Cv L C) (hQ : IsStableUnramifiedProPQuotient L C p h) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {T e} (hT : Rep L h T e)
    (hk : h.ker = MaxProPUnramifiedKernel L C p) : Max T r := by
  classical
  obtain ⟨n, S, hn, hS, c⟩ := branch_count_le_iff_ker_eq_proP_key hF hC hQ hι hT
  obtain ⟨⟨_, _, _, _, -⟩, -, hb, -⟩ := geometricGroup_comparison p K Ω L C hC
  have := hC.2.2.2.1
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := algebraicClosure K Ω) (F := GeometricFunctionField L)
  obtain ⟨S1, s1, s2, s3⟩ : ∃ S1, S ⊆ S1 ∧ S1.Nonempty ∧ S1.card ≤ S.card - 1 + 1 := by
    obtain rfl | o := S.eq_empty_or_nonempty
    exacts [⟨{Classical.arbitrary _}, by simp⟩, ⟨S, le_rfl, o, by omega⟩]
  have hP : ∀ P : Place (algebraicClosure K Ω) (GeometricFunctionField L), ∃ (O : Place (algebraicClosure K Ω) T.KK) (V : ValuationSubring Ω),
      (∀ z, (GeometricFunctionField L).val z ∈ V ↔ z ∈ P.1) ∧ ∀ z, e z ∈ V ↔ z ∈ O.1 := fun P => by
    obtain ⟨V, hV, h3⟩ := rep_up (GeometricFunctionField L).val P
    obtain ⟨O, hO⟩ := rep_dn (L := L) e (fun a => (hT.1 _).2 fun s _ => s.1.commutes a) hV
    exact ⟨O, V, h3, hO⟩
  choose f hf using hP
  refine ⟨n, S1.image f, (hn n).2 rfl, s2.image f, ?_, fun O d hd1 hd => ?_⟩
  · have := c.2 hk
    have := Finset.card_image_le (s := S1) (f := f)
    omega
  obtain ⟨V, hV, hO⟩ := rep_up e O
  obtain ⟨s, rfl, hsV⟩ := rep_dec hQ.1 hQ.2.1 hT.1 hT.2 hd hO
  have hVC : V.comap (algebraMap L Ω) ∈ C := by_contra fun hD => hd1 (hQ.2.2.1 (mem_maxProPUnramifiedKernel_of_stabilizes hC hV hD s hsV))
  obtain ⟨P, hP⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
  have hPS : P ∈ S := (hS P).2 (by
    convert hVC using 1
    ext a
    exact (hP (geometricFunctionFieldInclusion L a)).symm)
  obtain ⟨W, h3, h4⟩ := hf P
  obtain ⟨t, -, ht⟩ := exists_mem_closedSubgroup_conj_valuationSubring (⊤ : Subgroup (Ge L)) isClosed_univ W V fun x hx =>
    (h3 ⟨x, (hb x).2 fun s => hx s trivial⟩).trans (hP _).symm
  exact ⟨f P, Finset.mem_image_of_mem f (s1 hPS), h t, fun z => by rw [← h4, ← hO, hT.2, ht]⟩
theorem exists_ker_eq_maxProPUnramifiedKernel_of_largest (hF : Fr p G r) (hC : Cv L C) (hQ : IsStableUnramifiedProPQuotient L C p h) (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {T e} (hT : Rep L h T e)
    (hM : Max T r) : ∃ D ⊆ C, h.ker = MaxProPUnramifiedKernel L D p := by
  classical
  let D : Set (ValuationSubring L) := {W | ∃ (V : ValuationSubring Ω) (s : Ge L), IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) = W ∧
    (∀ z, z ∈ V ↔ s.1 z ∈ V) ∧ h s ≠ 1}
  have d : D ⊆ C := by
    rintro _ ⟨V, s, a, rfl, b, c⟩
    exact by_contra fun hD => c (hQ.2.2.1 (mem_maxProPUnramifiedKernel_of_stabilizes hC a hD s b))
  obtain ⟨-, -, hb, hi, -⟩ := geometricGroup_comparison p K Ω L C hC
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have k : MaxProPUnramifiedKernel L D p ≤ h.ker := fun m hm => by
    by_contra hm1
    obtain ⟨N, n1, n2, n3, n4⟩ := exists_open_normal_prime_pow_index_subset_of_quotient L hQ {h m}ᶜ isOpen_compl_singleton fun e => hm1 e.symm
    refine n4 (Subgroup.mem_sInf.1 hm (N.comap h) ⟨n1.comap _, n2.preimage hQ.1, ?_, fun V hV o s hsV => ?_⟩) rfl
    · rwa [N.index_comap_of_surjective hQ.2.1]
    · rw [Subgroup.mem_comap, show h s = 1 from by_contra fun c => o ⟨V, s, hV, rfl, (hi V hV s).2 hsV, c⟩]
      exact N.one_mem
  obtain ⟨n, S, hn, hS, c⟩ := branch_count_le_iff_ker_eq_proP_key hF ⟨hC.1, hC.2.1, hC.2.2.1, ‹_›, hC.2.2.2.2.subset d⟩ ⟨hQ.1, hQ.2.1, k, hQ.2.2.2⟩ hι hT
  obtain ⟨m, S0, g, s0, s1, s2⟩ := hM
  obtain rfl := (hn m).1 g
  have hP : ∀ O : Place (algebraicClosure K Ω) T.KK, ∃ P : Place (algebraicClosure K Ω) (GeometricFunctionField L), ∀ (x : GeometricFunctionField L) z, e z = x → (x ∈ P.1 ↔ z ∈ O.1) := fun O => by
    obtain ⟨V, hV, h3⟩ := rep_up e O
    obtain ⟨P, hP⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
    exact ⟨P, fun x z o => by rw [← h3, o]; exact (hP x).symm⟩
  choose v hv using hP
  have l : S ⊆ S0.image v := fun P o => by
    obtain ⟨V, s, a, b, c, d⟩ := (hS P).1 o
    obtain ⟨W, hW, h3⟩ := rep_up (GeometricFunctionField L).val P
    obtain ⟨u, hu⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L) V W (b.trans (by ext a; exact (h3 (geometricFunctionFieldInclusion L a)).symm))
    obtain ⟨O, hO⟩ := rep_dn (L := L) e (fun a => (hT.1 _).2 fun s _ => s.1.commutes a) hW
    obtain ⟨O0, o0, f, hf⟩ := s2 O (h ⟨u * s.1 * u⁻¹, (Ge_normal₃ L).conj_mem _ s.2 u⟩) (fun w => d (by
      obtain ⟨t, t1, t2⟩ := hQ.2.2.2.conj_mem' _ ⟨_, w, rfl⟩ u
      obtain rfl : t = s := Subtype.ext (t2.trans (by simp [mul_assoc]))
      exact t1)) fun z => by
        rw [← hO, ← hO, hT.2]
        change _ ↔ u (s.1 (u.symm (e z))) ∈ W
        rw [hu, ← c, ← hu, u.apply_symm_apply]
    refine Finset.mem_image.2 ⟨O0, o0, Subtype.ext (ValuationSubring.ext _ _ fun x => ?_)⟩
    obtain ⟨z, hz⟩ := (hT.1 x).2 fun s _ => (hb x).1 x.2 s
    obtain ⟨t, rfl⟩ := hQ.2.1 f
    rw [hv O0 x z hz, hf, ← hO, hT.2, hz, (hb x).1 x.2]
    exact h3 x
  have := (Finset.card_le_card l).trans Finset.card_image_le
  have := s0.card_pos
  exact ⟨D, d, c.1 (by omega)⟩
end

theorem aGK_holds : aGK := fun _ _ _ _ _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ _ _ _ _ hC hQ hι _ _ hT =>
  ⟨fun H => let ⟨D, a, b⟩ := exists_ker_eq_maxProPUnramifiedKernel_of_largest hF hC hQ hι hT H; ⟨D, hC.2.2.2.2.subset a, b⟩, fun ⟨_, a, b⟩ =>
    largestTower_of_ker_eq_maxProPUnramifiedKernel hF ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, a⟩ ⟨hQ.1, hQ.2.1, b.ge, hQ.2.2.2⟩ hι hT b⟩

example (p : ℕ) [Fact p.Prime] (G : Type) [Group G] [TopologicalSpace G] (r : ℕ) :
    (∀ (Ω K : Type) [Field Ω] [IsAlgClosed Ω] [Field K] [CharZero K] [Algebra K Ω] [IsAlgClosed (algebraicClosure K Ω)] [CharZero (algebraicClosure K Ω)]
      (_ : algebraicClosure K Ω →+* Qb p) (L : IntermediateField K Ω) (h : Ge L →* G) (T : BranchedGaloisCover (algebraicClosure K Ω) G) e, Rep L h T e →
      (∃ C, IsStableUnramifiedProPQuotient L C p h ∧ Cv L C) → Fr p G r → (∀ D : Finset (ValuationSubring L), (∀ s, h s = 1 ↔ s ∈ MaxProPUnramifiedKernel L D p) → Max T r) ∧
        (Max T r → ∃ D : Finset (ValuationSubring L), ∀ s, h s = 1 ↔ s ∈ MaxProPUnramifiedKernel L D p)) ↔ FreeQuotientOverAlgebraicClosure p G r := by
  refine ⟨fun H a K Ω _ _ _ _ _ _ _ L C h b c ⟨ι⟩ T e d => ?_, fun H Ω K _ _ _ _ _ _ _ ι L h T e d ⟨C, c, b⟩ a => ?_⟩
  · obtain ⟨u, v⟩ := H Ω K ι L h T e d ⟨C, c, b⟩ a
    refine ⟨fun m => let ⟨D, o⟩ := v m; ⟨D, D.finite_toSet, Subgroup.ext o⟩, fun ⟨D, f, o⟩ => ?_⟩
    obtain ⟨D, rfl⟩ := f.exists_finset_coe
    exact u D (SetLike.ext_iff.1 o)
  · have u := H a K Ω L C h b c ⟨ι⟩ T e d
    refine ⟨fun D o => u.2 ⟨D, D.finite_toSet, Subgroup.ext o⟩, fun m => ?_⟩
    obtain ⟨D, f, o⟩ := u.1 m
    obtain ⟨D, rfl⟩ := f.exists_finset_coe
    exact ⟨D, SetLike.ext_iff.1 o⟩
end ProPGrothendieck.FreeGroupTowers
