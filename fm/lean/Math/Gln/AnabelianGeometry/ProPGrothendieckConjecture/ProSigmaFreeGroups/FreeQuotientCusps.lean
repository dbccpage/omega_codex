import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CurveSurfaceGroup IntermediateField ProPGrothendieck.CurvesBelowTowersStatements ProPGrothendieck.FreeGroupTowers ProPGrothendieck.ProSigmaSurfaceGroups
open AbsoluteGrothendieck.L0 (Qb)
section
variable {P : Set ℕ} {E F ι κ : Type} [Group E] [TopologicalSpace E] [Group F] [TopologicalSpace F]
def homDeterminedByValues (G : Type) [Group G] (x : ι → E) : Prop := ∀ t t' : E →* G, IsLocallyConstant t → IsLocallyConstant t' → t ∘ x = t' ∘ x → t = t'
def homWithAnyValues (G : Type) [Group G] (x : ι → E) : Prop := ∀ α : ι → G, ∃ t : E →* G, IsLocallyConstant t ∧ t ∘ x = α
variable (P) in
def generatesAbelianBasis (x : ι → E) : Prop := (∀ (G : Type) [Group G] [Finite G], (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → homDeterminedByValues G x) ∧
  ∀ (G : Type) [CommGroup G] [Finite G], (∀ q, q.Prime → q ∣ Nat.card G → q ∈ P) → homWithAnyValues G x
theorem exists_injective_generator_values_of_surjective {G : Type} [Group G] {x : ι → E} {y : κ → F} (hx : homDeterminedByValues G x) (hy : homWithAnyValues G y) (q : E →* F) (hq : Continuous q)
    (hs : Function.Surjective q) : ∃ u : (κ → G) → ι → G, Function.Injective u ∧ ∀ α, ∃ t : F →* G, IsLocallyConstant t ∧ t.comp q ∘ x = u α := by
  choose T h0 ha using hy
  refine ⟨fun α => (T α).comp q ∘ x, fun α β e => ?_, fun α => ⟨T α, h0 α, rfl⟩⟩
  rw [← ha α, ← ha β, (MonoidHom.cancel_right hs).1 (hx _ _ ((h0 α).comp_continuous hq) ((h0 β).comp_continuous hq) e)]
theorem generatesAbelianBasis_of_free {r : ℕ} {a : Fin r → E} (h : FeP P a) : generatesAbelianBasis P a :=
  ⟨fun G _ _ hP _ _ u v e => (h G hP _).unique ⟨u, e⟩ ⟨v, rfl⟩, fun G _ _ hP α => (h G hP α).exists⟩
theorem generatesAbelianBasis_of_surfacePresentation {n : ℕ} {a b : Fin n → E} (h : proPSurfacePresentation P a b) : generatesAbelianBasis P (Sum.elim a b) := by
  refine ⟨fun G _ _ hP _ _ u v e => b1_ext h hP _ _ u v (funext fun i => congrFun e (.inl i)) (funext fun i => congrFun e (.inr i)),
    fun G _ _ hP α => ?_⟩
  obtain ⟨t, u, v, w⟩ := (h.2 G hP (α ∘ .inl) (α ∘ .inr) (by
    apply List.prod_eq_one
    intro y hy
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hy
    rw [mul_comm ((α ∘ .inl) j)]
    group)).exists
  exact ⟨t, u, funext fun i => i.rec (congrFun v) (congrFun w)⟩
end
section
variable {p : ℕ} [hp : Fact p.Prime] {P : Set ℕ} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] {r : ℕ}
  {K Ω : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [CharZero (algebraicClosure K Ω)]
  [IsAlgClosed (algebraicClosure K Ω)] {L : IntermediateField K Ω} {C : Set (ValuationSubring L)} {h : Ge L →* G}
omit [IsTopologicalGroup G] [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] in
theorem card_le_rank_iff_ker_eq_unramifiedKernel (hF : IsFreeProSigmaOfRank p P G r) (hC : Cv L C) (hc : Continuous h) (hs : Function.Surjective h) (hin : NuS L C P ≤ h.ker)
    {E ι : Type} [Group E] [TopologicalSpace E] [T2Space E] [Finite ι] {x : ι → E} (hx : generatesAbelianBasis P x) {π : Ge L →* E} (πc : Continuous π)
    (πs : Function.Surjective π) (πk : π.ker = NuS L C P) : Nat.card ι ≤ r ↔ h.ker = NuS L C P := by
  have := hC.2.2.2.1
  have := compactSpace_Ge L
  obtain ⟨-, hm, ⟨a, -, ha⟩, -⟩ := hF
  refine ⟨fun hg => le_antisymm (fun γ hγ => Subgroup.mem_sInf.2 fun N hN => ?_) hin, fun hk => ?_⟩
  · obtain ⟨q, hq, hqπ⟩ := as_lift π h πc πs hc fun γ e => hin (πk.le e)
    have := hN.1
    have : Finite (Ge L ⧸ N) := N.quotient_finite_of_isOpen hN.2.1
    have : DiscreteTopology (Ge L ⧸ N) := QuotientGroup.discreteTopology hN.2.1
    obtain ⟨t0, ht0, ht0π⟩ := as_lift π (QuotientGroup.mk' N) πc πs QuotientGroup.continuous_mk fun δ e =>
      (QuotientGroup.eq_one_iff δ).2 (Subgroup.mem_sInf.1 (πk.le e) N hN)
    obtain ⟨u, hu, hut⟩ := exists_injective_generator_values_of_surjective (hx.1 (Ge L ⧸ N) hN.2.2.1) (fun α => (ha _ hN.2.2.1 α).exists) q hq fun y =>
      let ⟨δ, e⟩ := hs y; ⟨π δ, (hqπ δ).trans e⟩
    obtain ⟨α, hα⟩ := (hu.bijective_of_nat_card_le (by
      rw [Nat.card_fun, Nat.card_fun, Nat.card_fin]
      exact Nat.pow_le_pow_right Nat.card_pos hg)).2 (t0 ∘ x)
    obtain ⟨t, k0, ka⟩ := hut α
    have e := hx.1 _ hN.2.2.1 (t.comp q) t0 (k0.comp_continuous hq) ((IsLocallyConstant.iff_continuous _).2 ht0) (ka.trans hα)
    have h1 := ht0π γ
    rw [← e, MonoidHom.comp_apply, hqπ, MonoidHom.mem_ker.1 hγ, map_one] at h1
    exact (QuotientGroup.eq_one_iff γ).1 h1.symm
  · obtain ⟨q, hq, hqπ⟩ := as_lift h π hc hs πc fun γ e => πk.ge (hk.le e)
    have c : Nat.card (Multiplicative (ZMod p)) = p := by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hP : ∀ l : ℕ, l.Prime → l ∣ Nat.card (Multiplicative (ZMod p)) → l ∈ P := fun l hl hd => by
      rwa [(Nat.prime_dvd_prime_iff_eq hl hp.out).1 (c ▸ hd)]
    obtain ⟨u, hu, -⟩ := exists_injective_generator_values_of_surjective ((generatesAbelianBasis_of_free ha).1 _ hP) (hx.2 _ hP) q hq fun y => let ⟨δ, e⟩ := πs y; ⟨h δ, (hqπ δ).trans e⟩
    have h1 := Nat.card_le_card_of_injective u hu
    rwa [Nat.card_fun, Nat.card_fun, Nat.card_fin, c, Nat.pow_le_pow_iff_right hp.out.one_lt] at h1
theorem branch_count_le_iff_ker_eq_proSigma_key (pkf : OpenCurveProPFree) (hF : IsFreeProSigmaOfRank p P G r) (hC : Cv L C) (hc : Continuous h) (hs : Function.Surjective h) (hin : NuS L C P ≤ h.ker)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {T e} (hT : Rep L h T e) :
    ∃ (n : ℕ) (S : Finset (Place (algebraicClosure K Ω) (GeometricFunctionField L))), (∀ m, IsFunctionFieldOfGenus (algebraicClosure K Ω) (fx (algebraicClosure K Ω) T.af ⊤) m ↔ m = n) ∧
      (∀ V, V ∈ S ↔ V.1.comap (geometricFunctionFieldInclusion L) ∈ C) ∧ (2 * n + (S.card - 1) ≤ r ↔ h.ker = NuS L C P) := by
  obtain ⟨⟨n, hn⟩, -, -, -, -, S, -, -, -, hS, -⟩ := geometricGroup_comparison p K Ω L C hC
  obtain ⟨hf, -⟩ := (res_main K Ω L C hC P G h hc hs hin).2.2 T e hT
  have := hC.2.2.2.1
  let φ := ((equivMap (fx (algebraicClosure K Ω) T.af ⊤) e).trans (equivOfEq hf)).symm
  refine ⟨n, S, (gn_holds₂ _ _ _ n hn).1 (RingEquiv.refl _) φ.toRingEquiv φ.commutes, hS, ?_⟩
  obtain rfl | o := S.eq_empty_or_nonempty
  · obtain ⟨E, _, _, _, _, α, β, π, h', πc, πs, πk⟩ := exists_proP_surface_quotient_ker_NuS P hC hι hn
    have d : ∀ V, IsPlaceTrivialOnConstants K V → V.comap (algebraMap L Ω) ∉ C := fun V hV hD => by
      obtain ⟨W, hW⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
      refine Finset.notMem_empty W ((hS W).2 ?_)
      convert hD using 1
      ext a
      exact (hW (geometricFunctionFieldInclusion L a)).symm
    rw [← card_le_rank_iff_ker_eq_unramifiedKernel hF hC hc hs hin (generatesAbelianBasis_of_surfacePresentation h') πc πs (πk.trans (congrArg sInf (Set.ext fun U => and_congr_right' (and_congr_right'
      (and_congr_right' (forall₂_congr fun V hV => imp_congr_left (iff_of_true id (d V hV))))))))]
    simp [two_mul]
  · have := o.card_pos
    obtain ⟨E, _, _, _, _, α, π, h', πc, πs, πk⟩ := pkf K Ω L C hC p P n (2 * n + (S.card - 1)) S hι hn hS o (by omega)
    rw [← card_le_rank_iff_ker_eq_unramifiedKernel hF hC hc hs hin (generatesAbelianBasis_of_free h') πc πs πk, Nat.card_fin]
theorem mem_unramifiedKernel_of_stabilizes_place (hC : Cv L C) {V : ValuationSubring Ω} (hV : IsPlaceTrivialOnConstants K V) (hD : V.comap (algebraMap L Ω) ∉ C) (s : Ge L)
    (hs : ∀ z, z ∈ V ↔ s.1 z ∈ V) : s ∈ NuS L C P :=
  Subgroup.mem_sInf.2 fun _ hU => hU.2.2.2 V hV hD s (((geometricGroup_comparison 2 K Ω L C hC).2.2.2.1 V hV s).1 hs)
theorem max_of_ker_eq_unramifiedKernel (pkf : OpenCurveProPFree) (hF : IsFreeProSigmaOfRank p P G r) (hC : Cv L C) (hc : Continuous h) (hs : Function.Surjective h) (hin : NuS L C P ≤ h.ker)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {T e} (hT : Rep L h T e)
    (hk : h.ker = NuS L C P) : Max T r := by
  classical
  obtain ⟨n, S, hn, hS, c⟩ := branch_count_le_iff_ker_eq_proSigma_key pkf hF hC hc hs hin hι hT
  obtain ⟨⟨_, _, _, _, -⟩, -, hb, -⟩ := geometricGroup_comparison p K Ω L C hC
  have := hC.2.2.2.1
  have := FunctionFieldAdelesRiemannRoch.infinite_places (k := algebraicClosure K Ω) (F := GeometricFunctionField L)
  obtain ⟨S1, s1, s2, s3⟩ : ∃ S1, S ⊆ S1 ∧ S1.Nonempty ∧ S1.card ≤ S.card - 1 + 1 := by
    obtain rfl | o := S.eq_empty_or_nonempty
    exacts [⟨{Classical.arbitrary _}, by simp⟩, ⟨S, le_rfl, o, by omega⟩]
  have hP : ∀ Y : Place (algebraicClosure K Ω) (GeometricFunctionField L), ∃ (O : Place (algebraicClosure K Ω) T.KK) (V : ValuationSubring Ω),
      (∀ z, (GeometricFunctionField L).val z ∈ V ↔ z ∈ Y.1) ∧ ∀ z, e z ∈ V ↔ z ∈ O.1 := fun Y => by
    obtain ⟨V, hV, h3⟩ := rep_up (GeometricFunctionField L).val Y
    obtain ⟨O, hO⟩ := rep_dn (L := L) e (fun a => (hT.1 _).2 fun s _ => s.1.commutes a) hV
    exact ⟨O, V, h3, hO⟩
  choose f hf using hP
  refine ⟨n, S1.image f, (hn n).2 rfl, s2.image f, ?_, fun O d hd1 hd => ?_⟩
  · have := c.2 hk
    have := Finset.card_image_le (s := S1) (f := f)
    omega
  obtain ⟨V, hV, hO⟩ := rep_up e O
  obtain ⟨s, rfl, hsV⟩ := rep_dec hc hs hT.1 hT.2 hd hO
  have hVC : V.comap (algebraMap L Ω) ∈ C := by_contra fun hD => hd1 (hin (mem_unramifiedKernel_of_stabilizes_place hC hV hD s hsV))
  obtain ⟨Y, hP⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
  have hPS : Y ∈ S := (hS Y).2 (by
    convert hVC using 1
    ext a
    exact (hP (geometricFunctionFieldInclusion L a)).symm)
  obtain ⟨W, h3, h4⟩ := hf Y
  obtain ⟨t, -, ht⟩ := exists_mem_closedSubgroup_conj_valuationSubring (⊤ : Subgroup (Ge L)) isClosed_univ W V fun x hx =>
    (h3 ⟨x, (hb x).2 fun s => hx s trivial⟩).trans (hP _).symm
  exact ⟨f Y, Finset.mem_image_of_mem f (s1 hPS), h t, fun z => by rw [← h4, ← hO, hT.2, ht]⟩
theorem exists_ker_eq_unramifiedKernel_of_max (pkf : OpenCurveProPFree) (hF : IsFreeProSigmaOfRank p P G r) (hC : Cv L C) (hc : Continuous h) (hs : Function.Surjective h) (hin : NuS L C P ≤ h.ker)
    (hι : Nonempty (algebraicClosure K Ω →+* Qb p)) {T e} (hT : Rep L h T e)
    (hn0 : (h.ker.map (Ge L).subtype).Normal) (hM : Max T r) : ∃ D ⊆ C, h.ker = NuS L D P := by
  classical
  let D : Set (ValuationSubring L) := {W | ∃ (V : ValuationSubring Ω) (s : Ge L), IsPlaceTrivialOnConstants K V ∧ V.comap (algebraMap L Ω) = W ∧
    (∀ z, z ∈ V ↔ s.1 z ∈ V) ∧ h s ≠ 1}
  have d : D ⊆ C := by
    rintro _ ⟨V, s, a, rfl, b, c⟩
    exact by_contra fun hD => c (hin (mem_unramifiedKernel_of_stabilizes_place hC a hD s b))
  obtain ⟨-, -, hb, hi, -⟩ := geometricGroup_comparison p K Ω L C hC
  have := hC.2.2.2.1
  have := isGalois_of_isAlgClosed_of_charZero L
  have := compactSpace_Ge L
  have k : NuS L D P ≤ h.ker := fun m hm => by
    by_contra hm1
    obtain ⟨N, n1, n2, n3, n4⟩ := res_small h hc hs (klE L C P ▸ hin) {h m}ᶜ isOpen_compl_singleton fun e => hm1 e.symm
    refine n4 (Subgroup.mem_sInf.1 hm (N.comap h) ⟨n1.comap _, n2.preimage hc, ?_, fun V hV o s hsV => ?_⟩) rfl
    · rwa [N.index_comap_of_surjective hs]
    · rw [Subgroup.mem_comap, show h s = 1 from by_contra fun c => o ⟨V, s, hV, rfl, (hi V hV s).2 hsV, c⟩]
      exact N.one_mem
  obtain ⟨n, S, hn, hS, c⟩ := branch_count_le_iff_ker_eq_proSigma_key pkf hF ⟨hC.1, hC.2.1, hC.2.2.1, ‹_›, hC.2.2.2.2.subset d⟩ hc hs k hι hT
  obtain ⟨m, S0, g, s0, s1, s2⟩ := hM
  obtain rfl := (hn m).1 g
  have hP : ∀ O : Place (algebraicClosure K Ω) T.KK, ∃ Y : Place (algebraicClosure K Ω) (GeometricFunctionField L), ∀ (x : GeometricFunctionField L) z, e z = x → (x ∈ Y.1 ↔ z ∈ O.1) := fun O => by
    obtain ⟨V, hV, h3⟩ := rep_up e O
    obtain ⟨Y, hP⟩ := rep_dn (L := L) (GeometricFunctionField L).val (fun a => ⟨geometricFunctionFieldInclusion L a, rfl⟩) hV
    exact ⟨Y, fun x z o => by rw [← h3, o]; exact (hP x).symm⟩
  choose v hv using hP
  have l : S ⊆ S0.image v := fun Y o => by
    obtain ⟨V, s, a, b, c, d⟩ := (hS Y).1 o
    obtain ⟨W, hW, h3⟩ := rep_up (GeometricFunctionField L).val Y
    obtain ⟨u, hu⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := L) V W (b.trans (by ext a; exact (h3 (geometricFunctionFieldInclusion L a)).symm))
    obtain ⟨O, hO⟩ := rep_dn (L := L) e (fun a => (hT.1 _).2 fun s _ => s.1.commutes a) hW
    obtain ⟨O0, o0, f, hf⟩ := s2 O (h ⟨u * s.1 * u⁻¹, (Ge_normal₃ L).conj_mem _ s.2 u⟩) (fun w => d (by
      obtain ⟨t, t1, t2⟩ := hn0.conj_mem' _ ⟨_, w, rfl⟩ u
      obtain rfl : t = s := Subtype.ext (t2.trans (by simp [mul_assoc]))
      exact t1)) fun z => by
        rw [← hO, ← hO, hT.2]
        change _ ↔ u (s.1 (u.symm (e z))) ∈ W
        rw [hu, ← c, ← hu, u.apply_symm_apply]
    refine Finset.mem_image.2 ⟨O0, o0, Subtype.ext (ValuationSubring.ext _ _ fun x => ?_)⟩
    obtain ⟨z, hz⟩ := (hT.1 x).2 fun s _ => (hb x).1 x.2 s
    obtain ⟨t, rfl⟩ := hs f
    rw [hv O0 x z hz, hf, ← hO, hT.2, hz, (hb x).1 x.2]
    exact h3 x
  have := (Finset.card_le_card l).trans Finset.card_image_le
  have := s0.card_pos
  exact ⟨D, d, c.1 (by omega)⟩
end

theorem aGK_of_openCurveProPFree (pkf : OpenCurveProPFree) : ProSigmaFreeGroups.aGK := fun _ _ _ _ _ _ _ _ _ _ _ hF _ _ _ _ _ _ _ _ _ _ _ _ hC hc hs hk hι _ _ hT =>
  ⟨fun ⟨_, a, b⟩ => max_of_ker_eq_unramifiedKernel pkf hF ⟨hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, a⟩ hc hs b.ge hι hT b,
    fun o H => let ⟨D, a, b⟩ := exists_ker_eq_unramifiedKernel_of_max pkf hF hC hc hs hk hι hT o H; ⟨D, hC.2.2.2.2.subset a, b⟩⟩

example (p : ℕ) [Fact p.Prime] (P : Set ℕ) (G : Type) [Group G] [TopologicalSpace G] (r : ℕ) :
    (∀ (Ω K : Type) [Field Ω] [IsAlgClosed Ω] [Field K] [CharZero K] [Algebra K Ω] [IsAlgClosed (algebraicClosure K Ω)] [CharZero (algebraicClosure K Ω)]
      (_ : algebraicClosure K Ω →+* Qb p) (L : IntermediateField K Ω) (h : Ge L →* G) (T : BranchedGaloisCover (algebraicClosure K Ω) G) e (a : Fin r → G), Rep L h T e →
      Continuous h → (∀ d, ∃ s, h s = d) → (∃ C, Cv L C ∧ ∀ s ∈ NuS L C P, h s = 1) → p ≠ 2 → p ∈ P → 2 ≤ r → FeP P a →
      (∀ q, q.Prime → (∃ U : OpenNormalSubgroup G, q ∣ U.toSubgroup.index) → q ∈ P) →
      (∀ D : Finset (ValuationSubring L), (∀ s, h s = 1 ↔ s ∈ NuS L D P) → Max T r) ∧
        (Max T r → (∀ s, h s = 1 → ∀ u, ∃ t, h t = 1 ∧ t.1 = u * s.1 * u⁻¹) →
          ∃ D : Finset (ValuationSubring L), ∀ s, h s = 1 ↔ s ∈ NuS L D P)) ↔ ProSigmaFreeGroups.ProSigmaFreeQuotientCusps p P G r := by
  refine ⟨fun H ⟨a1, a2, ⟨a, a3, a4⟩, a5⟩ K Ω _ _ _ _ _ _ _ L C h b c1 c2 c3 ⟨ι⟩ T e d => ?_,
    fun H Ω K _ _ _ _ _ _ _ ι L h T e a d c1 c2 ⟨C, b, c3⟩ a1 a2 a3 a4 a5 => ?_⟩
  · obtain ⟨u, v⟩ := H Ω K ι L h T e a d c1 c2 ⟨C, b, c3⟩ a1 a2 a3 a4 fun q x ⟨U, y⟩ => a5 U q x y
    refine ⟨fun ⟨D, f, o⟩ => ?_, fun n m => let ⟨D, o⟩ := v m fun s x => n.conj_mem _ ⟨s, x, rfl⟩; ⟨D, D.finite_toSet, Subgroup.ext o⟩⟩
    obtain ⟨D, rfl⟩ := f.exists_finset_coe
    exact u D (SetLike.ext_iff.1 o)
  · have u := H ⟨a1, a2, ⟨a, a3, a4⟩, fun U q x y => a5 q x ⟨U, y⟩⟩ K Ω L C h b c1 c2 c3 ⟨ι⟩ T e d
    refine ⟨fun D o => u.1 ⟨D, D.finite_toSet, Subgroup.ext o⟩, fun m n => ?_⟩
    obtain ⟨D, f, o⟩ := u.2 ⟨fun _ ⟨s, x, y⟩ => y ▸ n s x⟩ m
    obtain ⟨D, rfl⟩ := f.exists_finset_coe
    exact ⟨D, SetLike.ext_iff.1 o⟩
end ProPGrothendieck.ProSigmaFreeGroups
