import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceLevels.StabiliserFields.FaithfulTowerRank

namespace AbsoluteGrothendieck.ClosedGroupLevels.Fd
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison AbsoluteGrothendieck.LevelTreeComparison.Ba AbsoluteGrothendieck.LevelTreeComparison.Fd
variable (p : ℕ) [Fact p.Prime]

theorem fd_E3 (hL : fd_L p) (hD : fd_D p) (hp : p ≠ 2) {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    {KK : Type} [Field KK] [Algebra (Qb p) KK] {N St O' K : Subgroup F} (ac : St →* RingAut KK)
    {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1]
    {q : N →* F1} (hq : Up p N q) (hNo : IsOpen (N : Set F)) (hSc : IsClosed (St : Set F)) (hSN : St ≤ N)
    (hP1 : ProP p F1) (hPj : ∀ D : Subgroup F1, IsClosed (D : Set F1) → ¬ IsOpen (D : Set F1) → PuncturedLineInertia.Proj p D)
    (hO : O' ≤ Op p N) (hKO : K ≤ Op p N) (hLin : Lin (Qb p) ac) (hK : ∀ f : St, ac f = 1 ↔ (f : F) ∈ K)
    {M : Type} [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M] [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M]
    {j : M →ₐ[Qb p] KK} {γ m r : ℕ} {z : Fin m → St} {O : Fin m → Place (Qb p) KK} (hγ : FunctionFieldAdelesRiemannRoch.gen (Qb p) M = γ)
    (hFix : Fix ac j) (hm : 1 ≤ m) (hrk : HasCharacterRank p O' St r)
    (hst : ∀ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c) ↔ f ∈ Cyc (z c) ⊔ K.subgroupOf St)
    (hinj : ∀ (c c' : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c') → c = c')
    (hfr : ∀ P : Place (Qb p) KK, (∃ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) P) ∨
      ∀ f : St, MapsPlaceTo ac f P P → (f : F) ∈ Op p N) :
    ∃ (ρ al : ℕ) (a : Fin al → Fin m), Function.Injective a ∧
      (∀ c : Fin m, (z c : F) ∉ Op p N ↔ ∃ i : Fin al, a i = c) ∧ HasCharacterRank p (Op p N) (St ⊔ Op p N : Subgroup F) ρ ∧
      (al = 0 → ρ ≤ 2 * γ) ∧ (1 ≤ al → ρ + 1 ≤ 2 * γ + al ∧ 2 ≤ 2 * γ + al) ∧
      (¬ IsOpen ((St ⊔ Op p N : Subgroup F) : Set F) → al = 0 →
        ρ + 1 ≤ 2 * γ ∨ (γ = 0 ∧ ρ = 0 ∧ St ⊔ Op p N = Op p N)) ∧
        ∀ D : Subgroup F1, D = (St.subgroupOf N).map q → ∃ w : Fin al → D,
          (∀ (i : Fin al) (u : N), (u : F) = z (a i) → (w i : F1) = q u) ∧
          (¬ IsOpen ((St ⊔ Op p N : Subgroup F) : Set F) → 1 ≤ al → ρ + 1 = 2 * γ + al →
            (2 * γ + al = 2 → γ = 0 ∧ ∀ i : Fin al, D = Cyc (w i : F1)) ∧
            (3 ≤ 2 * γ + al → ∃ (α1 β1 : Fin γ → D) (w' : Fin al → D), MarkSys p α1 β1 w' ∧
              ∀ i : Fin al, ConjCyc (w i) (w' i))) ∧
          ∃ (L : Type) (_ : Field L) (_ : Algebra (Qb p) L) (i : L →ₐ[Qb p] KK) (af : D →* RingAut L),
            IsGaloisTowerRamifiedAtCusps (Qb p) af ⊥ w γ ∧ (∀ w' : KK, (∃ l : L, i l = w') ↔ ∀ f : St, (f : F) ∈ Op p N → ac f w' = w') ∧
            ∀ (u : N) (d : D) (f : St), (d : F1) = q u → (f : F) = u → ∀ l : L, i (af d l) = ac f (i l) := by
  classical
  have hNc := N.isClosed_of_isOpen hNo
  have : CompactSpace St := isCompact_iff_compactSpace.1 hSc.isCompact
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  let D := (St.subgroupOf N).map q
  have hDc : IsClosed (D : Set F1) := hq.1.isClosedMap _ (hSc.preimage continuous_subtype_val)
  have : CompactSpace D := isCompact_iff_compactSpace.1 hDc.isCompact
  let qD : St →* D := (q.comp (Subgroup.inclusion hSN)).codRestrict D fun f => ⟨⟨f, hSN f.2⟩, f.2, rfl⟩
  have hqc : Continuous qD := (hq.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hqs : Function.Surjective qD := by
    rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩
  have h1 : ∀ f : St, qD f = 1 ↔ (f : F) ∈ Op p N := fun f =>
    Subtype.ext_iff.trans (mem_proPResidual_iff_map_eq_one hq ⟨f, hSN f.2⟩).symm
  have hcy : ∀ (c : Fin m) (f : St), MapsPlaceTo ac f (O c) (O c) → qD f ∈ Cyc (qD (z c)) := fun c f h => by
    have : Cyc (z c) ⊔ K.subgroupOf St ≤ (Cyc (qD (z c))).comap qD := sup_le
      (by rw [← Malnormality.procyclic_map_of_continuous qD hqc]; exact Subgroup.le_comap_map _ _)
      fun k hk => by rw [Subgroup.mem_comap, (h1 k).2 (hKO hk)]; exact one_mem _
    exact this ((hst c f).1 h)
  let e := Finite.equivFin {c : Fin m // (z c : F) ∉ Op p N}
  let a : Fin (Nat.card {c : Fin m // (z c : F) ∉ Op p N}) → Fin m := fun i => (e.symm i).1
  have ha : Function.Injective a := Subtype.val_injective.comp e.symm.injective
  have ha2 : ∀ c : Fin m, (z c : F) ∉ Op p N ↔ ∃ i, a i = c := fun c =>
    ⟨fun h => ⟨e ⟨c, h⟩, by simp [a]⟩, by rintro ⟨i, rfl⟩; exact (e.symm i).2⟩
  obtain ⟨L, _, _, ι, ad, j', OL, l1, l2, l3, l4, l5, l6, l7⟩ := hL St D KK ac M j qD _ (z ∘ a) (O ∘ a) hLin hFix hqc hqs
    (fun f h => (h1 f).2 (hKO ((hK f).1 h)))
    (fun i => ⟨(hst _ _).2 (Subgroup.mem_sup_left (Malnormality.self_mem_procyclic _)), hcy _⟩) (fun i i' f h => ha (hinj _ _ f h))
    (fun P => by
      rcases hfr P with ⟨c, g, h⟩ | h
      · by_cases hc : (z c : F) ∈ Op p N
        · refine Or.inr fun f hf => ?_
          have h2 := hcy c _ (fd_Mv_mul (fd_Mv_mul h hf) (fd_Mv_inv h))
          rw [(h1 _).2 hc] at h2
          have h3 := Malnormality.procyclic_le_of_isClosed₄ (W := ⊥) (by simp) (one_mem _) h2
          rw [Subgroup.mem_bot, map_mul, map_mul, map_inv, inv_mul_eq_one] at h3
          simpa using h3
        · obtain ⟨i, rfl⟩ := (ha2 c).1 hc
          exact Or.inl ⟨i, g, h⟩
      · exact Or.inr fun f hf => (h1 f).2 (h f hf))
  have hfin : Finite (LocallyConstantCharacterModP p D) := by
    have := Nat.finite_of_card_ne_zero (Eq.trans_ne hrk (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))
    refine Finite.of_injective (β := {χ : St →* Multiplicative (ZMod p) // IsLocallyConstant χ ∧
      ∀ d : St, (d : F) ∈ O' → χ d = 1}) (fun χ => ⟨χ.1.comp qD, χ.2.comp_continuous hqc, fun d hd => by
        rw [MonoidHom.comp_apply, (h1 d).2 (hO hd), map_one]⟩) fun χ χ' h => Subtype.ext (MonoidHom.ext fun y => ?_)
    obtain ⟨u, rfl⟩ := hqs y
    exact DFunLike.congr_fun (congrArg Subtype.val h) u
  obtain ⟨V0, -⟩ := (CompactGroupGalois.compact_group_place_orbits (Qb p) M St KK ac j hLin hFix).2.1 (O ⟨0, hm⟩)
  have hle : St ⊔ Op p N ≤ (D.comap q).map N.subtype := sup_le
    (fun f hf => ⟨⟨f, hSN hf⟩, (qD ⟨f, hf⟩).2, rfl⟩) fun f hf => ⟨⟨f, proPResidual_le₂ N hf⟩, by
      rw [SetLike.mem_coe, Subgroup.mem_comap, (mem_proPResidual_iff_map_eq_one hq ⟨f, proPResidual_le₂ N hf⟩).1 hf]; exact one_mem _, rfl⟩
  have hge : (D.comap q).map N.subtype ≤ St ⊔ Op p N := by
    rintro _ ⟨u, ⟨s, hs, hsu⟩, rfl⟩
    have h2 : ((s⁻¹ * u : N) : F) ∈ Op p N := (mem_proPResidual_iff_map_eq_one hq _).2 (by rw [map_mul, map_inv, hsu, inv_mul_cancel])
    simpa using mul_mem (Subgroup.mem_sup_left hs : (s : F) ∈ St ⊔ Op p N) (Subgroup.mem_sup_right h2)
  have hPD := ProPTreeDecomposition.FreeFundamentalGroup.proP_subgroup p hP1 D
  have hw1 : ∀ i, qD (z (a i)) ≠ 1 := fun i h => (e.symm i).2 ((h1 _).1 h)
  obtain ⟨ρ, d1, d4, d5⟩ := fd_D0 p hp D L ad M j' γ _ _ OL hPD hfin V0 hγ l1 l2 l3 l4 l5 hw1
  have hd := fun hno : ¬ IsOpen ((St ⊔ Op p N : Subgroup F) : Set F) => hD hp D L ad M j' γ _ _ OL hPD
    (hPj D hDc fun ho => hno (by
      rw [le_antisymm hle hge]; exact hNo.isOpenMap_subtype_val _ (ho.preimage hq.1))) hfin ⟨V0⟩ hγ l1 l2 l3 l4 l5 hw1
  have hρ : ∀ ρ' : ℕ, Nat.card (LocallyConstantCharacterModP p D) = p ^ ρ' → ρ' = ρ := fun ρ' h =>
    Nat.pow_right_injective (Fact.out : p.Prime).two_le (h.symm.trans d1)
  refine ⟨ρ, _, a, ha, ha2, ?_, d4, d5, fun hno h => ?_, fun D' hD' => ?_⟩
  · have hcl : IsClosed ((St ⊔ Op p N : Subgroup F) : Set F) := by
      rw [le_antisymm hle hge]
      exact hNc.isClosedEmbedding_subtypeVal.isClosedMap _ (hDc.preimage hq.1)
    have : CompactSpace (St ⊔ Op p N : Subgroup F) := isCompact_iff_compactSpace.1 hcl.isCompact
    have hN : St ⊔ Op p N ≤ N := sup_le hSN (proPResidual_le₂ N)
    let q2 : (St ⊔ Op p N : Subgroup F) →* D := (q.comp (Subgroup.inclusion hN)).codRestrict D fun f => by
      obtain ⟨u, hu, h⟩ := hle f.2
      rwa [show u = Subgroup.inclusion hN f from Subtype.ext h] at hu
    rw [HasCharacterRank, ← d1]
    refine fd_card_q p q2 ((hq.1.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _) (fun d => ?_) _
      fun χ _ => forall_congr' fun u => imp_congr_left ((mem_proPResidual_iff_map_eq_one hq ⟨u, hN u.2⟩).trans
        ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩)
    obtain ⟨f, rfl⟩ := hqs d
    exact ⟨⟨f, Subgroup.mem_sup_left f.2⟩, rfl⟩
  · obtain ⟨ρ', e1, d2, -⟩ := hd hno
    obtain rfl := hρ ρ' e1
    exact (d2 h).imp_right fun h => ⟨h.1, h.2.1, sup_eq_right.2 fun f hf => (h1 ⟨f, hf⟩).1 (h.2.2 _)⟩
  · subst hD'
    refine ⟨fun i => qD (z (a i)), fun i u hu => congrArg q (Subtype.ext hu.symm), fun hno h he => ?_,
      L, inferInstance, inferInstance, ι, ad,
      ⟨l1, l2, ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, j', l3, hγ⟩, OL, l4⟩,
      fun w' => (l6 w').trans (forall_congr' fun f => imp_congr_left (h1 f)), fun u d f hd hf l => ?_⟩
    · obtain ⟨ρ', e1, -, d3⟩ := hd hno
      obtain rfl := hρ ρ' e1
      refine ⟨fun h2 => ⟨by omega, fun i => ?_⟩, ((d3 h).2.2 he).2⟩
      have h3 := Malnormality.procyclic_map_of_continuous D.subtype continuous_subtype_val (qD (z (a i)))
      rw [show Cyc (qD (z (a i))) = ⊤ from ((d3 h).2.2 he).1 h2 i, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h3
      exact h3
    · rw [← l7, show d = qD f from Subtype.ext (hd.trans (congrArg q (Subtype.ext hf.symm)))]

end
end AbsoluteGrothendieck.ClosedGroupLevels.Fd
