import Gln.AnabelianGeometry.ProPGrothendieckConjecture.ProSigmaFreeGroups.Statements

noncomputable section
namespace ProPGrothendieck.ProSigmaFreeGroups
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res IntermediateField

theorem eq_and_eq_zero_of_riemannHurwitz_marked {g n m d c s s' t : ℕ} {r : ℤ} (hc : 0 < c) (h0 : c + 2 ≤ 2 * g + s) (h1 : 2 * n + s' ≤ m * c + 2)
    (h2 : m ≤ d) (ht : t ≤ s') (hr : 0 ≤ r) (h3 : 2 * (n : ℤ) - 2 = d * (2 * (g : ℤ) - 2) + (r + (s * d - t))) :
    d = m ∧ r = 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h2
  have h4 : (a : ℤ) ≤ a * c := by exact_mod_cast Nat.le_mul_of_pos_right a hc
  have h5 : ((m + a : ℕ) : ℤ) * c ≤ ((m + a : ℕ) : ℤ) * (2 * (g : ℤ) - 2 + s) :=
    mul_le_mul_of_nonneg_left (by omega) (by positivity)
  zify at h1 ht
  push_cast at h3 h5
  have h6 : (a : ℤ) * c + r ≤ 0 := by nlinarith
  omega

theorem rhs_holds : GaloisOfSmallEulerCharacteristic := by
  classical
  intro k _ _ _ M B _ _ _ _ _ _ _ g n m c S S' hM hB hc h0 h1 hS h2
  obtain ⟨_, _, _, rfl⟩ := hM
  obtain ⟨_, _, _, rfl⟩ := hB
  obtain ⟨hπ0, hF2⟩ := FunctionFieldAdelesRiemannRoch.fundamentalEquality_holds k M B
  choose π hπ using hπ0
  choose tb htb using fun b : Place k M => exists_isUnif_thm b
  let e : Place k B → ℤ := fun V' => FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M B (tb (π V')))
  have he : ∀ (V' : Place k B) (V0 : Place k M) (s : M),
      V'.1.comap (algebraMap M B) = V0.1 → IsUnif V0 s → e V' = FunctionFieldAdelesRiemannRoch.ord V' (algebraMap M B s) := by
    intro V' V0 s hV0 hs
    have e0 : V0 = π V' := Subtype.ext (hV0.symm.trans (hπ V'))
    subst e0
    show FunctionFieldAdelesRiemannRoch.ord V' _ = _
    rw [FunctionFieldAdelesRiemannRoch.ord_algebraMap_eq_ramification_mul hV0 (htb _) s, FunctionFieldAdelesRiemannRoch.ord_unif _ hs, mul_one]
  obtain ⟨hfin, hrh⟩ := FunctionFieldAdelesRiemannRoch.riemannHurwitzFormula_holds₄ k M B e he
  have h3 : ∀ V' : Place k B, 0 ≤ e V' - 1 := fun V' => sub_nonneg.2 ((hF2 (π V') _ (htb _)).2.1 V' (hπ V'))
  have h4 : Nat.card Gal(B/M) ≤ Module.finrank M B := by
    rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  set T := S'.filter fun V' => π V' ∈ S with hT
  have c1 : ∀ W ∈ S, ∑ V' ∈ T with π V' = W, e V' = Module.finrank M B := fun W hW => by
    obtain ⟨a1, -, a3⟩ := hF2 W _ (htb _)
    rw [← a3, ← finsum_mem_coe_finset]
    refine finsum_mem_congr (Set.ext fun V' => ?_) fun V' hV' => he V' W _ hV' (htb _)
    simp only [hT, Finset.coe_filter, Finset.mem_filter, Set.mem_ofPred_eq]
    refine ⟨fun h => h.2 ▸ hπ V', fun h => ?_⟩
    have e0 : π V' = W := Subtype.ext ((hπ V').symm.trans h)
    exact ⟨⟨hS V' W hW h, e0 ▸ hW⟩, e0⟩
  have c2 : ∑ V' ∈ T, (e V' - 1) = S.card * (Module.finrank M B : ℤ) - T.card := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_fiberwise_of_maps_to (t := S) (g := π) (fun V' h => (Finset.mem_filter.1 h).2),
      Finset.sum_congr rfl c1]
    simp
  set R := hfin.toFinset ∪ T
  have c3 : ∑ᶠ V', (e V' - 1) = ∑ V' ∈ R \ T, (e V' - 1) + ∑ V' ∈ T, (e V' - 1) := by
    rw [Finset.sum_sdiff Finset.subset_union_right]
    exact finsum_eq_sum_of_support_subset _ fun V' h => by
      rw [Finset.coe_union, Set.Finite.coe_toFinset]; exact Or.inl h
  rw [c3, c2] at hrh
  obtain ⟨h5, h6⟩ := eq_and_eq_zero_of_riemannHurwitz_marked hc h0 h1 (h2.trans h4) (Finset.card_filter_le _ _)
    (Finset.sum_nonneg fun V' _ => h3 V') hrh
  have h7 : Nat.card Gal(B/M) = Module.finrank M B := by omega
  have hG : IsGalois M B := IsGalois.of_card_aut_eq_finrank M B h7
  have h8 : ∀ V', π V' ∉ S → e V' = 1 := fun V' hV' => by
    by_contra hne
    refine hne (sub_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun V' _ => h3 V').1 h6 V' ?_))
    exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (hfin.mem_toFinset.2 (sub_ne_zero.2 hne)),
      fun h => hV' (Finset.mem_filter.1 h).2⟩
  refine ⟨by omega, hG, fun O s hs => ?_⟩
  by_cases hO : π O ∈ S
  · exact Or.inr ⟨π O, hO, hπ O⟩
  refine Or.inl ?_
  let : TopologicalSpace (Gal(B/M)) := ⊥
  have : DiscreteTopology (Gal(B/M)) := ⟨rfl⟩
  let af : Gal(B/M) →* RingAut B := MulSemiringAction.toRingAut _ B
  have hl : ProfiniteSurfaceGroupLocal.Lin k af := ⟨fun f c => by
    rw [IsScalarTower.algebraMap_apply k M B]; exact f.commutes _, fun z => isOpen_discrete _⟩
  have hf : ProfiniteSurfaceGroupLocal.Fix af (IsScalarTower.toAlgHom k M B) := fun z =>
    (IsGalois.mem_range_algebraMap_iff_fixed z).symm
  obtain ⟨-, -, h9⟩ := ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits k M Gal(B/M) B af _ hl hf
  obtain ⟨a1, -, a3⟩ := hF2 (π O) _ (htb _)
  set A := {V' : Place k B | V'.1.comap (algebraMap M B) = (π O).1}
  have a4 : A.ncard = Module.finrank M B := by
    rw [finsum_mem_congr (s := A) (t := A) (g := fun _ => (1 : ℤ)) rfl (fun V' hV' => (he V' (π O) _ hV' (htb _)).symm.trans
        (h8 V' ((Subtype.ext ((hπ V').symm.trans hV') : π V' = π O) ▸ hO))),
      finsum_mem_eq_finite_toFinset_sum _ a1] at a3
    rw [Set.ncard_eq_toFinset_card _ a1]
    simpa using a3
  have : ∀ P : A, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f P.1 O := fun P => (h9 P.1 O).1 (P.2.trans (hπ O).symm)
  choose F hF using this
  have hi : ∀ (P : Place k B) f, ProfiniteSurfaceGroupLocal.MapsPlaceTo af f P O → ProfiniteSurfaceGroupLocal.MapsPlaceTo af f O O → P = O := fun P f a b =>
    Subtype.ext (SetLike.ext fun z => by rw [a z, b z])
  have hinj : Function.Injective F := fun P P' c =>
    Subtype.ext (Subtype.ext (SetLike.ext fun z => by rw [hF P z, hF P' z, c]))
  have hb := (Nat.bijective_iff_injective_and_card F).2 ⟨hinj, by rw [h7, ← a4]; rfl⟩
  obtain ⟨P, hP⟩ := hb.2 s
  obtain ⟨P', hP'⟩ := hb.2 1
  have b1 := hi P s (hP ▸ hF P) hs
  have b2 := hi P' 1 (hP' ▸ hF P') fun _ => Iff.rfl
  rw [← hP, ← hP', Subtype.ext (b1.trans b2.symm)]

theorem exists_trivial_extension_marked_curve (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (g : ℕ) (hg : 2 ≤ g) :
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M), IsFunctionFieldOfGenus k M g ∧ ∀ S : Finset (Place k M), ∃ c, 0 < c ∧ c + 2 ≤ 2 * g + S.card ∧
      2 * g + S.card ≤ 1 * c + 2 ∧ (∀ O : Place k M, ∀ W ∈ S, O.1.comap (algebraMap M M) = W.1 → O ∈ S) ∧
      1 ≤ Nat.card (M ≃ₐ[M] M) := by
  obtain ⟨T, hT, -⟩ := exists_full_tower_trivial_group k g
  refine ⟨fx k T.af ⊤, _, _, hT.1, fun S => ⟨2 * g + S.card - 2, by omega, by omega, by omega, fun O W hW h => ?_, Nat.card_pos⟩⟩
  rwa [show O = W from Subtype.ext h]

example : (∀ (k X Y : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field X] [Field Y] [Algebra k X] [Algebra k Y]
    [Algebra X Y] [IsScalarTower k X Y] [Module.Finite X Y] (gX gY : ℕ), IsFunctionFieldOfGenus k X gX → IsFunctionFieldOfGenus k Y gY →
    ∀ (SX : Finset (Place k X)) (SY : Finset (Place k Y)),
    {O : Place k Y | ∃ W ∈ SX, ∀ x, x ∈ W.1 ↔ algebraMap X Y x ∈ O.1} ⊆ SY → ∀ m c : ℕ, 1 ≤ c →
    (c : ℤ) ≤ 2 * gX - 2 + SX.card → 2 * (gY : ℤ) - 2 + SY.card ≤ m * c → m ≤ Nat.card Gal(Y/X) →
    IsGalois X Y ∧ Nat.card Gal(Y/X) = m ∧ ∀ O : Place k Y, (¬ ∃ W ∈ SX, ∀ x, x ∈ W.1 ↔ algebraMap X Y x ∈ O.1) →
      ∀ s : Gal(Y/X), (∀ y, y ∈ O.1 ↔ s y ∈ O.1) → s = 1) ↔ GaloisOfSmallEulerCharacteristic := by
  constructor
  · intro h k _ _ _ M B _ _ _ _ _ _ _ g n m c S S' hM hB hc h0 h1 hS h2
    obtain ⟨a, b, d⟩ := h k M B g n hM hB S S' (fun O ⟨W, hW, e⟩ => hS O W hW (SetLike.ext fun x => (e x).symm)) m c hc
      (by omega) (by zify at h1; omega) h2
    exact ⟨b, a, fun O s hs => or_iff_not_imp_right.2 fun hn =>
      d O (fun ⟨W, hW, e⟩ => hn ⟨W, hW, SetLike.ext fun x => (e x).symm⟩) s hs⟩
  · intro h k M B _ _ _ _ _ _ _ _ _ _ g n hM hB S S' hS m c hc h0 h1 h2
    obtain ⟨a, b, d⟩ := h k M B g n m c S S' hM hB hc (by omega) (by zify; omega)
      (fun O W hW e => hS ⟨W, hW, fun x => by rw [← e]; rfl⟩) h2
    exact ⟨b, a, fun O hn s hs => (d O s hs).resolve_right fun ⟨W, hW, e⟩ => hn ⟨W, hW, fun x => by rw [← e]; rfl⟩⟩
end ProPGrothendieck.ProSigmaFreeGroups
