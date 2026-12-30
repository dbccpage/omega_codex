import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Restriction.KummerCharacters

namespace AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia AbsoluteGrothendieck.LocalLinesDensityOne.In AbsoluteGrothendieck.GenusZeroProLGluing Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem exists_limit_generating_tuple {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] {n : ℕ}
    (P : Subgroup H → Set (Fin n → H)) (hP : ∀ V : Subgroup H, IsClosed (P V))
    (hP' : ∀ V W : Subgroup H, V ≤ W → P V ⊆ P W) (A : Subgroup H → Prop) (h0 : A ⊤)
    (h1 : ∀ V W : Subgroup H, A V → A W → A (V ⊓ W)) (h2 : ∀ V : Subgroup H, A V → IsOpen (V : Set H))
    (h3 : ∀ V : Subgroup H, A V → ∃ δ : Fin n → H, δ ∈ P V ∧ (List.ofFn δ).prod ∈ V ∧
      Subgroup.closure (Set.range δ) ⊔ V = ⊤) :
    ∃ δ : Fin n → H, ∀ V : Subgroup H, A V → δ ∈ P V ∧ (List.ofFn δ).prod ∈ V ∧
      Subgroup.closure (Set.range δ) ⊔ V = ⊤ := by
  have : Nonempty {V : Subgroup H // A V} := ⟨⟨⊤, h0⟩⟩
  let S : {V : Subgroup H // A V} → Set (Fin n → H) := fun V =>
    P V.1 ∩ ({δ | (List.ofFn δ).prod ∈ V.1} ∩ {δ | Subgroup.closure (Set.range δ) ⊔ V.1 = ⊤})
  have hcl : ∀ V, IsClosed (S V) := fun V => by
    refine IsClosed.inter (hP _) (IsClosed.inter ?_ ?_)
    · have hc : Continuous fun δ : Fin n → H => (List.ofFn δ).prod := by
        simp only [List.ofFn_eq_map]
        exact continuous_list_prod (f := fun (i : Fin n) (δ : Fin n → H) => δ i) _ fun i _ => continuous_apply i
      exact (V.1.isClosed_of_isOpen (h2 V.1 V.2)).preimage hc
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro δ hδ
      have hev : ∀ᶠ η in nhds δ, ∀ c : Fin n, (δ c)⁻¹ * η c ∈ V.1 := by
        rw [Filter.eventually_all]
        intro c
        have hc : Continuous fun η : Fin n → H => (δ c)⁻¹ * η c := continuous_const.mul (continuous_apply c)
        exact ((h2 V.1 V.2).preimage hc).mem_nhds (by simp)
      filter_upwards [hev] with η hη h
      apply hδ
      refine top_le_iff.1 ((top_le_iff.2 h).trans (sup_le ((Subgroup.closure_le _).2 ?_) le_sup_right))
      rintro _ ⟨c, rfl⟩
      rw [← mul_inv_cancel_left (δ c) (η c)]
      exact Subgroup.mul_mem_sup (Subgroup.subset_closure ⟨c, rfl⟩) (hη c)
  have hm : ∀ V W : {V : Subgroup H // A V}, V.1 ≤ W.1 → S V ⊆ S W := fun V W h δ hδ =>
    ⟨hP' _ _ h hδ.1, h hδ.2.1, top_le_iff.1 ((top_le_iff.2 hδ.2.2).trans (sup_le_sup_left h _))⟩
  obtain ⟨δ, hδ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed S
    (fun V W => ⟨⟨V.1 ⊓ W.1, h1 _ _ V.2 W.2⟩, hm _ _ inf_le_left, hm _ _ inf_le_right⟩)
    (fun V => h3 V.1 V.2) (fun V => (hcl V).isCompact) hcl
  rw [Set.mem_iInter] at hδ
  exact ⟨δ, fun V hV => hδ ⟨V, hV⟩⟩

variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem root_X_sub_ne_zero {a : K} {M : ℕ} (hM : 0 < M) {r : Ω}
    (hr : r ^ M = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω a) : r ≠ 0 := by
  rintro rfl
  rw [zero_pow hM.ne'] at hr
  exact X_sub_ne_zero_of_isAlgebraic₂ (isAlgebraic_algebraMap a) hr.symm

theorem exists_admissible_fixes_root {m : ℕ} (y : Fin m → K) (c : Fin m) {M : ℕ} (hM : 0 < M) {r : Ω}
    (hr : r ^ M = algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) :
    ∃ V : Subgroup (Geo K Ω), Adm K y V ∧ ∀ γ ∈ V, (γ : Ω ≃ₐ[RatFunc K] Ω) r = r := by
  have := IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)
  have hal : IsAlgebraic K (algebraMap K Ω (y c)) := isAlgebraic_algebraMap _
  have hr0 : r ≠ 0 := root_X_sub_ne_zero hM hr
  obtain ⟨χ, hχ⟩ := IsRestrictionAlongEmbedding.exists_kummer_character_of_root (K := K) hM hr0 fun γ => by rw [hr, map_sub, AlgEquiv.commutes, cl_K]
  have h1 : ∀ γ : Geo K Ω, (γ : Ω ≃ₐ[RatFunc K] Ω) r = r → χ γ = 1 := fun γ e =>
    Units.ext (mul_right_cancel₀ hr0 ((hχ γ).symm.trans (e.trans (one_mul r).symm)))
  have h2 : ∀ γ ∈ χ.ker, (γ : Ω ≃ₐ[RatFunc K] Ω) r = r := fun γ e =>
    (hχ γ).trans (by rw [show χ γ = 1 from e, Units.val_one, one_mul])
  refine ⟨χ.ker, ⟨inferInstance, ?_, ?_⟩, h2⟩
  · have e : (χ.ker : Set (Geo K Ω)) = Subtype.val ⁻¹' {γ : Ω ≃ₐ[RatFunc K] Ω | γ r = r} :=
      Set.ext fun γ => ⟨h2 γ, h1 γ⟩
    rw [e]
    exact ((ge_ev_lc r).isOpen_fiber r).preimage continuous_subtype_val
  · rintro γ ⟨O, a, hO, ha, hI⟩
    exact h1 γ (ac_fixF hO hal (ha c) hI hM hr)

theorem last_generator_canonical_at_infinity {m : ℕ} {y : Fin m → K} {δ : Fin (m + 1) → Geo K Ω} (hy : Function.Injective y) (h : IsInertiaGeneratingTuple K y δ)
    (c : Fin m) {ζ : ℕ+ → Ω} (hc : ∀ (M : ℕ+) (r : Ω), r ^ (M : ℕ) =
      algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c) →
        (δ c.castSucc : Ω ≃ₐ[RatFunc K] Ω) r = ζ M * r) :
    CanI K ζ (δ (Fin.last m) : Ω ≃ₐ[RatFunc K] Ω) := by
  have := isAlgClosed_of_isAlgClosure_ratFunc K Ω
  obtain ⟨O, hO, hI⟩ := h.2.1
  refine ⟨O, hO.1, hO.2, hI, fun M s hs => ?_⟩
  have ht : (algebraMap (RatFunc K) Ω RatFunc.X)⁻¹ ≠ 0 := inv_ne_zero (IsRestrictionAlongEmbedding.algebraMap_ratFunc_X_ne_zero (K := K))
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [zero_pow M.ne_zero] at hs
    exact ht hs.symm
  obtain ⟨η, hη⟩ : ∃ η : Ω, (δ (Fin.last m) : Ω ≃ₐ[RatFunc K] Ω) s = η * s :=
    ⟨_, (div_mul_cancel₀ _ hs0).symm⟩
  have h0 : η ≠ 0 := fun e => by
    rw [e, zero_mul, _root_.map_eq_zero] at hη
    exact hs0 hη
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq
    (algebraMap (RatFunc K) Ω RatFunc.X - algebraMap K Ω (y c)) M.pos
  have h1 := (IsRestrictionAlongEmbedding.generator_acts_on_root_by_primitiveRoot hy h c M.pos h0
    (fun u hu => IsRestrictionAlongEmbedding.map_eq_mul_of_pow_eq_pow (δ _).2 M.pos hs0 (hu.trans hs.symm) hη) hr).1
  rw [hη, mul_right_cancel₀ (root_X_sub_ne_zero M.pos hr) (h1.symm.trans (hc M r hr))]

end
end AbsoluteGrothendieck.PuncturedLineGroup.CanonicalGenerators
