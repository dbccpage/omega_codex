import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.BlockRegularity.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DecompositionCharacterLifts
open ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {𝔩 : Ideal (𝔹 O D)}

theorem regAt_sat {R : Type} [CommRing R] {J 𝔭 : Ideal R} (le : J ≤ sat J 𝔭) (h : RegAt J 𝔭) : RegAt (sat J 𝔭) 𝔭 := by
  obtain ⟨q, reg⟩ := h
  refine ⟨q, ?_⟩
  have e : (sat J 𝔭).map (algebraMap R (Localization.AtPrime 𝔭)) = J.map (algebraMap R (Localization.AtPrime 𝔭)) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun r hr => ?_) (Ideal.map_mono le)
    obtain ⟨u, hu, hm⟩ := (LocalRingUniversalProperty.sat_iff q).1 hr
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ ((IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔭 u).2 hu), ← map_mul]
    exact Ideal.mem_map_of_mem _ hm
  rw [e]
  exact reg

theorem regAt_triB_and_regAt_blocks [pr : 𝔩.IsPrime] (h0 : (p : 𝔹 O D) ∉ 𝔩) (l : ordinaryBlockIdeal O D ≤ 𝔩) :
    RegAt (ordinaryBlockIdeal O D) 𝔩 ∧ RegAt (blks O D) 𝔩 := by
  have mw : (uB O D).w ∈ ordinaryBlockIdeal O D := (le_sup_right : _ ≤ ordinaryBlockIdeal O D) (Ideal.subset_span (Set.mem_insert _ _))
  have mc : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i k : Fin D.N), Out (n := 2 * D.b) (up v.1.1) i k → (uB O D).c v g i k ∈ ordinaryBlockIdeal O D :=
    fun v g i k h => (le_sup_right : _ ≤ ordinaryBlockIdeal O D) (Ideal.subset_span (Or.inr ⟨v, g, i, k, Or.inl ⟨h, rfl⟩⟩))
  have md : ∀ (v : DistinguishedWildPrimes D) (g : Dec v.1.1) (i : Fin D.N), (uB O D).c v g i i - (uB O D).δ v g i ∈ ordinaryBlockIdeal O D := fun v g i => by
    exact (le_sup_right : _ ≤ ordinaryBlockIdeal O D) (Ideal.subset_span (Or.inr ⟨v, g, i, i, Or.inr rfl⟩))
  refine ⟨regAt_core h0 (fun v g i k h => l (mc v g i k h)) (fun v g i => l (md v g i)) _ le_sup_left l
      (fun v => { S := fun i k => ¬ Out (n := 2 * D.b) (up v.1.1) i k, T := fun i k => ¬ Out (n := 2 * D.b) (up v.1.1) i k ∧ i ≠ k,
                  sub := fun i k h => h.1, refl := fun i => by simp [Out],
                  trans := fun i j k a b => by revert a b; cases up v.1.1 <;> simp [Out] <;> omega,
                  left := fun i j k a b => by revert a b; cases up v.1.1 <;> simp [Out, ne_eq, ← Fin.val_inj] <;> omega,
                  right := fun i j k a b => by revert a b; cases up v.1.1 <;> simp [Out, ne_eq, ← Fin.val_inj] <;> omega })
      (fun v i k s ne => ⟨s, ne⟩) (fun v g i k h => mc v g i k (not_not.1 h)) (fun v g i _ => md v g i) ?_,
    regAt_core h0 (fun v g i k h => l (mc v g i k h)) (fun v g i => l (md v g i)) _ le_rfl (le_sup_left.trans l)
      (fun _ => { S := fun _ _ => True, T := fun _ _ => True, sub := fun _ _ _ => trivial, refl := fun _ => trivial,
                  trans := fun _ _ _ _ _ => trivial, left := fun _ _ _ _ _ => trivial, right := fun _ _ _ _ _ => trivial })
      (fun _ _ _ _ _ => trivial) (fun _ _ _ _ h => absurd trivial h) (fun _ _ _ h => absurd trivial h)
      fun B _ _ _ f _ hb _ _ _ => (blks_le_ker_iff_isBlk f).2 hb⟩
  intro B _ _ _ f _ hb hw hc hd
  refine sup_le ((blks_le_ker_iff_isBlk f).2 hb) (Ideal.span_le.2 ?_)
  rintro r (rfl | ⟨v, g, i, k, ⟨ho, rfl⟩ | rfl⟩)
  · exact hw mw
  · exact hc v g i k (not_not.2 ho)
  · change f _ = 0
    rw [map_sub, sub_eq_zero]
    exact hd v g i fun h => h.2 rfl

theorem triangularBlocks_le_ordinaryBlocks : ordinaryBlockIdeal O D ≤ ordinaryBlockComponent O D := by
  have ne : ordinaryBlockIdeal O D ⊔ Ideal.span {r | ∃ v g i k, i ≠ k ∧ r = (uB O D).c v g i k} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top (sup_le (sup_le ?_ (Ideal.span_le.2 ?_)) (Ideal.span_le.2 ?_))
    · exact le_maximalIdeal fun e => (Ideal.Quotient.nontrivial_iff.1 (inferInstance : Nontrivial (𝔹 O D ⧸ blks O D))) e
    · rintro r (rfl | ⟨v, g, i, k, ⟨ho, rfl⟩ | rfl⟩)
      · exact Ser.X_mem _
      · simpa [uB, Blk.of, Matrix.one_apply, show i ≠ k from fun e => by subst e; simp [Out] at ho] using
          (Ser.X_mem (O := O) (BlockCoordinate.c (D := D) v g i k) : _ ∈ maximalIdeal _)
      · simpa [uB, Blk.of] using sub_mem (Ser.X_mem (O := O) (BlockCoordinate.c (D := D) v g i i)) (Ser.X_mem (O := O) (BlockCoordinate.δ (D := D) v g i))
    · rintro r ⟨v, g, i, k, ne, rfl⟩
      simpa [uB, Blk.of, Matrix.one_apply, ne] using (Ser.X_mem (O := O) (BlockCoordinate.c (D := D) v g i k) : _ ∈ maximalIdeal _)
  intro r hr
  exact Ideal.subset_span ⟨1, fun m => ne ((Ideal.eq_top_iff_one _).2 m), by simpa using hr⟩

end ArtinAllFieldsProofs.DecompositionCharacterLifts
