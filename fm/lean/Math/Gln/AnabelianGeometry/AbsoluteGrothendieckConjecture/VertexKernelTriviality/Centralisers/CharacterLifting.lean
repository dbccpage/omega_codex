import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.VertexKernelTriviality.LevelLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Projectivity

namespace AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
noncomputable section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F]
  [TotallyDisconnectedSpace F] {l : ℕ} [Fact l.Prime]

theorem exists_primePow_index_subgroup_le_of_pow_mem {N A M : OpenSubgroup F} (hA : Nle A N) (hM : Lam l N A M) (W : Subgroup F) (hW : IsOpen (W : Set F))
    (hWM : W ≤ M) (b : ℕ) (hb : ∀ s ∈ M, s ^ l ^ b ∈ W) : ∃ M' : OpenSubgroup F, Lam l N A M' ∧ (M' : Subgroup F) ≤ W := by
  let C : Subgroup F :=
    { carrier := {g : F | ∀ n ∈ N, n * g * n⁻¹ ∈ W}
      one_mem' := fun n _ => by simpa using W.one_mem
      mul_mem' := fun {g h : F} hg hh n hn => by
        have := W.mul_mem (hg n hn) (hh n hn)
        simpa [mul_assoc] using this
      inv_mem' := fun {g : F} hg n hn => by
        have := W.inv_mem (hg n hn)
        simpa [mul_assoc] using this }
  have hCW : C ≤ W := fun g hg => by simpa using hg 1 N.toSubgroup.one_mem
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW W.one_mem
  have hC : IsOpen (C : Set F) := Subgroup.isOpen_mono (H₁ := (U : Subgroup F))
    (fun g hg n _ => hU (U.isNormal'.conj_mem g hg n)) U.isOpen
  have hn : (N : Subgroup F) ≤ SubgroupNormaliser C := le_normaliser_of_conj_mem₂ fun g hg u hu n hn => by
    have := hu (n * g) (N.toSubgroup.mul_mem hn hg)
    simpa [mul_assoc] using this
  have hAN : (A : Subgroup F) ≤ N := hA.1
  refine ⟨⟨C, hC⟩, ⟨⟨fun g hg => hM.1.1 (hWM (hCW hg)), hn⟩, fun g hg => hM.2.1 (hWM (hCW hg)), ?_⟩, hCW⟩
  refine (Pp_iff_forall_pow_mem (U := ⟨C, hC⟩) (le_trans hAN hn)).2 fun s hs => ?_
  obtain ⟨a, ha⟩ := (Pp_iff_forall_pow_mem (le_trans hAN hM.1.2)).1 hM.2.2 s hs
  refine ⟨a + b, fun n hn => ?_⟩
  have := hb _ (conj_mem_of_mem_normaliser₃ (hM.1.2 hn) ha)
  rw [conj_pow, ← pow_mul, ← pow_add] at this
  exact this

theorem exists_lift_character_openSubgroup {r : ℕ} {e : Fin (r + 1) → F} (he : ProfiniteSurfaceGroupLocal.FreeAll e) {N A M : OpenSubgroup F} (hA : Nle A N)
    (hM : Lam l N A M) {Q P R : Type} [Group Q] [Group P] [Group R] [Finite P] [Finite R] (q : (A : Subgroup F) →* Q)
    (hq : ∀ u : (A : Subgroup F), (u : F) ∈ M → q u = 1) (H : Subgroup Q) (χ : H →* R) (π : P →* R)
    (hπ : Function.Surjective π) (hP : IsPGroup l P) : ∃ (M' : OpenSubgroup F) (V : Subgroup F) (s : V →* P),
      Lam l N A M' ∧ M' ≤ M ∧ (∀ g : V, (g : F) ∈ M' → s g = 1) ∧ ∀ (u : (A : Subgroup F)) (h : q u ∈ H),
        ∃ hv : (u : F) ∈ V, π (s ⟨u, hv⟩) = χ ⟨q u, h⟩ := by
  let V : Subgroup F :=
    { carrier := {g : F | ∃ h : g ∈ (A : Subgroup F), q ⟨g, h⟩ ∈ H}
      one_mem' := ⟨Subgroup.one_mem _, by
        show q 1 ∈ H
        rw [map_one]; exact H.one_mem⟩
      mul_mem' := fun {g h : F} ⟨hg, hg2⟩ ⟨hh, hh2⟩ => ⟨Subgroup.mul_mem _ hg hh, by
        show q (⟨g, hg⟩ * ⟨h, hh⟩) ∈ H
        rw [map_mul]; exact H.mul_mem hg2 hh2⟩
      inv_mem' := fun {g : F} ⟨hg, hg2⟩ => ⟨Subgroup.inv_mem _ hg, by
        show q (⟨g, hg⟩⁻¹) ∈ H
        rw [map_inv]; exact H.inv_mem hg2⟩ }
  have hVA : V ≤ A := fun g hg => hg.1
  have hMV : (M : Subgroup F) ≤ V := fun g hg => ⟨hM.2.1 hg, by rw [hq _ hg]; exact H.one_mem⟩
  have hV : IsOpen (V : Set F) := Subgroup.isOpen_mono hMV M.isOpen
  let t : V →* R := χ.comp ((q.comp (Subgroup.inclusion hVA)).codRestrict H fun g => g.2.2)
  have ht : IsLocallyConstant t := by
    refine ProfiniteSurfaceGroupLocal.ProLQuotients.gr_lc_inv t ((M : Subgroup F).subgroupOf V) (M.isOpen.preimage continuous_subtype_val)
      fun f n hn => ?_
    have : t n = 1 := by
      have h1 : (q.comp (Subgroup.inclusion hVA)).codRestrict H (fun g => g.2.2) n = 1 := Subtype.ext (hq _ hn)
      show χ _ = 1
      rw [h1, map_one]
    rw [map_mul, this, mul_one]
  obtain ⟨s, hs, hst⟩ := ProfiniteSurfaceGroupLocal.ProLQuotients.gr_proj V e he hV P R π hπ t ht
  have hK : IsOpen (((s.ker.map V.subtype : Subgroup F)) : Set F) := by
    rw [Subgroup.coe_map]
    refine hV.isOpenMap_subtype_val _ ?_
    have : ((s.ker : Subgroup V) : Set V) = s ⁻¹' {1} := by ext; simp
    rw [this]; exact hs.isOpen_fiber 1
  obtain ⟨b, hb⟩ := IsPGroup.iff_card.1 hP
  obtain ⟨M', hM', hle⟩ := exists_primePow_index_subgroup_le_of_pow_mem hA hM (s.ker.map V.subtype ⊓ (M : Subgroup F)) (hK.inter M.isOpen) inf_le_right b
    fun g hg => ⟨⟨⟨g, hMV hg⟩ ^ l ^ b, by
      show s _ = 1
      rw [map_pow, ← hb, pow_card_eq_one'], rfl⟩, M.toSubgroup.pow_mem hg _⟩
  refine ⟨M', V, s, hM', fun g hg => (hle hg).2, fun g hg => ?_, fun u h => ⟨⟨u.2, h⟩, hst _⟩⟩
  obtain ⟨g', h1, h2⟩ := (hle hg).1
  have : g' = g := Subtype.ext h2
  exact this ▸ h1

omit [TotallyDisconnectedSpace F] in
theorem exists_finite_isPGroup_quotient {N A M : OpenSubgroup F} (hA : Nle A N) (hM : Lam l N A M) : ∃ (Q : Type) (_ : Group Q) (_ : Finite Q)
    (q : (A : Subgroup F) →* Q), IsPGroup l Q ∧ ∀ u : (A : Subgroup F), q u = 1 ↔ (u : F) ∈ M := by
  have hn : ((M : Subgroup F).subgroupOf A).Normal := ⟨fun u hu g => by
    rw [Subgroup.mem_subgroupOf] at hu ⊢
    exact conj_mem_of_mem_normaliser₃ (hM.1.2 (hA.1 g.2)) hu⟩
  obtain ⟨a, ha⟩ := hM.2.2
  have hc : Nat.card ((A : Subgroup F) ⧸ (M : Subgroup F).subgroupOf A) = l ^ a := ha
  refine ⟨(A : Subgroup F) ⧸ (M : Subgroup F).subgroupOf A, inferInstance, Nat.finite_of_card_ne_zero ?_,
    QuotientGroup.mk' _, IsPGroup.of_card hc, fun u => QuotientGroup.eq_one_iff u⟩
  rw [hc]
  exact pow_ne_zero _ (Fact.out : l.Prime).ne_zero

end
end AbsoluteGrothendieck.VertexKernelTriviality.CharacterCentralisers
