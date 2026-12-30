import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace ForgetfulMapSurjective

theorem fg_refl (I : Type) : fg (Function.Embedding.refl I) = ContinuousMap.id (M I) := by
  ext ⟨a⟩; rfl

theorem sub (I : Type) [Finite I] (h : Nat.card I ≤ 2) : Subsingleton (M I) := by
  classical
  refine ⟨fun x y => ?_⟩
  induction x using Quotient.inductionOn with | h a => ?_
  induction y using Quotient.inductionOn with | h b => ?_
  apply Quotient.sound
  by_cases hI : IsEmpty I
  · exact ⟨1, 0, one_ne_zero, fun i => (hI.false i).elim⟩
  rw [not_isEmpty_iff] at hI
  obtain ⟨i0⟩ := hI
  by_cases hk : ∃ k, k ≠ i0
  · obtain ⟨k, hk⟩ := hk
    have two : ∀ x, x = i0 ∨ x = k := by
      intro x
      by_contra hx
      push Not at hx
      have : Fintype I := Fintype.ofFinite I
      have h3 : ({i0, k, x} : Finset I).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hx.2.symm]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hk.symm, hx.1.symm⟩
      have := Finset.card_le_univ ({i0, k, x} : Finset I)
      rw [h3, ← Nat.card_eq_fintype_card] at this
      omega
    have hne : a.1 i0 - a.1 k ≠ 0 := sub_ne_zero.2 (fun e => hk (a.2 e).symm)
    refine ⟨(b.1 i0 - b.1 k) / (a.1 i0 - a.1 k), b.1 i0 - (b.1 i0 - b.1 k) / (a.1 i0 - a.1 k) * a.1 i0,
      div_ne_zero (sub_ne_zero.2 (fun e => hk (b.2 e).symm)) hne, fun i => ?_⟩
    rcases two i with rfl | rfl
    · ring
    · field_simp
      ring
  · push Not at hk
    exact ⟨1, b.1 i0 - a.1 i0, one_ne_zero, fun i => by rw [hk i]; ring⟩

theorem pi_bot (I : Type) [Finite I] (h : Nat.card I ≤ 2) (a : M I) : ProfiniteFundamentalGroup a = ⊥ := by
  have := sub I h
  refine eq_bot_iff.2 fun g hg => ?_
  rw [mem_Pi] at hg
  refine (Subgroup.mem_bot).2 (P.ind (S := {1}) isClosed_singleton (fun p => ?_) hg)
  rw [Set.mem_singleton_iff, cls_congr p (Path.refl a) (fun s => Subsingleton.elim _ _), cls_refl]

theorem kr (I J : Type) (j : J ↪ I) (a : M I) (u : I) (hj : Set.range j = {u}ᶜ) :
    ForgetKernel j a = PointPushingSubgroup u a := by
  have hm : ∀ x, j x ≠ u := fun x => by
    have : j x ∈ ({u}ᶜ : Set I) := hj ▸ Set.mem_range_self x
    simpa using this
  let j' : J ↪ {x // x ≠ u} := ⟨fun x => ⟨j x, hm x⟩, fun x y h => j.injective (congrArg Subtype.val h)⟩
  have hs : Function.Surjective j' := by
    rintro ⟨y, hy⟩
    have : y ∈ Set.range j := hj ▸ (show y ∈ ({u}ᶜ : Set I) from hy)
    obtain ⟨x, rfl⟩ := this
    exact ⟨x, rfl⟩
  let e := Equiv.ofBijective j' ⟨j'.injective, hs⟩
  have hjj : j = j'.trans (Function.Embedding.subtype (· ≠ u)) := by ext x; rfl
  have hinv : e.symm.toEmbedding.trans j' = Function.Embedding.refl _ := by
    ext y; exact congrArg Subtype.val (e.apply_symm_apply y)
  have inj : Function.Injective (profinitePathMap (fg j')) := by
    intro p q h
    have h2 := congrArg (profinitePathMap (fg e.symm.toEmbedding)) h
    rw [← profinitePathMap_comp, ← profinitePathMap_comp, ← fg_trans, hinv, fg_refl, gmap_id_apply, gmap_id_apply] at h2
    exact h2
  have key : ∀ p, profinitePathMap (fg j) p = profinitePathMap (fg j') (profinitePathMap (fg (Function.Embedding.subtype (· ≠ u))) p) := by
    intro p; rw [hjj, fg_trans, profinitePathMap_comp]
  ext p
  simp only [PointPushingSubgroup, ForgetKernel, Subgroup.mem_inf, MonoidHom.mem_ker]
  change _ ∧ profinitePathMap (fg j) p = 1 ↔ _ ∧ profinitePathMap (fg (Function.Embedding.subtype (· ≠ u))) p = 1
  rw [key]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, inj (h2.trans (map_one _).symm)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, map_one]⟩

end ForgetfulMapSurjective

theorem ForgetfulMapSurjective.main (up : Up) : ModuliFrameLemmas.ForgetSurjective := by
  intro I _ a b
  refine ⟨fun h => ForgetfulMapSurjective.pi_bot I h a, fun J j => ⟨up I J j a b, fun u hu => ForgetfulMapSurjective.kr I J j a u hu⟩⟩

end PadicSections.GrothendieckTeichmullerTheory
