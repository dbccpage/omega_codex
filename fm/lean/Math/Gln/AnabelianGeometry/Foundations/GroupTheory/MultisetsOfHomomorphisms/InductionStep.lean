import Gln.AnabelianGeometry.Foundations.GroupTheory.MultisetsOfHomomorphisms.BaseCase
import Mathlib

namespace PadicSections.G.FreeT2Step

open scoped BigOperators
open PadicSections.G.FreeT2Main

theorem step {r n : ℕ} (hr : r.Prime) (hrn : n.factorial ^ 2 < r) {P : Type} [Group P]
    [Fintype P] {A : Type} [AddCommGroup A] [Module (ZMod r) A] [Finite A]
    (hA : Good r n P A) : Good r n P (ZMod r × A) := by
  classical
  have : NeZero r := ⟨hr.ne_zero⟩
  intro O hc hyp
  obtain ⟨ka', hka'⟩ := hA (fun y => (O y).map Prod.snd) (fun y => by rw [Multiset.card_map, hc])
    (fun be => by
      obtain ⟨la, hla⟩ := hyp (be.comp (LinearMap.snd (ZMod r) (ZMod r) A))
      exact ⟨la, fun y => by rw [Multiset.map_map, ← hla y]; rfl⟩)
  obtain ⟨la0, hla0⟩ := hyp (LinearMap.fst (ZMod r) (ZMod r) A)
  have hper : ∀ y, ∃ π : Equiv.Perm (Fin n), O y = Finset.univ.val.map
      (fun i => (Multiplicative.toAdd (la0 (π i) y), Multiplicative.toAdd (ka' i y))) := by
    intro y
    obtain ⟨g, hg⟩ := PadicSections.G.FreeT2Aux.exists_enum' (O y) (hc y)
    have hs : Finset.univ.val.map (fun i => Multiplicative.toAdd (ka' i y))
        = Finset.univ.val.map (fun i => (g i).2) := by
      rw [← show (O y).map Prod.snd = _ from hka' y, hg, Multiset.map_map]
      rfl
    obtain ⟨σ, hσ⟩ := PadicSections.G.FreeT2Aux.exists_perm _ _ hs
    have hg2 : O y = Finset.univ.val.map (fun i => g (σ i)) := by
      rw [PadicSections.G.FreeT2Aux.perm_map g σ, hg]
    have hf : Finset.univ.val.map (fun i => (g (σ i)).1)
        = Finset.univ.val.map (fun i => Multiplicative.toAdd (la0 i y)) := by
      rw [← hla0 y, hg2, Multiset.map_map]
      rfl
    obtain ⟨τ, hτ⟩ := PadicSections.G.FreeT2Aux.exists_perm _ _ hf
    refine ⟨τ, ?_⟩
    rw [hg2]
    congr 1
    funext i
    exact Prod.ext (hτ i) (hσ i).symm
  choose π hπ using hper
  obtain ⟨π0, hπ0⟩ := PadicSections.G.FreeT2Aux.fiber Finset.univ π
  rw [Fintype.card_perm, Fintype.card_fin, Finset.card_univ] at hπ0
  set Y := Finset.univ.filter (fun y => π y = π0) with hYdef
  let ka : Fin n → (P →* Multiplicative (ZMod r × A)) := fun i => pairMonoidHom (la0 (π0 i)) (ka' i)
  have hY : ∀ y ∈ Y, O y = Finset.univ.val.map (fun i => Multiplicative.toAdd (ka i y)) := by
    intro y hy
    have h1 : π y = π0 := (Finset.mem_filter.1 hy).2
    rw [hπ y, h1]
    rfl
  have claim : ∀ be : ZMod r × A →ₗ[ZMod r] ZMod r, ∀ y,
      (O y).map be = (Finset.univ.val.map (fun i => Multiplicative.toAdd (ka i y))).map be := by
    intro be
    obtain ⟨la, hla⟩ := hyp be
    have hsig : ∀ y, ∃ σ : Equiv.Perm (Fin n), y ∈ Y →
        ∀ i, be (Multiplicative.toAdd (ka i y)) = Multiplicative.toAdd (la (σ i) y) := by
      intro y
      by_cases hy : y ∈ Y
      · have h1 : Finset.univ.val.map (fun i => be (Multiplicative.toAdd (ka i y)))
            = Finset.univ.val.map (fun i => Multiplicative.toAdd (la i y)) := by
          rw [← hla y, hY y hy, Multiset.map_map]
          rfl
        obtain ⟨σ, hσ⟩ := PadicSections.G.FreeT2Aux.exists_perm _ _ h1
        exact ⟨σ, fun _ => hσ⟩
      · exact ⟨1, fun h => absurd h hy⟩
    choose σ hσ using hsig
    obtain ⟨σ0, hσ0⟩ := PadicSections.G.FreeT2Aux.fiber Y σ
    rw [Fintype.card_perm, Fintype.card_fin] at hσ0
    set Z := Y.filter (fun y => σ y = σ0) with hZdef
    have h2 : Fintype.card P ≤ Z.card * n.factorial ^ 2 := by
      calc Fintype.card P ≤ Y.card * n.factorial := hπ0
        _ ≤ Z.card * n.factorial * n.factorial := Nat.mul_le_mul_right _ hσ0
        _ = _ := by ring
    have hpos : 0 < Z.card := by
      rcases Nat.eq_zero_or_pos Z.card with h | h
      · rw [h, zero_mul] at h2
        have := Fintype.card_pos (α := P)
        omega
      · exact h
    have hZ : Fintype.card P < Z.card * r :=
      lt_of_le_of_lt h2 (Nat.mul_lt_mul_of_pos_left hrn hpos)
    have heq : ∀ i, mapH be (ka i) = la (σ0 i) := by
      intro i
      apply PadicSections.G.FreeT2Sep.hom_eq_of_agree hr _ _ Z _ hZ
      intro y hy
      have hyY : y ∈ Y := (Finset.mem_filter.1 hy).1
      have hσy : σ y = σ0 := (Finset.mem_filter.1 hy).2
      have h3 := hσ y hyY i
      rw [hσy] at h3
      exact Multiplicative.toAdd.injective h3
    intro y
    rw [hla y, Multiset.map_map, ← PadicSections.G.FreeT2Aux.perm_map (fun i => Multiplicative.toAdd (la i y)) σ0]
    congr 1
    funext i
    exact (congrArg Multiplicative.toAdd (DFunLike.congr_fun (heq i) y)).symm
  refine ⟨ka, fun y => ?_⟩
  apply PadicSections.G.FreeT2Sep.sep hr (O y) _ _ (fun be => claim be y)
  have := PadicSections.G.FreeT2Aux.two_mul_le n
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin, hc y]
  omega

end PadicSections.G.FreeT2Step
