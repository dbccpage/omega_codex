import Mathlib
namespace ArtinSoluble.PoitouTate₃
variable {X Y A : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]

theorem card_hom_le [Finite X] [Finite A] [IsAddCyclic A] : Nat.card (X →+ A) ≤ Nat.card X := by
  have := Fintype.ofFinite X
  have : NeZero (Nat.card A) := ⟨Nat.card_pos.ne'⟩
  let e := (zmodAddCyclicAddEquiv (G := A) inferInstance).symm
  rw [Nat.card_eq_fintype_card (α := X), ← AddChar.card_eq, ← Nat.card_eq_fintype_card]
  refine Nat.card_le_card_of_injective (fun f => ZMod.stdAddChar.compAddMonoidHom (e.toAddMonoidHom.comp f)) fun f g h => ?_
  ext x
  exact e.injective (ZMod.injective_stdAddChar (DFunLike.congr_fun h x))

theorem eq_zero_of_hom [Finite X] {n : ℕ} [NeZero n] (hn : ∀ x : X, n • x = 0) (x : X)
    (h : ∀ f : X →+ ZMod n, f x = 0) : x = 0 := by
  by_contra hx
  obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Multiplicative X) ℂ
    (a := .ofAdd x) hx
  have e : rootsOfUnity n ℂ ≃* Multiplicative (ZMod n) := mulEquivOfCyclicCardEq (by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity]; simp)
  let ψ := φ.codRestrict (rootsOfUnity n ℂ) fun y => by
    rw [mem_rootsOfUnity, ← map_pow, show y ^ n = 1 from hn y.toAdd, map_one]
  have : e (ψ (.ofAdd x)) = 1 := h (AddMonoidHom.toMultiplicative.symm (e.toMonoidHom.comp ψ))
  exact hφ (congrArg Subtype.val (e.map_eq_one_iff.1 this))

theorem surjective_of_sep [Finite X] [Finite A] [IsAddCyclic A] (β : Y →+ X →+ A)
    (h : ∀ x, (∀ y, β y x = 0) → x = 0) : Function.Surjective β := by
  have : Finite (X →+ A) := DFunLike.finite _
  have : Finite (β.range →+ A) := DFunLike.finite _
  refine AddMonoidHom.range_eq_top.1 (AddSubgroup.eq_top_of_le_card _ (card_hom_le.trans (le_trans ?_ (card_hom_le (A := A)))))
  refine Nat.card_le_card_of_injective β.range.subtype.flip ((injective_iff_map_eq_zero _).2 fun x hx => h x fun y => ?_)
  exact DFunLike.congr_fun hx ⟨β y, y, rfl⟩

theorem exists_of_ker [Finite A] [IsAddCyclic A] (β : Y →+ X →+ A) [β.flip.ker.FiniteIndex] (l : X →+ A)
    (h : ∀ x, (∀ y, β y x = 0) → l x = 0) : ∃ y, β y = l := by
  obtain ⟨y, hy⟩ := surjective_of_sep (QuotientAddGroup.kerLift β.flip).flip
    (fun x hx => QuotientAddGroup.kerLift_injective β.flip (by rw [map_zero]; exact AddMonoidHom.ext hx))
    (QuotientAddGroup.lift _ l fun x hx => h x (DFunLike.congr_fun (show β.flip x = 0 from hx)))
  exact ⟨y, AddMonoidHom.ext fun x => DFunLike.congr_fun hy (x : X ⧸ β.flip.ker)⟩

end ArtinSoluble.PoitouTate₃
