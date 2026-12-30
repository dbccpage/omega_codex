import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ProductFormula
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Epsilon

noncomputable section

namespace ArtinAllFieldsProofs.DiscComplexOperators
open CategoryTheory _root_.ArtinAllFields ArtinAllFields.Cx ArtinAllFields.EF ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂
open scoped Classical
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
  {C : Ctx F W} {𝔯 : Rings p W}

theorem faces_strata (pos : n ≠ 0) {m : ℕ} {I : Pos C.D.K} (h : I ∈ C.D.faces n 1 C.S ∅ m) (f : IsFamily (n + 1) I) :
    ((∀ v, (C.D.fam (n + 1) C.S m I v).card = 1) ∨ ∀ v, (C.D.fam (n + 1) C.S m I v).card = n) ∧
      ∃ u v, Fin.last n ∈ C.D.fam (n + 1) C.S m I u ∧ Fin.last n ∉ C.D.fam (n + 1) C.S m I v := by
  obtain ⟨⟨_, ⟨b, rfl⟩, ty⟩, ns⟩ := h
  have lev := C.D.isLev C.S m
  have sp (v : C.S.primes) := C.D.fam_spec (S := C.S) f m v
  have le : ∀ v : C.S.primes, I (C.D.pl v m) ⊆ Finset.range (n + 1) := fun v x hx => by
    rw [sp v, Finset.mem_map] at hx; obtain ⟨i, -, rfl⟩ := hx; exact Finset.mem_range.2 i.2
  have last (v : C.S.primes) : Fin.last n ∈ C.D.fam (n + 1) C.S m I v ↔ n ∈ I (C.D.pl v m) := by
    rw [sp v, Finset.mem_map]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨i, hi, e⟩ => by rwa [show i = Fin.last n from Fin.ext e] at hi⟩
  have mem (q) (hq : q ∈ C.D.lev C.S m) : ∃ v : C.S.primes, C.D.pl v m = q := by
    obtain ⟨v, hv, rfl⟩ := hq; exact ⟨⟨v, hv⟩, rfl⟩
  have inS (v : C.S.primes) : C.D.pl v m ∈ C.D.lev C.S m := ⟨v.1, v.2, rfl⟩
  obtain ⟨⟨w, hw⟩, lt⟩ := C.D.X.nonempty
  obtain ⟨w', hw', hnw'⟩ := Set.exists_of_ssubset lt
  obtain ⟨v₁, rfl⟩ := mem w (lev.wild (lt.subset hw))
  obtain ⟨v₂, rfl⟩ := mem w' (lev.wild hw')
  have nstd (B : Bool) : ∃ v : C.S.primes, I (C.D.pl v m) ≠ Face.endType n 1 B := by
    by_contra hc
    push Not at hc
    exact absurd (ns _ fun q hq => by obtain ⟨v, rfl⟩ := mem q hq; exact hc v) (by simp [Face.types])
  cases b with
  | false =>
    have card (v : C.S.primes) : (I (C.D.pl v m)).card = 1 := by
      rw [← (ty _ (inS v)).1]; simp [Face.endType]
    refine ⟨.inl fun v => by have := card v; rwa [sp v, Finset.card_map] at this, ?_⟩
    have c := (ty _ (inS v₁)).2 n
    simp only [Side.cnt, hw, not_true, iff_false, Face.endType, Bool.false_eq_true, if_false] at c
    obtain ⟨x, hx⟩ : ({j ∈ I (C.D.pl v₁ m) | ¬ j < n}).Nonempty := Finset.card_pos.1 (lt_of_lt_of_le (by simp [Finset.filter_singleton]) c)
    rw [Finset.mem_filter] at hx
    obtain rfl : x = n := by have := Finset.mem_range.1 (le v₁ hx.1); omega
    obtain ⟨v, hv⟩ := nstd false
    refine ⟨v₁, v, (last v₁).2 hx.1, fun k => hv ?_⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (card v)
    have := (last v).1 k
    rw [ha, Finset.mem_singleton] at this
    subst this
    simp [ha, Face.endType]
  | true =>
    have card (v : C.S.primes) : (I (C.D.pl v m)).card = n := by
      rw [← (ty _ (inS v)).1]; simp [Face.endType]
    refine ⟨.inr fun v => by have := card v; rwa [sp v, Finset.card_map] at this, ?_⟩
    have c := (ty _ (inS v₂)).2 n
    simp only [Side.cnt, hnw', not_false_eq_true, iff_true, Face.endType, if_true] at c
    rw [show ({j ∈ Finset.range n | j < n}) = Finset.range n from Finset.filter_true_of_mem fun j hj => Finset.mem_range.1 hj, Finset.card_range] at c
    obtain ⟨u, hu⟩ := nstd true
    refine ⟨u, v₂, (last u).2 (by_contra fun k => hu ?_), fun k => ?_⟩
    · refine Finset.eq_of_subset_of_card_le (fun x hx => Finset.mem_range.2 ?_) (by simp [Face.endType, card u])
      have := Finset.mem_range.1 (le u hx)
      rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | rfl
      exacts [h, absurd hx k]
    · have s : {j ∈ I (C.D.pl v₂ m) | j < n} ⊆ (I (C.D.pl v₂ m)).erase n := fun x hx => by
        rw [Finset.mem_filter] at hx; exact Finset.mem_erase.2 ⟨hx.2.ne, hx.1⟩
      have := Finset.card_le_card s
      rw [Finset.card_erase_of_mem ((last v₂).1 k), card v₂] at this
      omega

theorem negligible_frac {k : Type} [Field k] {N : ℕ} {A : Type} [CommRing A] {y : Datum N A C.S} {B : Blk N M C.D.K} {I : C.S.Fam N}
    (f : A →+* k) (h : C.D.Negligible (y.map ((algebraMap k (FractionRing k)).comp f)) B I) : C.D.Negligible (y.map f) B I := by
  obtain ⟨a, ha, un, e⟩ := h
  refine ⟨a, ha, un, isUnit_iff_ne_zero.2 fun z => e.ne_zero ?_⟩
  have := congrArg (algebraMap k (FractionRing k)) z
  rw [map_sub, map_one, map_zero, map_prod] at this
  exact this

end ArtinAllFieldsProofs.DiscComplexOperators
