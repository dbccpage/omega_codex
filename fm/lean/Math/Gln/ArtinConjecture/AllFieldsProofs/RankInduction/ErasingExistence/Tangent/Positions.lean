import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.ErasingExistence.Tangent.GeneratorValues

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.ErasingExistenceDerivation
open ArtinAllFields ArtinAllFields.Gal ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinSoluble ArtinSoluble.CA IsLocalRing ArtinAllFieldsProofs.LocalErasingSmoothness ArtinAllFieldsProofs.ErasingSubstitution Module
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ}

theorem c_inj {v v' : WildPrime F} {g : Dec v.1} {g' : Dec v'.1} {i k i' k' : Fin (n + 1)}
    (h : (LCo.c v g (ElementCoordinate.y i k) : LCo F n) = LCo.c v' g' (ElementCoordinate.y i' k')) : v = v' ∧ HEq g g' ∧ i = i' ∧ k = k' := by
  cases h; exact ⟨rfl, HEq.rfl, rfl, rfl⟩

variable (L : ∀ v : WildPrime F, LocBasis v.1) (𝔠 : Cond F) (Z : WildPrime F → Set ℕ)

theorem erased_spec (b : erasedVars (n := n) L 𝔠 Z) :
    ∃ (q : WildPrime F × Fin (n + 1) × Fin (n + 1)) (o : Option (Fin (q.1.1.place.locDeg F.G + 1))),
      b.1 = LCo.c q.1 (gen (L q.1) o) (ElementCoordinate.y q.2.1 q.2.2) ∧ FreeErased 𝔠 Z q.1 q.2.1 q.2.2 := by
  obtain ⟨_, ⟨v, g, i, k, rfl, fe, hg⟩⟩ := b
  rcases hg with rfl | ⟨t, rfl⟩
  · exact ⟨(v, i, k), none, rfl, fe⟩
  · exact ⟨(v, i, k), some t, rfl, fe⟩

def posOf (b : erasedVars (n := n) L 𝔠 Z) : WildPrime F × Fin (n + 1) × Fin (n + 1) := (erased_spec L 𝔠 Z b).choose

theorem posOf_free (b : erasedVars (n := n) L 𝔠 Z) : FreeErased 𝔠 Z (posOf L 𝔠 Z b).1 (posOf L 𝔠 Z b).2.1 (posOf L 𝔠 Z b).2.2 :=
  (erased_spec L 𝔠 Z b).choose_spec.choose_spec.2

theorem posOf_eq (b : erasedVars (n := n) L 𝔠 Z) {v : WildPrime F} {g : Dec v.1} {i k : Fin (n + 1)}
    (h : b.1 = LCo.c v g (ElementCoordinate.y i k)) : posOf L 𝔠 Z b = (v, i, k) := by
  obtain ⟨o, e, -⟩ := (erased_spec L 𝔠 Z b).choose_spec
  obtain ⟨h1, -, h2, h3⟩ := c_inj (e.symm.trans h)
  exact Prod.ext h1 (Prod.ext h2 h3)

theorem mem_erased {q : WildPrime F × Fin (n + 1) × Fin (n + 1)} (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2)
    (o : Option (Fin (q.1.1.place.locDeg F.G + 1))) :
    (LCo.c q.1 (gen (L q.1) o) (ElementCoordinate.y q.2.1 q.2.2) : LCo F n) ∈ erasedVars (n := n) L 𝔠 Z := by
  refine ⟨q.1, _, q.2.1, q.2.2, rfl, hq, ?_⟩
  cases o
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

def fib {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) (q : WildPrime F × Fin (n + 1) × Fin (n + 1))
    (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2) (o : Option (Fin (q.1.1.place.locDeg F.G + 1))) :
    {j : Fin a // posOf L 𝔠 Z (var j) = q} :=
  ⟨var.symm ⟨_, mem_erased L 𝔠 Z hq o⟩, by rw [Equiv.apply_symm_apply]; exact posOf_eq L 𝔠 Z _ rfl⟩

theorem fib_val {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) (q : WildPrime F × Fin (n + 1) × Fin (n + 1))
    (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2) (o : Option (Fin (q.1.1.place.locDeg F.G + 1))) :
    (var (fib L 𝔠 Z var q hq o).1).1 = LCo.c q.1 (gen (L q.1) o) (ElementCoordinate.y q.2.1 q.2.2) := by
  simp [fib]

theorem fib_surj {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) (q : WildPrime F × Fin (n + 1) × Fin (n + 1))
    (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2) : Function.Surjective (fib L 𝔠 Z var q hq) := by
  rintro ⟨j, hj⟩
  obtain ⟨q', o', e, -⟩ := erased_spec L 𝔠 Z (var j)
  have : posOf L 𝔠 Z (var j) = q' := posOf_eq L 𝔠 Z _ e
  rw [hj] at this; subst this
  refine ⟨o', Subtype.ext ?_⟩
  apply var.injective
  simp only [fib, Equiv.apply_symm_apply]
  exact Subtype.ext e.symm

theorem card_fiber {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) (q : WildPrime F × Fin (n + 1) × Fin (n + 1))
    (hq : FreeErased 𝔠 Z q.1 q.2.1 q.2.2) :
    Fintype.card {j : Fin a // posOf L 𝔠 Z (var j) = q} = q.1.1.place.locDeg F.G + 2 := by
  let f : Option (Fin (q.1.1.place.locDeg F.G + 1)) → {j : Fin a // posOf L 𝔠 Z (var j) = q} := fun o =>
    ⟨var.symm ⟨_, mem_erased L 𝔠 Z hq o⟩, by rw [Equiv.apply_symm_apply]; exact posOf_eq L 𝔠 Z _ rfl⟩
  have fi : Function.Injective f := by
    intro o o' h
    have h1 := congrArg (fun j : {j : Fin a // posOf L 𝔠 Z (var j) = q} => (var j.1).1) h
    simp only [f, Equiv.apply_symm_apply] at h1
    obtain ⟨-, h2, -, -⟩ := c_inj h1
    exact gen_injective (L q.1) (eq_of_heq h2)
  have fs : Function.Surjective f := by
    rintro ⟨j, hj⟩
    obtain ⟨q', o', e, -⟩ := erased_spec L 𝔠 Z (var j)
    have : posOf L 𝔠 Z (var j) = q' := posOf_eq L 𝔠 Z _ e
    rw [hj] at this; subst this
    refine ⟨o', Subtype.ext ?_⟩
    apply var.injective
    simp only [f, Equiv.apply_symm_apply]
    exact Subtype.ext e.symm
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨fi, fs⟩), Fintype.card_option, Fintype.card_fin]

def posSet {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) : Finset (WildPrime F × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.image fun j => posOf L 𝔠 Z (var j)

theorem mem_posSet {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) (q : WildPrime F × Fin (n + 1) × Fin (n + 1)) :
    q ∈ posSet L 𝔠 Z var ↔ FreeErased 𝔠 Z q.1 q.2.1 q.2.2 := by
  constructor
  · intro h
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact posOf_free L 𝔠 Z _
  · intro hq
    refine Finset.mem_image.2 ⟨var.symm ⟨_, mem_erased L 𝔠 Z hq none⟩, Finset.mem_univ _, ?_⟩
    rw [Equiv.apply_symm_apply]; exact posOf_eq L 𝔠 Z _ rfl

theorem a_eq {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) :
    a = ∑ q ∈ posSet L 𝔠 Z var, (q.1.1.place.locDeg F.G + 2) := by
  have h := Finset.card_eq_sum_card_image (fun j => posOf L 𝔠 Z (var j)) (Finset.univ : Finset (Fin a))
  rw [Finset.card_univ, Fintype.card_fin] at h
  refine h.trans (Finset.sum_congr rfl fun q hq => ?_)
  rw [← card_fiber L 𝔠 Z var q ((mem_posSet L 𝔠 Z var q).1 hq), Fintype.card_subtype]

theorem nPos_eq {a : ℕ} (var : Fin a ≃ erasedVars (n := n) L 𝔠 Z) : nPos (n := n) 𝔠 Z = (posSet L 𝔠 Z var).card := by
  unfold nPos
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun q => (mem_posSet L 𝔠 Z var q).symm)

end ArtinAllFieldsProofs.ErasingExistenceDerivation
