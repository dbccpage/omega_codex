import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusTwist.Reduction

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerEquiv

def eqv {A B : Type} [Field A] [Field B] (f : A →+* B) (S : Subfield A) : S ≃+* S.map f :=
  RingEquiv.ofBijective (RingHom.codRestrict (f.comp S.subtype) (S.map f)
    (fun x => Subfield.mem_map.2 ⟨x, x.2, rfl⟩))
    ⟨fun x y h => Subtype.ext (f.injective (congrArg Subtype.val h)),
     fun ⟨y, hy⟩ => by
      obtain ⟨x, hx, rfl⟩ := Subfield.mem_map.1 hy
      exact ⟨⟨x, hx⟩, rfl⟩⟩

theorem eqv_apply {A B : Type} [Field A] [Field B] (f : A →+* B) (S : Subfield A) (x : S) :
    ((eqv f S x : S.map f) : B) = f x := rfl

theorem sepClosed_of_equiv {A B : Type} [Field A] [Field B] (e : A ≃+* B) [IsSepClosed A] :
    IsSepClosed B := by
  refine IsSepClosed.of_exists_root B fun q _ hirr hsep => ?_
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root (q.map e.symm.toRingHom)
    (by rw [Polynomial.degree_map]; exact (Polynomial.degree_pos_of_irreducible hirr).ne')
    (hsep.map)
  refine ⟨e x, ?_⟩
  have hq : q = (q.map e.symm.toRingHom).map e.toRingHom := by
    rw [Polynomial.map_map]; ext n; simp
  rw [hq, Polynomial.eval_map]
  have : Polynomial.eval₂ e.toRingHom (e.toRingHom x) (q.map e.symm.toRingHom) =
      e.toRingHom ((q.map e.symm.toRingHom).eval x) := Polynomial.eval₂_at_apply _ _
  exact this.trans (by rw [hx.eq_zero, map_zero])

end PadicSections.G.FrobeniusPowerEquiv

namespace PadicSections.G.FrobeniusPowerEquiv

open PadicSections.G.Mv

theorem lpw_eq_map_iterateFrobenius {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (i : ℕ) (L : Subfield k) :
    Lpw p i L = L.map (iterateFrobenius k p i) := by
  unfold Lpw
  have : {x | ∃ c ∈ L, x = c ^ p ^ i} = (L.map (iterateFrobenius k p i) : Set k) := by
    ext x
    simp only [Set.mem_ofPred_eq, Subfield.coe_map, Set.mem_image, SetLike.mem_coe,
      iterateFrobenius_def]
    constructor
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
    · rintro ⟨c, hc, rfl⟩; exact ⟨c, hc, rfl⟩
  rw [this, Subfield.closure_eq]

theorem ar_map_subfield {A B : Type} [Field A] [Field B] (f : A →+* B) (L : Subfield A) (h : IsSeparableOverFinitelyGenerated L) :
    IsSeparableOverFinitelyGenerated (L.map f) := by
  obtain ⟨s, hs⟩ := h
  let e := eqv f L
  refine ⟨s.image e, ?_⟩
  have hc : Subfield.closure ((s.image e : Finset (L.map f)) : Set (L.map f)) =
      (Subfield.closure (s : Set L)).map e.toRingHom := by
    rw [Finset.coe_image, RingHom.map_field_closure]; rfl
  rw [hc]
  exact Algebra.IsSeparable.of_equiv_equiv (eqv e.toRingHom (Subfield.closure (s : Set L))) e
    (by ext x; rfl)

end PadicSections.G.FrobeniusPowerEquiv

namespace PadicSections.G.FrobeniusPowerEquiv

open PadicSections.G.Mv

theorem frobeniusPowersSepClosed_holds : FrobeniusPowersSepClosed := by
  intro p k _ hp hc L hSL hAr
  have := Fact.mk hp
  refine ⟨?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · ext x
    rw [lpw_eq_map_iterateFrobenius]
    simp [Subfield.mem_map]
  · rw [lpw_eq_map_iterateFrobenius]
    have := hSL.1
    refine ⟨sepClosed_of_equiv (eqv (iterateFrobenius k p i) L), fun c => ?_⟩
    obtain ⟨e, he⟩ := hSL.2 c
    refine ⟨e + i, Subfield.mem_map.2 ⟨c ^ p ^ e, he, ?_⟩⟩
    rw [iterateFrobenius_def, ← pow_mul, ← pow_add]
  · rw [lpw_eq_map_iterateFrobenius]; exact ar_map_subfield _ L hAr
  · rw [lpw_eq_map_iterateFrobenius p 1, lpw_eq_map_iterateFrobenius p i, lpw_eq_map_iterateFrobenius p (i + 1), Subfield.map_map]
    congr 1
    ext x
    simp only [RingHom.comp_apply, iterateFrobenius_def, ← pow_mul, pow_succ, pow_zero, one_mul]

end PadicSections.G.FrobeniusPowerEquiv
