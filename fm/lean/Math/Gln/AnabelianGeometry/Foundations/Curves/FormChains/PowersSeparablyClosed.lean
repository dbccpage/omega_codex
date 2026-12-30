import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.PolesAtOnePoint
import Gln.AnabelianGeometry.Foundations.Curves.FormChains.SeparableRoot
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors

noncomputable section

open Classical

namespace PadicSections.G.FrobeniusPowerSepClosed

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.RationalPointsOfForm Polynomial

theorem sepClosed_of_equiv {L K : Type} [Field L] [Field K] [IsSepClosed L] (e : L ≃+* K) :
    IsSepClosed K := by
  refine IsSepClosed.of_exists_root _ fun q _ hirr hsep => ?_
  set q' := q.map (e.symm : K →+* L)
  have hdeg : q'.degree ≠ 0 := by
    rw [degree_map_eq_of_injective e.symm.injective]
    exact (degree_pos_of_irreducible hirr).ne'
  obtain ⟨x, hx⟩ := IsSepClosed.exists_root q' hdeg (hsep.map)
  refine ⟨e x, ?_⟩
  have : q'.eval x = 0 := hx
  rw [eval_map] at this
  have h2 := congrArg (e : L →+* K) this
  rw [map_zero, Polynomial.hom_eval₂] at h2
  have hid : (e : L →+* K).comp (e.symm : K →+* L) = RingHom.id K := by
    ext c
    simp
  rw [hid] at h2
  exact h2

theorem isSepClosed_powerSubfield {p : ℕ} (hp : p.Prime) {k : Type} [Field k] [CharP k p] (L : Subfield k)
    [IsSepClosed L] (i : ℕ) : IsSepClosed (Lpw p i L) := by
  have : Fact p.Prime := ⟨hp⟩
  have hmem : ∀ x : L, (x : k) ^ p ^ i ∈ Lpw p i L := fun x =>
    Subfield.subset_closure ⟨x, x.2, rfl⟩
  let φ : L →+* Lpw p i L :=
    { toFun := fun x => ⟨(x : k) ^ p ^ i, hmem x⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp [mul_pow]
      map_zero' := by ext; simp [zero_pow (pow_ne_zero _ hp.ne_zero)]
      map_add' := fun a b => by ext; simp [add_pow_char_pow] }
  have hinj : Function.Injective φ := φ.injective
  have hsurj : Function.Surjective φ := by
    rintro ⟨c, hc⟩
    obtain ⟨e, heL, he⟩ := PadicSections.G.FrobeniusPowerSeparableRoot.exists_root_of_mem_powerSubfield hp L i hc
    exact ⟨⟨e, heL⟩, Subtype.ext he⟩
  exact sepClosed_of_equiv (RingEquiv.ofBijective φ ⟨hinj, hsurj⟩)

end PadicSections.G.FrobeniusPowerSepClosed
