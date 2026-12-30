import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Models

noncomputable section

open Classical Polynomial

namespace PadicSections.G.Mv

namespace SeparablePowerMembership

theorem mem_of_sep_pow {p : ℕ} {k : Type} [Field k] [CharP k p] (hp : p.Prime) (L' : Subfield k)
    (y : k) (hs : IsSeparable L' y) (n : ℕ) (hn : y ^ p ^ n ∈ L') : y ∈ L' := by
  have : ExpChar k p := ExpChar.prime hp
  have h1 : (minpoly L' y).natSepDegree = 1 :=
    (minpoly.natSepDegree_eq_one_iff_pow_mem p).2 ⟨n, ⟨⟨_, hn⟩, rfl⟩⟩
  have h2 : (minpoly L' y).natDegree = 1 := by
    rw [← Polynomial.Separable.natSepDegree_eq_natDegree hs]; exact h1
  obtain ⟨z, hz⟩ := (minpoly.natDegree_eq_one_iff).1 h2
  rw [← hz]; exact z.2

theorem pow_mem_of_sep {p : ℕ} {k : Type} [Field k] [CharP k p] (hp : p.Prime) (L L' : Subfield k)
    (K0 : Subfield L) (E : ℕ) (hK : ∀ a : K0, (((a : L) : k)) ^ p ^ E ∈ L') (x : L)
    (hx : IsSeparable K0 x) (hrad : ∀ c : k, ∃ e : ℕ, c ^ p ^ e ∈ L') :
    ((x : k)) ^ p ^ E ∈ L' := by
  have : ExpChar k p := ExpChar.prime hp
  let ψ : K0 →+* k := (iterateFrobenius k p E).comp (L.subtype.comp K0.subtype)
  have hψ : ∀ a : K0, ψ a ∈ L' := fun a => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]; exact hK a
  let ψ' : K0 →+* L' := ψ.codRestrict L' hψ
  set g := minpoly K0 x
  set y : k := (x : k) ^ p ^ E
  have hroot : aeval y (g.map ψ') = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, Polynomial.map_map]
    have : (algebraMap L' k).comp ψ' = (iterateFrobenius k p E).comp (L.subtype.comp K0.subtype) := by
      ext a; rfl
    rw [this, ← Polynomial.map_map, ← expand_eval, ← map_expand, map_iterateFrobenius_expand,
      eval_pow]
    have h0 : (g.map (L.subtype.comp K0.subtype)).eval (x : k) = 0 := by
      rw [← Polynomial.map_map, eval_map, ← Subfield.coe_subtype, eval₂_at_apply]
      have : (g.map K0.subtype).eval x = 0 := by
        rw [eval_map]; exact minpoly.aeval K0 x
      rw [this, map_zero]
    rw [h0, zero_pow (pow_ne_zero _ hp.ne_zero)]
  have hs : IsSeparable L' y :=
    Polynomial.Separable.of_dvd (Polynomial.Separable.map (f := ψ') hx) (minpoly.dvd L' y hroot)
  obtain ⟨n, hn⟩ := hrad y
  exact mem_of_sep_pow hp L' y hs n hn

end SeparablePowerMembership

open SeparablePowerMembership in
theorem lpE_of : LpE := by
  intro p k _ _ hp L L' hL hAr hL'
  have : ExpChar k p := ExpChar.prime hp
  obtain ⟨s, hsep⟩ := hAr
  choose f hf using fun a : L => hL'.2 (a : k)
  refine ⟨s.sup f, ?_⟩
  set E := s.sup f
  have hs : ∀ a ∈ s, ((a : L) : k) ^ p ^ E ∈ L' := by
    intro a ha
    have hle : f a ≤ E := Finset.le_sup ha
    have : p ^ E = p ^ f a * p ^ (E - f a) := by rw [← pow_add, Nat.add_sub_cancel' hle]
    rw [this, pow_mul]
    exact pow_mem (hf a) _
  let φ : L →+* k := (iterateFrobenius k p E).comp L.subtype
  have hK : Subfield.closure (s : Set L) ≤ L'.comap φ := by
    rw [Subfield.closure_le]
    intro a ha
    show φ a ∈ L'
    simp only [φ, RingHom.comp_apply, iterateFrobenius_def]
    exact hs a ha
  have hx : ∀ x : L, ((x : k)) ^ p ^ E ∈ L' := fun x =>
    pow_mem_of_sep hp L L' _ E (fun a => by
      have := hK a.2
      simpa [φ, iterateFrobenius_def] using this) x (Algebra.IsSeparable.isSeparable _ x) hL'.2
  unfold Lpw
  rw [Subfield.closure_le]
  rintro _ ⟨c, hc, rfl⟩
  exact hx ⟨c, hc⟩

end PadicSections.G.Mv
