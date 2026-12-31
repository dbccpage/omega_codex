import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.Part01

noncomputable section
open Classical

namespace PadicSections.G.ArtinSchreierPicard
open PadicSections.B

theorem ringEquiv_pow_apply_eq_iterate₂ {F : Type} [Field F] (σ : F ≃+* F) (N : ℕ) (x : F) : (σ ^ N) x = (⇑σ)^[N] x := by
  induction N generalizing x with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, Function.iterate_succ_apply, ← ih]
    rfl

theorem finite_orbit_of_ringEquiv_pow_fixes {F : Type} [Field F] (σ : F ≃+* F) (x : F) (N : ℕ) (hN : 0 < N)
    (hx : (σ ^ N) x = x) : {y | ∃ m : ℕ, (⇑σ)^[m] x = y}.Finite := by
  have hper : Function.IsPeriodicPt (⇑σ) N x := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← ringEquiv_pow_apply_eq_iterate₂]; exact hx
  refine ((Set.finite_Iio N).image fun m => (⇑σ)^[m] x).subset ?_
  rintro y ⟨m, rfl⟩
  exact ⟨m % N, Nat.mod_lt _ hN, hper.iterate_mod_apply m⟩

theorem picardTorsion_finiteOrbit_of_hypotheses (hW1 : PadicSections.G.HR.WeilSchmidtFrobenius) (hBase : PadicSections.V.CurveBasicProperties.{0}) (hCount : PadicSections.V.PicTorsionCardCharZeroOrAlgOverFinite)
    (hDeg : PadicSections.V.PrincipalDivisorDegreeZero₄.{0}) : LF := by
  intro l p f _ k F _ _ _ _ _ T s g hp hpl hf hFb hF hOn hg horb
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨⟨gen, hgen⟩, -⟩ := hBase k F hF
  have hSc : PadicSections.V.IsCharZeroOrAlgOverFinite k := Or.inr hFb
  have hlne : l ≠ 0 := (Fact.out : l.Prime).ne_zero
  have hl0 : (l : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p l]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : l.Prime)).1 h)
  have hfb' : ∀ x : k, ∃ n : ℕ, 1 ≤ n ∧ x ^ (p ^ n) = x := fun x => exists_pow_prime_pow_eq_self_of_isIntegral p x (hFb x)
  have hc : ∀ c : k, s.σ (algebraMap k F c) = algebraMap k F (c ^ (p ^ f)) := fun c => by
    rw [hOn c, hg c]
  have horb' : ∀ x : F, {y | ∃ m : ℕ, (⇑s.σ)^[m] x = y}.Finite := fun x => by
    obtain ⟨N, hN, hNx⟩ := horb x
    exact finite_orbit_of_ringEquiv_pow_fixes s.σ x N hN hNx
  obtain ⟨P, hmon, -, hRH, -, htl⟩ := hW1 p hp k F hfb' hF gen hgen f hf s hc horb'
  have hpic0 : ∀ (x : Pic k F) (r : ℕ), (l ^ r : ℕ) • x = 0 → x ∈ PadicSections.G.HR.pic0Set k F := by
    intro x r hx
    obtain ⟨x0, rfl⟩ := tors_range hDeg hF l hlne x r hx
    induction x0 using QuotientAddGroup.induction_on with
    | H D => exact ⟨D, rfl⟩
  refine ⟨P, ?_, fun α hα => ?_⟩
  · have hw := torsionBasis_rank_eq_two_mul_genus hDeg hCount hSc hF gen hgen hl0 T
    obtain ⟨w, b, hker, hrng⟩ := T
    change w = 2 * gen at hw
    subst hw
    exact charpoly_eq_map_of_charpoly_mod_pow _ s P hpic0 (fun c hc1 x M h1 h2 h3 h4 =>
      htl l c (Fact.out : l.Prime) (Ne.symm hpl) hc1 x M h1 h2 h3 h4)
  · have hP0 : P.map (Int.castRingHom ℂ) ≠ 0 := (hmon.map _).ne_zero
    have hmem : α ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [Polynomial.mem_roots hP0, Polynomial.IsRoot, Polynomial.eval_map, ← hα,
        Polynomial.aeval_def, algebraMap_int_eq]
    have := hRH α hmem
    rw [this]; push_cast; ring

end PadicSections.G.ArtinSchreierPicard
