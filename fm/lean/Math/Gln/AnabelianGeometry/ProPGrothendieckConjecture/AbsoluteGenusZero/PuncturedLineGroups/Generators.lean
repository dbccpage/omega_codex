import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CurveGroupSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.CountRootOfUnity
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsOfUnity

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Polynomial
open ProPGrothendieck.MeasureValuedCocycles (cy)
theorem exists_not_isOfFinOrder_cyclotomic_of_irreducible (p : ℕ) [hp : Fact p.Prime] (F k κ : Type) [Field F] [CharZero F] [Field k] [Field κ] [Algebra k κ] [IsAlgClosure k κ] [Algebra F k] [FiniteDimensional F k]
    [Algebra F (PadicAlgCl p)] (ir : ∀ m, Irreducible (cyclotomic (p ^ (m + 1)) F)) : Nonempty (κ →+* PadicAlgCl p) ∧ ∃ σ, ¬ IsOfFinOrder (cy p k κ σ) := by
  let _ : Algebra F κ := ((algebraMap k κ).comp (algebraMap F k)).toAlgebra
  have : IsScalarTower F k κ := .of_algebraMap_eq fun _ => rfl
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap F κ).injective
  have : IsAlgClosed κ := IsAlgClosure.isAlgClosed k
  have : Algebra.IsAlgebraic F κ := Algebra.IsAlgebraic.trans F k κ
  have : IsAlgClosure F κ := ⟨inferInstance, inferInstance⟩
  refine ⟨⟨(IsAlgClosed.lift : κ →ₐ[F] PadicAlgCl p).toRingHom⟩, ?_⟩
  obtain ⟨g, hg⟩ := SenTheoryCharts.exists_algEquiv_forall_of_forall_le (F := F) (E := κ) (fun m x y => x ^ p ^ m = 1 ∧ y = x ^ (1 + p)) fun m => by
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (p ^ (m + 1))
    have pr := hζ.pow_of_coprime (1 + p) (Nat.Coprime.pow_right _ (by simp))
    obtain ⟨s, hs⟩ := IsConjRoot.exists_algEquiv (K := F) ((pr.minpoly_eq_cyclotomic_of_irreducible (ir m)).symm.trans (hζ.minpoly_eq_cyclotomic_of_irreducible (ir m)))
    refine ⟨s, ?_⟩
    rintro j hj x _ ⟨h, rfl⟩
    obtain ⟨c, e⟩ := pow_dvd_pow p (hj.trans m.le_succ)
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (ξ := x) (by rw [e, pow_mul, h, one_pow])
    rw [map_pow, hs, pow_right_comm]
  have hn : ∀ n m (x : κ), x ^ p ^ m = 1 → (g ^ n) x = x ^ (1 + p) ^ n := fun n m x h => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', AlgEquiv.mul_apply, ih, map_pow, hg m x _ ⟨h, rfl⟩, ← pow_mul, ← pow_succ']
  obtain ⟨a, b, hab, he⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ => (g ^ n).toAlgHom.comp (IsScalarTower.toAlgHom F k κ)) (fun _ => Set.mem_univ _) Set.finite_univ
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
  have hfix : ∀ x, (g ^ (c + 1)) (algebraMap k κ x) = algebraMap k κ x := fun x => by
    have := DFunLike.congr_fun he x
    rw [add_assoc, pow_add] at this
    exact ((g ^ a).injective this).symm
  refine ⟨AlgEquiv.ofRingEquiv (f := (g ^ (c + 1)).toRingEquiv) hfix, fun h => ?_⟩
  obtain ⟨n, n0, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (show IsOfFinOrder (cy p F κ (g ^ (c + 1))) from h)
  rw [← map_pow, ← pow_mul] at e
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + p) ^ ((c + 1) * n) := ⟨_, rfl⟩
  have N1 : 1 < N := hN ▸ Nat.one_lt_pow (by positivity) (by have := hp.out.pos; omega)
  have Np := Nat.lt_pow_self (n := N) hp.out.one_lt
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot κ (p ^ N)
  have h2 := cyclotomicCharacter.spec p (n := N) (MulSemiringAction.toRingAut (κ ≃ₐ[F] κ) κ (g ^ ((c + 1) * n))) ζ hζ.pow_eq_one
  have : Fact (1 < p ^ N) := ⟨N1.trans Np⟩
  rw [show cyclotomicCharacter κ p _ = 1 from e, Units.val_one, map_one, ZMod.val_one] at h2
  exact N1.ne' (hζ.pow_inj Np this.out (((hn _ N ζ hζ.pow_eq_one).trans (congrArg _ hN.symm)).symm.trans h2))
theorem puncturedLineGenerator_holds : PuncturedLineGeneratorStatement := by
  rintro p hp k κ _ _ _ _ (h | ⟨_, h⟩)
  · exact exists_not_isOfFinOrder_cyclotomic_of_irreducible p ℚ k κ fun m => cyclotomic.irreducible_rat (pow_pos hp.out.pos _)
  · exact exists_not_isOfFinOrder_cyclotomic_of_irreducible p ℚ_[p] k κ fun m => N.s1_irr p m
end ProPGrothendieck.AbsoluteGenusZero
