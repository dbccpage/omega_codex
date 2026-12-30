import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyTwo.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Towers.RootsExistence
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part16

namespace ProPGrothendieck.CurveTowers.V
open ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck.L0 (Qb)
theorem hyperellipticLayerLemma_holds : HyperellipticLayerLemma := by
  intro p hp Y T a b sf fu σ cm c m hc
  replace cm : ∀ d a, σ (T.af d a) = T.af d (σ a) := fun d => DFunLike.congr_fun (cm d).eq
  have i := (algebraMap (Qb p) T.KK).injective
  choose f hf using A.P.exists_map_algebraMap_eq_algebraMap T (τ := σ) (s := 1) (by simpa using cm)
  choose f' hf' using A.P.exists_map_algebraMap_eq_algebraMap T (τ := σ.symm) (s := 1) fun d a => σ.symm_apply_eq.2 (by simp [cm])
  let g : Qb p ≃+* Qb p := ⟨⟨f, f', fun x => i (by rw [← hf', ← hf, σ.symm_apply_apply]), fun x => i (by rw [← hf, ← hf', σ.apply_symm_apply])⟩, fun x y => i (by simp [← hf]), fun x y => i (by simp [← hf])⟩
  obtain ⟨ζ, z⟩ := ProPGrothendieck.SenTheoryCharts.exists_compatible_primitiveRoots_prime_pow p
  obtain ⟨l, l', cl, cl', o⟩ := FinitelyGeneratedFields.et_ex_one sf
  have k := (h2_action_iff_forall_om_comp_eq_mul a b _ _).1 (SurfaceZariskiDensity.actsOnSecondHomologyBy_cyclotomicCharacter_of_Ov (Y := ⟨Y.Q, Y.g, a, b, Y.odd, Y.pro, sf⟩) ⟨RingHom.id _⟩ T fu z (σ := g) (τ := σ) (κ := 1) ⟨hf, cm, by simp⟩) l l' cl cl'
  rw [o, mul_one] at k
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨n, -, rfl⟩ := ((z m).1.map_of_injective i).eq_pow_of_pow_eq_one hc
  have s := cyclotomicCharacter.spec p (n := m) g (ζ m) (z m).1.pow_eq_one
  rw [show ((cyclotomicCharacter (Qb p) p g : ℤ_[p]ˣ) : ℤ_[p]) = 1 from k.symm.trans o, map_one, ZMod.val_one_eq_one_mod, ← pow_eq_pow_mod 1 (z m).1.pow_eq_one, pow_one] at s
  rw [map_pow, hf, show f _ = _ from s]
end ProPGrothendieck.CurveTowers.V
