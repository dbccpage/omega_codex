import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Pairing.CuspConjugacy
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspidalInertia.FilledGroup

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles Classical

theorem markedAutomorphismsLift_of_filtrationBrackets : FiltrationBracketsExactImage → HyperbolicSurfaceCuspLemma → MarkedAutomorphismsLift := by
  intro fj cu p _ g n P F _ _ _ _ _ _ A S σ u hσ hE h
  let ψ : F →ₜ* F := ⟨σ.toMonoidHom, hσ⟩
  let A1 : FilledCuspSurfaceGroup p g n P F := ⟨A.T, ψ.comp A.φ, A.hyp, σ.surjective.comp A.onto, Eq.trans (Set.ext fun q => σ.map_eq_one_iff) A.ker⟩
  obtain ⟨s, hs⟩ := exists_perm_isConj_cusp_generators cu S A.hyp σ u hE.1
  obtain ⟨t, t1, t2, ⟨q, hq, t3⟩, t4⟩ := pairingCuspConjugacy_key fj A1 A u s (fun i => (isConj_map_ofAdd_of_isConj_one A.φ.toMonoidHom A.φ.continuous _ _ (h (s i)) u).symm.trans
    ((hs i).trans (σ.toMonoidHom.map_isConj (h i)))) (by
      rintro rfl l m
      obtain ⟨v, hv⟩ := surfaceGroups_EO_holds p g 0 1 P F A.T S A.φ
      have k := (hv fun i => by
        rw [Subsingleton.elim i (Fin.last 0), show A.φ (A.T.c _ _) = 1 from map_lastCusp_eq_one A 1]
        exact subset_closure (one_mem _)).1
      rw [k l m (fun i => i.elim0) fun i => i.elim0, mul_left_comm, ← hE.2 l m (fun i => i.elim0) fun i => i.elim0]
      exact k (l.comp ψ) (m.comp ψ) (fun i => i.elim0) fun i => i.elim0)
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p g (n + 1) P A.T t t1
  let β : MulAut P := MulAut.conj q⁻¹ * τ.toMulEquiv
  have hβ : ∀ x, β x = q⁻¹ * t x * q⁻¹⁻¹ := fun x => congrArg (q⁻¹ * · * q⁻¹⁻¹) (hτ x)
  have bc : Continuous β := by rw [show (β : P → P) = _ from funext hβ]; fun_prop
  have b1 : β (A.c 1) = A.c u := by rw [hβ, show t (A.c 1) = _ from t3]; group
  refine ⟨β, bc, fun x => ?_, fun t => (map_ofAdd_eq_ofAdd_mul_of_map_one β.toMonoidHom bc _ _ (u : ℤ_[p]) b1 t :), exists_perm_isConj_cusp_generators cu A.T (by have := A.hyp; omega) β u fun i => ?_⟩
  · change A.φ (β x) = _
    rw [hβ, inv_inv, map_mul, map_mul, map_inv, show A.φ q = 1 from hq, inv_one, one_mul, mul_one, t2]; rfl
  · refine Fin.lastCases ⟨Fin.last n, ?_⟩ (fun i => ⟨_, (t4 i).trans (isConj_iff.2 ⟨_, (hβ _).symm⟩)⟩) i
    exact (show β _ = _ from b1) ▸ IsConj.refl _

theorem IF_of : FiltrationBracketsExactImage → TwoFibresIsomorphic := by
  intro fj p _ g n B F E B' P E' B'' P' E'' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ χ M r r' A A' h
  obtain ⟨t, t1, t2, ⟨q, hq, t3⟩, t4⟩ := pairingCuspConjugacy_key fj (FilledGroupOfAddedCusp A h) (FilledGroupOfAddedCusp A' h) 1 1 (fun i => (A'.old i).symm.trans (A.old i)) (by
    rintro rfl l m
    rw [Units.val_one, one_mul]
    exact (A.orientationCompat l m (fun i => i.elim0) fun i => i.elim0).trans (A'.orientationCompat l m (fun i => i.elim0) fun i => i.elim0).symm)
  obtain ⟨t', t1', -⟩ := pairingCuspConjugacy_key fj (FilledGroupOfAddedCusp A' h) (FilledGroupOfAddedCusp A h) 1 1 (fun i => (A.old i).symm.trans (A'.old i)) (by
    rintro rfl l m
    rw [Units.val_one, one_mul]
    exact (A'.orientationCompat l m (fun i => i.elim0) fun i => i.elim0).trans (A.orientationCompat l m (fun i => i.elim0) fun i => i.elim0).symm)
  obtain ⟨τ, hτ⟩ := surfaceGroupHopfian_holds p g (n + 1) P A.N.S (t'.comp t) (t1'.comp t1)
  let α := MulEquiv.ofBijective t.toMonoidHom ⟨fun x y e => τ.injective ((hτ x).trans ((congrArg t' e).trans (hτ y).symm)), t1⟩
  refine ⟨⟨α, t.continuous, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := α.toEquiv) t.continuous⟩, t2, fun i => ?_, ⟨q, hq, t3⟩, fun e he => ?_⟩
  · exact Fin.lastCases (isConj_iff.2 ⟨q, t3.symm⟩) t4 i
  · obtain ⟨x, rfl⟩ := (A.N.ex e).1 he
    refine ⟨A'.N.j (t x), Mx_proj_comp_j _ _, by rw [A'.fj, A.fj]; exact congrArg M.j (t2 x), fun y s hs => ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul] at hs
    rw [← A.N.inj hs]
    change _ * A'.N.j (t _) * _ = A'.N.j (t _)
    simp only [map_mul, map_inv]
end ProPGrothendieck.CuspidalExtension
