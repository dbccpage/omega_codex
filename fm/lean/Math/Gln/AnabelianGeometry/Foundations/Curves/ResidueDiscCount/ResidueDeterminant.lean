import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResidueDiscCount.ProductDeterminant
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem exists_det_mul_prod_eq_prod_residue_norms {κ : Type} [Field κ] {ι : Type} [Fintype ι] {Lf : ι → Type} [∀ i, Field (Lf i)]
    [∀ i, Algebra κ (Lf i)] (sv : ∀ i, Lf i) (hs : ∀ i, Transcendental κ (sv i))
    [∀ i, FiniteDimensional κ⟮sv i⟯ (Lf i)] {N : ℕ} (ev : Fin N → ∀ i, Lf i)
    (hind : ∀ p : Fin N → Polynomial κ, (∀ i, ∑ s, aeval (sv i) (p s) * ev s i = 0) → p = 0)
    (hN : ∑ i, Module.finrank κ⟮sv i⟯ (Lf i) = N) (av : ∀ i, Lf i) (Pb : Matrix (Fin N) (Fin N) (Polynomial κ))
    (hP : ∀ s i, av i * ev s i = ∑ s', aeval (sv i) (Pb s s') * ev s' i) :
    ∃ gi hi : ι → Polynomial κ, (∀ i, hi i ≠ 0 ∧
      algebraMap κ⟮sv i⟯ (Lf i) (Algebra.norm κ⟮sv i⟯ (av i)) * aeval (sv i) (hi i) = aeval (sv i) (gi i)) ∧
      Pb.det * ∏ i, hi i = ∏ i, gi i := by
  letI alg : ∀ i, Algebra (RatFunc κ) (Lf i) := fun i =>
    ((algebraMap κ⟮sv i⟯ (Lf i)).comp (RatFuncEquivAdjoinSimple (hs i)).toRingEquiv.toRingHom).toAlgebra
  letI algP : ∀ i, Algebra (Polynomial κ) (Lf i) := fun i =>
    ((algebraMap (RatFunc κ) (Lf i)).comp (algebraMap (Polynomial κ) (RatFunc κ))).toAlgebra
  haveI : ∀ i, IsScalarTower (Polynomial κ) (RatFunc κ) (Lf i) := fun i =>
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hmap : ∀ i p, algebraMap (Polynomial κ) (Lf i) p = aeval (sv i) p := by
    intro i p
    change algebraMap κ⟮sv i⟯ (Lf i) (RatFuncToAdjoinSimple (hs i) (algebraMap (Polynomial κ) (RatFunc κ) p)) = _
    rw [ratFuncToAdjoinSimple_algebraMap, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have hli0 : LinearIndependent (Polynomial κ) ev := by
    rw [Fintype.linearIndependent_iff]
    intro p hp
    have := hind p (fun i => by
      have h := congrFun hp i
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at h
      simp only [Algebra.smul_def, hmap] at h
      exact h)
    exact fun s => congrFun this s
  have hli : LinearIndependent (RatFunc κ) ev := (LinearIndependent.iff_fractionRing (Polynomial κ) (RatFunc κ)).1 hli0
  have hfr : ∀ i, Module.finrank (RatFunc κ) (Lf i) = Module.finrank κ⟮sv i⟯ (Lf i) := fun i =>
    Algebra.finrank_eq_of_equiv_equiv (RatFuncEquivAdjoinSimple (hs i)).toRingEquiv (RingEquiv.refl (Lf i)) rfl
  haveI : ∀ i, FiniteDimensional (RatFunc κ) (Lf i) := fun i =>
    Module.finite_of_finrank_pos (by rw [hfr]; exact Module.finrank_pos)
  have hdim : Module.finrank (RatFunc κ) (∀ i, Lf i) = Fintype.card (Fin N) := by
    rw [Module.finrank_pi_fintype, Fintype.card_fin, ← hN]
    exact Finset.sum_congr rfl fun i _ => hfr i
  let B := basisOfLinearIndependentOfCardEqFinrank' (K := RatFunc κ) ev hli hdim.symm
  let f : (∀ i, Lf i) →ₗ[RatFunc κ] (∀ i, Lf i) :=
    LinearMap.pi fun i => (Algebra.lmul (RatFunc κ) (Lf i) (av i)).comp (LinearMap.proj i)
  have hfe : ∀ s, f (ev s) = ∑ s', algebraMap (Polynomial κ) (RatFunc κ) (Pb s s') • ev s' := by
    intro s; funext i
    simp only [f, LinearMap.pi_apply, LinearMap.coe_comp, Function.comp_apply, LinearMap.coe_proj,
      Function.eval, Finset.sum_apply, Pi.smul_apply]
    change av i * ev s i = _
    rw [hP s i]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [algebraMap_smul, Algebra.smul_def, hmap]
  have hmat : LinearMap.toMatrix B B f = (Pb.map (algebraMap (Polynomial κ) (RatFunc κ))).transpose := by
    ext s' s
    rw [LinearMap.toMatrix_apply, coe_basisOfLinearIndependentOfCardEqFinrank', hfe, Matrix.transpose_apply,
      Matrix.map_apply]
    have e1 : (∑ s'', algebraMap (Polynomial κ) (RatFunc κ) (Pb s s'') • ev s'') =
        ∑ s'', algebraMap (Polynomial κ) (RatFunc κ) (Pb s s'') • B s'' := by simp [B]
    rw [e1, B.repr_sum_self]
  have hdet1 : LinearMap.det f = algebraMap (Polynomial κ) (RatFunc κ) Pb.det := by
    rw [← LinearMap.det_toMatrix B, hmat, Matrix.det_transpose, RingHom.map_det]; rfl
  have hdet2 : LinearMap.det f = ∏ i, Algebra.norm (RatFunc κ) (av i) :=
    det_pi_comp_proj_eq_prod ι Lf (fun i => Algebra.lmul (RatFunc κ) (Lf i) (av i))
  have hν : ∀ i, RatFuncEquivAdjoinSimple (hs i) (Algebra.norm (RatFunc κ) (av i)) = Algebra.norm κ⟮sv i⟯ (av i) := fun i =>
    Algebra.norm_eq_of_ringEquiv (RatFuncEquivAdjoinSimple (hs i)).toRingEquiv rfl (av i)
  have hnd : ∀ i, Algebra.norm (RatFunc κ) (av i) *
      algebraMap (Polynomial κ) (RatFunc κ) (Algebra.norm (RatFunc κ) (av i)).denom =
      algebraMap (Polynomial κ) (RatFunc κ) (Algebra.norm (RatFunc κ) (av i)).num := by
    intro i
    have h := RatFunc.num_div_denom (Algebra.norm (RatFunc κ) (av i))
    rw [div_eq_iff (by simpa using RatFunc.denom_ne_zero (Algebra.norm (RatFunc κ) (av i)))] at h
    exact h.symm
  refine ⟨fun i => (Algebra.norm (RatFunc κ) (av i)).num, fun i => (Algebra.norm (RatFunc κ) (av i)).denom,
    fun i => ⟨RatFunc.denom_ne_zero _, ?_⟩, ?_⟩
  · rw [← hν i, ← hmap, ← hmap]
    change algebraMap (RatFunc κ) (Lf i) (Algebra.norm (RatFunc κ) (av i)) *
      algebraMap (RatFunc κ) (Lf i) (algebraMap _ _ (Algebra.norm (RatFunc κ) (av i)).denom) =
      algebraMap (RatFunc κ) (Lf i) (algebraMap _ _ (Algebra.norm (RatFunc κ) (av i)).num)
    rw [← map_mul, hnd i]
  · apply IsFractionRing.injective (Polynomial κ) (RatFunc κ)
    rw [map_mul, map_prod, map_prod, ← hdet1, hdet2, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hnd i

end PadicSections.G.LocalCurveModels
