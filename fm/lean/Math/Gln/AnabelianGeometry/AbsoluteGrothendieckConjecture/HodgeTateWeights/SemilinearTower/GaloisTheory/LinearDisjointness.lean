import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.LinearDisjointness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.Residues.ConstantExtensionTraces

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.ResiduesAndForms.C.Res Polynomial
noncomputable section
variable {k k' F Ω : Type} [Field k] [Field k'] [CharZero k] [CharZero k'] [Algebra k k'] [IsAlgClosed k]
  [Field F] [Algebra (RatFunc k) F] [FiniteDimensional (RatFunc k) F] [Field Ω]

theorem exists_basis_independent_over_constExt₂ (i : F →+* Ω) (j : RatFunc k' →+* Ω)
    (hcomp : j.comp (constExt k k') = i.comp (algebraMap (RatFunc k) F)) :
    ∃ (n : ℕ) (b : Module.Basis (Fin n) (RatFunc k) F), ∀ r : Fin n → RatFunc k',
      ∑ l, j (r l) * i (b l) = 0 → ∀ l, r l = 0 := by
  let _ : Algebra (RatFunc k') Ω := j.toAlgebra
  let pb := Field.powerBasisOfFiniteOfSeparable (RatFunc k) F
  have hαint : IsIntegral (RatFunc k) pb.gen := IsIntegral.of_finite _ _
  have hcomp' : (algebraMap (RatFunc k') Ω).comp (constExt k k') = i.comp (algebraMap (RatFunc k) F) := hcomp
  have hroot : aeval (i pb.gen) ((minpoly (RatFunc k) pb.gen).map (constExt k k')) = 0 := by
    rw [aeval_def, eval₂_map, hcomp', ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hβint : IsIntegral (RatFunc k') (i pb.gen) := ⟨_, (minpoly.monic hαint).map _, hroot⟩
  have hdvd := minpoly.dvd (RatFunc k') (i pb.gen) hroot
  let _ : Algebra (RatFunc k) (RatFunc k') := (constExt k k').toAlgebra
  have hcoef : ∀ l, (minpoly (RatFunc k') (i pb.gen)).coeff l ∈ Set.range (constExt k k') := by
    intro l
    obtain ⟨P, hP, hPc⟩ := isIntegral_coeff_of_dvd (minpoly (RatFunc k) pb.gen)
      (minpoly (RatFunc k') (i pb.gen)) (minpoly.monic hαint) (minpoly.monic hβint) hdvd l
    exact disj_ratfunc _ ⟨P, hP, hPc⟩
  obtain ⟨g₀, hg₀map, hg₀deg, hg₀monic⟩ :=
    lifts_and_degree_eq_and_monic ((lifts_iff_coeff_lifts _).mpr hcoef) (minpoly.monic hβint)
  have hg₀α : aeval pb.gen g₀ = 0 := by
    apply i.injective
    rw [map_zero, aeval_def, hom_eval₂, ← hcomp', ← eval₂_map, hg₀map, ← aeval_def, minpoly.aeval]
  have hle : pb.dim ≤ (minpoly (RatFunc k') (i pb.gen)).natDegree := by
    have h1 := natDegree_le_of_dvd (minpoly.dvd _ _ hg₀α) hg₀monic.ne_zero
    rw [natDegree_eq_of_degree_eq hg₀deg, pb.natDegree_minpoly] at h1
    exact h1
  have hli : LinearIndependent (RatFunc k') (fun l : Fin pb.dim => i pb.gen ^ (l : ℕ)) :=
    (linearIndependent_pow (K := RatFunc k') (i pb.gen)).comp (Fin.castLE hle) (Fin.castLE_injective hle)
  refine ⟨pb.dim, pb.basis, fun r hr => Fintype.linearIndependent_iff.mp hli r ?_⟩
  rw [← hr]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pb.basis_eq_pow, map_pow, Algebra.smul_def]
  rfl

theorem eq_zero_of_constants_linearIndependent (i : F →+* Ω) (j : RatFunc k' →+* Ω)
    (hcomp : j.comp (constExt k k') = i.comp (algebraMap (RatFunc k) F)) {m : ℕ} (c : Fin m → k')
    (hc : LinearIndependent k c) (f : Fin m → F)
    (h : ∑ a, j (algebraMap k' (RatFunc k') (c a)) * i (f a) = 0) (a : Fin m) : f a = 0 := by
  obtain ⟨n, b, hb⟩ := exists_basis_independent_over_constExt₂ i j hcomp
  have e : ∀ r, j (constExt k k' r) = i (algebraMap (RatFunc k) F r) := fun r => RingHom.congr_fun hcomp r
  have h1 := hb (fun l => ∑ a, algebraMap k' (RatFunc k') (c a) * constExt k k' (b.repr (f a) l)) (by
    rw [← h]
    simp only [map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [← b.sum_repr (f a)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, e, Algebra.smul_def, map_mul, mul_assoc])
  refine b.repr.map_eq_zero_iff.mp (Finsupp.ext fun l => ?_)
  exact indep_ratFunc c hc (fun a => b.repr (f a) l) (h1 l) a

variable [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem constants_eq_zero_of_linearIndependent (i : F →+* Ω) (j : RatFunc k' →+* Ω)
    (hcomp : j.comp (constExt k k') = i.comp (algebraMap (RatFunc k) F)) {m : ℕ} (a : Fin m → k') (g : Fin m → F)
    (hg : LinearIndependent k g) (h : ∑ l, j (algebraMap k' (RatFunc k') (a l)) * i (g l) = 0) : a = 0 := by
  let W : Submodule k k' := Submodule.span k (Set.range a)
  have : FiniteDimensional k W := FiniteDimensional.span_of_finite k (Set.finite_range a)
  let b := Module.finBasis k W
  have hW : ∀ l, a l ∈ W := fun l => Submodule.subset_span ⟨l, rfl⟩
  have ha : ∀ l, a l = ∑ s, algebraMap k k' (b.repr ⟨a l, hW l⟩ s) * (b s : k') := fun l => by
    have := congrArg Subtype.val (b.sum_repr ⟨a l, hW l⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
    exact this.symm
  have e : ∀ c : k, j (algebraMap k' (RatFunc k') (algebraMap k k' c)) = i (algebraMap k F c) := fun c => by
    rw [← ext_constExt_C, IsScalarTower.algebraMap_apply k (RatFunc k) F]
    exact RingHom.congr_fun hcomp _
  have h1 := eq_zero_of_constants_linearIndependent i j hcomp (fun s => (b s : k')) (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W))
    (fun s => ∑ l, b.repr ⟨a l, hW l⟩ s • g l) (by
      rw [← h]
      simp only [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      conv_rhs => rw [ha l]
      rw [map_sum, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, map_mul, e, Algebra.smul_def, map_mul]
      ring)
  funext l
  rw [ha l]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [Fintype.linearIndependent_iff.mp hg _ (h1 s) l, map_zero, zero_mul]

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
