import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.Part01
import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.NilpotentElements
import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.ProjectionImage

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem groupLieImplicationFinite_holds : GroupLieImplicationFinite := by
  intro hG hL
  intro p _ R R0 _ _ _ _ _ _ _ _ _ _ HH _ _ _ _ _ n rh pi hrh hpi hsurj K' hK' hS1 hS2
  by_contra H
  haveI : Module.Free ℤ_[p] R := WRing.free
  haveI : Module.Finite ℤ_[p] R := WRing.fin
  haveI : Module.Free ℤ_[p] R0 := WRing.free
  haveI : Module.Finite ℤ_[p] R0 := WRing.fin
  haveI : IsModuleTopology ℤ_[p] (MatrixProdAlgebra n R R0) := isModuleTopology_matrixProdAlgebra
  obtain ⟨⟨h0, hadd, hsm⟩, hnorm, -, -, -, -⟩ :=
    hG p (MatrixProdAlgebra n R R0) (CommutatorClosureImage rh pi) (isCompact_commutatorClosureImage rh pi hrh hpi)
  have hZ := lieLattice_snd_eq_zero_of_fst_eq_zero (p := p) hG hrh hpi H
  letI := FractionRingPadicAlgebra p R
  letI := FractionRingPadicAlgebra p R0
  haveI := isScalarTower_padic_fractionRing p R
  haveI := isScalarTower_padic_fractionRing p R0
  haveI := finite_padic_fractionRing p R
  let D : PadicLieLatticePair p (FractionRing R) (FractionRing R0) (MatrixProdAlgebra n R R0) n :=
    { L := LL p (CommutatorClosureImage rh pi)
      zero := h0
      add := fun x hx y hy => (hadd x hx y hy).1
      lie := fun x hx y hy => (hadd x hx y hy).2
      smul := hsm
      f1 := (algebraMap R (FractionRing R)).mapMatrix.comp (RingHom.fst _ _)
      f2 := (algebraMap R0 (FractionRing R0)).mapMatrix.comp (RingHom.snd _ _)
      h1 := fun c x => mapMatrix_fractionRing_smul c x.1
      h2 := fun c x => mapMatrix_fractionRing_smul c x.2
      inj := fun x hx hx0 => by
        have h1 : x.1 = 0 := by
          ext i j
          have := congrFun (congrFun hx0 i) j
          exact IsFractionRing.injective R (FractionRing R) (this.trans (map_zero _).symm)
        have h2 := hZ x hx h1
        show (algebraMap R0 (FractionRing R0)).mapMatrix x.2 = 0
        rw [h2, map_zero] }
  have he12 : ∃ X : PadicLieLatticeSpan D, LieSpanProjection D X = !![0, 1; 0, 0] := by
    obtain ⟨x, hx, N, hN, hx2⟩ := exists_mem_lieLattice_snd_upper_nilpotent (p := p) hG hrh hpi hsurj
    refine exists_lieSpanProjection_eq_of_nsmul D hx N hN _ ?_
    show (algebraMap R0 (FractionRing R0)).mapMatrix x.2 = _
    rw [hx2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he21 : ∃ X : PadicLieLatticeSpan D, LieSpanProjection D X = !![0, 0; 1, 0] := by
    obtain ⟨x, hx, N, hN, hx2⟩ := exists_mem_lieLattice_snd_lower_nilpotent (p := p) hG hrh hpi hsurj
    refine exists_lieSpanProjection_eq_of_nsmul D hx N hN _ ?_
    show (algebraMap R0 (FractionRing R0)).mapMatrix x.2 = _
    rw [hx2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  let K'' : Set (Matrix.GeneralLinearGroup (Fin n) (FractionRing R)) :=
    {u | ∃ k ∈ K', u = Matrix.GeneralLinearGroup.map (algebraMap R (FractionRing R)) (rh k)}
  have hN : (ClosedCommutator HH).Normal := Subgroup.is_normal_topologicalClosure _
  have hconj : ∀ k ∈ K'', ∀ X : PadicLieLatticeSpan D,
      ∃ hX : (k : Matrix (Fin n) (Fin n) (FractionRing R)) * X *
        (↑k⁻¹ : Matrix (Fin n) (Fin n) (FractionRing R)) ∈ PadicLieLatticeSpan D,
      LieSpanProjection D ⟨_, hX⟩ = LieSpanProjection D X := by
    rintro k ⟨k0, hk0, rfl⟩
    apply lieSpanProjection_conj D
    intro x hx
    have hu : ∀ g ∈ CommutatorClosureImage rh pi, RepresentationPairHom rh pi k0 * g * (RepresentationPairHom rh pi k0)⁻¹ ∈
        CommutatorClosureImage rh pi := by
      intro g hg
      obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hg
      exact Subgroup.mem_map.2 ⟨k0 * h * k0⁻¹, hN.conj_mem h hh k0, by simp [map_mul, map_inv]⟩
    refine ⟨_, hnorm _ hu x hx, ?_, ?_⟩
    · show (algebraMap R (FractionRing R)).mapMatrix (((RepresentationPairHom rh pi k0 : (MatrixProdAlgebra n R R0)ˣ) :
          MatrixProdAlgebra n R R0) * x * (↑(RepresentationPairHom rh pi k0)⁻¹ : MatrixProdAlgebra n R R0)).1 = _
      rw [← map_inv, representationPairHom_coe, representationPairHom_coe, Prod.fst_mul, Prod.fst_mul, map_mul, map_mul,
        map_inv]
      rfl
    · show (algebraMap R0 (FractionRing R0)).mapMatrix (((RepresentationPairHom rh pi k0 : (MatrixProdAlgebra n R R0)ˣ) :
          MatrixProdAlgebra n R R0) * x * (↑(RepresentationPairHom rh pi k0)⁻¹ : MatrixProdAlgebra n R R0)).2 =
        (algebraMap R0 (FractionRing R0)).mapMatrix x.2
      rw [← map_inv, representationPairHom_coe, representationPairHom_coe, Prod.snd_mul, Prod.snd_mul]
      simp only [map_inv, hK' k0 hk0, inv_one, Units.val_one, one_mul, mul_one]
  have hS1' : ∀ Z : Submodule (FractionRing R) (Fin n → FractionRing R),
      (∀ k ∈ K'', ∀ z ∈ Z, (k : Matrix (Fin n) (Fin n) (FractionRing R)).mulVec z ∈ Z) →
      ∃ Z' : Submodule (FractionRing R) (Fin n → FractionRing R), IsCompl Z Z' ∧
        ∀ X : PadicLieLatticeSpan D, ∀ z ∈ Z', (X : Matrix (Fin n) (Fin n) (FractionRing R)).mulVec z ∈ Z' := by
    intro Z hZs
    obtain ⟨Z', hc, hst⟩ := hS1 Z (fun k hk z hz => hZs _ ⟨k, hk, rfl⟩ z hz)
    exact ⟨Z', hc, padicLieLatticeSpan_mulVec_mem D Z' (fun x hx z hz => mulVec_mem_of_stableBy hx Z' hst z hz)⟩
  have hS2' : ∀ c : Matrix (Fin n) (Fin n) (FractionRing R),
      (∀ k ∈ K'', c * (k : Matrix (Fin n) (Fin n) (FractionRing R)) =
        (k : Matrix (Fin n) (Fin n) (FractionRing R)) * c) →
      ∀ X : PadicLieLatticeSpan D, c * (X : Matrix (Fin n) (Fin n) (FractionRing R)) =
        (X : Matrix (Fin n) (Fin n) (FractionRing R)) * c := by
    intro c hc
    exact commute_padicLieLatticeSpan D c (fun x hx => commute_mapMatrix_of_commute hx c (hS2 c (fun k hk => hc _ ⟨k, hk, rfl⟩)))
  exact hL p (FractionRing R) (FractionRing R0) n (PadicLieLatticeSpan D) (LieSpanProjection D) he12 he21 K''
    hconj hS1' hS2'

end Hzk
end G
end PadicSections
