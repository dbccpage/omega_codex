import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.PowerCongruentOne
import Gln.AnabelianGeometry.Foundations.LieTheory.LieLatticeGluing.InvolutionTrivial

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

section
variable {p : ℕ} [Fact p.Prime] {R R0 HH : Type} [CommRing R] [IsDomain R] [Algebra ℤ_[p] R]
    [TopologicalSpace R] [WRing p R] [CommRing R0] [IsDomain R0] [Algebra ℤ_[p] R0]
    [TopologicalSpace R0] [WRing p R0] [Group HH] [TopologicalSpace HH] [IsTopologicalGroup HH]
    [CompactSpace HH] {n : ℕ} {rh : HH →* Matrix.GeneralLinearGroup (Fin n) R}
    {pi : HH →* Matrix.GeneralLinearGroup (Fin 2) R0}

theorem lieLattice_snd_eq_zero_of_fst_eq_zero (hG : CompactGroupLogLieLattice)
    (hrh : ∀ i j, Continuous fun g => (rh g : Matrix (Fin n) (Fin n) R) i j)
    (hpi : ∀ i j, Continuous fun g => (pi g : Matrix (Fin 2) (Fin 2) R0) i j)
    (H : ¬ ∃ k ∈ ClosedCommutator HH, rh k = 1 ∧ ¬ IsScal (pi k)) :
    ∀ x ∈ LL p (CommutatorClosureImage rh pi), x.1 = 0 → x.2 = 0 := by
  haveI : Module.Free ℤ_[p] R := WRing.free
  haveI : Module.Finite ℤ_[p] R := WRing.fin
  haveI : Module.Free ℤ_[p] R0 := WRing.free
  haveI : Module.Finite ℤ_[p] R0 := WRing.fin
  haveI : IsModuleTopology ℤ_[p] (MatrixProdAlgebra n R R0) := isModuleTopology_matrixProdAlgebra
  obtain ⟨-, -, huniq, hzero, -, m0, hm0⟩ :=
    hG p (MatrixProdAlgebra n R R0) (CommutatorClosureImage rh pi) (isCompact_commutatorClosureImage rh pi hrh hpi)
  intro x hx h1
  obtain ⟨k, hk, hk2, hklg⟩ := hm0 x hx
  obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hk
  have e1 : IsPadicLog p (rh h : Matrix (Fin n) (Fin n) R) 0 := by
    have := isPadicLog_fst hklg
    simpa [representationPairHom_coe, h1] using this
  have hpd1 : IsDivisibleByPrimePow p 2 ((rh h : Matrix (Fin n) (Fin n) R) - 1) := by
    have := isDivisibleByPrimePow_fst hk2
    simpa [representationPairHom_coe] using this
  have hg' : (((rh h : Matrix (Fin n) (Fin n) R), (1 : Matrix (Fin 2) (Fin 2) R0)) :
      MatrixProdAlgebra n R R0) = 1 := by
    apply hzero _ (isDivisibleByPrimePow_prodMk hpd1 ⟨0, by simp⟩)
    exact isPadicLog_prod_mk e1 (isPadicLog_one (p := p) (0 : Matrix (Fin 2) (Fin 2) R0))
  have hr1 : rh h = 1 := Units.ext (congrArg Prod.fst hg')
  have hsc : IsScal (pi h) := by
    by_contra hns
    exact H ⟨h, hh, hr1, hns⟩
  obtain ⟨r, hrr⟩ := hsc
  have hdet := det_eq_one_of_mem_closedCommutator p pi hpi h hh
  rw [hrr] at hdet
  have hdet' : r * r = 1 := by
    have h2 : r = 1 ∨ r = -1 := by simpa [Matrix.det_fin_two, Matrix.scalar_apply] using hdet
    rcases h2 with h2 | h2 <;> simp [h2]
  have hpd2 : IsDivisibleByPrimePow p 2 ((pi h : Matrix (Fin 2) (Fin 2) R0) - 1) := by
    have := isDivisibleByPrimePow_snd hk2
    simpa [representationPairHom_coe] using this
  obtain ⟨s, hs⟩ := hpd2
  have h00 : r - 1 = ((p : ℤ_[p]) ^ 2) • s 0 0 := by
    have := congrFun (congrFun hs 0) 0
    rw [hrr] at this
    simpa [Matrix.scalar_apply] using this
  have hr : r = 1 := eq_one_of_mul_self_eq_one_of_sub_one_eq_sq_smul p r (s 0 0) hdet' h00
  have hpi1 : (pi h : Matrix (Fin 2) (Fin 2) R0) = 1 := by
    rw [hrr, hr]; simp
  have hphi : ((RepresentationPairHom rh pi h : (MatrixProdAlgebra n R R0)ˣ) : MatrixProdAlgebra n R R0) = 1 := by
    rw [representationPairHom_coe, hr1, hpi1]; rfl
  rw [hphi] at hklg
  have h3 := huniq 1 ⟨0, by simp⟩ _ _ hklg (isPadicLog_one (p := p) (0 : MatrixProdAlgebra n R R0))
  have hp0 : ((p : ℤ_[p]) ^ m0) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hx0 : x = 0 := (smul_eq_zero.1 h3).resolve_left hp0
  rw [hx0]; rfl

end

end Hzk
end G
end PadicSections
