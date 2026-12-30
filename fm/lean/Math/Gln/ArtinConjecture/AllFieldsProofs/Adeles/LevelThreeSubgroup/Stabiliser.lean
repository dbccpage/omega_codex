import Gln.ArtinConjecture.AllFieldsProofs.HomologicalAlgebra.FiniteDomination.Statements

set_option autoImplicit false

noncomputable section

open Matrix ArtinSoluble.L.Op.FiniteDomination ArtinSoluble.Z.K ArtinSoluble.Z.K.Ad

namespace ArtinAllFieldsLemmas.LevelThreeStabiliser

open ArtinAllFieldsProofs.Dim

theorem map_mem_levelThree (N : ℕ) (γ : GL (Fin N) ℤ) (hγ : γ ∈ Gamma3 N) :
    GeneralLinearGroup.map (algebraMap ℚ (Af ℚ))
      (GeneralLinearGroup.map (Int.castRingHom ℚ) γ) ∈ U3 N := by
  refine Subgroup.mem_map.mpr
    ⟨GeneralLinearGroup.map (Int.castRingHom (integralFiniteAdeles₈ ℚ)) γ, ?_, ?_⟩
  · rw [MonoidHom.mem_ker]
    apply Units.ext
    ext i j
    have hm : GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) γ = 1 := hγ
    have h1 : ((γ i j : ℤ) : ZMod 3) = (((1 : Matrix (Fin N) (Fin N) ℤ) i j : ℤ) : ZMod 3) := by
      have h2 : (GeneralLinearGroup.map (Int.castRingHom (ZMod 3)) γ) i j
          = (1 : GL (Fin N) (ZMod 3)) i j := by rw [hm]
      rcases eq_or_ne i j with h | h <;> simpa [Matrix.one_apply, h] using h2
    obtain ⟨c, hc⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h1.symm
    have hc' : (γ i j : ℤ) = (1 : Matrix (Fin N) (Fin N) ℤ) i j + 3 * c := by
      push_cast at hc
      linarith
    show (Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)})) (((γ i j : ℤ) : integralFiniteAdeles₈ ℚ)) = _
    have h3 : (Ideal.Quotient.mk (Ideal.span {(3 : integralFiniteAdeles₈ ℚ)})) 3 = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
    rw [hc']
    push_cast
    rw [map_add, map_mul, h3, zero_mul, add_zero]
    rcases eq_or_ne i j with h | h <;> simp [Matrix.one_apply, h]
  · apply Units.ext
    ext i j
    simp

end ArtinAllFieldsLemmas.LevelThreeStabiliser

theorem ArtinAllFieldsProofs.Dim.levelThreeFixesBasePoint_holds : ArtinAllFieldsProofs.Dim.LevelThreeFixesBasePoint := by
  unfold ArtinAllFieldsProofs.Dim.LevelThreeFixesBasePoint
  intro N γ hγ
  show QuotientGroup.mk _ = QuotientGroup.mk _
  rw [QuotientGroup.eq]
  simpa using inv_mem (ArtinAllFieldsLemmas.LevelThreeStabiliser.map_mem_levelThree N γ hγ)

end
