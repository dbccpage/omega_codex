import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.BranchPointCharacter.StabiliserCorrection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.CuspConjugation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroup.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.MarkingAndOrbits

namespace AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.CrossedProductTowers.GM Topology
open AbsoluteGrothendieck.WeakMarkings.U.W77.Tw (semidirectConjHom inl_semidirectConjHom₅ continuous_semidirectConjHom₆)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : Ctx p} {A : Arith X}

def padicIntMulRightHom (a : ℤ_[p]) : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] :=
  AddMonoidHom.toMultiplicative (AddMonoidHom.mulRight a)

theorem padicIntMulRightHom_cont (a : ℤ_[p]) : Continuous (padicIntMulRightHom a) :=
  continuous_ofAdd.comp ((continuous_id.mul continuous_const).comp continuous_toAdd)

theorem padicIntMulRightHom_apply (a b : ℤ_[p]) : padicIntMulRightHom a (Multiplicative.ofAdd b) = Multiplicative.ofAdd (b * a) := rfl

theorem exists_semidirectConjHom_eq_pow_unit {ν : X.F} (hν1 : ν ≠ 1) (hνc : ν ∈ Cusp X.x) :
    ∃ f : Multiplicative ℤ_[p] →* X.F, Continuous f ∧ f (Multiplicative.ofAdd 1) = ν ∧
      ∀ e : CrossedProductGroup A, semidirectConjHom e ν ∈ Cyc ν → semidirectConjHom e ν = f (Multiplicative.ofAdd ((A.u e.right : ℤ_[p]ˣ) : ℤ_[p])) := by
  obtain ⟨c, t, hct⟩ := hνc
  obtain ⟨E, hE, hE1, hEm⟩ := A.marked c
  obtain ⟨a, ha⟩ := exists_padicHom_eq_of_mem_procyclic E hE _ hE1 ((AbsoluteGrothendieck.CrossedProductTowers.CP.mem_cyc_conj_iff_conj_mem_cyc t (X.x c) ν).1 hct)
  have hν : ν = t * E (Multiplicative.ofAdd a) * t⁻¹ := by rw [ha]; group
  have hcj : ∀ r : X.F, Continuous (MulAut.conj r).toMonoidHom := fun r =>
    (continuous_const.mul continuous_id).mul continuous_const
  refine ⟨(MulAut.conj t).toMonoidHom.comp (E.comp (padicIntMulRightHom a)), (hcj t).comp (hE.comp (padicIntMulRightHom_cont a)), ?_,
    fun e he => ?_⟩
  · show t * E (Multiplicative.ofAdd (1 * a)) * t⁻¹ = ν
    rw [one_mul, ← hν]
  obtain ⟨r, hr⟩ := hEm e.right
  set u : ℤ_[p] := ((A.u e.right : ℤ_[p]ˣ) : ℤ_[p])
  have h1 : semidirectConjHom e (E (Multiplicative.ofAdd a)) =
      (e.left * r) * E (Multiplicative.ofAdd (a * u)) * (e.left * r)⁻¹ :=
    padicHom_eq_of_apply_one_eq ((semidirectConjHom e).comp E) ((MulAut.conj (e.left * r)).toMonoidHom.comp (E.comp (padicIntMulRightHom u)))
      ((continuous_semidirectConjHom₆ e).comp hE) ((hcj _).comp (hE.comp (padicIntMulRightHom_cont u))) (by
        show e.left * A.ρ1 e.right (E (Multiplicative.ofAdd 1)) * e.left⁻¹ =
          (e.left * r) * E (Multiplicative.ofAdd (1 * u)) * (e.left * r)⁻¹
        rw [hE1, hr, one_mul]; group) a
  have h2 : semidirectConjHom e ν = (semidirectConjHom e t * (e.left * r)) * E (Multiplicative.ofAdd (a * u)) *
      (semidirectConjHom e t * (e.left * r))⁻¹ := by
    rw [hν, map_mul, map_mul, map_inv, h1]; group
  have hm := padicHom_apply_mem_procyclic E hE _ hE1 (a * u)
  have hne : semidirectConjHom e ν ≠ 1 := fun h => hν1 (by
    have h3 := inl_semidirectConjHom₅ e ν
    rw [h, map_one, eq_comm, mul_inv_eq_one, mul_eq_left] at h3
    exact CrossedProductGroup.inl_injective (A := A) (h3.trans (map_one _).symm))
  generalize semidirectConjHom e t * (e.left * r) = w at h2
  have h4 := (AbsoluteGrothendieck.CrossedProductTowers.CP.cusp_eq_and_mem_cyc_of_mem_conj_cusp_groups p X.hyp.1.1 X.hyp.1.2.2.1 X.hyp.2.1 c c t w _ hne
    (procyclic_le_of_isClosed₂ (cyc_closed _) hct he) (by rw [h2]; exact cyc_conj_mem w hm)).2
  have h5 := mul_comm_of_mem_procyclic₄ _ hE _ hE1 h4 hm
  show semidirectConjHom e ν = t * E (Multiplicative.ofAdd (u * a)) * t⁻¹
  rw [h2, mul_comm u a]
  calc w * E (Multiplicative.ofAdd (a * u)) * w⁻¹
      = t * (t⁻¹ * w * E (Multiplicative.ofAdd (a * u))) * w⁻¹ := by group
    _ = _ := by rw [h5]; group

end
end AbsoluteGrothendieck.WeakMarkings.U.BranchPointCharacter
