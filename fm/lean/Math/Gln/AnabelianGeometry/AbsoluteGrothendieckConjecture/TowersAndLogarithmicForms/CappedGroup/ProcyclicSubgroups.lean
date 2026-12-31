import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.FillingCusps

namespace AbsoluteGrothendieck.CrossedProductTowers.GM
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem procyclic_le_of_isClosed₂ {x : F} {W : Subgroup F} (hW : IsClosed (W : Set F)) (hx : x ∈ W) : Cyc x ≤ W :=
  Subgroup.topologicalClosure_minimal _ ((Subgroup.zpowers_le).2 hx) hW

theorem mem_procyclic_self₃ (x : F) : x ∈ Cyc x :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem cyc_closed (x : F) : IsClosed (Cyc x : Set F) :=
  Subgroup.isClosed_topologicalClosure _

theorem mem_closure_zpowers_of_mem_procyclic {x z : F} (hz : z ∈ Cyc x) : z ∈ closure ((Subgroup.zpowers x : Subgroup F) : Set F) := by
  have : z ∈ ((Subgroup.zpowers x).topologicalClosure : Set F) := hz
  rwa [Subgroup.topologicalClosure_coe] at this

theorem padicHom_apply_mem_procyclic (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (x : F)
    (h1 : e (Multiplicative.ofAdd 1) = x) (z : ℤ_[p]) : e (Multiplicative.ofAdd z) ∈ Cyc x :=
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.quo_e_mem e he (Cyc x) (cyc_closed x) (by rw [h1]; exact mem_procyclic_self₃ x) z

theorem exists_padicHom_eq_of_mem_procyclic [T2Space F] (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (x : F)
    (h1 : e (Multiplicative.ofAdd 1) = x) {z : F} (hz : z ∈ Cyc x) :
    ∃ a : ℤ_[p], e (Multiplicative.ofAdd a) = z := by
  have hc : IsClosed (Set.range fun a : ℤ_[p] => e (Multiplicative.ofAdd a)) :=
    (isCompact_range (he.comp continuous_ofAdd)).isClosed
  have hsub : ((Subgroup.zpowers x : Subgroup F) : Set F) ⊆ Set.range fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(k : ℤ_[p]), ?_⟩
    show e (Multiplicative.ofAdd (k : ℤ_[p])) = x ^ k
    have : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
      rw [← ofAdd_zsmul, zsmul_one]
    rw [this, map_zpow, h1]
  have := closure_minimal hsub hc
  exact this (mem_closure_zpowers_of_mem_procyclic hz)

theorem padicHom_eq_of_apply_one_eq [T2Space F] (e e' : Multiplicative ℤ_[p] →* F) (he : Continuous e) (he' : Continuous e')
    (h1 : e (Multiplicative.ofAdd 1) = e' (Multiplicative.ofAdd 1)) (z : ℤ_[p]) :
    e (Multiplicative.ofAdd z) = e' (Multiplicative.ofAdd z) := by
  refine PadicInt.denseRange_natCast.induction_on (p := fun z => e (Multiplicative.ofAdd z) = e' (Multiplicative.ofAdd z)) z
    (isClosed_eq (he.comp continuous_ofAdd) (he'.comp continuous_ofAdd)) fun k => ?_
  have : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
    rw [← ofAdd_nsmul, nsmul_one]
  rw [this, map_pow, map_pow, h1]

theorem cyc_conj_mem {x z : F} (t : F) (hz : z ∈ Cyc x) : t * z * t⁻¹ ∈ Cyc (t * x * t⁻¹) := by
  let φ : F →* F := (MulAut.conj t).toMonoidHom
  have hφ : Continuous φ := (continuous_const.mul continuous_id).mul continuous_const
  have h := map_mem_closure hφ (s := ((Subgroup.zpowers x : Subgroup F) : Set F))
    (t := ((Subgroup.zpowers (t * x * t⁻¹) : Subgroup F) : Set F)) (mem_closure_zpowers_of_mem_procyclic hz) ?_
  · show t * z * t⁻¹ ∈ ((Subgroup.zpowers (t * x * t⁻¹)).topologicalClosure : Set F)
    rw [Subgroup.topologicalClosure_coe]
    simpa [φ, MulAut.conj_apply] using h
  · rintro _ ⟨k, rfl⟩
    refine ⟨k, ?_⟩
    simp [φ, MulAut.conj_apply, conj_zpow]

theorem procyclic_conj_eq_map (x t : F) : Cyc (t * x * t⁻¹) = (Cyc x).map (MulAut.conj t).toMonoidHom := by
  apply le_antisymm
  · intro z hz
    refine ⟨t⁻¹ * z * t⁻¹⁻¹, ?_, by simp [MulAut.conj_apply, mul_assoc]⟩
    have := cyc_conj_mem t⁻¹ hz
    simpa [mul_assoc] using this
  · rintro _ ⟨z, hz, rfl⟩
    exact cyc_conj_mem t hz

theorem mul_comm_of_mem_procyclic₄ [T2Space F] (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (x : F)
    (h1 : e (Multiplicative.ofAdd 1) = x) {z z' : F} (hz : z ∈ Cyc x) (hz' : z' ∈ Cyc x) :
    z * z' = z' * z := by
  obtain ⟨a, rfl⟩ := exists_padicHom_eq_of_mem_procyclic e he x h1 hz
  obtain ⟨b, rfl⟩ := exists_padicHom_eq_of_mem_procyclic e he x h1 hz'
  calc e (Multiplicative.ofAdd a) * e (Multiplicative.ofAdd b)
      = e (Multiplicative.ofAdd a * Multiplicative.ofAdd b) := (map_mul e _ _).symm
    _ = e (Multiplicative.ofAdd b * Multiplicative.ofAdd a) := by rw [mul_comm (Multiplicative.ofAdd a)]
    _ = _ := map_mul e _ _

end
end
end AbsoluteGrothendieck.CrossedProductTowers.GM
