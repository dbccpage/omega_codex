import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.Coverings.WreathProduct
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.CuspGroupsModKernel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.ProLQuotients.Freeness

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open Topology Filter AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (cu PreAll)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Malnormality (procyclic_le_of_isClosed₄ self_mem_procyclic)
noncomputable section

theorem orderOf_conj_eq {Q : Type} [Group Q] (t z : Q) : orderOf (t * z * t⁻¹) = orderOf z :=
  orderOf_injective (MulAut.conj t).toMonoidHom (MulAut.conj t).injective z

theorem cu_ker_eq_conj_pow_orderOf {H Q : Type} [Group H] [Group Q] (π : H →* Q) (t z : H) :
    cu π.ker t z = t * z ^ orderOf (π z) * t⁻¹ := by
  rw [cu, Subgroup.relIndex_ker, MonoidHom.map_zpowers, Nat.card_zpowers, map_mul, map_mul, map_inv, orderOf_conj_eq, conj_pow]

variable {H F Q : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [Group Q]

theorem exists_map_eq_map_zpow_of_mem_cyc (π : F →* Q) (hπ : IsLocallyConstant π) {y z : F} (h : z ∈ Cyc y) : ∃ i : ℤ, π z = π (y ^ i) := by
  obtain ⟨i, hi⟩ : π z ∈ Subgroup.zpowers (π y) := procyclic_le_of_isClosed₄ (W := (Subgroup.zpowers (π y)).comap π)
    (isOpen_compl_iff.1 (hπ (Subgroup.zpowers (π y) : Set Q)ᶜ)) (Subgroup.mem_zpowers (π y)) h
  exact ⟨i, by rw [map_zpow]; exact hi.symm⟩

theorem map_mem_cyc_of_continuous (φ : H →* F) (hφ : Continuous φ) {y z : H} (h : z ∈ Cyc y) : φ z ∈ Cyc (φ y) :=
  procyclic_le_of_isClosed₄ (W := (Cyc (φ y)).comap φ) ((Subgroup.isClosed_topologicalClosure _).preimage hφ) (self_mem_procyclic (φ y)) h

theorem conj_mem_cyc_conj₃ (t : F) {y z : F} (h : z ∈ Cyc y) : t * z * t⁻¹ ∈ Cyc (t * y * t⁻¹) :=
  map_mem_cyc_of_continuous (MulAut.conj t).toMonoidHom ((continuous_const.mul continuous_id).mul continuous_const) h

theorem cyc_eq_of_mem_of_mem {y z : F} (h : z ∈ Cyc y) (h' : y ∈ Cyc z) : Cyc y = Cyc z :=
  le_antisymm (procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) h') (procyclic_le_of_isClosed₄ (Subgroup.isClosed_topologicalClosure _) h)

theorem commute_of_mem_cyc₄ [T2Space F] {y z : F} (h : z ∈ Cyc y) : Commute y z :=
  Subgroup.mem_centralizer_singleton_iff.1 (procyclic_le_of_isClosed₄ (W := Subgroup.centralizer {y})
    (Set.isClosed_centralizer _) (Subgroup.mem_centralizer_singleton_iff.2 rfl) h) |>.symm

theorem orderOf_map_eq_of_mem_cyc (π : F →* Q) (hπ : IsLocallyConstant π) {y z : F} (h : z ∈ Cyc y) (h' : y ∈ Cyc z) :
    orderOf (π y) = orderOf (π z) := by
  obtain ⟨i, hi⟩ := exists_map_eq_map_zpow_of_mem_cyc π hπ h
  obtain ⟨j, hj⟩ := exists_map_eq_map_zpow_of_mem_cyc π hπ h'
  rw [map_zpow] at hi hj
  exact Nat.dvd_antisymm (orderOf_dvd_of_mem_zpowers ⟨j, hj.symm⟩) (orderOf_dvd_of_mem_zpowers ⟨i, hi.symm⟩)

theorem presentation_map_of_continuous_equiv (κ : H ≃* F) (h : Continuous κ) (h' : Continuous κ.symm) {g n : ℕ} {α β : Fin g → H} {x : Fin n → H}
    (hP : PreAll α β x) : PreAll (fun i => κ (α i)) (fun i => κ (β i)) fun c => κ (x c) := by
  refine ⟨by simpa [hP.1] using (ProfiniteSurfaceGroupLocal.ProLQuotients.gr_map_rel κ.toMonoidHom α β x).symm, fun P _ _ a b ξ hr => ?_⟩
  obtain ⟨t, ⟨t1, t2, t3, t4⟩, hu⟩ := hP.2 P a b ξ hr
  refine ⟨t.comp κ.symm.toMonoidHom, ⟨t1.comp_continuous h', by simpa, by simpa, by simpa⟩, ?_⟩
  rintro t' ⟨s1, s2, s3, s4⟩
  rw [← hu (t'.comp κ.toMonoidHom) ⟨s1.comp_continuous h, s2, s3, s4⟩]
  ext f
  simp

omit [TopologicalSpace F] [IsTopologicalGroup F] in
theorem exists_double_coset_representatives {ι : Type} [Finite ι] (D : ι → Subgroup F) (U : Subgroup F) [Finite (F ⧸ U)] :
    ∃ (m : ℕ) (c : Fin m → ι) (t : Fin m → F), ∀ (i : ι) (f : F),
      ∃! b : Fin m, c b = i ∧ ∃ u ∈ U, ∃ z ∈ D i, f = u * t b * z := by
  let S : Setoid (ι × F) :=
    { r := fun a b => b.1 = a.1 ∧ ∃ u ∈ U, ∃ z ∈ D a.1, a.2 = u * b.2 * z
      iseqv := ⟨fun a => ⟨rfl, 1, one_mem _, 1, one_mem _, by simp⟩,
        fun {a b} ⟨h, u, hu, z, hz, e⟩ => ⟨h.symm, u⁻¹, inv_mem hu, z⁻¹, h ▸ inv_mem hz, by rw [e]; group⟩,
        fun {a b c} ⟨h, u, hu, z, hz, e⟩ ⟨h', u', hu', z', hz', e'⟩ =>
          ⟨h'.trans h, u * u', mul_mem hu hu', z' * z, mul_mem (h ▸ hz') hz, by rw [e, e']; group⟩⟩ }
  have : Finite (Quotient S) := Finite.of_surjective
    (fun a : ι × (F ⧸ U) => Quotient.mk S (a.1, a.2.out⁻¹)) fun w => by
      obtain ⟨⟨c, f⟩, rfl⟩ := Quotient.exists_rep w
      obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U f⁻¹
      exact ⟨(c, (f⁻¹ : F)), Quotient.sound ⟨rfl, u⁻¹, inv_mem u.2, 1, one_mem _, by simp [hu]⟩⟩
  let e := (Finite.equivFin (Quotient S)).symm
  refine ⟨_, fun b => (e b).out.1, fun b => (e b).out.2, fun c f => ?_⟩
  have k : ∀ b, ((e b).out.1 = c ∧ ∃ u ∈ U, ∃ z ∈ D c, f = u * (e b).out.2 * z) ↔
      b = e.symm (Quotient.mk S (c, f)) := fun b => by
    rw [Equiv.eq_symm_apply, eq_comm (a := e b), Quotient.mk_eq_iff_out]
    rfl
  exact ⟨_, (k _).2 rfl, fun b hb => (k b).1 hb⟩

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
