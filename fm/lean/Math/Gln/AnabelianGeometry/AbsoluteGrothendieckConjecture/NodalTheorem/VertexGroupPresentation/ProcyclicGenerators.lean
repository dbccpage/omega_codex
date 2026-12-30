import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section

theorem auxiliary_compatibility {a b d m : ℕ} (hm : 0 < m) (hd : d ∣ m) (h : (d : ℤ) ∣ 1 - a * b) :
    ∃ c : ℕ, c.Coprime m ∧ (d : ℤ) ∣ (a : ℤ) - c := by
  have : NeZero m := ⟨hm.ne'⟩
  have h1 : a.Coprime d := Nat.coprime_of_mul_modEq_one b (Nat.modEq_iff_dvd.2 (by simpa using h))
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd (ZMod.unitOfCoprime a h1)
  refine ⟨(u : ZMod m).val, ZMod.val_coe_unit_coprime u, Nat.modEq_iff_dvd.1 ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_val, ← ZMod.unitsMap_val hd, hu, ZMod.coe_unitOfCoprime]

theorem exists_zpow_mem_iff_dvd {A : Type} [Group A] (H : Subgroup A) (z : A) : ∃ d : ℕ, ∀ i : ℤ, z ^ i ∈ H ↔ (d : ℤ) ∣ i := by
  refine ⟨MulAction.period z ((1 : A) : A ⧸ H), fun i => ?_⟩
  rw [← MulAction.zpow_smul_eq_iff_period_dvd, MulAction.Quotient.smul_coe, QuotientGroup.eq, smul_eq_mul, mul_one,
    mul_one, inv_mem_iff]

section
variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem isClosed_procyclic₂ (z : A) : IsClosed (Cyc z : Set A) := Subgroup.isClosed_topologicalClosure _

theorem exists_mul_pow_inv_mem_procyclic_pow {z u : A} {m : ℕ} (hm : 0 < m) (hu : u ∈ Cyc z) : ∃ a : ℕ, u * (z ^ a)⁻¹ ∈ Cyc (z ^ m) := by
  have hc : IsClosed (⋃ a : Fin m, {u : A | u * (z ^ (a : ℕ))⁻¹ ∈ Cyc (z ^ m)}) :=
    isClosed_iUnion_of_finite fun a => (isClosed_procyclic₂ (z ^ m)).preimage (continuous_id.mul continuous_const)
  have hs : ((Subgroup.zpowers z : Subgroup A) : Set A) ⊆
      ⋃ a : Fin m, {u : A | u * (z ^ (a : ℕ))⁻¹ ∈ Cyc (z ^ m)} := by
    rintro _ ⟨i, rfl⟩
    have h0 : (0 : ℤ) < m := by exact_mod_cast hm
    have h1 := Int.emod_nonneg i h0.ne'
    have h2 := Int.emod_lt_of_pos i h0
    refine Set.mem_iUnion.2 ⟨⟨(i % m).toNat, by omega⟩, ?_⟩
    show z ^ i * (z ^ (i % m).toNat)⁻¹ ∈ Cyc (z ^ m)
    have e : z ^ i * (z ^ (i % m).toNat)⁻¹ = (z ^ m) ^ (i / m) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub, ← zpow_mul, Int.toNat_of_nonneg h1, Int.emod_def]
      congr 1
      ring
    rw [e]
    exact zpow_mem (grp_self _) _
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 (closure_minimal hs hc hu)
  exact ⟨a, ha⟩
end

theorem procyclicGeneratorExponent_holds : Exp_Cut := by
  intro A _ _ _ _ _ _ z w m hm h
  obtain ⟨a, ha⟩ := exists_mul_pow_inv_mem_procyclic_pow hm (h ▸ grp_self w : w ∈ Cyc z)
  obtain ⟨b, hb⟩ := exists_mul_pow_inv_mem_procyclic_pow hm (h.symm ▸ grp_self z : z ∈ Cyc w)
  obtain ⟨d, hd⟩ := exists_zpow_mem_iff_dvd (Cyc (z ^ m)) z
  obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Cyc (z ^ m), w = u * z ^ a := ⟨_, ha, by group⟩
  have hle : Cyc (z ^ m) ≤ Cyc z := grp_le_of_mem (pow_mem (grp_self z) m)
  have hc : Commute u (z ^ a) := grp_cyc_comm (hle hu) (pow_mem (grp_self z) a)
  have h1 : Cyc ((u * z ^ a) ^ m) ≤ Cyc (z ^ m) := grp_le_of_mem (by
    rw [hc.mul_pow, ← pow_mul, mul_comm a m, pow_mul]
    exact mul_mem (pow_mem hu m) (pow_mem (grp_self _) a))
  have h2 : z ^ (1 - (a : ℤ) * b) ∈ Cyc (z ^ m) := by
    have h3 := mul_mem (h1 hb) (pow_mem hu b)
    have hc' : Commute (u ^ b) ((z ^ a) ^ b) := hc.pow_pow b b
    have e : z * ((u * z ^ a) ^ b)⁻¹ * u ^ b = z ^ (1 - (a : ℤ) * b) := by
      rw [hc.mul_pow, mul_inv_rev, zpow_sub, zpow_one, zpow_mul, zpow_natCast, zpow_natCast]
      simp only [mul_assoc, inv_mul_cancel, mul_one]
    rwa [e] at h3
  have h4 : d ∣ m := Int.natCast_dvd_natCast.1 ((hd m).1 (by rw [zpow_natCast]; exact grp_self _))
  obtain ⟨c, hc1, hc2⟩ := auxiliary_compatibility hm h4 ((hd _).1 h2)
  refine ⟨c, hc1, ?_⟩
  have h5 := mul_mem hu ((hd _).2 hc2)
  rwa [zpow_sub, zpow_natCast, zpow_natCast, ← mul_assoc] at h5

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.VertexGroupPresentation₂
