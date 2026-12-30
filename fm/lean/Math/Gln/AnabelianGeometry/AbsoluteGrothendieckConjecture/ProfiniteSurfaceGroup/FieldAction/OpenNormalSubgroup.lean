import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.Malnormality.Main

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] {π : E →* Γ}
  {F1 : Type} [Group F1] [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1]
  [T2Space F1] [TotallyDisconnectedSpace F1] {U : Subgroup π.ker} {q : U →* F1} {EU : Subgroup E}

theorem ac_kap (hUp : Up_Cut) (hπ : Continuous π) (hN : IsOpenNormalInExtension p π U) (hq : Up p U q) :
    ∃ κ : E →* MulAut F1, ∀ e : E, Continuous (κ e) ∧
      ∀ u u' : U, (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → q u' = κ e (q u) := by
  have := TowerChain.as_cpt p hπ
  obtain ⟨-, -, -, u4, -⟩ := (hUp p π.ker U hN.1).2 F1 q hq
  choose κ h1 h2 using fun e : E => u4 (MulAut.conjNormal e) (TowerChain.as_cont p π e) (TowerChain.as_iff p hN e)
  refine ⟨MonoidHom.mk' κ fun e e' => MulEquiv.ext fun w => ?_, fun e => ⟨h1 e, h2 e⟩⟩
  obtain ⟨u, rfl⟩ := hq.2.1 w
  rw [MulAut.mul_apply, ← h2 e' u ⟨_, hN.2 e' _ u.2⟩ rfl, ← h2 e _ ⟨_, hN.2 e _ (hN.2 e' _ u.2)⟩ rfl]
  exact (h2 (e * e') u _ (by rw [map_mul]; rfl)).symm

def subgroupGaloisProjection (π : E →* Γ) (EU : Subgroup E) : EU →* padicAbsGaloisGroup p := (Γ.subtype.comp π).comp EU.subtype

theorem ac_open (hπ : Continuous π) {A : Subgroup E} (hA : IsOpen (A : Set E)) (hAE : A ≤ EU) (hE : IsOpen (EU : Set E))
    (ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p))) :
    IsOpen ((A.map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
  have hc : Continuous (Γ.subtype.comp π) := continuous_subtype_val.comp hπ
  have h1 : IsClosed ((A.map (Γ.subtype.comp π) : Subgroup (padicAbsGaloisGroup p)) : Set (padicAbsGaloisGroup p)) := by
    rw [Subgroup.coe_map]
    exact ((A.isClosed_of_isOpen hA).isCompact.image hc).isClosed
  have : Finite (E ⧸ A) := A.quotient_finite_of_isOpen hA
  have : Finite (padicAbsGaloisGroup p ⧸ (subgroupGaloisProjection p π EU).range) := Subgroup.quotient_finite_of_isOpen _ ho
  have h2 : (subgroupGaloisProjection p π EU).range = EU.map (Γ.subtype.comp π) := by
    rw [subgroupGaloisProjection, ← MonoidHom.map_range, Subgroup.range_subtype]
  have h3 : A.relIndex EU ≠ 0 := fun h => A.index_ne_zero_of_finite (Subgroup.index_eq_zero_of_relIndex_eq_zero h)
  have h4 : (A.map (Γ.subtype.comp π)).relIndex (EU.map (Γ.subtype.comp π)) ≠ 0 := by
    rw [Subgroup.relIndex_map_map]
    intro h
    have h5 := Subgroup.index_eq_zero_of_relIndex_eq_zero h
    exact A.index_ne_zero_of_finite (Nat.eq_zero_of_zero_dvd (h5 ▸ Subgroup.index_dvd_of_le le_sup_left))
  have : (A.map (Γ.subtype.comp π)).FiniteIndex := ⟨by
    rw [← Subgroup.relIndex_mul_index (Subgroup.map_mono hAE), ← h2]
    exact mul_ne_zero (h2 ▸ h4) Subgroup.index_ne_zero_of_finite⟩
  exact Subgroup.isOpen_of_isClosed_of_finiteIndex _ h1

theorem ac_germ (hπ : Continuous π) (hN : IsOpenNormalInExtension p π U) (hE : IsOpen (EU : Set E))
    (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) (ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p)))
    (κ : E →* MulAut F1) (e : E) :
    ∃ W : Subgroup (padicAbsGaloisGroup p), IsOpen (W : Set (padicAbsGaloisGroup p)) ∧ ∀ d : EU, subgroupGaloisProjection p π EU d ∈ W →
      ∃ d' : EU, subgroupGaloisProjection p π EU d' = (π e : padicAbsGaloisGroup p) * subgroupGaloisProjection p π EU d * (π e : padicAbsGaloisGroup p)⁻¹ ∧
        ∀ f : F1, κ e ((κ.comp EU.subtype) d f) = (κ.comp EU.subtype) d' (κ e f) := by
  let A : Subgroup E := EU ⊓ EU.comap (MulAut.conj e).toMonoidHom
  have hA : IsOpen (A : Set E) := hE.inter (hE.preimage ((continuous_const.mul continuous_id).mul continuous_const))
  refine ⟨_, ac_open p hπ hA inf_le_left hE ho, fun d ⟨a, ha, h⟩ => ?_⟩
  have h1 : (d : E) * a⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
    exact Subtype.ext h.symm
  have h2 := (hm _).2 (hN.2 e _ ((hm ⟨_, h1⟩).1 (EU.mul_mem d.2 (EU.inv_mem ha.1))))
  have h3 : e * d * e⁻¹ ∈ EU := by
    have h4 := EU.mul_mem h2 ha.2
    simpa [mul_assoc] using h4
  refine ⟨⟨_, h3⟩, by simp [subgroupGaloisProjection], fun f => ?_⟩
  change κ e (κ d f) = κ (e * d * e⁻¹) (κ e f)
  rw [← MulAut.mul_apply, ← MulAut.mul_apply, ← map_mul, ← map_mul, inv_mul_cancel_right]

theorem action_compatible_subgroupGaloisProjection (hπ : Continuous π) (hq : Function.Surjective q) (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U)
    (ho : IsOpen ((subgroupGaloisProjection p π EU).range : Set (padicAbsGaloisGroup p))) {KK : Type} [Field KK] [Algebra (Qb p) KK]
    {af : F1 →* RingAut KK} {Φ : EU →* RingAut KK} (h1 : ∀ d : EU, ProPCurveIsomorphisms.Semi p (π d : padicAbsGaloisGroup p) (Φ d : KK ≃+* KK))
    (h2 : ∀ z : KK, IsOpen {d : EU | Φ d z = z}) (h3 : ∀ u : U, Φ ⟨_, (hm u).2 u.2⟩ = af (q u)) :
    IsArithmeticSemilinearAction p af (subgroupGaloisProjection p π EU) Φ := by
  refine ⟨(continuous_subtype_val.comp hπ).comp continuous_subtype_val, ho, h1, h2, fun f => ?_, fun d hd => ?_⟩
  · obtain ⟨u, rfl⟩ := hq f
    exact ⟨⟨_, (hm u).2 u.2⟩, congrArg Subtype.val (show π _ = 1 from (u : π.ker).2), h3 u⟩
  · exact ⟨_, h3 ⟨⟨d, Subtype.ext hd⟩, (hm _).1 d.2⟩⟩

omit [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E]
  [TopologicalSpace F1] [IsTopologicalGroup F1] [CompactSpace F1] [T2Space F1] [TotallyDisconnectedSpace F1] in
theorem extendedAction_conj_eq (hq : Function.Surjective q) (hm : ∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) {κ : E →* MulAut F1}
    (hκ : ∀ (e : E) (u u' : U), (u' : π.ker) = MulAut.conjNormal e (u : π.ker) → q u' = κ e (q u)) {R : Type} [Group R]
    {af : F1 →* R} {Φ : EU →* R} (h3 : ∀ u : U, Φ ⟨_, (hm u).2 u.2⟩ = af (q u)) (d : EU) (f : F1) :
    Φ d * af f * (Φ d)⁻¹ = af ((κ.comp EU.subtype) d f) := by
  obtain ⟨u, rfl⟩ := hq f
  have h : MulAut.conjNormal (d : E) (u : π.ker) ∈ U :=
    (hm _).1 (EU.mul_mem (EU.mul_mem d.2 ((hm u).2 u.2)) (EU.inv_mem d.2))
  change _ = af (κ d (q u))
  rw [← hκ d u ⟨_, h⟩ rfl, ← h3, ← h3, ← map_inv, ← map_mul, ← map_mul]
  rfl

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.FieldAction₂
