import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.GeometricSums
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]

variable (E 𝔅) in
abbrev bB : Module.Basis (Fin (Module.finrank E 𝔅)) (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (FiniteAdelicAlgebra E 𝔅) :=
  (Module.finBasis E 𝔅).baseChange (AutomorphicRepresentationsGL.FiniteAdeles₄ E)

variable (𝔅) in
def sc (i j k : Fin (Module.finrank E 𝔅)) : E :=
  (Module.finBasis E 𝔅).repr (Module.finBasis E 𝔅 i * Module.finBasis E 𝔅 j) k

theorem repr_one_tmul (b : 𝔅) (k) :
    (bB E 𝔅).repr ((1 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) ⊗ₜ[E] b) k = algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((Module.finBasis E 𝔅).repr b k) := by
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]

theorem repr_mul (x y : FiniteAdelicAlgebra E 𝔅) (k) : (bB E 𝔅).repr (x * y) k =
    ∑ i, ∑ j, (bB E 𝔅).repr x i * (bB E 𝔅).repr y j * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (sc 𝔅 i j k) := by
  conv_lhs => rw [← (bB E 𝔅).sum_repr x, ← (bB E 𝔅).sum_repr y]
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul,
    Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  rw [Module.Basis.baseChange_apply, Module.Basis.baseChange_apply, Algebra.TensorProduct.tmul_mul_tmul,
    mul_one, repr_one_tmul, sc]

variable (𝔅) in
theorem exD : ∃ D : ℕ, 0 < D ∧ ∀ i j k, (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (sc 𝔅 i j k) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E := by
  choose N hN0 hN using fun t : Fin (Module.finrank E 𝔅) × Fin (Module.finrank E 𝔅) × Fin (Module.finrank E 𝔅) =>
    RankinSelbergTheory.den_one (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (sc 𝔅 t.1 t.2.1 t.2.2))
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => hN0 t, fun i j k => ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ (i, j, k))
  rw [hq, Nat.cast_mul, mul_comm ((N (i, j, k) : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ E), mul_assoc]
  exact mul_mem (natCast_mem _ _) (hN (i, j, k))

def LL (m : ℕ) (_hm : 0 < m) : AddSubgroup (FiniteAdelicAlgebra E 𝔅) where
  carrier := {x | ∀ k, algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((m : E)⁻¹) * (bB E 𝔅).repr x k ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}
  zero_mem' := by simp
  add_mem' {x y} hx hy k := by rw [map_add, Finsupp.add_apply, mul_add]; exact add_mem (hx k) (hy k)
  neg_mem' {x} hx k := by rw [map_neg, Finsupp.neg_apply, mul_neg]; exact neg_mem (hx k)

theorem mem_congruenceLattice {m : ℕ} {hm : 0 < m} {x : FiniteAdelicAlgebra E 𝔅} :
    x ∈ LL m hm ↔ ∀ k, ∃ y ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E, (bB E 𝔅).repr x k = (m : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * y := by
  have h0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hc : algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((m : E)⁻¹) * (m : AutomorphicRepresentationsGL.FiniteAdeles₄ E) = 1 := by
    rw [← map_natCast (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ← map_mul, inv_mul_cancel₀ h0, map_one]
  refine ⟨fun h k => ⟨_, h k, ?_⟩, fun h k => ?_⟩
  · rw [← mul_assoc, mul_comm (m : AutomorphicRepresentationsGL.FiniteAdeles₄ E), hc, one_mul]
  · obtain ⟨y, hy, e⟩ := h k
    rwa [e, ← mul_assoc, hc, one_mul]

theorem co_apply (x : FiniteAdelicAlgebra E 𝔅) (k) : co E 𝔅 x k = (bB E 𝔅).repr x k := rfl

theorem isOpen_congruence_LL (m : ℕ) (hm : 0 < m) : IsOpen (LL (E := E) (𝔅 := 𝔅) m hm : Set (FiniteAdelicAlgebra E 𝔅)) := by
  show IsOpen {x | ∀ k, _}
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k => AutomorphicRepresentationsGL.isOpen_integralFiniteAdeles₄.preimage (continuous_const.mul (cont_repr _ k))

theorem isCompact_congruence_LL (m : ℕ) (hm : 0 < m) : IsCompact (LL (E := E) (𝔅 := 𝔅) m hm : Set (FiniteAdelicAlgebra E 𝔅)) := by
  let S : Set (AutomorphicRepresentationsGL.FiniteAdeles₄ E) := {a | algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((m : E)⁻¹) * a ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E}
  have hS : IsCompact S := by
    refine (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.image (continuous_const.mul continuous_id (f := fun _ => (m : AutomorphicRepresentationsGL.FiniteAdeles₄ E)))).of_isClosed_subset
      (AutomorphicRepresentationsGL.isCompact_integralFiniteAdeles₄.isClosed.preimage (continuous_const.mul continuous_id)) fun a ha => ?_
    have h0 : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    refine ⟨_, ha, ?_⟩
    show (m : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) ((m : E)⁻¹) * a) = a
    rw [← mul_assoc, ← map_natCast (algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E)), ← map_mul, mul_inv_cancel₀ h0, map_one, one_mul]
  have := (co E 𝔅).isCompact_preimage.2 (isCompact_univ_pi fun _ => hS)
  convert this using 1
  ext x; simp [co_apply, LL, S]

theorem congruenceLattice_mul_mem {D M : ℕ} (hD : ∀ i j k, (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (sc 𝔅 i j k) ∈ AutomorphicRepresentationsGL.IntegralFiniteAdeles₃ E)
    (h : 0 < D * M) {x y : FiniteAdelicAlgebra E 𝔅} (hx : x ∈ LL (D * M) h) (hy : y ∈ LL (D * M) h) : x * y ∈ LL (D * M) h := by
  rw [mem_congruenceLattice] at hx hy ⊢
  choose a ha ea using hx
  choose b hb eb using hy
  intro k
  refine ⟨∑ i, ∑ j, (M : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * a i * b j * ((D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * algebraMap E (AutomorphicRepresentationsGL.FiniteAdeles₄ E) (sc 𝔅 i j k)),
    sum_mem fun i _ => sum_mem fun j _ => mul_mem (mul_mem (mul_mem (natCast_mem _ _) (ha i)) (hb j)) (hD i j k), ?_⟩
  rw [repr_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ea, eb]; push_cast; ring

theorem exists_LL_small_of_mem_nhds_zero (U : Set (FiniteAdelicAlgebra E 𝔅)) (hU : U ∈ 𝓝 0) {D : ℕ} (hD : 0 < D) :
    ∃ M : ℕ, ∃ h : 0 < D * M, (LL (E := E) (𝔅 := 𝔅) (D * M) h : Set (FiniteAdelicAlgebra E 𝔅)) ⊆ U := by
  have h1 : (co E 𝔅).symm ⁻¹' U ∈ 𝓝 (0 : Fin (Module.finrank E 𝔅) → AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
    (co E 𝔅).symm.continuous.continuousAt.preimage_mem_nhds (by rw [show (co E 𝔅).symm 0 = 0 from (bB E 𝔅).equivFun.symm.map_zero]; exact hU)
  rw [nhds_pi, Filter.mem_pi] at h1
  obtain ⟨I, -, t, ht, hIt⟩ := h1
  have h2 : (⋂ i, t i) ∈ 𝓝 (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) := Filter.iInter_mem.2 ht
  have h3 : (fun a : AutomorphicRepresentationsGL.FiniteAdeles₄ E => (D : AutomorphicRepresentationsGL.FiniteAdeles₄ E) * a) ⁻¹' (⋂ i, t i) ∈ 𝓝 (0 : AutomorphicRepresentationsGL.FiniteAdeles₄ E) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using h2)
  obtain ⟨M, hM, hM'⟩ := smallN h3
  refine ⟨M, Nat.mul_pos hD hM, fun x hx => ?_⟩
  rw [SetLike.mem_coe, mem_congruenceLattice] at hx
  have : co E 𝔅 x ∈ I.pi t := fun k _ => by
    obtain ⟨y, hy, e⟩ := hx k
    have := Set.mem_iInter.1 (hM' y hy) k
    rwa [co_apply, e, Nat.cast_mul, mul_assoc]
  simpa using hIt this

def OnePlusLatticeSubgroup (L : AddSubgroup (FiniteAdelicAlgebra E 𝔅)) (hL : ∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) : Subgroup (FiniteAdelicUnits₃ E 𝔅) where
  carrier := {g | g.val - 1 ∈ L ∧ (g⁻¹).val - 1 ∈ L}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    have k : ∀ u v : FiniteAdelicAlgebra E 𝔅, u - 1 ∈ L → v - 1 ∈ L → u * v - 1 ∈ L := fun u v hu hv => by
      have : u * v - 1 = (u - 1) * (v - 1) + (u - 1) + (v - 1) := by noncomm_ring
      rw [this]; exact add_mem (add_mem (hL _ hu _ hv) hu) hv
    exact ⟨by simpa using k _ _ ha.1 hb.1, by simpa [mul_inv_rev] using k _ _ hb.2 ha.2⟩
  inv_mem' {a} ha := ⟨by simpa using ha.2, by simpa using ha.1⟩

theorem isOpen_onePlusLatticeSubgroup (L : AddSubgroup (FiniteAdelicAlgebra E 𝔅)) hL (ho : IsOpen (L : Set (FiniteAdelicAlgebra E 𝔅))) :
    IsOpen (OnePlusLatticeSubgroup L hL : Set (FiniteAdelicUnits₃ E 𝔅)) :=
  (ho.preimage (Units.continuous_val.sub continuous_const)).inter
    (ho.preimage (Units.continuous_coe_inv.sub continuous_const))

theorem isCompact_JJ_of_isCompact (L : AddSubgroup (FiniteAdelicAlgebra E 𝔅)) hL (hc : IsCompact (L : Set (FiniteAdelicAlgebra E 𝔅))) :
    IsCompact (OnePlusLatticeSubgroup L hL : Set (FiniteAdelicUnits₃ E 𝔅)) := by
  let T : Set (FiniteAdelicAlgebra E 𝔅) := (fun z => z - 1) ⁻¹' L
  have hT : IsCompact T := by
    have := (Homeomorph.addRight (-1 : FiniteAdelicAlgebra E 𝔅)).isCompact_preimage.2 hc
    convert this using 1
    ext z; simp [T, sub_eq_add_neg]
  have := Units.isClosedEmbedding_embedProduct.isCompact_preimage (hT.prod (hT.image MulOpposite.continuous_op))
  convert this using 1
  ext g
  simp [OnePlusLatticeSubgroup, T, Units.embedProduct_apply]

end Sf
end UnitaryBaseChange
end
end
section
open scoped NumberField TensorProduct Matrix Topology Classical
open NumberField MeasureTheory Polynomial
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitaryBaseChange
namespace Sf
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {𝔅 : Type} [Ring 𝔅] [Algebra E 𝔅] [StarRing 𝔅] [StarModule E 𝔅] [FiniteDimensional E 𝔅]

theorem locallyProfinite_finAdelicUnits : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnits₃ E 𝔅) := by
  intro W hW
  obtain ⟨D, hD, hDs⟩ := exD (E := E) 𝔅
  rw [Units.isEmbedding_embedProduct.isInducing.nhds_eq_comap] at hW
  obtain ⟨t, ht, htW⟩ := hW
  simp only [Units.embedProduct_apply, Units.val_one, inv_one, nhds_prod_eq] at ht
  obtain ⟨V1, hV1, V2, hV2, hV⟩ := Filter.mem_prod_iff.1 ht
  let U : Set (FiniteAdelicAlgebra E 𝔅) := {z | 1 + z ∈ V1 ∧ MulOpposite.op (1 + z) ∈ V2}
  have c1 : Continuous fun z : FiniteAdelicAlgebra E 𝔅 => 1 + z := by fun_prop
  have c2 : Continuous fun z : FiniteAdelicAlgebra E 𝔅 => MulOpposite.op (1 + z) := MulOpposite.continuous_op.comp c1
  have hU : U ∈ 𝓝 0 := Filter.inter_mem
    ((c1.continuousAt (x := 0)).preimage_mem_nhds (by rw [add_zero]; exact hV1))
    ((c2.continuousAt (x := 0)).preimage_mem_nhds (by rw [add_zero]; exact hV2))
  obtain ⟨M, hM, hLU⟩ := exists_LL_small_of_mem_nhds_zero U hU hD
  refine ⟨OnePlusLatticeSubgroup (LL (D * M) hM) (fun x hx y hy => congruenceLattice_mul_mem hDs hM hx hy), isOpen_onePlusLatticeSubgroup _ _ (isOpen_congruence_LL _ _),
    isCompact_JJ_of_isCompact _ _ (isCompact_congruence_LL _ _), fun g hg => htW (hV ⟨?_, ?_⟩)⟩
  · have := (hLU hg.1).1
    simpa [Units.embedProduct_apply] using this
  · have := (hLU hg.2).2
    simpa [Units.embedProduct_apply] using this

theorem closed_subgroup_group_hypotheses {G : Type} [Group G] [TopologicalSpace G] (h : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis G) (H : Subgroup G)
    (hH : IsClosed (H : Set G)) : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis H := by
  intro W hW
  rw [Topology.IsInducing.subtypeVal.nhds_eq_comap] at hW
  obtain ⟨W', hW', hsub⟩ := hW
  obtain ⟨J, hJo, hJc, hJW⟩ := h W' (by simpa using hW')
  exact ⟨J.comap H.subtype, hJo.preimage continuous_subtype_val,
    hH.isClosedEmbedding_subtypeVal.isCompact_preimage hJc, fun x hx => hsub (hJW hx)⟩

theorem locallyProfinite_finAdelicUnitary : LocalHarmonicAnalysis.HasCompactOpenSubgroupBasis (FiniteAdelicUnitaryGroup₃ E 𝔅) := closed_subgroup_group_hypotheses locallyProfinite_finAdelicUnits _ isClosed_unitarySubgroupOfUnits

end Sf
end UnitaryBaseChange
end
end
