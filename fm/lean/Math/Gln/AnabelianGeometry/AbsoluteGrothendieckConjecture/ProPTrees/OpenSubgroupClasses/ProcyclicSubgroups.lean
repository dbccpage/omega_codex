import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.TreeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Restriction.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.ProcyclicSubgroups
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.NormalisersIntersections
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.Coboundary.ProcyclicOpenIntersection

namespace AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂ AbsoluteGrothendieck.ProcyclicUniformWeights.MalnormalProcyclic AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
variable (p : ℕ) [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]

theorem continuous_mulAut_conj_toMonoidHom (t : F) : Continuous (MulAut.conj t).toMonoidHom := by
  show Continuous fun z : F => t * z * t⁻¹
  fun_prop

theorem mem_cyc_conj_iff_inv_conj_mem (t c z : F) : z ∈ Cyc (t * c * t⁻¹) ↔ t⁻¹ * z * t ∈ Cyc c := by
  constructor
  · intro h
    have h1 := grp_map_mem (MulAut.conj t⁻¹).toMonoidHom (continuous_mulAut_conj_toMonoidHom _) h
    simpa [MulAut.conj_apply, mul_assoc] using h1
  · intro h
    have h1 := grp_map_mem (MulAut.conj t).toMonoidHom (continuous_mulAut_conj_toMonoidHom _) h
    simpa [MulAut.conj_apply, mul_assoc] using h1

theorem mem_cyc_iff_coe_mem_cyc {W : Subgroup F} (w d : W) : d ∈ Cyc w ↔ (d : F) ∈ Cyc (w : F) :=
  ⟨fun h => grp_map_mem W.subtype continuous_subtype_val h, fun h => AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.OpenSubgroupRestriction₂.mem_cyc_of_coe_mem_cyc w d h⟩

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem exists_maxCyc_eq_cyc_conj_inf {g : ℕ} {a b : Fin g → (⊤ : Subgroup F)} (hP : ProP p F) (hS : SurfSys p ⊤ g a b)
    {c : F} (hc : MaxCyc c) (W : Subgroup F) (hW : IsOpen (W : Set F)) (t : F) :
    ∃ y : W, MaxCyc y ∧ Cyc (y : F) = Cyc (t * c * t⁻¹) ⊓ W := by
  have hfin : Finite (F ⧸ W) := W.quotient_finite_of_isOpen hW
  have hidx : W.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hex : ∃ n : ℕ, 0 < n ∧ (t * c * t⁻¹) ^ n ∈ W := by
    obtain ⟨n, h1, -, h2⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hidx (t * c * t⁻¹)
    exact ⟨n, h1, h2⟩
  classical
  obtain ⟨hn, hxn⟩ := Nat.find_spec hex
  have hmin : ∀ m : ℕ, 0 < m → m < Nat.find hex → (t * c * t⁻¹) ^ m ∉ W :=
    fun m h0 hm h => Nat.find_min hex hm ⟨h0, h⟩
  have hcy := cyc_pow_eq_cyc_inf hW hn hxn hmin
  generalize Nat.find hex = n at hn hxn hcy
  have hy1 : (t * c * t⁻¹) ^ n ≠ 1 := by
    intro h
    have h2 := torsion_eq_one_of_pow_eq_one_of_surfSys p hP hS _ n hn h
    apply hc.1
    have h3 : c = t⁻¹ * (t * c * t⁻¹) * t := by group
    rw [h3, h2]; group
  refine ⟨⟨(t * c * t⁻¹) ^ n, hxn⟩, ⟨fun h => hy1 (congrArg Subtype.val h), ?_⟩, hcy⟩
  intro c' hle
  apply grp_le_of_mem
  rw [mem_cyc_iff_coe_mem_cyc]
  show (c' : F) ∈ Cyc ((t * c * t⁻¹) ^ n)
  rw [hcy]
  refine ⟨?_, c'.2⟩
  show (c' : F) ∈ Cyc (t * c * t⁻¹)
  rw [mem_cyc_conj_iff_inv_conj_mem]
  by_contra hu
  have hbot := maximalProcyclicMalnormal_holds p F g a b hP hS c (t⁻¹ * (c' : F) * t) hc hu
  have hyc' : (t * c * t⁻¹) ^ n ∈ Cyc (c' : F) := (mem_cyc_iff_coe_mem_cyc c' _).1 (hle (grp_self _))
  have hcomm : (t * c * t⁻¹) ^ n * (c' : F) = (c' : F) * (t * c * t⁻¹) ^ n :=
    grp_cyc_comm hyc' (grp_self _)
  have hz1 : t⁻¹ * (t * c * t⁻¹) ^ n * t ∈ Cyc c :=
    (mem_cyc_conj_iff_inv_conj_mem t c _).1 (Subgroup.pow_mem _ (grp_self _) n)
  have hz2 : t⁻¹ * (t * c * t⁻¹) ^ n * t ∈ Cyc ((t⁻¹ * (c' : F) * t) * c * (t⁻¹ * (c' : F) * t)⁻¹) := by
    rw [mem_cyc_conj_iff_inv_conj_mem]
    have h4 : (t⁻¹ * (c' : F) * t)⁻¹ * (t⁻¹ * (t * c * t⁻¹) ^ n * t) * (t⁻¹ * (c' : F) * t) =
        t⁻¹ * ((c' : F)⁻¹ * ((t * c * t⁻¹) ^ n * (c' : F))) * t := by group
    rw [h4, hcomm, inv_mul_cancel_left]
    exact hz1
  have hz : t⁻¹ * (t * c * t⁻¹) ^ n * t ∈ (⊥ : Subgroup F) := hbot ▸ ⟨hz1, hz2⟩
  rw [Subgroup.mem_bot] at hz
  apply hy1
  have h5 : (t * c * t⁻¹) ^ n = t * (t⁻¹ * (t * c * t⁻¹) ^ n * t) * t⁻¹ := by group
  rw [h5, hz]; group
end AbsoluteGrothendieck.ProPTreeDecomposition.FreeSystemCharacters
