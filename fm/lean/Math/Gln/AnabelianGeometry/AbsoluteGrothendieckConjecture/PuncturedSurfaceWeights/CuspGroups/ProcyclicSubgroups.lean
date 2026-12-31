import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.ProcyclicSubgroups.MaximalExistence
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.UniformWeights.OpenStabiliser

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ScaledProcyclicMoments AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {F D : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D]

theorem grp_self (x : F) : x ∈ Cyc x :=
  Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers x)

theorem grp_le_of_mem {x y : F} (h : x ∈ Cyc y) : Cyc x ≤ Cyc y := by
  apply Subgroup.topologicalClosure_minimal
  · rwa [Subgroup.zpowers_le]
  · exact Subgroup.isClosed_topologicalClosure _

theorem grp_map_mem (φ : F →* D) (hφ : Continuous φ) {x y : F} (hy : y ∈ Cyc x) :
    φ y ∈ Cyc (φ x) := by
  have hle : Cyc x ≤ (Cyc (φ x)).comap φ := by
    apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le, Subgroup.mem_comap]
      exact grp_self _
    · exact (Subgroup.isClosed_topologicalClosure _).preimage hφ
  exact hle hy

theorem grp_cyc_map [CompactSpace F] [T2Space D] (φ : F →* D) (hφ : Continuous φ) (x : F) :
    Cyc (φ x) = (Cyc x).map φ := by
  apply le_antisymm
  · apply Subgroup.topologicalClosure_minimal
    · rw [Subgroup.zpowers_le]
      exact ⟨x, grp_self x, rfl⟩
    · rw [Subgroup.coe_map]
      exact ((Subgroup.isClosed_topologicalClosure (Subgroup.zpowers x)).isCompact.image hφ).isClosed
  · rw [Subgroup.map_le_iff_le_comap]
    intro y hy
    exact grp_map_mem φ hφ hy

theorem grp_cyc_comm [T2Space F] {x y z : F} (hy : y ∈ Cyc x) (hz : z ∈ Cyc x) : y * z = z * y := by
  have hcl : ∀ w : F, IsClosed {v : F | Commute v w} := fun w =>
    isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hsub : ∀ w : F, Commute x w → Cyc x ≤ {v : F | Commute v w} := by
    intro w hw v hv
    have hle : ((Subgroup.zpowers x : Subgroup F) : Set F) ⊆ {v : F | Commute v w} := by
      rintro _ ⟨k, rfl⟩
      exact hw.zpow_left k
    have hv' : v ∈ closure ((Subgroup.zpowers x : Subgroup F) : Set F) := by
      rw [← Subgroup.topologicalClosure_coe]; exact hv
    exact closure_minimal hle (hcl w) hv'
  have hxy : Commute y x := hsub x (Commute.refl x) hy
  have hz' : Commute z y := hsub y hxy.symm hz
  exact hz'.symm.eq

theorem padicInt_hom_ext_one [T2Space F] (e e' : Multiplicative ℤ_[p] →* F) (he : Continuous e)
    (he' : Continuous e') (h : e (Multiplicative.ofAdd 1) = e' (Multiplicative.ofAdd 1)) :
    ∀ u, e u = e' u := by
  have hd := PadicInt.denseRange_intCast (p := p)
  intro u
  have key : ∀ a : ℤ_[p], e (Multiplicative.ofAdd a) = e' (Multiplicative.ofAdd a) := by
    intro a
    refine hd.induction_on (p := fun a => e (Multiplicative.ofAdd a) = e' (Multiplicative.ofAdd a)) a ?_ ?_
    · exact isClosed_eq (he.comp continuous_ofAdd) (he'.comp continuous_ofAdd)
    · intro k
      show e (Multiplicative.ofAdd (k : ℤ_[p])) = e' (Multiplicative.ofAdd (k : ℤ_[p]))
      have hk : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
        rw [← ofAdd_zsmul, zsmul_one]
      rw [hk, map_zpow, map_zpow, h]
  simpa using key (Multiplicative.toAdd u)

theorem padicInt_hom_mem_cyc (e : Multiplicative ℤ_[p] →* F) (he : Continuous e) (u : Multiplicative ℤ_[p]) :
    e u ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
  have hd := PadicInt.denseRange_intCast (p := p)
  have key : ∀ a : ℤ_[p], e (Multiplicative.ofAdd a) ∈ Cyc (e (Multiplicative.ofAdd 1)) := by
    intro a
    refine hd.induction_on (p := fun a => e (Multiplicative.ofAdd a) ∈ Cyc (e (Multiplicative.ofAdd 1))) a ?_ ?_
    · exact (Subgroup.isClosed_topologicalClosure _).preimage (he.comp continuous_ofAdd)
    · intro k
      show e (Multiplicative.ofAdd (k : ℤ_[p])) ∈ _
      have hk : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
        rw [← ofAdd_zsmul, zsmul_one]
      rw [hk, map_zpow]
      exact Subgroup.le_topologicalClosure _ (Subgroup.zpow_mem_zpowers _ k)
  simpa using key (Multiplicative.toAdd u)

theorem exists_padicInt_hom_range_cyc [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (hP : ProP p F) (c : F) :
    ∃ e : Multiplicative ℤ_[p] →* F, Continuous e ∧ e (Multiplicative.ofAdd 1) = c ∧
      ∀ x, x ∈ Cyc c ↔ ∃ u, e u = x := by
  obtain ⟨ψ, hψc, hψn⟩ := AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂.u0_ext p hP c
  have hd := PadicInt.denseRange_intCast (p := p)
  have hadd : ∀ x y : ℤ_[p], ψ (x + y) = ψ x * ψ y := by
    intro x y
    refine hd.induction_on₂ (p := fun x y => ψ (x + y) = ψ x * ψ y) ?_ ?_ x y
    · exact isClosed_eq (hψc.comp (continuous_fst.add continuous_snd))
        ((hψc.comp continuous_fst).mul (hψc.comp continuous_snd))
    · intro a b
      show ψ ((a : ℤ_[p]) + (b : ℤ_[p])) = ψ a * ψ b
      rw [← Int.cast_add, hψn, hψn, hψn, zpow_add]
  have h0 : ψ 0 = 1 := by simpa using hψn 0
  let e : Multiplicative ℤ_[p] →* F :=
    { toFun := fun u => ψ (Multiplicative.toAdd u)
      map_one' := by simp only [toAdd_one]; exact h0
      map_mul' := fun u v => by simp only [toAdd_mul]; exact hadd _ _ }
  have he : ∀ u, e u = ψ (Multiplicative.toAdd u) := fun u => rfl
  have hec : Continuous e := hψc.comp continuous_toAdd
  have he1 : e (Multiplicative.ofAdd 1) = c := by
    rw [he, toAdd_ofAdd]
    simpa using hψn 1
  refine ⟨e, hec, he1, ?_⟩
  intro x
  constructor
  · intro hx
    have hK : IsClosed (Set.range ψ) := (isCompact_range hψc).isClosed
    have hsub : ((Subgroup.zpowers c : Subgroup F) : Set F) ⊆ Set.range ψ := by
      intro y hy
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      exact ⟨n, hψn n⟩
    have hx' : x ∈ closure ((Subgroup.zpowers c : Subgroup F) : Set F) := by
      rw [← Subgroup.topologicalClosure_coe]
      exact hx
    obtain ⟨u, rfl⟩ := (hK.closure_subset_iff.mpr hsub) hx'
    exact ⟨Multiplicative.ofAdd u, rfl⟩
  · rintro ⟨u, rfl⟩
    have := padicInt_hom_mem_cyc p e hec u
    rwa [he1] at this

def padicMulHom (k : ℤ_[p]) : Multiplicative ℤ_[p] →* Multiplicative ℤ_[p] :=
  (AddMonoidHom.mulLeft k).toMultiplicative

theorem padicMulHom_apply₂ (k : ℤ_[p]) (u : Multiplicative ℤ_[p]) :
    padicMulHom p k u = Multiplicative.ofAdd (k * Multiplicative.toAdd u) := rfl

theorem padicMulHom_cont (k : ℤ_[p]) : Continuous (padicMulHom p k) :=
  continuous_ofAdd.comp ((continuous_const.mul continuous_id).comp continuous_toAdd)

end
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
