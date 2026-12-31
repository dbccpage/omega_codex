import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CappedGroupStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.CuspGroups.Malnormality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Double.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.GenusZeroStructure.HomomorphismLift

namespace AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {G1 : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (pr : E →* G1)

abbrev conjOnKernel₃ (γ : E) : pr.ker →* pr.ker := (MulAut.conjNormal γ : MulAut pr.ker).toMonoidHom

theorem coe_kerConj (γ : E) (k : pr.ker) : ((conjOnKernel₃ pr γ k : pr.ker) : E) = γ * k * γ⁻¹ :=
  MulAut.conjNormal_apply γ k

theorem continuous_kerConj (γ : E) : Continuous (conjOnKernel₃ pr γ) := by
  have : Continuous fun k : pr.ker => ((conjOnKernel₃ pr γ k : pr.ker) : E) := by
    simp_rw [coe_kerConj]; exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  exact continuous_induced_rng.2 this

def cuspNormalizerSet {n : ℕ} (x : Fin n → pr.ker) (c : Fin n) : Set E :=
  {γ | ∃ z ∈ Cyc (x c), γ * (x c : E) * γ⁻¹ = (z : E)}

theorem isHom_kernel_apply_padicHom {l : pr.ker → ℤ_[p]} (hl : IsHom p ⊤ l) (e : Multiplicative ℤ_[p] →* pr.ker)
    (he : Continuous e) (a : ℤ_[p]) :
    l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1)) := by
  have hd := PadicInt.denseRange_intCast (p := p)
  have hlc := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_cont p hl
  refine hd.induction_on (p := fun a => l (e (Multiplicative.ofAdd a)) = a * l (e (Multiplicative.ofAdd 1))) a ?_ ?_
  · exact isClosed_eq (hlc.comp (he.comp continuous_ofAdd)) (continuous_id.mul continuous_const)
  · intro k
    show l (e (Multiplicative.ofAdd (k : ℤ_[p]))) = (k : ℤ_[p]) * _
    have hk : Multiplicative.ofAdd (k : ℤ_[p]) = Multiplicative.ofAdd (1 : ℤ_[p]) ^ k := by
      rw [← ofAdd_zsmul, zsmul_one]
    rw [hk, map_zpow, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_zpow p hl]

variable [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] [CompactSpace pr.ker]

theorem isHom_kerConj_eq_cyclotomicChar_mul {n : ℕ} {α β : Fin 0 → pr.ker} {x : Fin n → pr.ker} (hM : MarkSys p α β x)
    (hmk : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ γ : E, ∃ t : pr.ker, γ * x c * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : pr.ker) : E))
    {l : pr.ker → ℤ_[p]} (hl : IsHom p ⊤ l) (γ : E) (k : pr.ker) :
    l (conjOnKernel₃ pr γ k) = ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * l k := by
  have h1 : IsHom p ⊤ (fun z => l (conjOnKernel₃ pr γ z)) := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_comp p hl _ (continuous_kerConj pr γ)
  have h2 : IsHom p ⊤ (fun z => ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p]) * l z + 0 * l z) :=
    AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_lin p hl hl _ 0
  have := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_ext p hM h1 h2 (fun d => ?_) k
  · simpa using this
  obtain ⟨e, he, he1, het⟩ := hmk d
  obtain ⟨t, ht⟩ := het γ
  have : conjOnKernel₃ pr γ (x d) = t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ :=
    Subtype.ext (by rw [coe_kerConj, ht])
  simp only [this, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_conj p hl, isHom_kernel_apply_padicHom pr hl e he, he1, zero_mul, add_zero]

theorem mul_mem_Nc {n : ℕ} (x : Fin n → pr.ker) (c : Fin n) {γ δ : E} (hγ : γ ∈ cuspNormalizerSet pr x c)
    (hδ : δ ∈ cuspNormalizerSet pr x c) : γ * δ ∈ cuspNormalizerSet pr x c := by
  obtain ⟨z, hz, hzd⟩ := hδ
  obtain ⟨w, hw, hwg⟩ := hγ
  have hxw : conjOnKernel₃ pr γ (x c) = w := Subtype.ext (by rw [coe_kerConj, hwg])
  have h1 := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_map_mem (conjOnKernel₃ pr γ) (continuous_kerConj pr γ) hz
  rw [hxw] at h1
  refine ⟨conjOnKernel₃ pr γ z, AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.grp_le_of_mem hw h1, ?_⟩
  rw [coe_kerConj, ← hzd]
  group

theorem isClosed_Nc {n : ℕ} (x : Fin n → pr.ker) (c : Fin n) : IsClosed (cuspNormalizerSet pr x c) := by
  have hK : IsCompact ((Subtype.val : pr.ker → E) '' (Cyc (x c) : Set pr.ker)) :=
    ((Subgroup.isClosed_topologicalClosure _).isCompact).image continuous_subtype_val
  have : cuspNormalizerSet pr x c = (fun γ : E => γ * (x c : E) * γ⁻¹) ⁻¹' ((Subtype.val : pr.ker → E) '' (Cyc (x c) : Set pr.ker)) := by
    ext γ
    simp only [cuspNormalizerSet, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
    constructor
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, h.symm⟩
    · rintro ⟨z, hz, h⟩; exact ⟨z, hz, h.symm⟩
  rw [this]
  exact hK.isClosed.preimage ((continuous_id.mul continuous_const).mul continuous_inv)

theorem exists_mem_cuspNormalizerSet_eq_mul {n : ℕ} (x : Fin n → pr.ker)
    (hmk : ∀ c : Fin n, ∃ e : Multiplicative ℤ_[p] →* pr.ker, Continuous e ∧ e (Multiplicative.ofAdd 1) = x c ∧
      ∀ γ : E, ∃ t : pr.ker, γ * x c * γ⁻¹ =
        ((t * e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])) * t⁻¹ : pr.ker) : E))
    (c : Fin n) (γ : E) : ∃ γ' ∈ cuspNormalizerSet pr x c, ∃ k : pr.ker, γ' = (k : E) * γ := by
  obtain ⟨e, he, he1, het⟩ := hmk c
  obtain ⟨t, ht⟩ := het γ
  refine ⟨(t⁻¹ : pr.ker) * γ, ⟨e (Multiplicative.ofAdd ((padicCyclotomicChar ((pr γ : G1) : padicAbsGaloisGroup p) : ℤ_[p]ˣ) : ℤ_[p])),
    by rw [← he1]; exact AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p e he _, ?_⟩, t⁻¹, rfl⟩
  have h : ((t⁻¹ : pr.ker) : E) * γ * (x c : E) * (((t⁻¹ : pr.ker) : E) * γ)⁻¹ =
      ((t⁻¹ : pr.ker) : E) * (γ * x c * γ⁻¹) * ((t⁻¹ : pr.ker) : E)⁻¹ := by group
  rw [h, ht]
  push_cast
  group

theorem mem_cyc_of_conj_mem_cyc (hp : p ≠ 2) (hP : ProP p pr.ker) {n : ℕ} {α β : Fin 0 → pr.ker} {x : Fin n → pr.ker}
    (hM : MarkSys p α β x) (c : Fin n) {k z : pr.ker} (hz : z ∈ Cyc (x c)) (hz1 : z ≠ 1)
    (hk : k * z * k⁻¹ ∈ Cyc (x c)) : k ∈ Cyc (x c) :=
  (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.cusp_malnormal₂ p (AbsoluteGrothendieck.CuspedSurfaceGroupWeights.SurfaceGroupDouble.dbl_main p) hp hP hM c c k z hz1 hz hk).2

end

end
end AbsoluteGrothendieck.CrossedProductTowers.SplitExtensions
