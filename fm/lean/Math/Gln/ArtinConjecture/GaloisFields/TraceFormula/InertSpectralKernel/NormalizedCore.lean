import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerAverage.LeftEquivariance
import Gln.ArtinConjecture.GaloisFields.TraceFormula.LocalComparison.InertGroup
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Topology Filter
noncomputable section
namespace ArtinGaloisProofs.InertKernelAdjoint

section grp
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

def conjCore (P0 U : Subgroup G) : Subgroup G where
  carrier := {g | ∀ p ∈ P0, p⁻¹ * g * p ∈ U}
  mul_mem' {a b} ha hb p hp := by
    have e : p⁻¹ * (a * b) * p = (p⁻¹ * a * p) * (p⁻¹ * b * p) := by group
    rw [e]; exact U.mul_mem (ha p hp) (hb p hp)
  one_mem' p hp := by simp
  inv_mem' {a} ha p hp := by
    have e : p⁻¹ * a⁻¹ * p = (p⁻¹ * a * p)⁻¹ := by group
    rw [e]; exact U.inv_mem (ha p hp)

theorem conjCore_le (P0 U : Subgroup G) : conjCore P0 U ≤ U := fun g hg => by
  simpa using hg 1 P0.one_mem

theorem conjCore_norm (P0 U : Subgroup G) :
    ∀ p ∈ P0, ∀ u ∈ conjCore P0 U, p⁻¹ * u * p ∈ conjCore P0 U := by
  intro p hp u hu q hq
  have e : q⁻¹ * (p⁻¹ * u * p) * q = (p * q)⁻¹ * u * (p * q) := by group
  rw [e]; exact hu _ (P0.mul_mem hp hq)

theorem conjCore_open (P0 U : Subgroup G) (hP0 : IsCompact (P0 : Set G)) (hU : IsOpen (U : Set G)) :
    IsOpen (conjCore P0 U : Set G) := by
  apply Subgroup.isOpen_of_mem_nhds
  have hc : Continuous fun z : G × G => z.2⁻¹ * z.1 * z.2 := by fun_prop
  have h : ∀ p ∈ (P0 : Set G), ∀ᶠ z : G × G in 𝓝 ((1 : G), p), z.2⁻¹ * z.1 * z.2 ∈ (U : Set G) := by
    intro p _
    have hm : (fun z : G × G => z.2⁻¹ * z.1 * z.2) ((1 : G), p) ∈ (U : Set G) := by simp [U.one_mem]
    exact hc.continuousAt.preimage_mem_nhds (hU.mem_nhds hm)
  have := hP0.eventually_forall_of_forall_eventually (x₀ := (1 : G)) (P := fun g p => p⁻¹ * g * p ∈ (U : Set G)) h
  filter_upwards [this] with g hg p hp using hg p hp

theorem conjCore_compact [T2Space G] (P0 U : Subgroup G) (hU : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) : IsCompact (conjCore P0 U : Set G) := by
  refine hUc.of_isClosed_subset ?_ (conjCore_le P0 U)
  have e : (conjCore P0 U : Set G) = ⋂ p ∈ (P0 : Set G), (fun g => p⁻¹ * g * p) ⁻¹' (U : Set G) := by
    ext g; simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe]; rfl
  rw [e]
  exact isClosed_biInter fun p _ => (Subgroup.isClosed_of_isOpen U hU).preimage (by fun_prop)

theorem level_of_lc (hB : ∀ O ∈ 𝓝 (1 : G), ∃ V : Subgroup G, IsOpen (V : Set G) ∧ (V : Set G) ⊆ O)
    (f : G → ℂ) (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∃ V : Subgroup G, IsOpen (V : Set G) ∧ ∀ y, ∀ u ∈ V, f (y * u) = f y := by
  have hg : ∀ g : G, ∃ V : Subgroup G, IsOpen (V : Set G) ∧ ∀ u ∈ V, f (g * u) = f g := by
    intro g
    have h1 : {y | f y = f g} ∈ 𝓝 g := (hf.isOpen_fiber (f g)).mem_nhds rfl
    have h2 : (fun u => g * u) ⁻¹' {y | f y = f g} ∈ 𝓝 (1 : G) := by
      apply (continuous_const_mul g).continuousAt.preimage_mem_nhds; simpa using h1
    obtain ⟨V, hV, hVs⟩ := hB _ h2
    exact ⟨V, hV, fun u hu => hVs hu⟩
  choose V hVo hV using hg
  obtain ⟨t, ht⟩ := hc.isCompact.elim_finite_subcover (fun g => (fun u => g * u) '' (V g : Set G))
    (fun g => isOpenMap_mul_left g _ (hVo g)) (fun y _ => Set.mem_iUnion.2 ⟨y, 1, (V y).one_mem, mul_one y⟩)
  refine ⟨⨅ g ∈ t, V g, ?_, ?_⟩
  · apply Subgroup.isOpen_of_mem_nhds
    refine Filter.mem_of_superset ((Filter.biInter_finset_mem t).2 fun g _ => (hVo g).mem_nhds (V g).one_mem) ?_
    intro z hz
    simp only [SetLike.mem_coe, Subgroup.mem_iInf]
    intro g hg; exact Set.mem_iInter₂.1 hz g hg
  · intro y u hu
    have hu' : ∀ g ∈ t, u ∈ V g := fun g hg => by
      simp only [Subgroup.mem_iInf] at hu; exact hu g hg
    by_cases hy : y ∈ tsupport f
    · have := ht hy
      simp only [Set.mem_iUnion] at this
      obtain ⟨g, hg, a, ha, rfl⟩ := this
      rw [mul_assoc, hV g _ (mul_mem ha (hu' g hg)), hV g a ha]
    · by_cases hyu : y * u ∈ tsupport f
      · have := ht hyu
        simp only [Set.mem_iUnion] at this
        obtain ⟨g, hg, a, ha, e⟩ := this
        have e2 : y = g * (a * u⁻¹) := by
          calc y = y * u * u⁻¹ := by group
            _ = g * a * u⁻¹ := by rw [← e]
            _ = g * (a * u⁻¹) := by group
        rw [← e, hV g a ha, e2, hV g _ (mul_mem ha (inv_mem (hu' g hg)))]
      · rw [image_eq_zero_of_notMem_tsupport hyu, image_eq_zero_of_notMem_tsupport hy]

variable [MeasurableSpace G]

theorem int_right_inv {μ0 : Measure G} {P0 U : Subgroup G} (hnull : μ0 (P0 : Set G)ᶜ = 0)
    (hN : ∀ p ∈ P0, ∀ u ∈ U, p⁻¹ * u * p ∈ U) (F : G → ℂ) (hF : ∀ y, ∀ u ∈ U, F (y * u) = F y)
    (c : G → ℂ) (g u : G) (hu : u ∈ U) :
    ∫ p, c p * F (g * u * p) ∂μ0 = ∫ p, c p * F (g * p) ∂μ0 := by
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 hnull] with p hp
  have e : g * u * p = g * p * (p⁻¹ * u * p) := by group
  rw [e, hF _ _ (hN p hp u hu)]

theorem adj_supp [T2Space G] {μ0 : Measure G} {P0 : Subgroup G} (hP0 : IsCompact (P0 : Set G))
    (hnull : μ0 (P0 : Set G)ᶜ = 0) (c : G → ℂ) (h : G → ℂ) (hh : HasCompactSupport h) :
    HasCompactSupport (fun g => ∫ p, c p * h (g * p) ∂μ0) := by
  refine HasCompactSupport.intro (hh.isCompact.mul hP0.inv) ?_
  intro g hg
  refine integral_eq_zero_of_ae ?_
  filter_upwards [mem_ae_iff.2 hnull] with p hp
  have hn : g * p ∉ tsupport h := fun hm => hg ⟨g * p, hm, p⁻¹, by simpa using hp, by group⟩
  simp [image_eq_zero_of_notMem_tsupport hn]
end grp
end ArtinGaloisProofs.InertKernelAdjoint
