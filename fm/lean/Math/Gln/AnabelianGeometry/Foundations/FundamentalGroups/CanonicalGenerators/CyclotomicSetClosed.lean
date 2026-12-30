import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CanonicalGenerators.ClosedDenseSubset
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.InertiaGenerators.Marking

noncomputable section

namespace PadicSections
namespace G
namespace CyclotomicCompatibleSet

open CyclicSubgroupClosure ConjugacyStableCyclicCoset

variable {K : Type} [Field K]

theorem eval_closed (x y : HE.Cl K) : IsClosed {g : HE.GK K | g x = y} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro g hg
  have hxi : IsIntegral K x := (Algebra.IsIntegral.isIntegral x)
  let E' : IntermediateField K (HE.Cl K) := IntermediateField.adjoin K {x}
  have : FiniteDimensional K E' := IntermediateField.adjoin.finiteDimensional hxi
  have hxE : x ∈ E' := IntermediateField.subset_adjoin K {x} (Set.mem_singleton x)
  refine ⟨(fun h => g * h) '' (E'.fixingSubgroup : Set (HE.GK K)), ?_, ?_, ?_⟩
  · rintro _ ⟨h, hh, rfl⟩
    have : h x = x := (IntermediateField.mem_fixingSubgroup_iff E' h).1 hh x hxE
    show (g * h) x ≠ y
    rw [AlgEquiv.mul_apply, this]; exact hg
  · exact (Homeomorph.mulLeft g).isOpenMap _ (IntermediateField.fixingSubgroup_isOpen E')
  · exact ⟨1, E'.fixingSubgroup.one_mem, mul_one g⟩

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [T2Space E] (π : E →* HE.GK K) (c : π.ker) (N : ℕ)

def CyclotomicConjugationSet : Set E :=
  {e | ∃ a : ℕ, a < N ∧ (∀ ζ : HE.Cl K, ζ ^ N = 1 → π e ζ = ζ ^ a) ∧
    ∃ x : π.ker, (x : E) = e * c * e⁻¹ ∧ x ∈ conjugateCosetSet c N a}

omit [CompactSpace E] [T2Space E] in
theorem mem_Hs (hN : 0 < N) {e : E} {a : ℕ} (h1 : ∀ ζ : HE.Cl K, ζ ^ N = 1 → π e ζ = ζ ^ a)
    {x : π.ker} (hx : (x : E) = e * c * e⁻¹) (hk : x ∈ conjugateCosetSet c N a) : e ∈ CyclotomicConjugationSet π c N := by
  refine ⟨a % N, Nat.mod_lt _ hN, fun ζ hζ => ?_, x, hx, ?_⟩
  · rw [h1 ζ hζ]
    conv_lhs => rw [← Nat.mod_add_div a N]
    rw [pow_add, pow_mul, hζ, one_pow, mul_one]
  · rw [conjugateCosetSet_eq_of_dvd (u := ((a % N : ℕ) : ℤ)) (v := (a : ℤ)) ?_]
    · exact hk
    · refine ⟨-((a / N : ℕ) : ℤ), ?_⟩
      have h' : ((a % N : ℕ) : ℤ) + N * ((a / N : ℕ) : ℤ) = a := by exact_mod_cast Nat.mod_add_div a N
      linarith

omit [CompactSpace E] [T2Space E] in
theorem conj_mem {e e' : E} (he : e ∈ CyclotomicConjugationSet π c N) {f : E} (hf : f ∈ π.ker)
    (hee : e' * (c : E) * e'⁻¹ = f * c * f⁻¹)
    (hχ : ∀ ζ : HE.Cl K, ζ ^ N = 1 → π (e * e') ζ = π e ζ) : e * e' ∈ CyclotomicConjugationSet π c N := by
  obtain ⟨a, ha, h1, x, hx, hk⟩ := he
  have hmem : e * f * e⁻¹ ∈ π.ker := by
    rw [MonoidHom.mem_ker] at hf ⊢; rw [map_mul, map_mul, hf, mul_one, map_inv, mul_inv_cancel]
  refine ⟨a, ha, fun ζ hζ => by rw [hχ ζ hζ, h1 ζ hζ], ⟨e * f * e⁻¹, hmem⟩ * x * ⟨e * f * e⁻¹, hmem⟩⁻¹,
    ?_, conj_mem_kset _ _ _ _ hk⟩
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, hx]
  rw [show e * e' * (c : E) * (e * e')⁻¹ = e * (e' * c * e'⁻¹) * e⁻¹ by group, hee]
  group

omit [CompactSpace E] [T2Space E] in
theorem isCompact_powerClassSet [CompactSpace π.ker] (a : ℤ) : IsCompact (conjugateCosetSet c N a) := by
  have hz : CompactSpace (zc (c ^ N)) := isCompact_iff_compactSpace.1 (isClosed_zc _).isCompact
  have : conjugateCosetSet c N a = Set.range (fun q : π.ker × zc (c ^ N) => q.1 * (c ^ a * q.2) * q.1⁻¹) := by
    ext x
    constructor
    · rintro ⟨f, w, hw, rfl⟩; exact ⟨(f, ⟨w, hw⟩), rfl⟩
    · rintro ⟨⟨f, w⟩, rfl⟩; exact ⟨f, w, w.2, rfl⟩
  rw [this]
  exact isCompact_range (by fun_prop)

theorem Hs_closed (hπ : Continuous π) : IsClosed (CyclotomicConjugationSet π c N) := by
  have := ClosedKernelStableSubset.t2Space_absoluteGaloisGroup (K := K)
  have hker : IsClosed (π.ker : Set E) := by
    have : (π.ker : Set E) = π ⁻¹' {1} := by ext; simp
    rw [this]; exact isClosed_singleton.preimage hπ
  have : CompactSpace π.ker := isCompact_iff_compactSpace.1 hker.isCompact
  have e : CyclotomicConjugationSet π c N = ⋃ a ∈ Finset.range N, ({e : E | ∀ ζ : HE.Cl K, ζ ^ N = 1 → π e ζ = ζ ^ a} ∩
      (fun e : E => e * (c : E) * e⁻¹) ⁻¹' (Subtype.val '' conjugateCosetSet c N a)) := by
    ext e
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
      Set.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨a, ha, h1, x, hx, hk⟩; exact ⟨a, ha, h1, x, hk, hx⟩
    · rintro ⟨a, ha, h1, x, hk, hx⟩; exact ⟨a, ha, h1, x, hx, hk⟩
  rw [e]
  refine isClosed_biUnion_finset fun a _ => IsClosed.inter ?_ ?_
  · have : {e : E | ∀ ζ : HE.Cl K, ζ ^ N = 1 → π e ζ = ζ ^ a} =
        ⋂ ζ : HE.Cl K, ⋂ (_ : ζ ^ N = 1), π ⁻¹' {g : HE.GK K | g ζ = ζ ^ a} := by
      ext; simp
    rw [this]
    exact isClosed_iInter fun ζ => isClosed_iInter fun _ => (eval_closed _ _).preimage hπ
  · exact ((isCompact_powerClassSet π c N a).image continuous_subtype_val).isClosed.preimage (by fun_prop)

end CyclotomicCompatibleSet
end G
end PadicSections

end
