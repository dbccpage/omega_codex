import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ConverseFromCharacters.KummerStatements
import Gln.AnabelianGeometry.Foundations.Valuations.FrobeniusExistence.AlgebraicClosure

noncomputable section

namespace PadicSections
namespace G
namespace GaloisActionOnPlaces₂

open CapD GenusZeroPrimeToP ConverseFromCharacters

variable {K : Type} [Field K]

theorem mem_gm {m : ℕ} {g : HE.GK K} :
    g ∈ RootsOfUnityFixingSubgroup (K := K) m ↔ ∀ z : HE.Cl K, z ^ m = 1 → g z = z := by
  constructor
  · intro hg z hz
    exact (mem_fixingSubgroup_iff _).1 hg z (IntermediateField.subset_adjoin K _ hz)
  · intro h
    have hle : IntermediateField.adjoin K {z : HE.Cl K | z ^ m = 1} ≤
        IntermediateField.fixedField (Subgroup.zpowers g) := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      intro f hf
      obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
      have hs : g ∈ MulAction.stabilizer (HE.GK K) z := by
        rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def]; exact h z hz
      have := (MulAction.stabilizer (HE.GK K) z).zpow_mem hs k
      rw [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at this
      exact this
    exact (IntermediateField.le_iff_le _ _).1 hle (Subgroup.mem_zpowers g)

theorem lc_of_ker {H M : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [Group M]
    (ch : H →* M) (hk : IsOpen (ch.ker : Set H)) : IsLocallyConstant ch := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  intro y
  by_cases hy : ∃ x0, ch x0 = y
  · obtain ⟨x0, rfl⟩ := hy
    have : ch ⁻¹' {ch x0} = (fun x => x0⁻¹ * x) ⁻¹' (ch.ker : Set H) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv]
      constructor
      · intro h; rw [h, inv_mul_cancel]
      · intro h; rw [← mul_inv_cancel_left (ch x0) (ch x), h, mul_one]
    rw [this]
    exact hk.preimage (continuous_const.mul continuous_id)
  · push Not at hy
    have : ch ⁻¹' {y} = ∅ := by
      ext x; simp [hy x]
    rw [this]; exact isOpen_empty

theorem act_of_fr {p n : ℕ} {g : HE.GK K} {u : ValuationSubring (HE.Cl K)} (h : HE.Fr p g u n) :
    HE.act g u = u := by
  ext a
  change g.symm a ∈ u ↔ a ∈ u
  rw [← h.2.1, AlgEquiv.apply_symm_apply]

theorem mem_act {s : HE.GK K} {u : ValuationSubring (HE.Cl K)} {a : HE.Cl K} :
    a ∈ HE.act s u ↔ s.symm a ∈ u := Iff.rfl

theorem below_act (s : HE.GK K) (u : ValuationSubring (HE.Cl K)) : HE.below (HE.act s u) = HE.below u := by
  ext a
  change s.symm (algebraMap K (HE.Cl K) a) ∈ u ↔ algebraMap K (HE.Cl K) a ∈ u
  rw [AlgEquiv.commutes]

theorem act_mem_offS {S : Set (ValuationSubring K)} (s : HE.GK K) {u : ValuationSubring (HE.Cl K)}
    (hu : u ∈ closurePlacesOffSet S) : HE.act s u ∈ closurePlacesOffSet S := by
  refine ⟨fun h => hu.1 ?_, by rw [below_act]; exact hu.2⟩
  ext a
  constructor
  · intro _; trivial
  · intro _
    have : s a ∈ HE.act s u := by rw [h]; trivial
    rw [mem_act, AlgEquiv.symm_apply_apply] at this
    exact this

end GaloisActionOnPlaces₂
end G
end PadicSections
