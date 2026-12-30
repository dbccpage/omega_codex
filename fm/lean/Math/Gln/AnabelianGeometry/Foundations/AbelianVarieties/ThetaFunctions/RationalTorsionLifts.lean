import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.PairingOrthogonality
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaBasis.AutomorphyFactorRational
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.SectionRatioSpanLifts

open PadicSections.G.ThetaVarieties PadicSections.G.ThetaTransformationLaws PadicSections.G.WeilPairingOrthogonality PadicSections.G.ThetaMultiplierRationality

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}

theorem span_ratio {ι : Type} (L : IntermediateField K Ω) (φ : ι → T.M → Ω) (X Y : T.M) (a : Ω)
    (h : ∀ i, φ i Y = a * φ i X) :
    ∀ f ∈ Submodule.span L (Set.range φ), f Y = a * f X := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨i, rfl⟩ := hg
    exact h i
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg, mul_add]
  | smul c f _ hf => simp only [Pi.smul_apply, hf, mul_smul_comm]

theorem lifts {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω]
    {h : ℕ} (hT : T.IsThetaVariety p k h) (hk : IsAlgClosedFiniteTrdeg (k0 K k Ω)) (m : ℕ)
    (hfl : ∀ A ∈ T.TorsionPreimageSubgroup m, T.fl A ≤ k0 K k Ω) :
    ∃ b : T.TorsionQuotient m → T.M,
      (∀ x, ∃ hb : b x ∈ T.TorsionPreimageSubgroup m, (QuotientAddGroup.mk (⟨b x, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧
      (∀ x, T.IsFixedOverSubfield (k0 K k Ω) (b x)) := by
  have key : ∀ x : T.TorsionQuotient m, ∃ B : T.M, (∃ hb : B ∈ T.TorsionPreimageSubgroup m,
      (QuotientAddGroup.mk (⟨B, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧ T.IsFixedOverSubfield (k0 K k Ω) B := by
    intro x
    obtain ⟨⟨y, hy⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨l, hl, hfx⟩ := hT.o6b _ hk y (hfl y hy)
    have hyl : y + l ∈ T.TorsionPreimageSubgroup m := (T.TorsionPreimageSubgroup m).add_mem hy (mem_torsion_of_mem_lattice₂ hl)
    refine ⟨y + l, ⟨hyl, ?_⟩, hfx⟩
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
    have e : ((-(⟨y + l, hyl⟩ : T.TorsionPreimageSubgroup m) + ⟨y, hy⟩ : T.TorsionPreimageSubgroup m) : T.M) = -l := by
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]; abel
    rw [e]; exact T.Λ.neg_mem hl
  choose b hb using key
  exact ⟨b, fun x => (hb x).1, fun x => (hb x).2⟩

end PadicSections.G.SectionRatioSpanLifts
