import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaSectionDimension.TwistedPullbacks
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationByP.DegreeTwoSections

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem finrank_span_sections_sq (hS3 : S3) (hCn : ThetaFunctionFifthStatement) (hDv : Dv) {p : ℕ} {K k Ω : Type} [Field K] [Field k]
    [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (m : ℕ) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (A : T.M) (hA : T.IsFixedOverSubfield L A) :
    Module.finrank L (Submodule.span L (T.Sec L (m ^ 2) (m • A))) = m ^ (2 * h) := by
  obtain ⟨_, hfinJ, hk0⟩ := hDv p K k Ω hp hU h T hT m hpm
  have hcl0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := baseConstantField_closed hU
  have hrep : ∀ x : T.TorsionQuotient m, ∃ b : T.M, (∃ hb : b ∈ T.TorsionPreimageSubgroup m,
      (QuotientAddGroup.mk (⟨b, hb⟩ : T.TorsionPreimageSubgroup m) : T.TorsionQuotient m) = x) ∧ T.IsFixedOverSubfield (k0 K k Ω) b := by
    intro x
    set a : T.TorsionPreimageSubgroup m := Quotient.out x with ha
    obtain ⟨y, hy, hFy⟩ := hT.o6b (k0 K k Ω) hcl0 a.1 (hk0 a.1 a.2)
    have hmem : a.1 + y ∈ T.TorsionPreimageSubgroup m := by
      show m • (a.1 + y) ∈ T.Λ
      rw [smul_add]; exact T.Λ.add_mem a.2 (AddSubgroup.nsmul_mem _ hy m)
    refine ⟨a.1 + y, ⟨hmem, ?_⟩, hFy⟩
    have hx : (QuotientAddGroup.mk a : T.TorsionQuotient m) = x := Quotient.out_eq' x
    rw [← hx, QuotientAddGroup.eq]
    rw [AddSubgroup.mem_addSubgroupOf]
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg]
    rw [neg_add_rev, add_assoc, neg_add_cancel, add_zero]
    exact T.Λ.neg_mem hy
  choose b hb hbk using hrep
  obtain ⟨hli, hsp⟩ := hS3 p K k Ω hp hU h T hT L hL m A hm hpm hA b hb hbk
  have : Fintype (T.TorsionQuotient m) := Fintype.ofFinite _
  rw [← hsp, finrank_span_eq_card hli, ← Nat.card_eq_fintype_card]
  exact hCn p K k Ω hp hU h T hT m hpm

theorem squareDegreeSections_glue (hEig : TwistedPullbackEigensections) (hS0a : S0a) (hS0b : S0b) (hS0d : S0d) (hS3 : S3)
    (hCn : ThetaFunctionFifthStatement) (hDv : Dv) : JacobianBaseChangeAuxiliary := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT L n A hL hn hA
  apply le_pow_of_coprime_square_bounds p n h _ hp.two_le (by omega)
  intro m m' hm hpm hcop hpm' hle
  have hm' : 2 ≤ m' := by
    by_contra hlt
    push Not at hlt
    interval_cases m' <;> nlinarith
  have h1 := hEig p K k Ω hp hU h T hT L n A m hL hn hA hm hpm hcop
  have hmA : T.IsFixedOverSubfield L (m • A) := fixedPoint_nsmul T L A m hA
  have hnegA : T.IsFixedOverSubfield L (-(m • A)) := fun σ hσ => by rw [smul_neg, hmA σ hσ]
  have hn2 : 2 ≤ m ^ 2 * n := by nlinarith
  have h2 := finrank_span_sections_mono T hS0a hS0b hS0d hp hU hT L hL (m ^ 2 * n) (m' ^ 2) (m • A) (-(m • A))
    hn2 hle hmA hnegA
  have h0 : T.IsFixedOverSubfield L (0 : T.M) := fun σ _ => smul_zero σ
  have h3 := finrank_span_sections_sq hS3 hCn hDv hp hU T hT L hL m' hm' hpm' 0 h0
  rw [add_neg_cancel, ← smul_zero m'] at h2
  rw [h3] at h2
  exact h1.trans h2

end PadicSections.G.Mv
