import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.Annihilator.RationalTateSpace
import Gln.AnabelianGeometry.Foundations.Assembly.ThetaFunctions.Products
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField

noncomputable section

open Classical

namespace PadicSections.G.SectionZeroSetInvariance

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem cl_k0 {p : ℕ} (hU : IsUniversalDomain p K k Ω) : IsAlgClosedFiniteTrdeg (k0 K k Ω) := by
  obtain ⟨hc1, hc2⟩ := PadicSections.G.BaseAlgebraicClosureImage.k0_cl (K := K) (k := k) (Ω := Ω) hU.2.1.isAlgebraic hU.2.1.isAlgClosed
  exact ⟨hc1, by rw [show k0 K k Ω = (IsScalarTower.toAlgHom K k Ω).fieldRange from rfl, hc2]; exact Cardinal.aleph0_pos⟩

theorem section_zero_out_class_iff {p h : ℕ} {T : ThetaVarietyData K Ω} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (hT : T.IsThetaVariety p k h) {n : ℕ} {A : T.M}
    {f : T.M → Ω} (hn : 2 ≤ n) (hA : T.IsFixedOverSubfield (k0 K k Ω) A) (hf : f ∈ T.Sec (k0 K k Ω) n A) (X : T.M) :
    f (Quotient.out (cl T X)) = 0 ↔ f X = 0 := by
  have hy : -X + Quotient.out (cl T X) ∈ T.Λ := QuotientAddGroup.eq.mp (Quotient.out_eq (cl T X)).symm
  have e := ((PadicSections.G.Products₂.s0c p K k Ω hp hU h T hT _ (cl_k0 hU)).1 n A A f hn hA hA hf).2.2.2 X _ hy
  rw [add_neg_cancel_left] at e
  rw [e]
  have h1 : T.cx (-X + Quotient.out (cl T X)) ≠ 0 := by
    unfold ThetaVarietyData.cx; rw [dif_pos hy]; exact Units.ne_zero _
  have h2 : T.χx (-X + Quotient.out (cl T X)) (n • X + A) ≠ 0 := by
    unfold ThetaVarietyData.χx; rw [dif_pos hy]; unfold ThetaVarietyData.χv; exact Units.ne_zero _
  constructor
  · intro h0
    rcases mul_eq_zero.mp h0 with h3 | h3
    · exact absurd h3 (mul_ne_zero (pow_ne_zero _ h1) h2)
    · exact h3
  · intro h0; rw [h0, mul_zero]

theorem anB (hDl : CurveBaseChangeStatement) : PadicSections.G.RationalTateSpace.RationalTateSpaceAuxiliary := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT l _ ζ n _ ι₀ Ψ hl hZt hTl S hSc hS hW
  have hl' : l.Prime := Fact.out
  obtain ⟨𝓕, h𝓕, hSeq⟩ := hSc
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, y₀ ∉ S := by
    by_contra hc
    push Not at hc
    exact hS (eq_top_iff.mpr (fun y _ => hc y))
  have hy₀' : y₀ ∉ (S : Set (ThetaQuotientGroup T)) := hy₀
  rw [hSeq] at hy₀'
  obtain ⟨f, hf, hfy⟩ : ∃ f ∈ 𝓕, f (Quotient.out y₀) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hy₀' hc
  obtain ⟨nf, A, hn, hA, hfs⟩ := h𝓕 f hf
  have hf0 : f ≠ 0 := fun h0 => hfy (by rw [h0]; rfl)
  set s := nf + 2
  have hls : nf + 2 ≤ (l ^ s) ^ 2 := by
    have h1 : s < l ^ s := Nat.lt_pow_self hl'.one_lt
    have h2 : l ^ s ≤ (l ^ s) ^ 2 := Nat.le_self_pow (by norm_num) _
    omega
  have hpl : ¬ p ∣ l ^ s := by
    intro hd
    exact hl ((Nat.prime_dvd_prime_iff_eq hp hl').mp (hp.dvd_of_dvd_pow hd)).symm
  obtain ⟨X, hXT, -, hfX⟩ := hDl p K k Ω hp hU h T hT _ nf A f (PadicSections.G.SectionZeroSetInvariance.cl_k0 hU) hn hA hfs hf0 (l ^ s) hpl hls
  have hXt : ((l ^ s) ^ 2) • cl T X = 0 := by
    have e : cl T (((l ^ s) ^ 2) • X) = ((l ^ s) ^ 2) • cl T X := map_nsmul (QuotientAddGroup.mk' T.Λ) _ X
    rw [← e]
    exact (QuotientAddGroup.eq_zero_iff _).mpr hXT
  have hXr : cl T X ∈ ι₀.range := (hTl.2.1 _).2 ⟨2 * s, by rw [pow_mul']; exact hXt⟩
  obtain ⟨v, hv⟩ := hXr
  have hvW : v ∈ PadicSections.G.RationalTateSpace.RationalTateSpace₂ ι₀ S := by rw [hW]; trivial
  have hXS : cl T X ∈ S := by have := hvW 1; rw [one_smul, hv] at this; exact this
  have hXS' : cl T X ∈ (S : Set (ThetaQuotientGroup T)) := hXS
  rw [hSeq] at hXS'
  exact hfX ((section_zero_out_class_iff hp hU hT hn hA hfs X).1 (hXS' f hf))

end PadicSections.G.SectionZeroSetInvariance
