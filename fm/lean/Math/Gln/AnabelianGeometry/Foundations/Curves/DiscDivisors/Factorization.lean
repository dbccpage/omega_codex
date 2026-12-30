import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiscDivisors.Coefficients
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q.DeL
open PadicSections.B PadicSections.G.LocalCurveModels PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {r : ℕ} {Ω κ : Type} [Field Ω] [Field κ]
  {D : PolarGapData r (IntegerSubring₃ k)} {K : Type} [NormedCommRing K]

theorem isAlgClosed_embedding_fieldRange (b : ConstantFieldWithResidueMap l Ω κ) : IsAlgClosed b.j.fieldRange := by
  haveI : IsAlgClosed Ω := b.ok.1.1
  refine IsAlgClosed.of_ringEquiv Ω _ (RingEquiv.ofBijective b.j.rangeRestrictField ⟨b.j.rangeRestrictField.injective, ?_⟩)
  rintro ⟨x, hx⟩
  obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hx
  exact ⟨a, rfl⟩

theorem mem_fieldRange_of_mem_finiteExtension (b : ConstantFieldWithResidueMap l Ω κ) (k' : FinitePadicSubfield l) {x : ℂ_[l]} (hx : x ∈ k'.1) : x ∈ b.j.fieldRange := by
  haveI := k'.2
  haveI : Algebra.IsAlgebraic ℚ_[l] k'.1 := Algebra.IsAlgebraic.of_finite ℚ_[l] k'.1
  have h1 : IsAlgebraic ℚ_[l] (⟨x, hx⟩ : k'.1) := Algebra.IsAlgebraic.isAlgebraic _
  have h2 : IsAlgebraic ℚ_[l] x := IntermediateField.isAlgebraic_iff.mp h1
  obtain ⟨a, ha⟩ := (b.ok.2.2.2 x).2 h2
  exact RingHom.mem_fieldRange.mpr ⟨a, ha⟩

theorem exists_eq_prod_pointFactor (hW : W1) (b : ConstantFieldWithResidueMap l Ω κ) (C : PolarGapLaurentChart D ℂ_[l] K) (k' : FinitePadicSubfield l) (v : K) (hh : C.h (v - 1) = v - 1) (hn : ‖v - 1‖ < 1)
    (hc : ∀ j n, C.co v j n ∈ k'.1) :
    ∃ (N : ℕ) (zs : Fin (r + 1) → Fin N → Ω), (∀ j i, ‖b.j (zs j i)‖ < 1) ∧ v = ∏ j, ∏ i, C.pt j (b.j (zs j i)) := by
  obtain ⟨N, hN, hW'⟩ := hW r (IntegerSubring₃ k) D
  have hco : ∀ j i, C.co (v - 1) j i ∈ b.j.fieldRange := by
    intro j i
    rw [map_sub, Pi.sub_apply, Pi.sub_apply, laurent_coeff_one₂]
    refine Subfield.sub_mem _ (mem_fieldRange_of_mem_finiteExtension b k' (hc j i)) ?_
    split_ifs
    · exact Subfield.one_mem _
    · exact Subfield.zero_mem _
  obtain ⟨y, hy, hprod⟩ := hW' ℂ_[l] K C b.j.fieldRange (v - 1) (isAlgClosed_embedding_fieldRange b) hh hn hco
  choose zs hzs using fun j i => RingHom.mem_fieldRange.mp (hy j i).1
  refine ⟨N, zs, fun j i => ?_, ?_⟩
  · rw [hzs]
    by_contra h
    push Not at h
    have h1 := one_le_pow₀ h (n := N)
    have h2 := (hy j i).2
    linarith
  · simp_rw [hzs]
    rw [← hprod]; ring

end PadicSections.G.LocalCurveModels.Q.DeL
