import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.ApproximateImage
noncomputable section
open Classical Filter Polynomial
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section MP
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F]
  [Algebra Ω F] [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B}
  {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem norm_iota_sub_fl_le (U : TiltedModelCover X Y) {c : ℂ_[l]} (hc : c ∈ IntegerSubring₃ k) : ‖U.C.ι ⟨c, hc⟩ - Y.fl c‖ ≤ ρ := by
  have hp : l.Prime := Fact.out
  have hck := mem_field_of_mem_integerSubring hc
  have hcn := norm_le_one_of_mem_integerSubring hc
  have hlρ : ‖(l : ℂ_[l])‖ ≤ ρ := by
    have h2 := PadicComplex.norm_extends' (p := l) (l : ℚ_[l])
    rw [show ((l : ℚ_[l]) : ℂ_[l]) = (l : ℂ_[l]) by simp, Padic.norm_p] at h2
    rw [h2]; exact P.ul.2.2.1
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hf : 0 < f := P.ul.2.1
  have hcq : ‖c ^ l ^ (2 * f) - c‖ ≤ ρ := ((P.cs ⟨c, hck⟩).2.2.2.2.1 hcn).2.2
  obtain ⟨ζ, hζq, hcζ⟩ := exists_teichmuller_limit (2 * f) (by omega) hlρ hρ1 hcn hcq
  have hζn : ‖ζ‖ ≤ 1 := by
    rw [show ζ = c - (c - ζ) by ring]; exact norm_sub_le_of_norm_le_of_norm_le₃ hcn (hcζ.trans hρ1.le)
  have hq1 : 1 < l ^ (2 * f) := Nat.one_lt_pow (by omega) hp.one_lt
  have halg : IsAlgebraic ℚ_[l] ζ :=
    ⟨(Polynomial.X ^ l ^ (2 * f) - Polynomial.X : Polynomial ℚ_[l]), FiniteField.X_pow_card_sub_X_ne_zero ℚ_[l] hq1, by simp [hζq]⟩
  obtain ⟨d₀, hd₀⟩ := (b.ok.2.2.2 ζ).2 halg
  have hd₀O : d₀ ∈ b.O := (b.ok.2.2.1 d₀).2 (by rw [hd₀]; exact hζn)
  set d : b.O := ⟨d₀, hd₀O⟩
  have hdq : d ^ (l ^ (2 * f) - 2 + 2) = d := by
    rw [show l ^ (2 * f) - 2 + 2 = l ^ (2 * f) by omega]
    apply Subtype.ext
    apply b.j.injective
    simp only [SubmonoidClass.coe_pow, map_pow]
    change b.j d₀ ^ l ^ (2 * f) = b.j d₀
    rw [hd₀, hζq]
  have hnd : ¬ l ∣ l ^ (2 * f) - 2 + 1 := by
    intro h
    have h2 : l ∣ l ^ (2 * f) := dvd_pow_self l (by omega)
    have h3 : l ∣ l ^ (2 * f) - (l ^ (2 * f) - 2 + 1) := Nat.dvd_sub h2 h
    rw [show l ^ (2 * f) - (l ^ (2 * f) - 2 + 1) = 1 by omega] at h3
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  have hsh := (Y.tt.1.ul.2.2.2.2 d).2 _ hdq hnd
  obtain ⟨dc, hdc⟩ := exists_integer_eq_of_mem_integerSubring b hc
  have hrr : b.r dc = b.r d := by
    by_contra hne
    have h4 := norm_eq_one_of_residue_ne_zero₃ b (dc - d) (by rw [map_sub]; exact sub_ne_zero.2 hne)
    have e : b.j ((dc - d : b.O) : Ω) = c - ζ := by
      rw [show ((dc - d : b.O) : Ω) = (dc : Ω) - d₀ from rfl, map_sub, hdc, hd₀]
    rw [e] at h4
    linarith
  rw [tilt_coeffMap_eq_algebraMap_residue U hc dc hdc, hrr]
  have hθ : ‖algebraMap κ B (b.r d)‖ ≤ 1 := by
    rw [← (Y.tt.1.iv.1 _).1, hsh]; change ‖b.j d₀‖ ≤ 1; rw [hd₀]; exact hζn
  have h5 := (Y.tt.1.iv.1 (algebraMap κ B (b.r d))).2 hθ
  rw [hsh] at h5
  change ‖Y.fl (b.j d₀) - _‖ ≤ ρ at h5
  rw [hd₀] at h5
  have hBu : IsUltrametricDist B := Y.tt.1.ul.1.1
  have h6 := approximateHom_norm_sub_le_max Y.tt.1.ul.2.2.2.1 hζn (show ‖c - ζ‖ ≤ 1 from hcζ.trans hρ1.le)
  have e2 : algebraMap κ B (b.r d) - Y.fl c = -(Y.fl ζ - algebraMap κ B (b.r d)) + -(Y.fl c - Y.fl ζ) := by ring
  rw [e2]
  exact norm_add_le_of_norm_le_ultrametric (by rw [norm_neg]; exact h5) (by rw [norm_neg]; exact h6.trans (max_le hcζ le_rfl))
end MP

end PadicSections.G.LocalCurveModels
