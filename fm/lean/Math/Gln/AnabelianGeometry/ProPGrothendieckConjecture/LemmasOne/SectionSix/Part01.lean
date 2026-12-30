import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSix.Part06

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N ProPGrothendieck.AbsoluteGenusZero.N.Pf
open scoped Classical
section
variable {l : ℕ} [Fact l.Prime] {Ω κ : Type} [Field Ω] [Field κ] {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {k : FinitePadicSubfield l} {Λ : Lw b a ε k} {r r' : ℕ} {S : Sv Λ.P r} {S' : Sv Λ.P r'} {I I' : Type} (Φ : Fa Λ.E S I) (Φ' : Fa Λ.E S' I')
theorem reciprocity_two_terms (bf : ObstructionBilinear) (lk : LinkingTerms Φ Φ') : ∃ ω : S.Z → S.K, ∀ i j γ z, S.at z 0 = 0 → Λ.P.θ (S'.V.lg γ (Φ'.J' j (Φ.J i z))) =
    po (S'.C.co (S'.C.h (Φ'.u j))) γ * S.C.re (S.C.h (Φ.v i) * ω z) - po (S'.C.co (S'.C.h (Φ'.v j))) γ * S.C.re (S.C.h (Φ.u i) * ω z) := by
  obtain ⟨ω, om, hω⟩ := hO3 l Λ.f r r' k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S S'
  obtain ⟨⟨W⟩, hW⟩ := hO1 l Λ.f r r' k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S S'
  refine ⟨ω, fun i j γ z o => ?_⟩
  obtain ⟨T, t1, t2, t3, t4⟩ := lk i j
  obtain ⟨α, w, al⟩ := hW T W
  rw [r_th, hO4 l Λ.f r r' k Λ.ρ Λ.R Ω κ Λ.P b a ε Λ.E S S' T W α w ω _ _ al om t4 z γ o, (hω z z o o).2.2,
    (bf l Ω κ b a ε k Λ r' S').2 r S T W α w (Φ.u i) (Φ.v i) (Φ'.u j) (Φ'.v j) al (by rw [t3]; exact (Φ'.ok j).2.2.1) (by rw [t1]; exact (Φ.ok i).2.2.2) (by rw [t2, t3]; exact (Φ'.ok j).2.2.2),
    sub_mul, bundledCover_residue_sub, mul_assoc, mul_assoc, re_const_mul, re_const_mul]
theorem r_ext {x y : S.K} (u : S.C.h x = x) (v : S.C.h y = y) (o : ∀ γ, po (S.C.co x) γ = po (S.C.co y) γ) : x = y :=
  sub_eq_zero.1 (r_h (by rw [map_sub, u, v]) fun γ _ => by rw [map_sub]; exact sub_eq_zero.2 (o γ))
end
end ProPGrothendieck.ProPGrothendieckLemmas
