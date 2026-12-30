import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.Statement
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

def FinitePolarPartRegular : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
  ∀ x0 ∈ C.A, ∀ y0 ∈ C.B, U1 x0 → U1 y0 → ∏ s, C.pt (jj s) (yy s) ^ m s = x0 * y0 →
  ∃ f0 : ∀ i, L i, IsSeriesOfFunction X L rd C x0 f0 ∧ (∀ i, f0 i ≠ 0) ∧ ∀ i (W : HPlace B (L i)), (∀ (w' : HPlace κ (M.Fb i)), W.1.comap (algebraMap (M.Fb i) (L i)) = w'.1 → ∀ j, X.w j ≠ ⟨i, w'⟩) → f0 i ∈ W.1

def SeriesOrderBoundRegular : Prop := ∀ (l f r : ℕ) [Fact l.Prime] (k : FinitePadicSubfield l) (ρ : ℝ) (R Ω κ F B : Type) [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F] [NormedField B] [Algebra κ B]
    (P : HeightTwoPeriodRing k ρ f R) (b : ConstantFieldWithResidueMap l Ω κ) (a : κ) (ε : ℤˣ) (E : El P b a ε) (Y : TiltedEllipticCover E B) (M : GaussModel b F) τ (S : Sv P r) (X : ModelInDiscsAtInfinity M τ S.C),
  ∀ (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)], (∀ i, IsConstantFieldExtension₄ l κ (M.Fb i) B (L i)) →
  ∀ (rd : ℂ_[l] → B) (K : Type) [NormedCommRing K] (C : PolarGapLaurentChart S.D B K), (∀ c : b.O, rd (b.j c) = algebraMap κ B (b.r c)) → (∀ c, C.ι c = rd c.1) →
  ∀ Q : ∀ j, B → HPlace B (L (X.w j).1), (∀ j z, ‖z‖ < 1 → ∀ x ∈ M.V (X.w j).1, (∀ n < (0 : ℤ), ‖S.C.co (X.ex x) j n‖ < 1) →
      Val (Q j z) (algebraMap _ _ (M.red (X.w j).1 x)) (∑' n : ℕ, rd (S.C.co (X.ex x) j n) * z ^ n)) →
  ∀ (ι : Type) [Fintype ι] (jj : ι → Fin (r + 1)) (yy : ι → B) (m : ι → ℕ), (∀ s, ‖yy s‖ < 1) →
  ∀ x0 ∈ C.A, ∀ y0 ∈ C.B, U1 x0 → U1 y0 → ∏ s, C.pt (jj s) (yy s) ^ m s = x0 * y0 →
  ∀ f0 : ∀ i, L i, IsSeriesOfFunction X L rd C x0 f0 → (∀ i (W : HPlace B (L i)), (∀ (w' : HPlace κ (M.Fb i)), W.1.comap (algebraMap (M.Fb i) (L i)) = w'.1 → ∀ j, X.w j ≠ ⟨i, w'⟩) → f0 i ∈ W.1) →
  ∀ i (W : HPlace B (L i)) (t : L i), IsUnif W t →
    W.1.valuation (f0 i) ≤ W.1.valuation t ^ (DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) i W)

theorem function_of_positive_relation_of (hFa : FinitePolarPartRegular) (hFb : SeriesOrderBoundRegular) (hFc : DivisorEqOfDegreeZero) : FunctionOfPositiveRelation := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X L _ _ _ hX rd K _ C h1 h2 Q hval ι _ jj yy m hy x0 hx0 y0 hy0 hu hu' hrel
  obtain ⟨f0, hSr, hne, hreg⟩ := hFa l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2 Q hval ι jj yy m hy x0 hx0 y0 hy0 hu hu' hrel
  have : IsAlgClosed B := Y.tt.1.ul.2.1
  refine ⟨f0, hSr, fun i => ?_⟩
  have hFF : IsFunField B (L i) := (hX i).2.2.2.2.2.2.1
  have hdeg : HDiv.deg (DiscPointDivisor₂ X L Q jj yy (fun s => (m s : ℤ)) i) = 0 := by
    have e : ∀ D : HDiv B (L i), HDiv.deg D = degHom B (L i) D := fun D => rfl
    rw [e]
    simp only [DiscPointDivisor₂, Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul]
    refine Finset.sum_eq_zero fun s _ => ?_
    have h0 : ∀ j0 : Fin M.n, ∀ D' : HDiv B (L j0), degHom B (L j0) D' = 0 →
        degHom B (L i) ((Pi.single j0 D' : ∀ i, HDiv B (L i)) i) = 0 := by
      intro j0 D' hD'
      have := Pi.apply_single (fun i (D : HDiv B (L i)) => degHom B (L i) D) (fun i => map_zero _) j0 D' i
      rw [this, hD', Pi.single_zero]; rfl
    rw [h0 _ _ ?_, smul_zero]
    have hdj := (PadicSections.V.CBaseT_base B (L (X.w (jj s)).1) (hX (X.w (jj s)).1).2.2.2.2.2.2.1).2.2.2.2.2.1
    rw [map_sub]
    show HDiv.deg (Finsupp.single _ 1 : HDiv B (L (X.w (jj s)).1)) - HDiv.deg (Finsupp.single _ 1 : HDiv B (L (X.w (jj s)).1)) = 0
    rw [divisor_deg_single₃, divisor_deg_single₃, hdj, hdj, sub_self]
  exact hFc B (L i) hFF (f0 i) _ (hne i) hdeg
    (hFb l f r k ρ R Ω κ F B P b a ε E Y M τ S X L hX rd K C h1 h2 Q hval ι jj yy m hy x0 hx0 y0 hy0 hu hu' hrel f0 hSr hreg i)
end PadicSections.G.LocalCurveModels
