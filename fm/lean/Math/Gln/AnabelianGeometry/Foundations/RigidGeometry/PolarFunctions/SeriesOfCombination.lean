import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PolarFunctions.PolarOrder
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscExpansion.Main02
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscPoints.ValueAtPoint
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section PolarPartSeries
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} (X : ModelInDiscsAtInfinity M τ S.C)

theorem finitePolarPart_sr {B : Type} [NormedField B] (L : Fin M.n → Type) [∀ i, Field (L i)] [∀ i, Algebra B (L i)] [∀ i, Algebra (M.Fb i) (L i)]
    (rd : ℂ_[l] → B) {K : Type} [NormedCommRing K] (C : PolarGapLaurentChart S.D B K) (x : K) (g : ∀ i, L i)
    (h : ∀ j, ∃ (N : ℕ) (ιc : Type) (_ : Fintype ιc) (cs : ιc → B) (xs : ιc → F), (∀ e, xs e ∈ DiscRegularFunctions X j) ∧
      algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (X.ta j)) ^ N * g (X.w j).1 =
        ∑ e, cs e • algebraMap (M.Fb (X.w j).1) (L (X.w j).1) (M.red (X.w j).1 (xs e)) ∧
      ∀ n : ℤ, C.co x j n = if n + N < 0 then 0 else PowerSeries.coeff (n + N).toNat (∑ e, cs e • DiscPowerSeries X rd j (xs e))) :
    IsSeriesOfFunction X L rd C x g := by
  intro j
  obtain ⟨N, ιc, _, cs, xs, hxs, hg, hco⟩ := h j
  let e := Fintype.equivFin ιc
  refine ⟨N, Fintype.card ιc, cs ∘ e.symm, xs ∘ e.symm, fun q => hxs _, ?_, fun n => ?_⟩
  · rw [hg]
    exact (Fintype.sum_equiv e _ _ (fun q => by simp)).trans rfl
  · rw [hco n]
    congr 2
    exact Fintype.sum_equiv e _ _ (fun q => by simp)
end PolarPartSeries
end PadicSections.G.LocalCurveModels
