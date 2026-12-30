import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LinearSystem.CoefficientField
import Gln.AnabelianGeometry.Foundations.RigidGeometry.LaurentSeries.SubringEvaluation
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SectionEquations.Part02
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels.Q
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

theorem coeff_monomial_eq_ite {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K)
    (ν : Fin (r + 1) → ℤ) (j : Fin (r + 1)) (i : ℤ) : C.co (mo C ν) j i = if i = ν j then 1 else 0 := by
  have hof : C.co (mo C ν) = fun j => Pi.single (ν j) 1 := by
    apply co_of_eq_of_bounded_of_tendsto C.toLr
    · refine ⟨max ‖(1 : S)‖ 0, fun j i => ?_⟩
      by_cases h : i = ν j
      · subst h; simp
      · simp [h]
    · intro j
      apply tendsto_const_nhds.congr'
      filter_upwards [Filter.eventually_lt_atBot (ν j)] with i hi
      simp [hi.ne]
  rw [hof]
  by_cases h : i = ν j
  · subst h; simp
  · simp [h]

theorem isClosed_polarGap_subring_A {r : ℕ} {O S K : Type} [NormedCommRing O] [NormedCommRing S] [NormedCommRing K] {D : PolarGapData r O} (C : PolarGapLaurentChart D S K) :
    IsClosed (C.A : Set K) := by
  have hc : Continuous C.a := AddMonoidHomClass.continuous_of_bound C.a 1 (fun x => by rw [one_mul]; exact (C.sp x).2.1)
  have : (C.A : Set K) = {x | C.a x = x} := Set.ext fun x => (C.sp x).2.2.2.1
  rw [this]
  exact isClosed_eq hc continuous_id

section G
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r r' : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {Ω κ : Type} [Field Ω] [Field κ]
  {b : ConstantFieldWithResidueMap l Ω κ} {F' : Type} [Field F'] [Algebra Ω F'] {M' : GaussModel b F'} {τ' : Au l → ConstantPreservingAut₃ Ω F'} {S : Sv P r} {S' : Sv P r'} (X' : ModelInDiscsAtInfinity M' τ' S'.C)

theorem isClosed_rational_disc_subring (U : Subring S.K) (hU : U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) : IsClosed (U : Set S.K) := by
  have hPk : IsClosed ((RationalSeriesSubring₂ S : Subring S.K) : Set S.K) := isClosed_coeffSubringSeries S.C _ _
  rcases hU with rfl | rfl
  · simp only [RationalOffDiscSubring, Subring.coe_inf]
    exact (isClosed_polarGap_subring_A S.C).inter hPk
  · simp only [RationalOnDiscSubring, Subring.coe_inf]
    exact S.C.um.2.2.2.inter hPk

theorem const_mem_rational_disc_subring (U : Subring S.K) (hU : U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) (x : ℂ_[l]) (hx : x ∈ k.1) : S.C.c x ∈ U := by
  have hPk : S.C.c x ∈ RationalSeriesSubring₂ S := by
    show ∀ j n, S.C.co (S.C.c x) j n ∈ CoeffFieldSubring k
    intro j n; rw [S.C.cs]; split_ifs
    · exact hx
    · exact (CoeffFieldSubring k).zero_mem
  rcases hU with rfl | rfl
  · exact ⟨target_const_mem_A (S' := S) x, hPk⟩
  · refine ⟨((S.C.ft _).2.1).mpr ?_, hPk⟩
    funext p; simp only [po, S.C.cs, Pi.zero_apply]; simp; omega

theorem coeffAndPolarRows_entry_mem (W : DoubleSeries S S') (U : Subring S.K) (T : Set S.K) (hU : U = RationalOffDiscSubring S ∨ U = RationalOnDiscSubring S) (hT : T ⊆ U) {d : ℕ}
    (t : Fin (d + 1) → W.K) (u : W.K) (ν : Fin (r' + 1) → ℤ) (hL : IsLineDatum W.C T ρ t u ν) (q n : ℕ) :
    ∀ e ∈ CoeffAndPolarRows X' W q t u n, ∀ p, e p ∈ U := by
  have hUc := isClosed_rational_disc_subring U hU
  have hι : ∀ o, W.C.ι o ∈ U := by
    intro o; rw [W.ok.1]
    exact const_mem_rational_disc_subring U hU _ (mem_field_of_mem_ob k o.2)
  obtain ⟨-, v, y, -, -, -, -, -, hc⟩ := hL
  have hy : ∀ p, GeneratorSourceSeries X' W q p ∈ CoeffSubringSeries W.C U hUc := by
    intro p; rw [mem_coeffSubringSeries]; intro j n
    simp only [GeneratorSourceSeries]; rw [W.ok.2]
    exact const_mem_rational_disc_subring U hU _ (coeff_expansion_poleGenerator_mem_field X' q p j n)
  have ht : ∀ i, t i ∈ CoeffSubringSeries W.C U hUc := fun i => (mem_coeffSubringSeries _ _ _).mpr (fun j n => hT ((hc j n).2.2.2 i))
  have hu : u ∈ CoeffSubringSeries W.C U hUc := (mem_coeffSubringSeries _ _ _).mpr (fun j n => hT (hc j n).1)
  have hmo : mo W.C (fun _ => (n : ℤ)) ∈ CoeffSubringSeries W.C U hUc := by
    rw [mem_coeffSubringSeries]; intro j i; rw [coeff_monomial_eq_ite]
    split_ifs
    · exact U.one_mem
    · exact U.zero_mem
  rintro e (⟨i, j, m, rfl⟩ | ⟨j, m, rfl⟩) p
  · have h1 := (CoeffSubringSeries W.C U hUc).mul_mem (hy p) (ht i)
    have h2 := (CoeffSubringSeries W.C U hUc).sub_mem h1 (a_mem_coeffSubringSeries W.C U hUc hι h1)
    exact (mem_coeffSubringSeries _ _ _).mp h2 j m
  · have h1 := (CoeffSubringSeries W.C U hUc).mul_mem ((CoeffSubringSeries W.C U hUc).mul_mem (hy p) hu) hmo
    exact (mem_coeffSubringSeries _ _ _).mp h1 j _

theorem systemRowsInSubring_holds : SystemRowsInSubring := by
  intro l f r _ k ρ R Ω κ _ _ _ P b S F _ _ M τ X r' S' F' _ _ M' τ' X' W U T hU hT d t u ν hL n q G0 _ _
  exact coeffAndPolarRows_entry_mem X' W U T hU hT t u ν hL q n

end G
end PadicSections.G.LocalCurveModels.Q
