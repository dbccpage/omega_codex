import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.AbelTheorem.SeriesOfSums
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Statements
import Gln.AnabelianGeometry.Foundations.Curves.ConstantFieldExtension.Residues
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ConstantExtension.GenusLemmas
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

section AfD
variable {l f r : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {R Ω κ F B : Type} [NormedCommRing R] [Field Ω] [Field κ] [Field F] [Algebra Ω F]
  [NormedField B] [Algebra κ B] {P : HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} {E : El P b a ε} {Y : TiltedEllipticCover E B} {M : GaussModel b F}
  {τ : Au l → ConstantPreservingAut₃ Ω F} {S : Sv P r} {X : ModelInDiscsAtInfinity M τ S.C}

theorem exists_eq_sum_smul_red (hM3 : M3) (hX1 : X1) (hB1 : PoleCombinationSpan) (U : TiltedModelCover X Y) : ∃ m : ℕ, ∀ D : ∀ i, U.L i,
    (∀ i (W' : HPlace B (U.L i)), 1 < W'.1.valuation (D i) →
      ∃ W : HPlace κ (M.Fb i), W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 ∧ M.red i M.t ∉ W.1) →
    (∀ i (W' : HPlace B (U.L i)) (W : HPlace κ (M.Fb i)), ¬ M.Gd ⟨i, W⟩ → W'.1.comap (algebraMap (M.Fb i) (U.L i)) = W.1 →
      ∀ s, IsUnif W' s → W'.1.valuation (D i) ≤ W'.1.valuation s ^ m) →
    ∃ (ι : Type) (_ : Fintype ι) (cs : ι → B) (as : ι → F), (∀ e, as e ∈ IntegralOverChart b M.t) ∧
      ∀ i, D i = ∑ e, cs e • algebraMap (M.Fb i) (U.L i) (M.red i (as e)) := by
  obtain ⟨-, m, hm⟩ := hM3 l Ω κ F b M
  refine ⟨m, fun D hpole hbad => ?_⟩
  have hrep : ∀ i, ∃ (n : ℕ) (c : Fin n → B) (z : Fin n → M.Fb i), LinearIndependent κ c ∧
      D i = ∑ e, algebraMap B (U.L i) (c e) * algebraMap (M.Fb i) (U.L i) (z e) := by
    intro i
    obtain ⟨-, -, hκ, -, hB, hF, hL, hE, hc⟩ := U.xt.1 i
    have hspan := hB1 κ (M.Fb i) B (U.L i) hκ hB hF hL hE hc (D i) (fun W' hW' => by
      obtain ⟨W, hW, -⟩ := hpole i W' hW'; exact ⟨W, hW⟩)
    letI : Algebra κ (U.L i) := ((algebraMap B (U.L i)).comp (algebraMap κ B)).toAlgebra
    haveI : IsScalarTower κ B (U.L i) := IsScalarTower.of_algebraMap_eq (fun x => rfl)
    haveI : IsScalarTower κ (M.Fb i) (U.L i) := IsScalarTower.of_algebraMap_eq (fun x => (hc x).symm)
    exact PadicSections.V.exists_eq_sum_linearIndependent_const_mul hspan
  choose nn cc zz hli hD using hrep
  have hlift : ∀ i (e : Fin (nn i)), ∃ a ∈ IntegralOverChart b M.t, ∀ i', M.red i' a = (Pi.single i (zz i e) : ∀ i, M.Fb i) i' := by
    intro i e
    refine hm M.t (Or.inl rfl) _ fun w hwt => ?_
    obtain ⟨i', W⟩ := w
    by_cases hw : i' = i
    · subst hw
      simp only [Pi.single_eq_same]
      obtain ⟨-, -, hκ, -, hB, hF, hL, hE, hc⟩ := U.xt.1 i'
      obtain ⟨φ, -, hW⟩ := (hX1 l κ (M.Fb i') B (U.L i') (U.xt.1 i')).1
      obtain ⟨W', hW'c, -⟩ := (hW W).1
      have hbx := fun y => valuationOfIndependentSum_holds κ (M.Fb i') B (U.L i') hκ hF hc (nn i') (cc i') (zz i') (hli i') W W' hW'c y
      have hle1 : W'.1.valuation (D i') ≤ 1 := by
        by_contra hcon
        obtain ⟨W0, hW0, hW0t⟩ := hpole i' W' (lt_of_not_ge hcon)
        exact hW0t (by rw [← hW0, hW'c]; exact hwt)
      refine ⟨?_, fun hGd s hs => ?_⟩
      · have h1 := (hbx 1).1 (by rw [map_one, Valuation.map_one, ← hD]; exact hle1) e
        rw [Valuation.map_one] at h1
        exact (W.1.valuation_le_one_iff _).1 h1
      · have hs' := ((hW W).2 W' hW'c).1 s hs
        have h2 := hbad i' W' W hGd hW'c _ hs'
        have h3 := (hbx (s ^ m)).1 (by rw [map_pow, Valuation.map_pow, ← hD]; exact h2) e
        rwa [Valuation.map_pow] at h3
    · rw [Pi.single_eq_of_ne hw]
      exact ⟨W.1.zero_mem, fun _ _ _ => by rw [Valuation.map_zero]; exact zero_le'⟩
  choose aa haI hared using hlift
  refine ⟨Σ i, Fin (nn i), inferInstance, fun p => cc p.1 p.2, fun p => aa p.1 p.2, fun p => haI _ _, fun i' => ?_⟩
  rw [Fintype.sum_sigma, Finset.sum_eq_single i']
  · rw [hD i']
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hared, Pi.single_eq_same, Algebra.smul_def]
  · intro i _ hi
    refine Finset.sum_eq_zero fun e _ => ?_
    rw [hared, Pi.single_eq_of_ne (Ne.symm hi), map_zero, smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end AfD
end PadicSections.G.LocalCurveModels
