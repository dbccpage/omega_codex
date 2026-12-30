import Gln.Functoriality.Statements.Statements.CompletedLFunctions.ModelDefs
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DensityTheorem
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.FinitePart
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
open NumberField Filter Polynomial Complex
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.EulerProductNonvanishing₂
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR)
open AutomorphicRepComparison (famC)
open CompletedLFunctionResults (pol)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {n m : ℕ}
theorem eval_rankinSelberg_poly_eq_tensor_factor (Sc : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) {π : AutomorphicRepresentationsGL.Cusp k (Fin n)} {π' : AutomorphicRepresentationsGL.Cusp k (Fin m)} (hn : 0 < n) (hm : 0 < m) {P Pd ε}
    (J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε) (v : RankinSelbergTheory.Pl k) (s : ℂ) :
    (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = LF (tenF (famC π) (famC π')) v s := by
  obtain ⟨c, c1⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.localAdditiveCharacter_continuous_ne_one k v
  obtain ⟨g, gn⟩ := RankinSelbergTheory.Main.sha k n π v _ hn c c1
  obtain ⟨g', gn'⟩ := RankinSelbergTheory.Main.sha k m π' v _ hm c c1
  exact (((LocalCoefficients.recs Sc).1 (WeilDeligneTheory.ptV k v)).pair n m _ _ _ _ _ _ hn hm g g' ⟨c, c1⟩ gn gn' (J v) s).1
theorem core {χ : TotallyRealAndCMFunctoriality.Fam k} {P : RankinSelbergTheory.Pl k → ℂ[X]} {S : Finset (RankinSelbergTheory.Pl k)} {α : RankinSelbergTheory.Pl k → Fin n → ℂ} {β : RankinSelbergTheory.Pl k → Fin m → ℂ}
    {Q f g L : ℂ → ℂ} (hLF : ∀ v s, (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) = LF χ v s)
    (nz : ∀ v (s : ℂ), 1 ≤ s.re → (P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ≠ 0)
    (hPe : ∀ w ∉ S, P w = RankinSelbergTheory.rankinSelbergEulerPolynomial (α w) (β w)) (fd : Differentiable ℂ f) (gd : Differentiable ℂ g)
    (hf : RankinSelbergTheory.HasEulerProductFarRight P Q f) (hL : RankinSelbergTheory.IsPartialRankinSelbergL S α β L) (g0 : ∀ s : ℂ, 1 ≤ s.re → g s ≠ 0)
    (hg : ∀ s : ℂ, 1 < s.re → g s = Q s * L s) : EuI 1 χ Q f ∧ ∀ s : ℂ, 1 ≤ s.re → f s ≠ 0 := by
  have Fd : Differentiable ℂ fun s => f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) :=
    fd.mul (by
      have := Differentiable.finsetProd (u := S) fun w _ => RankinSelbergTheory.LocalZetaIntegrals₂.dXs w (P w)
      rw [Finset.prod_fn] at this; exact this)
  have full : ∀ s : ℂ, 1 < s.re → HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹)
      ((∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) * L s) := fun s hs => by
    have hl : HasProd (fun w : {w // w ∉ S} => ((P w).eval ((SymplecticTransfer.qv w.1 : ℂ) ^ (-s)))⁻¹) (L s) := by
      convert hL s hs using 2 with w
      rw [hPe w.1 w.2, RankinSelbergTheory.rankinSelbergEulerPolynomial_eval]
    exact (S.hasProd _).mul_compl hl
  have can : ∀ s : ℂ, 1 ≤ s.re → (∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) *
      ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = 1 := fun s hs => by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun w _ => inv_mul_cancel₀ (nz w s hs)
  obtain ⟨x₀, hx⟩ := id hf
  have e := RankinSelbergTheory.C4.ext_lR Fd gd (by
    filter_upwards [ev_lR.2 ⟨max x₀ 1, fun s hs =>
      And.intro ((le_max_left _ _).trans_lt hs) ((le_max_right _ _).trans_lt hs)⟩] with s a
    obtain ⟨b, hb, hfb⟩ := hx s a.1
    rw [hfb, hb.unique (full s a.2), hg s a.2]
    linear_combination (Q s * L s) * can s a.2.le)
  refine ⟨fun s hs => ⟨(∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) * L s, ?_, ?_⟩, fun s hs h0 => g0 s hs ?_⟩
  · rw [show (fun v => (LF χ v s)⁻¹) = fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹ from funext fun v => by rw [hLF]]
    exact full s hs
  · have h1 : f s * ∏ w ∈ S, (P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)) = g s := congrFun e s
    have h2 := can s hs.le
    rw [hg s hs] at h1
    linear_combination (∏ w ∈ S, ((P w).eval ((SymplecticTransfer.qv w : ℂ) ^ (-s)))⁻¹) * h1 - f s * h2
  · rw [← congrFun e s, h0, zero_mul]
theorem polePolynomial_zero : pol ((0 : Multiset ℝ).map fun t => 1 + t * I) = 1 := by
  funext s; simp [pol]
theorem polePolynomial_singleton (t : ℝ) : pol (({t} : Multiset ℝ).map fun t => 1 + t * I) = fun s => s - 1 - t * I := by
  funext s; simp [pol]; ring
theorem exists_entireFinitePart_tensor_cusp (Sc : AutomorphicRepresentationsGL.SupercuspidalCorrespondenceExists) (π : AutomorphicRepresentationsGL.Cusp k (Fin n)) (π' : AutomorphicRepresentationsGL.Cusp k (Fin m)) (hn : 0 < n) (hm : 0 < m)
    (u : π.Unitary) (u' : π'.Unitary) :
    ((∀ t, ¬ RankinSelbergTheory.Du π π' t) → ∃ f, IsEntireFinitePart (tenF (famC π) (famC π')) 0 f) ∧
      ∀ t, RankinSelbergTheory.Du π π' t → ∃ f, IsEntireFinitePart (tenF (famC π) (famC π')) {t} f := by
  obtain ⟨P, Pd, ε, J⟩ := RankinSelbergTheory.HeckeEigenvalueBound.exists_local_factor_data RankinSelbergTheory.Main.facEx hn hm u u'
  have J : RankinSelbergTheory.AreFiniteLocalFactors π π' P Pd ε := RankinSelbergTheory.C4.areFiniteLocalFactors_iff_isLocalFactorData.2 J
  obtain ⟨S1, α, hα⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π
  obtain ⟨S2, β, hβ⟩ := RankinSelbergTheory.GammaVerticalStrips.ex_sat π'
  have sα : RankinSelbergTheory.Sat π (S1 ∪ S2) α := RankinSelbergTheory.GammaVerticalStrips.sat_mono hα Finset.subset_union_left
  have sβ : RankinSelbergTheory.Sat π' (S1 ∪ S2) β := RankinSelbergTheory.GammaVerticalStrips.sat_mono hβ Finset.subset_union_right
  have hPe : ∀ w ∉ S1 ∪ S2, P w = RankinSelbergTheory.rankinSelbergEulerPolynomial (α w) (β w) := fun w hw => by
    obtain ⟨c, c1⟩ := RankinSelbergTheory.LocalZetaIntegrals₂.localAdditiveCharacter_continuous_ne_one k w
    obtain ⟨g, gn⟩ := RankinSelbergTheory.Main.sha k n π w _ hn c c1
    obtain ⟨g', gn'⟩ := RankinSelbergTheory.Main.sha k m π' w _ hm c c1
    exact (RankinSelbergTheory.le_unr hn hm g g' (sα w hw) (sβ w hw) c c1 gn gn' (J w)).1
  have hLF := eval_rankinSelberg_poly_eq_tensor_factor Sc hn hm J
  have nz := RankinSelbergTheory.Main.localFactorsHaveNoPoles_holds k n m π π' P Pd ε hn hm u u' J
  refine ⟨fun h => ?_, fun t d => ?_⟩
  · obtain ⟨f, fd, fp, hf⟩ := (RankinSelbergTheory.Main.ent k n m π π' P Pd ε hn hm u u' J).1 h
    obtain ⟨L, Ld, -, hL, L0⟩ := (RankinSelbergTheory.Main.part k n m π π' _ α β hn hm u u' sα sβ).1 h
    obtain ⟨a, b⟩ := core hLF nz hPe fd Ld hf hL L0 (fun s _ => by simp)
    refine ⟨f, fd, fp, ?_, b⟩
    rw [polePolynomial_zero]; exact a
  · obtain ⟨f, fd, fp, -, hf⟩ := (RankinSelbergTheory.Main.ent k n m π π' P Pd ε hn hm u u' J).2 t d
    obtain ⟨g, L, gd, -, hL, g0, hg⟩ := (RankinSelbergTheory.Main.part k n m π π' _ α β hn hm u u' sα sβ).2 t d
    obtain ⟨a, b⟩ := core hLF nz hPe fd gd hf hL g0 hg
    refine ⟨f, fd, fp, ?_, b⟩
    rw [polePolynomial_singleton]; exact a
end CompletedLFunctionTheory.EulerProductNonvanishing₂
namespace CompletedLFunctionTheory
theorem eul : Eul := fun Sc k _ _ _ π π' hn hm u u' => EulerProductNonvanishing₂.exists_entireFinitePart_tensor_cusp Sc π π' hn hm u u'
end CompletedLFunctionTheory
end
