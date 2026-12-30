import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.DeterminantBound
import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.RecurrencesAndSeparation.WhittakerCutoff

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerSupportGauge
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.GodementJacquet.AdelicHeight

variable {k : Type} [Field k] [NumberField k] {m : ℕ} [AdeleTopologyProperties k]

theorem van (A : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k (m + 1)) (hc' : AdelicGLComponentProperties k m) (hp : St_psi) (hd : St_dif) (hl : AllIdeleLogNormProperties) (hC : EisensteinSums.MirabolicCoefficientProperties) (hm : St_mat)
    {c : k} (c0 : c ≠ 0) (h1 : CoefficientOperatorProperties k (m + 1) c) {F Θ : G k (m + 1) → ℂ} (cF : Continuous F) (iF : IsInvariantRationalUnipotentFromRow (m + 1) F)
    (cen : ∀ z, ∃ w : ℂ, ∀ g, F (blockScalarDiagonal (m + 1) z * g) = w * F g) {M₁ : (Ad k)ˣ} (l : Lev Set.univ M₁ F) {S : Finset (Pl k)} {aw : G k m → ℂ}
    (hw : ∀ h y, OnI S h → Ofs S y → glInfiniteComponent y = 1 → co c 0 F (uh h * y) = aw h * co c 0 Θ y)
    (cpt : ∃ C : Set (G k m), IsCompact C ∧ ∀ h, OnI S h → aw h ≠ 0 → ∃ n, ∃ x ∈ C, Uni n ∧ h = n * x)
    (dec : ∀ h : G k m, ∃ y t κ, Uni y ∧ (∀ v, gv v κ ∈ KO v m) ∧ h = y * dg t * κ) {g : G k (m + 1)} (hg : g ∈ CentreMirabolicLocus S) :
    ∃ b : ℝ, ∀ h, b < lnd h → TranslatedWhittakerRestriction c F g h = 0 := by
  have M := hm (Ad k) (m + 1)
  have M' := hm (Ad k) m
  obtain ⟨M₀, iM, hs⟩ := exists_denominator_roots_of_whittaker_ne_zero A hc hp hd hC M M' c0 h1 cF iF l g
  obtain ⟨w, h₁, y₀, a1, a2, a3, hf⟩ := fact A hc hc' hp hC M M' h1 cF iF cen hg
  obtain ⟨C, cC, hC'⟩ := cpt
  obtain ⟨bC, hbC⟩ := cC.exists_bound_of_continuousOn (continuous_logDet₃ (k := k) (m := m) hl).continuousOn
  obtain ⟨b₂, hb₂⟩ := logDet_partAway_bddAbove A hc' (hl k) M' S M₀ iM
  refine ⟨bC - lnd h₁ + b₂, fun h hb => by_contra fun ne => ?_⟩
  obtain ⟨y, t, κ, hy, hκ, rfl⟩ := dec h
  have io : IO κ := fun a b => ⟨fun v => ((hc'.ko v _).1 (hκ v) a b).1, fun v => ((hc'.ko v _).1 (hκ v) a b).2⟩
  have I := hs y κ t hy io ne
  obtain ⟨hS, hO, s1, s2, s3, es⟩ := split hc' S (y * dg t * κ)
  have op : IsPartAwayFromPlaces S (y * dg t * κ) hO := es ▸ op_split s1 s2 s3
  have n1 := hf hS hO s1 s2 s3
  rw [← es] at n1
  have on : OnI S (hS * h₁) := fun u hu => by rw [map_mul, s1 u hu, a1 u hu, one_mul]
  have o2 : Ofs S (uh hO * y₀) := fun u hu => by rw [map_mul, localComponent_adelicBlockEmbed₂, s2 u hu, a2 u hu]; simp
  have o3 : glInfiniteComponent (uh hO * y₀) = 1 := by rw [map_mul, archComponent_adelicBlockEmbed, s3, a3]; simp
  rw [hw _ _ on o2 o3] at n1
  have awne : aw (hS * h₁) ≠ 0 := fun z => ne (norm_eq_zero.1 (by rw [n1, z]; simp))
  obtain ⟨n, x, xC, hn, e⟩ := hC' _ on awne
  have l1 : ln (1 : (Ad k)ˣ) = 0 := by have := (hl k).mul 1 1; rw [mul_one] at this; linarith
  have ln0 : lnd n = 0 := by rw [lnd, (M'.z0 n).2.2.2.2.2.2 hn, l1]
  have e2 := congrArg lnd e
  rw [logDet_mul₄ hl, logDet_mul₄ hl, ln0, zero_add] at e2
  have e3 := (le_abs_self _).trans (hbC x xC)
  have e4 := hb₂ y κ hO t hy hκ op I
  rw [es, logDet_mul₄ hl] at hb
  linarith

theorem main : AdelicBasicFactsHold → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.FourierCoefficientSlowlyIncreasing → RecurrencesAndSeparation.CoefficientTranslationLinearity → GammaMultiplicativity.DiagonalElementHeightBound → PieriFunctionUniformBound → ShintaniWhittakerFormula → WhittakerSummandGaugeDominated := by
  intro K hC hM _ hht _ _ k _ _ _ _ J c S a l F Θ aw W g hg
  obtain ⟨M₁, -, lev⟩ := W.levF
  obtain ⟨r, mg⟩ := W.mg
  obtain ⟨Cθ, hΘ⟩ := (hM k (J + 1 + 1) r c Θ 0 mg).1.2
  exact ⟨gauge (K.bas k) (K.cmp k _) (K.cmp k _) K.psi K.dif hC K.mat (K.ht k _) hht W.un.1 (K.co1 k _ c) W.cont W.inv W.cen lev W.w W.cpt mg.1 W.invΘ hΘ hg,
    NE_Ah_of_continuous_of_invQ hC (K.mat _ _) (K.mat _ _) c W.cont W.inv g,
    van (K.bas k) (K.cmp k _) (K.cmp k _) K.psi K.dif K.ln hC K.mat W.un.1 (K.co1 k _ c) W.cont W.inv W.cen lev W.w W.cpt
      (fun h => by
        obtain ⟨y, t, κ, hy, hκ, e⟩ := (K.kk k (J + 1)).2.2 h
        exact ⟨y, t, κ, hy, hκ.2, e⟩) hg⟩

end GeneralLinearForms.Proofs₂.WhittakerSupportGauge
