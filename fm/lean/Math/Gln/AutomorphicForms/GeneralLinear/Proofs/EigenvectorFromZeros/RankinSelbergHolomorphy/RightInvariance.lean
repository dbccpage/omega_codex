import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AddingOnePlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.BigCell.Decompositions
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.EulerProduct.CellIntegral
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.EulerFactorisation.RationalInvariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.RankinSelbergTranslation
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

variable {k : Type} [Field k] [NumberField k] {J n : ℕ}

theorem loc_dec (K : AdelicBasicFacts) (u : Pl k) (g : GL (Fin (J + 1)) (u.adicCompletion k)) : ∃ (z : (u.adicCompletion k)ˣ) (x : Fin J → u.adicCompletion k)
    (a : GL (Fin J) (u.adicCompletion k)), ∃ κ ∈ KO u (J + 1), g = blockScalarDiagonal (J + 1) z * col J x * up J.le_succ a * κ := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex u
  obtain ⟨l, ⟨y, κ, hy, hκ, e⟩, -⟩ := K.iwasawaStatement k u (J + 1) ϖ hϖ g
  have A := K.mat (u.adicCompletion k) (J + 1)
  have hP : HasLastRowZeroOffDiagonal (y * dg fun j => ϖ ^ l j) := by
    refine GeneralLinearForms.Proofs₂.LocalRayVector.centreMirabolic_mul (GeneralLinearForms.Proofs₂.LocalRayVector.zp_of_qs_last fun a b _ hab => hy a b hab) fun b hb => ?_
    show (diagonal fun i => ((ϖ ^ l i : (u.adicCompletion k)ˣ) : u.adicCompletion k)) (Fin.last J) b = 0
    exact Matrix.diagonal_apply_ne _ (fun e => by subst e; simp at hb)
  obtain ⟨z, y', a, -, hy', e'⟩ := exists_scalar_mul_mul_blockEmbed K.mat _ hP
  obtain ⟨x, y'', h2, e2⟩ := A.zc J y' hy'
  rw [((A.z0 y'').2.2.2.1).1 h2, one_mul] at e2
  exact ⟨z, x, a, κ, hκ, by rw [e, e', e2]⟩

theorem exists_idele_dia_eq_jFin_dia (K : AdelicBasicFacts) (u : Pl k) (z : (u.adicCompletion k)ˣ) : ∃ Z : (Ad k)ˣ, (blockScalarDiagonal n Z : G k n) = finitePlaceEmbedding u (blockScalarDiagonal n z) := by
  obtain ⟨Z, h1, h2, h3⟩ := GeneralLinearForms.Proofs₂.EulerProductOnePlace.cell_integral_lemma (K.bas k) u z
  have C := K.cmp k n
  refine ⟨Z, C.ext _ _ ?_ fun w => ?_⟩
  · rw [(C.jF u _).1]
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    show pinf ((diagonal fun a : Fin n => if a.val < n then (Z : Ad k) else 1) i j) = _
    by_cases h : i = j
    · subst h; simp [h1]
    · simp [h]
  · by_cases hw : w = u
    · subst hw
      rw [(C.jF w _).2.1]
      apply Units.ext
      refine Matrix.ext fun i j => ?_
      show pv w ((diagonal fun a : Fin n => if a.val < n then (Z : Ad k) else 1) i j) =
        (diagonal fun a : Fin n => if a.val < n then (z : w.adicCompletion k) else 1) i j
      by_cases h : i = j
      · subst h; simp [h2]
      · simp [h]
    · rw [(C.jF u _).2.2 w hw]
      exact localComponent_scalar_eq_one w n Z (h3 w hw)

theorem unipotent_equivariant_whittakerRestriction [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (F : G k (J + 1 + 1) → ℂ) (hF : Continuous F) (hi : IsInvariantRationalUnipotentFromRow (J + 1 + 1) F) (g : G k (J + 1 + 1)) :
    IsUnipotentEquivariant₃ c (RestrictedWhittakerTranslate c F g) := by
  intro y h hy
  have A := K.mat (Ad k) (J + 1 + 1)
  have A' := K.mat (Ad k) (J + 1)
  unfold RestrictedWhittakerTranslate
  rw [map_mul, mul_assoc, ((hC k _ c F _ hF hi 0 (Nat.zero_le _)).2.2.1) _ _
    (((A.z0 _).2.2.1).1 ((A.z0 _).2.1.2 ((A.up (J + 1) (J + 1).le_succ y).2.2.1 0 ((A'.z0 _).2.1.1 hy)))), (A.up (J + 1) (J + 1).le_succ y).2.2.2.1]

theorem continuous_whittakerRestriction [AdeleTopologyProperties k] (hC : EisensteinSums.MirabolicCoefficientProperties) (c : k) (F : G k (J + 1 + 1) → ℂ) (hF : Continuous F) (hi : IsInvariantRationalUnipotentFromRow (J + 1 + 1) F) (g : G k (J + 1 + 1)) :
    Continuous (RestrictedWhittakerTranslate c F g) :=
  (hC k _ c F _ hF hi 0 (Nat.zero_le _)).1.comp (continuous_adelicBlockEmbed.mul continuous_const)

theorem measurableSet_unipotent_compact_away (K : AdelicBasicFacts) (Sg : Finset (Pl k)) : MeasurableSet {h : G k n | ∀ w ∉ Sg, NK w h} := by
  have := GeneralLinearForms.Proofs₂.EulerProductAllPlaces.countable_finite_places k
  have e : {h : G k n | ∀ w ∉ Sg, NK w h} = ⋂ w : {w // w ∉ Sg}, {h : G k n | NK w.1 h} := by ext; simp
  rw [e]
  refine (isClosed_iInter fun w => ?_).measurableSet
  obtain ⟨ϖ, hϖ⟩ := unif_ex w.1
  rw [← GeneralLinearForms.Proofs₂.EulerProductOnePlace.P_zero K.mat w.1 ϖ]
  exact (GeneralLinearForms.Proofs₂.EulerProductOnePlace.P_clopen K.iwasawaStatement (K.bas k) (K.cmp k n) w.1 ϖ hϖ 0).1

theorem trR [AdeleTopologyProperties k] (K : AdelicBasicFacts) (F0 : G k n → ℂ) (hm : Measurable F0) (hZ : IsInvariantUnipotentTrivialColumns 0 F0) (y : G k n) :
    ∫ g, F0 (g * y) ∂qm k n 0 = ∫ g, F0 g ∂qm k n 0 := by
  have := (K.trans (G k n) (G k n) (qm k n 0) (qm k n 0) (fun g => F0 (g * y)) F0 1 one_pos
    (hm.comp (continuous_mul_const y).measurable) hm (fun h hh _ => by
      rw [ENNReal.ofReal_one, one_mul]
      exact (K.right k n 0 (h ∘ F0) (hh.comp hm) (fun γ g hγ => by
        simp only [Function.comp, hZ _ g (GeneralLinearForms.Proofs₂.EulerFactorisationNonvanishing.uni_rat (K.mat k n) (K.mat (Ad k) n) hγ)])).1 y)).2
  rw [this, Complex.ofReal_one, one_mul]

end GeneralLinearForms.Proofs₂.RankinSelbergTranslation
