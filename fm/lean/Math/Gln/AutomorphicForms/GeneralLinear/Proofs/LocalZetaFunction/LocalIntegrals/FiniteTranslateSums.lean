import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.ModuliAndShifts
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankCharacters
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.BandIdentity.LogDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalIntegralOneSide
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SpinorDefinitions

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ}

theorem on_jFin (C : AdelicGLComponentProperties k n) (z : GL (Fin n) (v.adicCompletion k)) : IsTrivialOffPlaces {v} (finitePlaceEmbedding v z : G k n) :=
  ⟨(C.jF v z).1, fun u hu => (C.jF v z).2.2 u (by simpa using hu)⟩

theorem translate_mem_span_translates₂ (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) (z : GL (Fin n) (v.adicCompletion k)) : (fun g => φ (g * finitePlaceEmbedding v z)) ∈ spn {v} φ :=
  Submodule.subset_span ⟨_, on_jFin C z, rfl⟩

theorem self_mem_span_translates (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) : φ ∈ spn {v} φ := by
  have := translate_mem_span_translates₂ (v := v) C φ 1
  simpa using this

theorem sum_translate_mem_span_translates (C : AdelicGLComponentProperties k n) (φ : G k n → ℂ) (m : GL (Fin n) (v.adicCompletion k) → ℂ) (s : Finset (GL (Fin n) (v.adicCompletion k))) :
    (∑ z ∈ s, m z • fun g => φ (g * finitePlaceEmbedding v z)) ∈ spn {v} φ :=
  Submodule.sum_mem _ fun z _ => Submodule.smul_mem _ _ (translate_mem_span_translates₂ C φ z)

theorem pi_tr [AdeleTopologyProperties k] (φ b : G k n → ℂ) (x y : G k n) : TranslatedInnerProduct (fun g => φ (g * x)) b y = TranslatedInnerProduct φ b (y * x) := by
  unfold TranslatedInnerProduct; simp only [mul_assoc]

theorem pi_sum [AdeleTopologyProperties k] (hpi : St_pi) (C : AdelicGLComponentProperties k n) (hn : 0 < n) (ω : (Ad k)ˣ → ℂ) (hω : ∀ z, ‖ω z‖ = 1) (φ : G k n → ℂ) (hA : ∀ ψ ∈ spn {v} φ, Au ω ψ)
    (m : GL (Fin n) (v.adicCompletion k) → ℂ) (s : Finset (GL (Fin n) (v.adicCompletion k))) (y : G k n) :
    TranslatedInnerProduct (∑ z ∈ s, m z • fun g => φ (g * finitePlaceEmbedding v z)) φ y = ∑ z ∈ s, m z * TranslatedInnerProduct φ φ (y * finitePlaceEmbedding v z) := by
  induction s using Finset.induction_on with
  | empty => simp [TranslatedInnerProduct, per]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      (hpi k n ω _ _ φ hn hω (hA _ (translate_mem_span_translates₂ C φ a)) (hA _ (sum_translate_mem_span_translates C φ m s)) (hA _ (self_mem_span_translates C φ))).2.1 (m a)]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [ih, pi_tr]

theorem chi_j {χ : (Ad k)ˣ →* ℂ} {ζ : ℂ} (hζ : IsUnramifiedWithValueAt χ v ζ) (z : GL (Fin n) (v.adicCompletion k)) (e : ℤ) (hz : Valued.v z.val.det = WithZero.exp (-e)) :
    χ (GeneralLinearGroup.det (finitePlaceEmbedding v z : G k n)) = ζ ^ e := by
  rw [GeneralLinearForms.Proofs₂.PairIntegralUnequalRank.det_jFin]
  exact hζ _ e hz

theorem chi_k (hb : AdeleComponentProperties k) {χ : (Ad k)ˣ →* ℂ} {ζ : ℂ} (hζ : IsUnramifiedWithValueAt χ v ζ) (z : GL (Fin n) (v.adicCompletion k)) (hz : z ∈ KO v n) :
    χ (GeneralLinearGroup.det (finitePlaceEmbedding v z : G k n)) = 1 := by
  rw [chi_j hζ z 0 (GeneralLinearForms.Proofs₂.PairIntegralUnequalRank.valued_det_integralGL hb v z hz), zpow_zero]

theorem cut_inv (hb : AdeleComponentProperties k) {t : v.adicCompletion k} {Ψ : Mx n (v.adicCompletion k) → ℂ} (hΨ : IsCongruenceBiInvariant v t Ψ) (e : ℤ) (κ : GL (Fin n) (v.adicCompletion k)) (hκ : κ ∈ PrincipalCongruenceSubgroup₉ v n t)
    (x : Mx n (v.adicCompletion k)) : restrictToDetValuation e Ψ (of.symm (κ.val * of x)) = restrictToDetValuation e Ψ x := by
  unfold restrictToDetValuation
  have h1 := GeneralLinearForms.Proofs₂.PairIntegralUnequalRank.valued_det_integralGL hb v κ hκ.1
  have h2 : Valued.v κ.val.det = 1 := by simpa using h1
  rw [Equiv.apply_symm_apply, det_mul, map_mul, h2, one_mul, (hΨ κ hκ x).1]

theorem kl_closed (C : AdelicGLComponentProperties k n) (t : v.adicCompletion k) : IsClosed (PrincipalCongruenceSubgroup₉ v n t) := by
  have e : PrincipalCongruenceSubgroup₉ v n t = (⋂ a, ⋂ b, ({κ | ‖κ.val a b‖ ≤ 1} ∩ {κ | ‖κ⁻¹.val a b‖ ≤ 1})) ∩ ⋂ a, ⋂ b, {κ | ‖(κ.val - 1) a b‖ ≤ ‖t‖} := by
    ext κ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    exact and_congr_left fun _ => C.ko v κ
  rw [e]
  have c1 : ∀ a b, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => ‖κ.val a b‖ := fun a b => (Units.continuous_val.matrix_elem a b).norm
  have c2 : ∀ a b, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => ‖κ⁻¹.val a b‖ := fun a b => ((Units.continuous_val.comp continuous_inv).matrix_elem a b).norm
  have c3 : ∀ a b, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => ‖(κ.val - 1) a b‖ := fun a b => ((Units.continuous_val.sub continuous_const).matrix_elem a b).norm
  exact (isClosed_iInter fun a => isClosed_iInter fun b => (isClosed_le (c1 a b) continuous_const).inter (isClosed_le (c2 a b) continuous_const)).inter
    (isClosed_iInter fun a => isClosed_iInter fun b => isClosed_le (c3 a b) continuous_const)

theorem congruenceAtPlace_measurableSet (C : AdelicGLComponentProperties k n) (t : v.adicCompletion k) : MeasurableSet (CongruenceSetAt v n t : Set (G k n)) :=
  ((kl_closed C t).preimage (C.cont.2.2 v)).measurableSet

end GeneralLinearForms.Proofs₂.LocalIntegralOneSide
