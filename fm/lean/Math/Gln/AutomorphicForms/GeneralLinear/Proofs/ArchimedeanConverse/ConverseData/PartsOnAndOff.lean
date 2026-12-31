import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.TranslateSums.WhittakerCoefficient
import Gln.AutomorphicForms.GeneralLinear.Proofs.EisensteinSums.FourierCoefficients.SatakeParameters
import Gln.AutomorphicForms.GeneralLinear.Proofs.AlgebraicNumberTheory.PlaceNorms.Part01
import Gln.AutomorphicForms.GeneralLinear.Proofs.GammaMultiplicativity.TestFunctions.CongruenceAwayFromPlace
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.WhittakerSupport.BoundedDenominators

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.FiniteWhittakerFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums
open GeneralLinearForms.Proofs₂.TranslateSumWhittakerCoefficient (cS_spec components_partAway)

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem cS_mul (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (g h : G k n) : cS S (g * h) = cS S g * cS S h := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, (cS_spec hc S _).1, (cS_spec hc S _).1, (cS_spec hc S _).1, one_mul]
  · rw [map_mul, (cS_spec hc S _).2, (cS_spec hc S _).2, (cS_spec hc S _).2]
    split_ifs <;> simp

theorem partOff_mul (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) (g h : G k n) : cO S (g * h) = cO S g * cO S h := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [map_mul, (components_partAway hc S _).1, (components_partAway hc S _).1, (components_partAway hc S _).1, one_mul]
  · rw [map_mul, (components_partAway hc S _).2, (components_partAway hc S _).2, (components_partAway hc S _).2]
    split_ifs <;> simp

theorem cS_on (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {y : G k n} (hy : IsTrivialOffPlaces S y) : cS S y = y := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [(cS_spec hc S _).1, hy.1]
  · rw [(cS_spec hc S _).2]
    split_ifs with h
    · rfl
    · exact (hy.2 v (by simpa using h)).symm

theorem partOff_eq_self (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {y : G k n} (hy : IsTrivialAtInfinityAndOn S y) : cO S y = y := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [(components_partAway hc S _).1, hy.1]
  · rw [(components_partAway hc S _).2]
    split_ifs with h
    · exact (hy.2 v h).symm
    · rfl

theorem partOff_congr (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {g h : G k n} (e : ∀ v ∉ S, gv v g = gv v h) : cO S g = cO S h := by
  refine hc.ext _ _ ?_ fun v => ?_
  · rw [(components_partAway hc S _).1, (components_partAway hc S _).1]
  · rw [(components_partAway hc S _).2, (components_partAway hc S _).2]
    split_ifs with h
    · rfl
    · exact e v h

theorem off_one (S : Finset (Pl k)) : IsTrivialAtInfinityAndOn S (1 : G k n) := ⟨map_one _, fun _ _ => map_one _⟩

theorem offS_localEmbed (hc : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {u : Pl k} (hu : u ∉ S) (x : GL (Fin n) (u.adicCompletion k)) : IsTrivialAtInfinityAndOn S (finitePlaceEmbedding u x) :=
  ⟨(hc.jF u x).1, fun v hv => (hc.jF u x).2.2 v fun e => hu (e ▸ hv)⟩

theorem near_partOff (hb : St_bas) (hC : St_cmp) {S₀ S : Finset (Pl k)} (hS : S₀ ⊆ S) {M : (Ad k)ˣ} (hM : IsModulus₂ (S₀ : Set (Pl k)) M) {y : G k n} (hy : ∀ v, gv v y ∈ KO v n) :
    Near Set.univ 0 M (cO S y) := by
  have hc := hC k n
  refine ⟨by rw [(components_partAway hc S _).1, Units.val_one, sub_self]; exact norm_zero.le, fun w hw => absurd (Set.mem_univ w) hw, fun v => ?_⟩
  rw [(components_partAway hc S _).2]
  split_ifs with h
  · exact ⟨one_mem _, fun a b => by simp⟩
  · refine ⟨hy v, fun a b => ?_⟩
    rw [hM.2.2 v fun h' => h (hS (by simpa using h'))]
    exact GeneralLinearForms.Proofs₂.TestFunctionConstruction.norm_sub_one_entry_le_one hb hC v (hy v) a b

theorem cont_of (hc : AdelicGLComponentProperties k n) (f : G k n → ℂ) (h : ∀ g y, (∀ v, gv v y ∈ KO v n) → f (g * y) = f g) : Continuous f := by
  refine (IsLocallyConstant.iff_eventually_eq f).2 (fun g => ?_) |>.continuous
  have t : (fun x : G k n => g⁻¹ * x) ⁻¹' {y | Near Set.univ 1 1 y} ∈ 𝓝 g := by
    refine (continuous_const_mul g⁻¹).continuousAt.preimage_mem_nhds ?_
    rw [inv_mul_cancel]
    exact hc.opn 1 1 one_pos
  filter_upwards [t] with x hx
  have := h g (g⁻¹ * x) fun v => (hx.2.2 v).1
  rwa [mul_inv_cancel_left] at this

theorem hecke_smul (u : Pl k) (t : GL (Fin n) (u.adicCompletion k)) (C : ℂ) (W f : G k n → ℂ) (g g' : G k n) (e : ∀ x, f (g * finitePlaceEmbedding u x) = C * W (g' * finitePlaceEmbedding u x)) :
    hecke u t f g = C * hecke u t W g' := by
  unfold hecke
  simp_rw [e, ← smul_eq_mul (a := C)]
  rw [smul_finsum]
  refine finsum_congr fun h => ?_
  rw [smul_finsum]

end GeneralLinearForms.Proofs₂.FiniteWhittakerFunction
