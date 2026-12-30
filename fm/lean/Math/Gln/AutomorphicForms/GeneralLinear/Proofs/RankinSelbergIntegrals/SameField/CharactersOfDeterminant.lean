import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndConjugates.EmbeddingDeterminant

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.L_c69
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem placesOver_self₂ (S : Set (Pl k)) : placesOver₉ k S = S := by
  ext w
  simp only [placesOver₉, Set.mem_ofPred_eq]
  convert Iff.rfl using 2
  apply HeightOneSpectrum.ext
  ext x
  rfl

theorem unitsMap_eq_id (X : Ext k k) (h : X.ι = RingHom.id _) : X.ιu = MonoidHom.id _ := by
  ext z; simp [Ext.ιu, h]

theorem unitsMap_comp_eq_self (X : Ext k k) (h : X.ι = RingHom.id _) {α : Type} (t : α → (Ad k)ˣ) : X.ιu ∘ t = t := by
  funext i; simp [unitsMap_eq_id X h]

theorem j_id (hm : St_mat) (X : Ext k k) (h : X.ι = RingHom.id _) (g : G k n) : X.j le_rfl g = g := by
  simp only [Ext.j, MonoidHom.comp_apply, h, GeneralLinearGroup.map_id, MonoidHom.id_apply]
  exact (hm _ n).reductionTheoryField1.1 g

theorem isModulus_mul {S : Set (Pl k)} {M M' : (Ad k)ˣ} (h : IsModulus₂ S M) (h' : IsModulus₂ S M') : IsModulus₂ S (M * M') := by
  refine ⟨by simp [h.1, h'.1], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_mul, map_mul, norm_mul]; exact mul_le_one₀ (h.2.1 v) (norm_nonneg _) (h'.2.1 v)
  · rw [Units.val_mul, map_mul, norm_mul, h.2.2 v hv, h'.2.2 v hv, one_mul]

theorem isModulus_pow₂ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) (e : ℕ) : IsModulus₂ S (M ^ e) := by
  refine ⟨by simp [h.1], fun v => ?_, fun v hv => ?_⟩
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (h.2.1 v)
  · rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, h.2.2 v hv, one_pow]

theorem isModulus_univ {S : Set (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) : IsModulus₂ Set.univ M := ⟨h.1, h.2.1, fun v hv => absurd (Set.mem_univ v) hv⟩

theorem near_one (S : Set (Pl k)) {ε : ℝ} (hε : 0 ≤ ε) (M : (Ad k)ˣ) : Near S ε M (1 : G k n) := by
  refine ⟨by simpa using hε, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => ?_⟩⟩
  rw [map_one]; simp

theorem near_univ {S : Set (Pl k)} {ε : ℝ} {M M' : (Ad k)ˣ} {y : G k n} (h : Near S ε M y)
    (hM : ∀ v ∈ S, ‖pv v M.val‖ ≤ ‖pv v M'.val‖) : Near Set.univ ε M' y := by
  refine ⟨h.1, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨(h.2.2 v).1, fun a b => ?_⟩⟩
  by_cases hv : v ∈ S
  · exact ((h.2.2 v).2 a b).trans (hM v hv)
  · rw [h.2.1 v hv]; simp

theorem logNorm_nonpos_of_isModulus (hl : IdeleLogNormProperties k) {S : Finset (Pl k)} {M : (Ad k)ˣ} (h : IsModulus₂ S M) : ln M ≤ 0 := by
  rw [hl.fin M S h.1 (fun v hv => h.2.2 v hv)]
  exact Finset.sum_nonpos fun v _ => Real.log_nonpos (norm_nonneg _) (h.2.1 v)

theorem parUp_self {f : Form k} {S : Finset (Pl k)} {a : Pl k → Multiset ℂ} (h : Par f S a) : ParUp (k := k) f S a := by
  intro w hw
  refine h w fun hS => hw ?_
  have : w ∈ placesOver₉ k (S : Set (Pl k)) := by rw [placesOver_self₂]; exact hS
  exact this

theorem chi_rat {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (γ : GL (Fin n) k) (g : G k n) :
    χ (GeneralLinearGroup.det (rat γ * g)) = χ (GeneralLinearGroup.det g) := by
  rw [map_mul, map_mul, rat, GeneralLinearGroup.map_det]
  have := h.triv (GeneralLinearGroup.det γ)
  rw [show χ (Units.map (algebraMap k (Ad k) : k →* Ad k) (GeneralLinearGroup.det γ)) = 1 from this, one_mul]

theorem character_det_scalar_mul (hm : St_mat) (χ : (Ad k)ˣ →* ℂ) (z : (Ad k)ˣ) (g : G k n) :
    χ (GeneralLinearGroup.det (blockScalarDiagonal n z * g)) = χ z ^ n * χ (GeneralLinearGroup.det g) := by
  rw [map_mul, map_mul, (hm _ n).dg.2.2.1, (hm _ n).dg.2.1]
  simp

theorem chi_cont {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) : Continuous fun g : G k n => χ (GeneralLinearGroup.det g) :=
  h.cont.comp GeneralLinearGroup.continuous_det

def boundedCharacterDet (n : ℕ) (χ : (Ad k)ˣ →* ℂ) (h : IsChar χ) : AdelicBoundedContinuous k n :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun g => χ (GeneralLinearGroup.det g)) (chi_cont h) 1 fun _ => (h.abs _).le

theorem norm_boundedCharacterDet_le_one (χ : (Ad k)ˣ →* ℂ) (h : IsChar χ) : ‖boundedCharacterDet n χ h‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ => (h.abs _).le

theorem det_jFin (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) : GeneralLinearGroup.det (finitePlaceEmbedding v κ : G k n) =
    GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 (GeneralLinearGroup.det κ)) : G k 1) := by
  apply Units.ext
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply]
  unfold finitePlaceEmbedding
  rw [GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, GeneralLinearForms.Proofs₂.UniformiserCompatibilityProof.det_emb, ← GeneralLinearGroup.val_det_apply,
    ← GeneralLinearGroup.val_det_apply, GeneralLinearForms.Proofs₂.TwistCentralCharacter.det_dia_one₃]

theorem valuation_det_integralGL (hb : AdeleComponentProperties k) (v : Pl k) (κ : GL (Fin n) (v.adicCompletion k)) (h : κ ∈ KO v n) :
    Valued.v (GeneralLinearGroup.det κ).val = WithZero.exp (-(0 : ℤ)) := by
  obtain ⟨κ₀, rfl⟩ := h
  rw [GeneralLinearGroup.map_det, ((hb.nrm v _).2.1 0)]
  set u := GeneralLinearGroup.det κ₀
  have h1 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 u.val.2
  have h2 : ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ ≤ 1 := ((hb.nrm v _).1).2 (u⁻¹).val.2
  have h3 : ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ *
      ‖((u⁻¹ : (v.adicCompletionIntegers k)ˣ).val : v.adicCompletion k)‖ = 1 := by
    rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
  show ‖((u : v.adicCompletionIntegers k) : v.adicCompletion k)‖ = _
  simp only [neg_zero, zpow_zero]
  nlinarith [norm_nonneg ((u : v.adicCompletionIntegers k) : v.adicCompletion k)]

theorem chi_unr (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k n) {χ : (Ad k)ˣ →* ℂ} (h : IsChar χ) (S : Set (Pl k)) (e : Pl k → ℂ)
    (he : ∀ v ∉ S, IsUnramifiedWithValueAt χ v (e v)) (y g : G k n) (hy : Near Sᶜ 0 1 y) :
    χ (GeneralLinearGroup.det (g * y)) = χ (GeneralLinearGroup.det g) := by
  refine hc.lev Sᶜ 1 (fun g => χ (GeneralLinearGroup.det g)) (chi_cont h) (fun v hv y g hy => ?_) y g hy
  have e1 : y = finitePlaceEmbedding v (gv v y) := by
    refine hc.ext _ _ ?_ fun w => ?_
    · rw [(hc.jF v _).1]
      apply Units.ext
      have := hy.1
      rwa [norm_le_zero_iff, sub_eq_zero] at this
    · by_cases hw : w = v
      · subst hw; rw [(hc.jF w _).2.1]
      · rw [(hc.jF v _).2.2 w hw]; exact hy.2.1 w hw
  show χ (GeneralLinearGroup.det (g * y)) = χ (GeneralLinearGroup.det g)
  rw [map_mul, map_mul, e1, det_jFin, he v hv _ 0 (valuation_det_integralGL hb v _ (hy.2.2 v).1), zpow_zero, mul_one]

end GeneralLinearForms.Proofs₂.L_c69
