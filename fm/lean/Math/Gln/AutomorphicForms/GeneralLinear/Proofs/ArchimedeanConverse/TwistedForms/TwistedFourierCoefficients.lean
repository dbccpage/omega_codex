import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.TwistedForms.CharacterProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.MirabolicTranslates.TwistedWeight
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.GluingTwoPlaces.Translation
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.UnipotentClosed

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterTwist₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.ConverseMirabolicTranslates GeneralLinearForms.Proofs₂.WhittakerSeriesGluing

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem near_zero_one (S : Set (Pl k)) (M : (Ad k)ˣ) : Near S 0 M (1 : G k n) :=
  ⟨by simp, fun v _ => map_one _, fun v => ⟨by rw [map_one]; exact one_mem _, fun a b => by simp⟩⟩

theorem near_pow (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M : (Ad k)ˣ} {y : G k n} (h : Near S 0 M y) (j : ℕ) : Near S 0 M (y ^ j) := by
  induction j with
  | zero => rw [pow_zero]; exact near_zero_one S M
  | succ j ih => rw [pow_succ']; exact GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding.near_mul C h ih

theorem lev_s (Bs : AdeleComponentProperties k) (C : AdelicGLComponentProperties k n) (S : Finset (Pl k)) {s : G k n → ℂ} {ξ : G k n →* ℂ} (hs : ∀ g y, s (g * y) = ξ y * s g) (hc : Continuous s) (s1 : s 1 ≠ 0)
    (hK : ∀ v ∉ S, ∀ h ∈ KO v n, ξ (finitePlaceEmbedding v h) = 1) : ∃ M : (Ad k)ˣ, IsModulus₂ (↑S) M ∧ Lev Set.univ M s := by
  have hξ : ∀ y, s y / s 1 = ξ y := fun y => by
    have := hs 1 y
    rw [one_mul] at this
    rw [this, mul_div_assoc, div_self s1, mul_one]
  have hU : {y : G k n | ‖s y / s 1 - 1‖ < 1 / 2} ∈ 𝓝 (1 : G k n) :=
    (isOpen_lt ((hc.div_const _).sub continuous_const).norm continuous_const).mem_nhds (by simp [div_self s1])
  obtain ⟨ε, M, hε, hM, hN⟩ := C.nhd' _ hU
  have h1 : ∀ y, Near Set.univ 0 M y → ξ y = 1 := fun y hy => GeneralLinearForms.Proofs₂.CuspFormsOnGL1.no_small fun j => by
    have h2 := near_pow C hy j
    have h3 : ‖s (y ^ j) / s 1 - 1‖ < 1 / 2 := hN _ ⟨h2.1.trans hε.le, h2.2.1, h2.2.2⟩
    rw [hξ, map_pow] at h3
    exact h3.le
  obtain ⟨ε', hε', hle⟩ := fin_min S (fun v => ‖pv v M.val‖) fun v _ => norm_pos_iff.2 (by
    have := (Units.map (pv v).toMonoidHom M).ne_zero
    exact this)
  obtain ⟨M₂, hM₂, hsm⟩ := exM Bs S ε' hε'
  refine ⟨M₂, hM₂, C.lev Set.univ M₂ s hc fun v _ y g hy => ?_⟩
  rw [hs]
  suffices ξ y = 1 by rw [this, one_mul]
  by_cases hv : v ∈ S
  · refine h1 y ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, fun w => ⟨(hy.2.2 w).1, fun a b => ?_⟩⟩
    by_cases e : w = v
    · subst e
      exact ((hy.2.2 w).2 a b).trans ((hsm w hv).2.trans (hle w hv))
    · rw [hy.2.1 w (by simpa using e)]; simp
  · have e : y = finitePlaceEmbedding v (gv v y) := by
      refine C.ext _ _ ?_ fun w => ?_
      · rw [(C.jF v _).1]; exact Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 hy.1))
      · by_cases e : w = v
        · subst e; rw [(C.jF w _).2.1]
        · rw [(C.jF v _).2.2 w e, hy.2.1 w (by simpa using e)]
    rw [e]
    exact hK v hv _ (hy.2.2 v).1

theorem co_s [AdeleTopologyProperties k] (c : k) (Φ s : G k n → ℂ) (hs : ∀ p (x : Fin p → Ad k) g, s (RankinSelbergDefinitions.col p x * g) = s g) (j : ℕ) :
    coF c (fun g => Φ g * s g) j = fun g => coF c Φ j g * s g := by
  induction j with
  | zero => rfl
  | succ j ih =>
    funext g
    show step c _ (coF c (fun g => Φ g * s g) j) g = step c _ (coF c Φ j) g * s g
    rw [ih]
    unfold step avg
    rw [← integral_mul_const]
    congr 1; funext x
    beta_reduce
    rw [hs]; ring

end GeneralLinearForms.Proofs₂.CharacterTwist₂
