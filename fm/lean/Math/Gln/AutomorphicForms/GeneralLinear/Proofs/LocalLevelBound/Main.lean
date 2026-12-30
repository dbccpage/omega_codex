import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.NormalisedVectorInSpan

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound GeneralLinearForms.RecurrencesAndSeparation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem core [IsTotallyReal k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (q1 : NumberFieldPlaces.St_q1) (hchr : LocalZetaFunction.St_chr) (unc : RecurrencesAndSeparation.ExistsUnramifiedAdditiveCharacter) (coc : RecurrencesAndSeparation.WhittakerCoefficientTranslate) (clne : LocalZetaFunction.EigenformClassNonempty) (clsp : LocalZetaFunction.ClassClosedUnderSpan)
    (smp : LocalZetaFunction.SimpleVectorExists) (levj : LocalZetaFunction.LevelIffLocalLevel) (modv : LocalZetaFunction.ModulusWithGivenComponent) (coL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (nf : LocalLevelBound.St_nf) (inj : LocalLevelBound.St_inj) (one : LocalLevelBound.St_one) (adm : LocalLevelBound.St_adm)
    (v : Pl k) (μ : Measure (v.adicCompletion k)) [μ.IsAddHaarMeasure] (m : ℕ) h φ₀ h₀ (c : ℤ → ℂ) (ϖ : (v.adicCompletion k)ˣ)
    (E : Eigen (⟨m + 1, h, φ₀, h₀⟩ : Form k)) (gs : HasScalarZetaCoefficients v μ ⟨m + 1, h, φ₀, h₀⟩ c) (hϖ : Unif v ϖ) : ∃ a : ℕ, Ord c a ∧
  (∃ φ, InCuspidalClass (⟨m + 1, h, φ₀, h₀⟩ : Form k) φ ∧ HasLevelAlong v (finitePlaceEmbedding v) (ϖ.val ^ a) φ) ∧ ∀ (ε : ℤ) (M : (Ad k)ˣ), ε = 1 ∨ ε = -1 → ∃ ν : G k (m + 1) →₀ ℂ, (∀ y ∈ ν.support, IsTrivialOffPlaces {v} y) ∧
    ∀ φ, InCuspidalClass (⟨m + 1, h, φ₀, h₀⟩ : Form k) φ → Lev {v} M φ →
    HasLevelAlong v (finitePlaceEmbedding v) (ϖ.val ^ a) (act ν φ) ∧ ∀ y, gv v y = 1 → co (ε : k) 0 (act ν φ) y = co (ε : k) 0 φ y := by
  obtain ⟨c₀, hU⟩ := unc k v
  obtain ⟨d, hd, hC⟩ := chr B.bas B.dif q1 hchr hU hϖ
  obtain ⟨φ', M₁, cl', m1, s'⟩ := simple clne clsp smp v _ E
  obtain ⟨Φ₀, Φs, Φn, Φf⟩ := exists_normalised_mem_span B clsp levj modv coL nf inj v m h φ₀ h₀ c₀ ϖ hU hϖ φ' M₁ cl' s'.1
  obtain ⟨N, -, fx0, o0⟩ := one k v μ m d c₀ ϖ h φ₀ h₀ φ' M₁ c hU hϖ hd cl' m1 s' gs Φ₀ Φs Φn Φf
  have all : ∀ Φ ∈ spn {v} φ', IsWhittakerNormalForm v ϖ c₀ Φ → IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ := by
    intro Φ hs hf
    by_cases h0 : Φ = 0
    · subst h0; intro _ _ _ _; rfl
    · obtain ⟨N', -, fx, o⟩ := one k v μ m d c₀ ϖ h φ₀ h₀ φ' M₁ c hU hϖ hd cl' m1 s' gs Φ hs h0 hf
      have : N' = N := by have := ord_uniq o o0; omega
      rwa [this] at fx
  refine ⟨N + (m + 1) * d, by push_cast; exact o0, ⟨Φ₀, clsp k _ φ' Φ₀ {v} cl' Φs Φn, Lj_pow_of_Fx_pow_of_le B.bas hϖ (Nat.le_add_right _ _) fx0⟩, fun ε M hε => ?_⟩
  have ε0 : (ε : k) ≠ 0 := by rcases hε with rfl | rfl <;> simp
  have he : ‖pv v (algebraMap k (Ad k) (Units.mk0 (ε : k) ε0).val)‖ = 1 := by
    rw [Units.val_mk0]; rcases hε with rfl | rfl <;> simp
  have hC' : ‖pv v (algebraMap k (Ad k) (Units.mk0 c₀ hU.1).val)‖ = ‖(ϖ.val ^ d)⁻¹‖ := hC
  set γ := (dc (m + 1) (Units.mk0 c₀ hU.1))⁻¹ * dc (m + 1) (Units.mk0 (ε : k) ε0) with hγ
  set τ := gv v (rat γ) with hτ
  set T : G k (m + 1) := finitePlaceEmbedding v τ with hT
  have onT : IsTrivialOffPlaces {v} T := GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton B.cmp v τ
  have onT' : IsTrivialOffPlaces {v} T⁻¹ := by rw [hT, ← map_inv]; exact GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton B.cmp v _
  have hP : gv v (rat γ * T⁻¹) = 1 := by rw [map_mul, map_inv, hT, ((B.cmp k (m + 1)).jF v τ).2.1, mul_inv_cancel]
  obtain ⟨t', t0, t1, ht⟩ := lev_R B.bas hϖ τ (M.isUnit.map (pv v)).ne_zero
  obtain ⟨M', hM'⟩ := lev_ex modv levj v (m + 1) t0 t1.le
  obtain ⟨ν, sν, hν⟩ := nf k v m c₀ M' ϖ hU hϖ
  have om : ∀ x y : G k (m + 1), IsTrivialOffPlaces {v} x → IsTrivialOffPlaces {v} y → IsTrivialOffPlaces {v} (x * y) := fun _ _ => GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.on_mul
  have use : ∀ φ ψ : G k (m + 1) → ℂ, InCuspidalClass (⟨m + 1, h, φ₀, h₀⟩ : Form k) φ → ψ ∈ spn {v} φ → Lev {v} M ψ → IsWhittakerNormalForm v ϖ c₀ (act ν fun g => ψ (g * T)) ∧
      ∀ y, gv v y = 1 → co c₀ 0 (act ν fun g => ψ (g * T)) y = co c₀ 0 (fun g => ψ (g * T)) y := by
    intro φ ψ cl hs l
    have g := Good_of_mem_spn clsp cl (translate_mem_translateSpan₃ hs onT)
    exact hν _ g.1 (InvQ_of_Good g) ((hM' _).2 (ht ψ ((levj k v (m + 1) M ψ).1 l)))
  refine ⟨tw T⁻¹ T ν, tw_supp om onT' onT sν, fun φ cl l => ?_⟩
  obtain ⟨-, coΨ⟩ := use φ φ cl (self_mem_translateSpan₃ _ _) l
  set Ψ := act ν fun g => φ (g * T) with hΨ
  have eq : act (tw T⁻¹ T ν) φ = fun g => Ψ (g * T⁻¹) := funext fun g => act_tw _ _ _ _ _
  have fxΨ : IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Ψ := by
    intro κ hκ hr g
    have z := adm k v ⟨m + 1, h, φ₀, h₀⟩ φ' φ M (tw (finitePlaceEmbedding v κ) T ν - tw 1 T ν) cl' cl (fun y hy => by
        rcases Finset.mem_union.1 (Finsupp.support_sub hy) with hy | hy
        · exact tw_supp om (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton B.cmp v κ) onT sν y hy
        · exact tw_supp om (on_one _) onT sν y hy) (fun φ'' hφ'' => by
        funext g
        rw [act_sub, act_tw, act_tw, mul_one]
        have := all _ (act_mem_translateSpan₂ (translate_mem_translateSpan₃ hφ''.1 onT) sν) (use φ' φ'' cl' hφ''.1 hφ''.2).1 κ hκ hr g
        rw [this, sub_self]; rfl) l
    have := congrFun z g
    rw [act_sub, act_tw, act_tw, mul_one] at this
    exact sub_eq_zero.1 this
  constructor
  · rw [eq]
    intro κ hκ g
    have K : τ * κ * τ⁻¹ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) (ϖ.val ^ N) := tau_conj B.bas B.cmp hϖ d N hC' he hκ
    have := fxΨ _ K.1 (row_of K) (g * T⁻¹)
    show Ψ (g * finitePlaceEmbedding v κ * T⁻¹) = Ψ (g * T⁻¹)
    rw [← this]
    congr 1
    rw [map_mul, map_mul, map_inv, ← hT]
    group
  · intro y hy
    have cm : rat γ * y = rat γ * T⁻¹ * y * T := by
      rw [mul_assoc _ y T, hT, GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.comm1 B.cmp hy τ]; group
    have e1 := coE coc (Good_of_mem_spn clsp cl (act_mem_translateSpan₂ (self_mem_translateSpan₃ {v} φ) (tw_supp om onT' onT sν))) (Units.mk0 (ε : k) ε0) (Units.mk0 c₀ hU.1) y
    have e2 := coE coc (good_cl cl) (Units.mk0 (ε : k) ε0) (Units.mk0 c₀ hU.1) y
    rw [Units.val_mk0, Units.val_mk0, ← hγ, cm] at e1 e2
    have e3 : (fun x => act (tw T⁻¹ T ν) φ (x * T)) = Ψ := by
      funext x; rw [eq]; show Ψ (x * T * T⁻¹) = Ψ x; rw [mul_inv_cancel_right]
    rw [e1, e2, ← (B.co1 k (m + 1) c₀).rt 0 _ T, e3, coΨ _ (by rw [map_mul, hP, hy, one_mul]), (B.co1 k (m + 1) c₀).rt 0 φ T]

theorem main : ConverseTheoremPreliminaries.St_base → NumberFieldPlaces.St_q1 → LocalZetaFunction.St_chr → RecurrencesAndSeparation.ExistsUnramifiedAdditiveCharacter → RecurrencesAndSeparation.WhittakerCoefficientTranslate → LocalZetaFunction.EigenformClassNonempty → LocalZetaFunction.ClassClosedUnderSpan → LocalZetaFunction.SimpleVectorExists → LocalZetaFunction.LevelIffLocalLevel → LocalZetaFunction.St_mod → LocalZetaFunction.ModulusWithGivenComponent → RecurrencesAndSeparation.CoefficientTranslationLinearity → LocalLevelBound.St_nf → LocalLevelBound.St_inj → LocalLevelBound.St_one → LocalLevelBound.St_adm → LocalLevelBound.OrderBoundsLevel := by
  intro B q1 hchr unc coc clne clsp smp levj _ modv coL nf inj one adm k _ _ _ _ v μ _ f c ϖ E gs hϖ
  obtain ⟨n, pos, φ₀, h₀⟩ := f
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact core B q1 hchr unc coc clne clsp smp levj modv coL nf inj one adm v μ m pos φ₀ h₀ c ϖ E gs hϖ

end GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
