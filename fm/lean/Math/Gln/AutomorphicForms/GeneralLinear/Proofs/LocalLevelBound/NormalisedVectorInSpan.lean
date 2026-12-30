import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalLevelBound.CongruenceConjugation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.LocalLevelBound GeneralLinearForms.RecurrencesAndSeparation

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

theorem on_one (S : Finset (Pl k)) : IsTrivialOffPlaces S (1 : G k n) := ⟨map_one _, fun _ _ => map_one _⟩

theorem self_mem_translateSpan₃ (S : Finset (Pl k)) (φ : G k n → ℂ) : φ ∈ spn S φ := Submodule.subset_span ⟨1, on_one S, by simp⟩

theorem translate_mem_translateSpan₃ {S : Finset (Pl k)} {φ ψ : G k n → ℂ} (hψ : ψ ∈ spn S φ) {z : G k n} (hz : IsTrivialOffPlaces S z) : (fun g => ψ (g * z)) ∈ spn S φ :=
  GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.rightTranslation_mem_span_translates hψ hz

theorem co_zero [AdeleTopologyProperties k] (coL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (c : k) (y : G k n) : co c 0 (0 : G k n → ℂ) y = 0 := by
  have := coL k n c 0 0 (0 : G k n → ℂ) continuous_const
  rw [act_zero, act_zero] at this
  rw [this]; rfl

theorem row_of {v : Pl k} {t : v.adicCompletion k} {κ : GL (Fin (m + 1)) (v.adicCompletion k)} (h : κ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) t) : Row v t κ.val := by
  intro b
  have := h.2 (Fin.last m) b
  simpa [Matrix.sub_apply, Matrix.one_apply, eq_comm] using this

theorem Lj_pow_of_Fx_pow_of_le (hb : St_bas) {v : Pl k} {ϖ : (v.adicCompletion k)ˣ} (hϖ : Unif v ϖ) {N a : ℕ} (h : N ≤ a) {Φ : G k (m + 1) → ℂ}
    (hF : IsFixedByLastRowCongruence v (ϖ.val ^ N) (finitePlaceEmbedding v) Φ) : HasLevelAlong v (finitePlaceEmbedding v) (ϖ.val ^ a) Φ := by
  obtain ⟨r1, r0⟩ := GeneralLinearForms.Proofs₂.SchwartzBruhatInvariance.norm_unif (hb k) hϖ
  intro κ hκ g
  have hκ' : κ ∈ PrincipalCongruenceSubgroup₉ v (m + 1) (ϖ.val ^ N) := ⟨hκ.1, fun a' b => (hκ.2 a' b).trans (by rw [norm_pow, norm_pow]; exact pow_le_pow_of_le_one r0.le r1.le h)⟩
  exact hF κ hκ'.1 (row_of hκ') g

theorem simple [IsTotallyReal k] [AdeleTopologyProperties k] (clne : LocalZetaFunction.EigenformClassNonempty) (clsp : LocalZetaFunction.ClassClosedUnderSpan) (smp : LocalZetaFunction.SimpleVectorExists) (v : Pl k) (f : Form k) (E : Eigen f) :
    ∃ φ' M, InCuspidalClass f φ' ∧ ‖pv v M.val‖ ≤ 1 ∧ IsSimpleVector v M φ' := by
  obtain ⟨φ₁, h₁⟩ := clne k f E
  obtain ⟨-, -, M, md, lev⟩ := id h₁
  have l : Lev {v} M φ₁ := fun y g hy => lev y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  obtain ⟨φ', hφ', ne, s⟩ := smp k v f φ₁ M h₁ l
  exact ⟨φ', M, clsp k f φ₁ φ' {v} h₁ hφ'.1 ne, md.2.1 v, s⟩

theorem exists_normalised_mem_span [IsTotallyReal k] [AdeleTopologyProperties k] (B : ConverseTheoremPreliminaries.St_base) (clsp : LocalZetaFunction.ClassClosedUnderSpan) (levj : LocalZetaFunction.LevelIffLocalLevel) (modv : LocalZetaFunction.ModulusWithGivenComponent) (coL : RecurrencesAndSeparation.CoefficientTranslationLinearity) (nf : LocalLevelBound.St_nf) (inj : LocalLevelBound.St_inj)
    (v : Pl k) (m : ℕ) h φ₀ h₀ (c₀ : k) (ϖ : (v.adicCompletion k)ˣ) (hU : IsUnramifiedCharacterOff c₀ {v}ᶜ) (hϖ : Unif v ϖ) (φ' : G k (m + 1) → ℂ) (M : (Ad k)ˣ)
    (cl : InCuspidalClass ⟨m + 1, h, φ₀, h₀⟩ φ') (l : Lev {v} M φ') : ∃ Φ ∈ spn {v} φ', Φ ≠ 0 ∧ IsWhittakerNormalForm v ϖ c₀ Φ := by
  have ne : φ' ≠ 0 := by obtain ⟨hc, -⟩ := cl; exact hc.ne
  have h1 : ¬ ∀ y x, gv v y = 1 → co c₀ 0 φ' (y * up m.le_succ (finitePlaceEmbedding v x)) = 0 := fun hh =>
    ne (inj k v m c₀ h φ₀ h₀ φ' hU.1 cl φ' (self_mem_translateSpan₃ _ _) hh)
  push Not at h1
  obtain ⟨y, x, hy, hx⟩ := h1
  have ez : up m.le_succ (finitePlaceEmbedding v x : G k m) = finitePlaceEmbedding v (up m.le_succ x) := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.adelicBlockEmbed_localEmbed B.cmp v x
  rw [ez] at hx
  obtain ⟨t', t0, t1, ht⟩ := lev_R B.bas hϖ (up m.le_succ x) (M.isUnit.map (pv v)).ne_zero
  obtain ⟨M', hM'⟩ := lev_ex modv levj v (m + 1) t0 t1.le
  obtain ⟨ν, sν, hν⟩ := nf k v m c₀ M' ϖ hU hϖ
  have hΘ : (fun g => φ' (g * finitePlaceEmbedding v (up m.le_succ x))) ∈ spn {v} φ' := translate_mem_translateSpan₃ (self_mem_translateSpan₃ _ _) (GeneralLinearForms.Proofs₂.GammaRecurrenceRelation.localEmbedding_supported_singleton B.cmp v _)
  have gΘ := Good_of_mem_spn clsp cl hΘ
  obtain ⟨a, b⟩ := hν _ gΘ.1 (InvQ_of_Good gΘ) ((hM' _).2 (ht φ' ((levj k v (m + 1) M φ').1 l)))
  refine ⟨_, act_mem_translateSpan₂ hΘ sν, fun h0 => hx ?_, a⟩
  have := b y hy
  rw [h0, co_zero coL, (B.co1 k (m + 1) c₀).rt 0 φ'] at this
  exact this.symm

end GeneralLinearForms.Proofs₂.LocalLevelBoundSimpleVector
