import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.TraceFormula.TwistedTraceFormula.TwistedConjugation
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.Normaliser
import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.IwahoriSubgroup.EisensteinCosets

open NumberField RamanujanSelberg Matrix MeasureTheory Topology Polynomial
open scoped Classical ENNReal NNReal

noncomputable section
namespace GeneralLinearForms.TwistedTrace.TwistedConjugation₄
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.JacquetLanglandsSteinberg GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0)
open GeneralLinearForms.NoTransfers (nrm Cyc MatrixHilbertNinety)
open Module (finrank)

section
variable (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] {m : ℕ}
theorem cnt : Countable (GL (Fin m) k) :=
  have := (reduction_theory_quotient_measure k m m).1
  Function.Surjective.countable (f := (Subtype.val : {γ : GL (Fin m) k // IsUnipotentFromRow m γ} → _)) fun γ => ⟨⟨γ, fun a _ h => absurd a.2 (by omega)⟩, rfl⟩
theorem exists_band_lintegral_eq (hm : 0 < m) (R : ℝ) (hR : 0 < R) : ∃ (j : GL (Fin m) k × Multiplicative ℤ →* G k m) (D : Set (G k m)),
    (∀ l, j l = rat l.1 * realScalarOfLogDet k m (R * l.2.toAdd)) ∧ Exact j D ∧ ∀ F : G k m → ℝ≥0∞, Measurable F → (∀ γ t g, F (rat γ * realScalarOfLogDet k m t * g) = F g) →
      ∫⁻ g in D, F g ∂Measure.haar = ENNReal.ofReal R * ∫⁻ g, F g ∂mu0 k m := by
  obtain ⟨lz, az, -, mz⟩ := (s_nu k (iwahori_eisenstein_cosets k) m hm ∅).zz
  obtain ⟨-, -, -, D, mD, eD, uD⟩ := reduction_theory_quotient_measure k m m
  obtain ⟨cl, al, rl⟩ := (reduction_theory_aux_two k m).lnd
  have q : ∀ γ : GL (Fin m) k, IsUnipotentFromRow m γ := fun γ a _ h => absurd a.2 (by omega)
  have mI : MeasurableSet (lnd ⁻¹' Set.Ico (0 : ℝ) R : Set (G k m)) := cl.measurable measurableSet_Ico
  have z0 : realScalarOfLogDet k m 0 = 1 := by simpa using az 0 0
  refine ⟨.mk' (fun l => rat l.1 * realScalarOfLogDet k m (R * l.2.toAdd)) fun p r => ?_, lnd ⁻¹' Set.Ico (0 : ℝ) R ∩ D, fun _ => rfl, ⟨mI.inter mD, fun g => ?_⟩, fun F mF hF => ?_⟩
  · simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, Int.cast_add, mul_add, az, map_mul]
    exact (Commute.mul_mul_mul_comm (mz _ _).symm _ _)
  · obtain ⟨a, ha, ua⟩ := existsUnique_add_zsmul_mem_Ico hR (lnd g) 0
    obtain ⟨γ, hγ, uγ⟩ := uD (realScalarOfLogDet k m (R * a) * g)
    refine ⟨(γ.1, .ofAdd a), ?_, fun ⟨δ, b⟩ h => ?_⟩
    · simpa [al, rl, lz, mul_assoc, add_comm, mul_comm R] using And.intro ha hγ
    · obtain rfl := ua b.toAdd (by simpa [al, rl, lz, add_comm, mul_comm R] using h.1)
      rw [← uγ ⟨δ, q δ⟩ (by simpa [mul_assoc] using h.2)]; rfl
  have z := (((slice_measure_integration k m hm).2 F mF fun γ g _ => by simpa [z0] using hF γ 0 g).1 fun x g => by
    simpa [realScalarOfLogDet, hm.ne'] using hF 1 (m * x) g).1 (Set.indicator (Set.Ico 0 R) 1) (measurable_const.indicator measurableSet_Ico)
  rw [lintegral_indicator_one measurableSet_Ico, Real.volume_Ico, sub_zero] at z
  rw [← z, ← Measure.restrict_restrict mI, ← eD, ← lintegral_indicator mI]
  refine lintegral_congr fun g => ?_
  by_cases h : lnd g ∈ Set.Ico 0 R
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (by exact h), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (by exact h), mul_zero]
end

variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (X : CyclicTwistData k K) {m : ℕ}
theorem e_rat (γ : GL (Fin m) k) : mp X.ι (rat γ) = rat (mp (algebraMap k K) γ) := Units.ext (Matrix.ext fun _ _ => X.alg _)
theorem s_rat (δ : GL (Fin m) K) : mp X.s (rat δ) = rat (mp (X.σ : K →+* K) δ) := Units.ext (Matrix.ext fun _ _ => X.cmp.1 _)
theorem s_e (x : G k m) : mp X.s (mp X.ι x) = mp X.ι x := Units.ext (Matrix.ext fun _ _ => (X.fix.1 _).2 ⟨_, rfl⟩)
theorem σ_A (γ : GL (Fin m) k) : mp (X.σ : K →+* K) (mp (algebraMap k K) γ) = mp (algebraMap k K) γ :=
  Units.ext (Matrix.ext fun _ _ => X.σ.commutes _)
theorem embedding_realCentral_eq_finrank_mul (t : ℝ) : mp X.ι (realScalarOfLogDet k m t) = realScalarOfLogDet K m (finrank k K * t) := by
  rw [realScalarOfLogDet, realScalarOfLogDet, mul_div_assoc, ← X.scal]
  refine Units.ext (Matrix.ext fun a b => ?_)
  show X.ι (diagonal _ a b) = diagonal _ a b
  by_cases h : a = b
  · subst h; simp [Ext.ιu]
  · simp [h]
theorem twist_fixes_realCentral (t : ℝ) : mp X.s (realScalarOfLogDet K m t) = realScalarOfLogDet K m t := by
  have := s_e X (realScalarOfLogDet k m (t / finrank k K))
  rwa [embedding_realCentral_eq_finrank_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 (X.cyc 0).1.1.ne')] at this
theorem σ_fix (δ : GL (Fin m) K) (h : mp (X.σ : K →+* K) δ = δ) : ∃ γ, mp (algebraMap k K) γ = δ := by
  have := X.gal
  refine fixed _ (algebraMap k K).injective _ (fun x hx => ?_) δ h
  refine IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed x).2 fun ρ => ?_)
  exact Subgroup.zpowers_le.2 (show X.σ ∈ MulAction.stabilizer _ x from hx) (X.gen ρ)
theorem N_tw (g δ : GL (Fin m) K) : nrm (mp (X.σ : K →+* K)) (g⁻¹ * δ * mp (X.σ : K →+* K) g) (finrank k K) = g⁻¹ * nrm (mp (X.σ : K →+* K)) δ (finrank k K) * g := by
  rw [nrm_tw, iter _ (X.cyc 0).1.2.1]
theorem N_rat (δ : GL (Fin m) K) (n) : nrm (mp X.s) (rat δ) n = rat (nrm (mp (X.σ : K →+* K)) δ n) :=
  (nrm_map rat (fun x => (s_rat X x).symm) δ n).symm
theorem irr_iff (γ : GL (Fin m) k) : Irr K γ ↔ Irreducible (mp (algebraMap k K) γ).val.charpoly := by
  rw [Irr, ← charpoly_map]; rfl
theorem conj_iff {Γ : Type} [Group Γ] {x y : Γ} (g : Γ) (h : g⁻¹ * x * g = y) : IsConj x y := isConj_iff.2 ⟨g⁻¹, by simpa using h⟩

theorem exists_comp (C : St_comp) (δ : GL (Fin m) K) (h : Irreducible (nrm (mp (X.σ : K →+* K)) δ (finrank k K)).val.charpoly) :
    ∃ (γ : GL (Fin m) k) (g : GL (Fin m) K), Comp γ.val ∧ Irr K γ ∧ Commute (g⁻¹ * δ * mp (X.σ : K →+* K) g) (mp (algebraMap k K) γ) ∧
      nrm (mp (X.σ : K →+* K)) (g⁻¹ * δ * mp (X.σ : K →+* K) g) (finrank k K) = mp (algebraMap k K) γ := by
  obtain ⟨g, hg⟩ := C.conjugation₂ K m _ h
  rw [charpoly_eq_of_isConj (conj_iff g rfl)] at h
  rw [← N_tw] at hg h
  have e := nrm_succ (mp (X.σ : K →+* K)) (g⁻¹ * δ * mp (X.σ : K →+* K) g) (finrank k K)
  rw [iter _ (X.cyc 0).1.2.1] at e
  have f := comp_eq C (comp_map (X.σ : K →+* K) hg) hg (isConj_iff.2 ⟨_, mul_inv_eq_of_eq_mul e⟩)
  obtain ⟨γ, hγ⟩ := σ_fix X _ f
  rw [f] at e
  rw [← hγ] at hg h
  exact ⟨γ, g, comp_of_map _ (algebraMap k K).injective hg, (irr_iff γ).2 h, hγ ▸ e, hγ.symm⟩

theorem stab (C : St_comp) {γ : GL (Fin m) k} {δ : GL (Fin m) K} (c : Comp γ.val) (h : Commute δ (mp (algebraMap k K) γ))
    (n : nrm (mp (X.σ : K →+* K)) δ (finrank k K) = mp (algebraMap k K) γ) (g : GL (Fin m) K) :
    g⁻¹ * δ * mp (X.σ : K →+* K) g = δ ↔ ∃ x, x⁻¹ * γ * x = γ ∧ mp (algebraMap k K) x = g := by
  have cm : ∀ {Γ : Type} [Group Γ] {x y : Γ}, x⁻¹ * y * x = y ↔ Commute x y := by
    intro Γ _ x y
    rw [mul_assoc, inv_mul_eq_iff_eq_mul]; exact eq_comm
  constructor
  · intro e
    have f := N_tw X g δ
    rw [e, n] at f
    have := cm.2 (commute_of_commute_comp C (comp_map _ c) _ _ (cm.1 f.symm) h)
    obtain ⟨x, rfl⟩ := σ_fix X g (mul_left_cancel (e.trans this.symm))
    exact ⟨x, map_inj _ (algebraMap k K).injective (by simpa using f.symm), rfl⟩
  · rintro ⟨x, e, rfl⟩
    rw [σ_A]
    exact cm.2 (commute_of_commute_comp C (comp_map _ c) _ _ ((cm.1 e).map _) h)

end GeneralLinearForms.TwistedTrace.TwistedConjugation₄
