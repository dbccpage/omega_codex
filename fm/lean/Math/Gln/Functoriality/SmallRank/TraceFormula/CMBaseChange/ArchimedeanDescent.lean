import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.BanachComplexification
import Gln.Functoriality.SmallRank.Assembly.SimpleTraceFormula.BaseChangeIdentity
import Gln.Functoriality.SmallRank.TraceFormula.CMBaseChange.ArchimedeanStatements
section
open scoped NumberField Topology ContDiff ENNReal Classical ComplexConjugate
open MeasureTheory Topology Matrix NumberField
open scoped Matrix.Norms.Operator
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R.BanachComplexificationDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison
section
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (n : ℕ) (wI : RP F ≃ CP L) [IsEmpty (CP F)] [IsEmpty (RP L)]
def BaseGroupToRealMatrices : ArchimedeanGL₄ F n →* RealMatrixProduct₂ (RP F) n where
  toFun g w := (g.1 w).val
  map_one' := rfl
  map_mul' _ _ := rfl
def ExtensionGroupToComplexMatrices : ArchimedeanGL₄ L n →* ComplexMatrixProduct (RP F) n where
  toFun y w := (y.2 (wI w)).val
  map_one' := rfl
  map_mul' _ _ := rfl
def eF : ArchimedeanGL₄ F n ≃ₜ (RP F → GL (Fin n) ℝ) := Homeomorph.prodUnique _ _
def eL : ArchimedeanGL₄ L n ≃ₜ (RP F → GL (Fin n) ℂ) where
  toFun y w := y.2 (wI w)
  invFun z := (fun w => isEmptyElim w, fun x => z (wI.symm x))
  left_inv y := Prod.ext (Subsingleton.elim _ _) (funext fun x => by simp)
  right_inv z := funext fun w => by simp
  continuous_toFun := continuous_pi fun w => (continuous_apply _).comp continuous_snd
  continuous_invFun := (continuous_pi fun w => isEmptyElim w).prodMk (continuous_pi fun x => continuous_apply _)
theorem oeR : IsOpenEmbedding (Units.val : GL (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := Units.isOpenEmbedding_val
theorem oeC : IsOpenEmbedding (Units.val : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) := Units.isOpenEmbedding_val
theorem oPF : IsOpenEmbedding (BaseGroupToRealMatrices (F := F) n) :=
  (IsOpenEmbedding.piMap fun _ : RP F => oeR n).comp (eF (F := F) n).isOpenEmbedding
theorem oPL : IsOpenEmbedding (ExtensionGroupToComplexMatrices (L := L) n wI) :=
  (IsOpenEmbedding.piMap fun _ : RP F => oeC n).comp (eL (L := L) n wI).isOpenEmbedding
theorem complexification_conj_apply_entry (y : ComplexMatrixProduct (RP F) n) (w i k) : (((XX (RP F) n).c ((XX (RP F) n).re y) - (XX (RP F) n).I *
    (XX (RP F) n).c ((XX (RP F) n).im y)) w) i k = conj (y w i k) := by
  simp only [XX, LinearMap.coe_toContinuousLinearMap', cL, reL, imL, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
    Pi.mul_apply, Matrix.sub_apply, smul_mul_assoc, one_mul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  apply Complex.ext <;> simp
theorem iF : IsUnitGroupRealisation (XX (RP F) n) (jR n wI) (θR L n) (BaseGroupToRealMatrices n) (ExtensionGroupToComplexMatrices n wI) where
  oP := oPF n
  oP' := oPL n wI
  uP a h := by
    have h' := Pi.isUnit_iff.1 h
    exact ⟨(fun w => (h' w).unit, fun w => isEmptyElim w), funext fun w => (h' w).unit_spec⟩
  uP' a h := by
    have h' := Pi.isUnit_iff.1 h
    refine ⟨(fun w => isEmptyElim w, fun x => (h' (wI.symm x)).unit), funext fun w => ?_⟩
    simp [ExtensionGroupToComplexMatrices]
  jP g := by
    funext w
    simp only [ExtensionGroupToComplexMatrices, jR, BaseGroupToRealMatrices]
    ext i k
    simp [XX, cL]
  θP y := by
    funext w
    ext i k
    rw [complexification_conj_apply_entry]
    rfl
variable {n} {wI}
theorem cm_charpoly_separable_of_regular (hn : 0 < n) {γ : ArchimedeanGL₄ F n} (hγ : IsRegularSemisimpleAtRealPlaces γ) (x : CP L) : ((jR n wI γ).2 x).val.charpoly.Separable := by
  have e : ((jR n wI γ).2 x).val = (γ.1 (wI.symm x)).val.map Complex.ofRealHom := rfl
  rw [e, Matrix.charpoly_map]
  exact (hγ _).map
theorem apL (hn : 0 < n) {γ : ArchimedeanGL₄ F n} (hγ : IsRegularSemisimpleAtRealPlaces γ) : IsTwistedConjProperMod (ElementCentralizer (jR n wI γ)).subtype id (jR n wI γ) ∧
    ∀ a ∈ ElementCentralizer (jR n wI γ), ∀ b ∈ ElementCentralizer (jR n wI γ), a * b = b * a :=
  have h := (AP_holds L n hn).2.1 (jR n wI γ) (fun w => isEmptyElim w) (cm_charpoly_separable_of_regular hn hγ)
  ⟨h.1, h.2.1⟩
theorem apF (hn : 0 < n) {γ : ArchimedeanGL₄ F n} (hγ : IsRegularSemisimpleAtRealPlaces γ) : (∀ a ∈ ElementCentralizer γ, ∀ b ∈ ElementCentralizer γ, a * b = b * a) ∧
    ∀ g' : ArchimedeanGL₄ F n, (∀ w, (g'.1 w).val.charpoly = (γ.1 w).val.charpoly) → IsConj γ g' :=
  have h := (AP_holds F n hn).2.1 γ hγ (fun w => isEmptyElim w)
  ⟨h.2.1, fun g' e => h.2.2 g' e fun w => isEmptyElim w⟩
theorem cmL (hn : 0 < n) (γ : ArchimedeanGL₄ F n) (hγ : IsRegularSemisimpleAtRealPlaces γ) (a b : ArchimedeanGL₄ L n) (ha : Commute a (jR n wI γ))
    (hb : Commute b (jR n wI γ)) : Commute a b :=
  (apL (wI := wI) hn hγ).2 a (Subgroup.mem_centralizer_singleton_iff.2 ha.eq) b
    (Subgroup.mem_centralizer_singleton_iff.2 hb.eq)
theorem cmF (hn : 0 < n) (γ : ArchimedeanGL₄ F n) (hγ : IsRegularSemisimpleAtRealPlaces γ) (a b : ArchimedeanGL₄ F n) (ha : Commute a γ) (hb : Commute b γ) : Commute a b :=
  (apF hn hγ).1 a (Subgroup.mem_centralizer_singleton_iff.2 ha.eq) b (Subgroup.mem_centralizer_singleton_iff.2 hb.eq)
theorem cjF (hn : 0 < n) (γ : ArchimedeanGL₄ F n) (hγ : IsRegularSemisimpleAtRealPlaces γ) (t : ArchimedeanGL₄ L n) (γ' : ArchimedeanGL₄ F n) (h : t⁻¹ * jR n wI γ * t = jR n wI γ') :
    ∃ c, γ' = c⁻¹ * γ * c := by
  have e : ∀ w, (γ'.1 w).val.charpoly = (γ.1 w).val.charpoly := fun w =>
    BaseChangeTraceIdentity₂.charpoly_eq_of_conj_map Complex.ofRealHom (t.2 (wI w)) (γ.1 w) (γ'.1 w) (by
      have := congrArg (fun z : ArchimedeanGL₄ L n => z.2 (wI w)) h
      simpa [jR] using this)
  obtain ⟨c, hc⟩ := isConj_iff.1 ((apF hn hγ).2 γ' e)
  exact ⟨c⁻¹, by rw [← hc, inv_inv]⟩
theorem cm_hilbert90_archimedean (s : ArchimedeanGL₄ L n) (hs : θR L n s * s = 1) :
    ∃ k, (θR L n k)⁻¹ * k = s ∧ ∀ t, Commute t s → Commute t k := by
  choose l hl using fun x : CP L => hilbert90_exists_isUnit_smul_one_add_conj_smul (s.2 x).val
  let k : ArchimedeanGL₄ L n := (fun w => isEmptyElim w, fun x => (hl x).unit)
  have kv : ∀ x, (k.2 x).val = l x • (1 : Matrix _ _ ℂ) + conj (l x) • (s.2 x).val := fun x => (hl x).unit_spec
  have key : ∀ x, (((θR L n) k).2 x).val * (s.2 x).val = (k.2 x).val := fun x => by
    have e1 : (((θR L n) k).2 x).val = ((k.2 x).val).map (starRingEnd ℂ) := rfl
    have e2 : (((θR L n) s).2 x).val * (s.2 x).val = 1 := by
      have := congrArg (fun z : ArchimedeanGL₄ L n => (z.2 x).val) hs
      simpa using this
    have e3 : (((θR L n) s).2 x).val = ((s.2 x).val).map (starRingEnd ℂ) := rfl
    have e4 : ((k.2 x).val).map (starRingEnd ℂ) = conj (l x) • (1 : Matrix _ _ ℂ) + l x • ((s.2 x).val).map (starRingEnd ℂ) := by
      rw [kv]
      ext i m
      by_cases h : i = m <;> simp [Matrix.one_apply, h]
    rw [e1, e4, add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, ← e3, e2, kv, add_comm]
  refine ⟨k, ?_, fun t ht => ?_⟩
  · have : k = θR L n k * s := Prod.ext (Subsingleton.elim _ _) (funext fun x => Units.ext (key x).symm)
    nth_rw 2 [this]
    group
  · refine Prod.ext (Subsingleton.elim _ _) (funext fun x => Units.ext ?_)
    have h1 : (t.2 x).val * (s.2 x).val = (s.2 x).val * (t.2 x).val := by
      have := congrArg (fun z : ArchimedeanGL₄ L n => (z.2 x).val) ht.eq
      simpa using this
    show (t.2 x).val * (k.2 x).val = (k.2 x).val * (t.2 x).val
    rw [kv, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, h1, mul_one, one_mul]
end
end UnitaryWhittaker.R.BanachComplexificationDescent
end
end
section
open scoped NumberField Topology ContDiff ENNReal Classical ComplexConjugate
open MeasureTheory Topology Matrix NumberField
open scoped Matrix.Norms.Operator
open AutomorphicRepresentationsGL (RP CP)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.R
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison BanachComplexificationDescent
theorem desc : CMDescentAtOne := by
  intro F L _ _ _ _ _ _ _ _ σ m n wI hm hf ho hn hw
  subst hm
  have e1 : IsEmpty (CP F) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 w.2 (IsTotallyReal.isReal w.1)⟩
  have e2 : IsEmpty (RP L) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  have I := iF (F := F) (L := L) n wI
  have W : Tw (jR n wI) (θR L n) IsRegularSemisimpleAtRealPlaces := I.tw (cmL hn) (fun γ hγ => (apL hn hγ).1) cm_hilbert90_archimedean
  refine ⟨W.tp, ?_⟩
  obtain ⟨U, hU, h⟩ := I.desc W (cmF hn) (cjF hn) (mI F n) (mI L n)
  refine ⟨U, hU, fun f hf hs => ?_⟩
  obtain ⟨-, Φ, cΦ, e⟩ := hf
  let lin : RealMatrixProduct₂ (RP F) n →ₗ[ℝ] (RP F → Fin n → Fin n → ℝ) × (CP F → Fin n → Fin n → ℂ) :=
    { toFun := fun a => (fun w i k => a w i k, 0)
      map_add' := fun a b => by ext <;> simp
      map_smul' := fun r a => by ext <;> simp }
  let lin' : (RP L → Fin n → Fin n → ℝ) × (CP L → Fin n → Fin n → ℂ) →ₗ[ℝ] ComplexMatrixProduct (RP F) n :=
    { toFun := fun p w => Matrix.of (p.2 (wI w))
      map_add' := fun a b => by ext; simp
      map_smul' := fun r a => by ext; simp }
  have eft : ∀ g, Φ (lin.toContinuousLinearMap (BaseGroupToRealMatrices n g)) = f g := fun g => by
    rw [e g]
    congr 1
    exact Prod.ext rfl (Subsingleton.elim _ _)
  obtain ⟨q, cq, sq, om⟩ := h (Φ ∘ lin.toContinuousLinearMap) (cΦ.comp (ContinuousLinearMap.contDiff _))
    (fun g hg => hs (subset_tsupport _ (by rw [Function.mem_support, ← eft]; exact hg)))
  refine ⟨q ∘ ExtensionGroupToComplexMatrices n wI, ⟨sq, q ∘ lin'.toContinuousLinearMap, cq.comp (ContinuousLinearMap.contDiff _), fun y => rfl⟩, ?_⟩
  have : (Φ ∘ lin.toContinuousLinearMap) ∘ BaseGroupToRealMatrices n = f := funext eft
  rw [this] at om
  exact om
end UnitaryWhittaker.R
end
end
