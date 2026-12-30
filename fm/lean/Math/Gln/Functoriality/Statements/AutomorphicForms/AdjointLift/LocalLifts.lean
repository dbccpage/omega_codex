import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.FiniteFactors
import Gln.Functoriality.Statements.Assembly.LocalLanglands.TransposeInverse
open NumberField Complex Filter
open scoped Classical Quaternion
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory
namespace LocalAdjointLifts
open AutomorphicRepresentationsGL (restrictRealParameterToComplex RP CP plE)
open CharactersWithLocalConditions (Fld)
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ Cls trR trC InC InJ)
open ArchimedeanWeilGroup.WeilGroupStructure
open ArchimedeanLanglandsParameter (W complexQuasiCharacter)
open SymmetricPowerDeduction.Loc (tenP dualP)
open WeilDeligneTheory (locR ptV)
open AdmissibleField.In (atEm cjC tenC)
open AutomorphicRepComparison (InfPar FamPar AutomorphicHypotheses)
open WeilDeligneDictionary (FinPar ptOf)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (IsAdjointWeilDeligne IsSymSquareWeilDeligne IsAdjointRepresentation)
open LocalCorrespondence (lf)
open InfinitePlace (mk)
open FiniteLocalFactors
variable {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
def oneF (k : Fld) [NumberField k] : TotallyRealAndCMFunctoriality.Fam k :=
  ⟨fun v => {((WeilDeligneTheory.locOf (ptV k v)).one, 0)}, fun _ => {(locR.one, 0)}, fun _ => {(0, 0)}⟩
theorem one_tensorParameter₂ {l : SymmetricPowerDeduction.Loc} (L : l.Laws) (X : l.Par) : tenP {(l.one, 0)} X = X := by
  unfold tenP
  simp only [Multiset.singleton_bind, L.oneTensor, Multiset.map_singleton, zero_add]
  refine (Multiset.bind_congr (g := fun b => {b}) fun b _ => rfl).trans ?_
  exact (Multiset.bind_singleton _ id).trans (Multiset.map_id _)
theorem tensorParameter_one₂ {l : SymmetricPowerDeduction.Loc} (L : l.Laws) (X : l.Par) : tenP X {(l.one, 0)} = X :=
  (L.tensorComm₂ _ _).trans (one_tensorParameter₂ L X)
theorem tenC_singleton_zero_left (X : ComplexParameter₄) : tenC {(0, 0)} X = X := by
  unfold tenC
  simp only [Multiset.singleton_bind]
  exact (Multiset.map_congr rfl fun a _ => by simp).trans (Multiset.map_id _)
theorem isOne_eq {o : TotallyRealAndCMFunctoriality.Fam k} (h : IsOne o) : o = oneF k := by
  have e := h (oneF k)
  have h1 : o.fin = (oneF k).fin := funext fun v =>
    (one_tensorParameter₂ (LocalCorrespondence.PairEpsilonFactors.laws _) _).symm.trans (congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.fin e) v)
  have h2 : o.re = (oneF k).re := funext fun v =>
    (one_tensorParameter₂ WeilDeligneTheory.laws_real _).symm.trans (congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.re e) v)
  have h3 : o.co = (oneF k).co := funext fun v =>
    (tenC_singleton_zero_left _).symm.trans (congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.co e) v)
  obtain ⟨f, r, c⟩ := o
  dsimp only at h1 h2 h3
  subst h1 h2 h3
  rfl
theorem realTrace_one (x : (Quaternion ℝ)ˣ) : trR {(locR.one, 0)} x = 1 := by
  have := ArchimedeanWeilGroup.wAll.w5.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1 0 x
  have e : ArchimedeanWeilGroup.artinRealParameter₂ 1 0 = {(locR.one, 0)} := rfl
  rw [e] at this
  rw [this]
  split_ifs <;> simp
theorem complexTrace_one (x : (Quaternion ℝ)ˣ) : trC {(0, 0)} x = 1 := by
  simp [trC, complexQuasiCharacter]
theorem at_add (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (t : k →+* ℂ) : atEm (addFamily φ ψ) t = atEm φ t + atEm ψ t := by
  unfold atEm
  split_ifs
  · simp [addFamily, restrictRealParameterToComplex, Multiset.add_bind]
  · rfl
  · simp [addFamily, cjC]
theorem at_one {t : k →+* ℂ} (h : ¬ (mk t).IsReal) : atEm (oneF k) t = {(0, 0)} := by
  unfold atEm
  split_ifs <;> simp [oneF, cjC]
theorem complexCharacter_neg_weight (l : ℤ) (u : ℂ) {z : ℂ} (hz : z ≠ 0) : complexQuasiCharacter (-l) u z = complexQuasiCharacter l u ((starRingEnd ℂ) z) := by
  have n0 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by simpa using hz
  have e : (starRingEnd ℂ) z / (‖z‖ : ℂ) = (z / ‖z‖)⁻¹ := by
    have : z * (starRingEnd ℂ) z = (‖z‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    field_simp
    linear_combination (1 : ℂ) * this
  unfold complexQuasiCharacter
  rw [RCLike.norm_conj, e, inv_zpow, zpow_neg]
theorem complexTrace_conjParameter (X : ComplexParameter₄) {x y : (Quaternion ℝ)ˣ} {z : ℂ} (h : x.val = z) (h' : y.val = (((starRingEnd ℂ) z : ℂ) : ℍ)) :
    trC (cjC X) x = trC X y := by
  have z0 := val_ne h
  have e1 : (⟨x.val.re, x.val.imI⟩ : ℂ) = z := by rw [h]; apply Complex.ext <;> simp
  have e2 : (⟨y.val.re, y.val.imI⟩ : ℂ) = (starRingEnd ℂ) z := by rw [h']; apply Complex.ext <;> simp
  unfold trC cjC
  rw [Multiset.map_map, e1, e2]
  congr 1
  exact Multiset.map_congr rfl fun a _ => complexCharacter_neg_weight _ _ z0
theorem exists_conj_complexTrace_conjParameter (x : (Quaternion ℝ)ˣ) (h : InC x) : ∃ (y : (Quaternion ℝ)ˣ), InC y ∧
    (∀ X : ComplexParameter₄, trC (cjC X) x = trC X y) ∧ ∀ X : ComplexParameter₄, trC (cjC X) (x * x) = trC X (y * y) := by
  obtain ⟨z, e⟩ := (inC_iff_exists_eq_coe x).1 h
  have z0 := val_ne e
  have c0 : (((starRingEnd ℂ) z : ℂ) : ℍ) ≠ 0 := by
    intro q
    have r : ((((starRingEnd ℂ) z : ℂ) : ℍ)).re = 0 := by rw [q]; rfl
    have i : ((((starRingEnd ℂ) z : ℂ) : ℍ)).imI = 0 := by rw [q]; rfl
    simp at r i
    exact z0 (Complex.ext r i)
  have ev : (Units.mk0 _ c0).val = (((starRingEnd ℂ) z : ℂ) : ℍ) := rfl
  refine ⟨Units.mk0 _ c0, (inC_iff_exists_eq_coe _).2 ⟨_, ev⟩, fun X => complexTrace_conjParameter X e ev, fun X => ?_⟩
  refine complexTrace_conjParameter (z := z * z) X ?_ ?_
  · rw [Units.val_mul, e, Quaternion.coeComplex_mul]
  · rw [Units.val_mul, ev, ← Quaternion.coeComplex_mul, map_mul]
theorem fin_adj (hF : AdF) (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) {n l : ℕ} (n0 : 0 < n) (V : LocalCorrespondence.WD (lf v) n) (U : LocalCorrespondence.WD (lf v) l)
    (φ ψ : WeilDeligneTheory.Par (ptOf σ v)) (F : FinPar σ v V φ)
    (e : tenP φ (dualP φ) = ψ + {((WeilDeligneTheory.locOf (ptOf σ v)).one, 0)}) (I : IsAdjointWeilDeligne V U) : FinPar σ v U ψ := by
  intro M h E
  have a := F M h E
  have b := (hF (lf v) M n V n0).2 l U I {((WeilDeligneTheory.locOf M.pt).one, 0)} fun X => tensorParameter_one₂ (LocalCorrespondence.PairEpsilonFactors.laws _) X
  obtain ⟨pt, c, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  subst a
  exact add_right_cancel (G := Multiset (_ × ℝ)) (b.trans e)
theorem fin_sq (hF : SqF) (σ : k ≃+* K) (v : RamanujanSelberg.Pl K) (V : LocalCorrespondence.WD (lf v) 3) (U : LocalCorrespondence.WD (lf v) 6)
    (φ ψ : WeilDeligneTheory.Par (ptOf σ v)) (F : FinPar σ v V φ) (e : CyclicBaseChange.A.IsSym2F (ptOf σ v) φ ψ) (I : IsSymSquareWeilDeligne V U) : FinPar σ v U ψ := by
  intro M h E
  have a := F M h E
  have b := (hF (lf v) M V).2 U
  obtain ⟨pt, c, tp, i, al, id, θ, eq, dg, q, sm⟩ := M
  cases h
  subst a
  exact b ψ I e
theorem inf_adj (hA : AdA) {F : Type} [Field F] (τ : F →+* ℂ) (t : k →+* ℂ) (hr : ComplexEmbedding.IsReal τ ↔ (mk t).IsReal)
    (φ ψ : TotallyRealAndCMFunctoriality.Fam k) {n l : ℕ} (n0 : 0 < n) (a : Representation ℂ (W τ) (Fin n → ℂ)) (R : Representation ℂ (W τ) (Fin l → ℂ))
    (h : InfPar t a φ) (e : tenF φ (dualF φ) = addFamily ψ (oneF k)) (I : IsAdjointRepresentation a R) : InfPar t R ψ := by
  have w := ArchimedeanWeilGroup.wAll.w4a
  have w5 := ArchimedeanWeilGroup.wAll.w5
  have tr : ∀ c c', Cls a c → (∀ x ∈ W τ, c x * c x⁻¹ - 1 = c' x) → Cls R c' := fun c c' hc hx =>
    (w F τ _ R _ ((hA F τ n a n0).2 l R c I hc)).1 c' hx
  refine ⟨fun g => tr _ _ (h.1 g) fun x hx => ?_, fun g => tr _ _ (h.2 g) fun x hx => ?_⟩
  · have q : tenP (l := locR) (φ.re ⟨_, g⟩) (dualP (l := locR) (φ.re ⟨_, g⟩)) = ψ.re ⟨_, g⟩ + ({(locR.one, 0)} : RealParameter₃) :=
      congrFun (congrArg TotallyRealAndCMFunctoriality.Fam.re e) _
    have q' := congrArg (trR · x) q
    beta_reduce at q'
    have A := (w5.1 _ _ x (cases τ ⟨x, hx⟩)).trans (congrArg (trR (φ.re ⟨_, g⟩) x * ·) (realTrace_dualParameter (φ.re ⟨_, g⟩) x))
    have B := (congrFun (w5.2.2.2.2.1 (ψ.re ⟨_, g⟩) {(locR.one, 0)}) x).trans (congrArg (trR (ψ.re ⟨_, g⟩) x + ·) (realTrace_one x))
    rw [A.symm.trans (q'.trans B)]; ring
  · have c := inC_of_not_isRealEmbedding (τ := τ) (fun r => g (hr.1 r)) ⟨x, hx⟩
    have q' := congrArg (trC · x) ((RealGammaFactors.atEm_tenF φ (dualF φ) t).symm.trans ((congrArg (atEm · t) e).trans (at_add ψ (oneF k) t)))
    beta_reduce at q'
    have A : trC (tenC (atEm φ t) (atEm (dualF φ) t)) x = trC (atEm φ t) x * trC (atEm φ t) x⁻¹ :=
      (w5.2.1 _ _ x c).trans (congrArg (trC (atEm φ t) x * ·) (by rw [at_dual]; exact complexTrace_map_neg _ c))
    have B : trC (atEm ψ t + atEm (oneF k) t) x = trC (atEm ψ t) x + 1 :=
      (congrFun (w5.2.2.2.2.2.1 _ _) x).trans (congrArg (trC (atEm ψ t) x + ·) (by rw [at_one g]; exact complexTrace_one x))
    rw [A.symm.trans (q'.trans B)]; ring
theorem inf_sq (hQ : SqA) {F : Type} [Field F] (τ : F →+* ℂ) (t : k →+* ℂ) (hr : ComplexEmbedding.IsReal τ ↔ (mk t).IsReal)
    (φ ψ : TotallyRealAndCMFunctoriality.Fam k) (a : Representation ℂ (W τ) (Fin 3 → ℂ)) (R : Representation ℂ (W τ) (Fin 6 → ℂ))
    (h : InfPar t a φ) (S : SqI φ ψ) (I : ArchimedeanLanglandsParameter.IsSym 2 a R) : InfPar t R ψ := by
  have w := ArchimedeanWeilGroup.wAll.w4a
  have tr : ∀ c c', Cls a c → (∀ x ∈ W τ, (c x ^ 2 + c (x * x)) / 2 = c' x) → Cls R c' := fun c c' hc hx =>
    (w F τ _ R _ ((hQ F τ a).2 R c I hc)).1 c' hx
  refine ⟨fun g => tr _ _ (h.1 g) fun x hx => (S.2.1 _ x (cases τ ⟨x, hx⟩)).symm, fun g => tr _ _ (h.2 g) fun x hx => ?_⟩
  have c := inC_of_not_isRealEmbedding (τ := τ) (fun r => g (hr.1 r)) ⟨x, hx⟩
  unfold atEm
  rw [dif_neg g]
  split_ifs with q
  · exact (S.2.2 _ x c).symm
  · obtain ⟨y, cy, h1, h2⟩ := exists_conj_complexTrace_conjParameter x c
    rw [h1, h1, h2]
    exact (S.2.2 _ y cy).symm
end LocalAdjointLifts
end CompletedLFunctionTheory
end
