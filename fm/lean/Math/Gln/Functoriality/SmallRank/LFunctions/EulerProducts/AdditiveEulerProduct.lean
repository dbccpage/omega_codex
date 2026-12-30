import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.UnimodularQuotient
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.DecayStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.ArchimedeanQuotient
import Gln.Functoriality.SmallRank.MeasureTheory.QuotientMeasures.TorusPushforward
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.AdelicGroup
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.WhittakerCoefficients
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.L1
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open AdelicSymplecticBasics (Fv)
variable {K : Type} [Field K] [NumberField K] {j n : ℕ}
abbrev FiniteAdelicMatrixSpace (K : Type) [Field K] [NumberField K] (j n : ℕ) := Fin j → Fin n → FiniteAdeles₄ K
abbrev LocalMatrixSpace (K : Type) [Field K] [NumberField K] (j n : ℕ) (v : Pl K) := Fin j → Fin n → Fv K v
instance borelSpace_localMatrixSpace (v : Pl K) : BorelSpace (LocalMatrixSpace K j n v) := ⟨rfl⟩
instance : BorelSpace (FiniteAdelicMatrixSpace K j n) := Pi.borelSpace
instance : BorelSpace (Fin j → Fin n → ArchimedeanCompletionProduct K) := Pi.borelSpace
instance : BorelSpace (Fin j → AdelicRowVector K (Fin n)) := Pi.borelSpace
variable (j n) in
def eF (v : Pl K) : FiniteAdelicMatrixSpace K j n →+ LocalMatrixSpace K j n v where
  toFun x a b := ev v (x a b)
  map_zero' := by ext; simp
  map_add' x y := by ext; simp
variable (j n) in
def integralMatrixSubgroup₂ (v : Pl K) : AddSubgroup (LocalMatrixSpace K j n v) where
  carrier := {y | ∀ a b, ‖y a b‖ ≤ 1}
  add_mem' ha hb a b := SymplecticTransfer.norm_add_le_of_le_local (ha a b) (hb a b)
  zero_mem' a b := by simp
  neg_mem' ha a b := by simpa using ha a b
theorem mem_integralMatrixBox_iff {v : Pl K} {y : LocalMatrixSpace K j n v} : y ∈ integralMatrixSubgroup₂ j n v ↔ ∀ a b, ‖y a b‖ ≤ 1 := Iff.rfl
theorem coe_bF_eq_pi_unitBall (v : Pl K) : (integralMatrixSubgroup₂ j n v : Set (LocalMatrixSpace K j n v)) =
    Set.pi univ fun _ => Set.pi univ fun _ => {x : Fv K v | ‖x‖ ≤ 1} := by
  ext y; simp [mem_integralMatrixBox_iff]
theorem rdF : L1.IsRestrictedProduct (eF (K := K) j n) (integralMatrixSubgroup₂ j n) where
  ce v := continuous_pi fun a => continuous_pi fun b => (ev_cont v).comp ((continuous_apply b).comp (continuous_apply a))
  Bo v := by
    rw [coe_bF_eq_pi_unitBall]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_set_pi finite_univ fun _ _ => SymplecticTransfer.isOpen_int v
  Bc v := by
    rw [coe_bF_eq_pi_unitBall]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => SymplecticTransfer.isCompact_int v
  Ao S := by
    have e : {x : FiniteAdelicMatrixSpace K j n | ∀ v ∉ S, eF j n v x ∈ integralMatrixSubgroup₂ j n v} = ⋂ a, ⋂ b, (fun x : FiniteAdelicMatrixSpace K j n => x a b) ⁻¹' AfT S := by
      ext x; simp only [mem_iInter, mem_ofPred_eq, mem_preimage, AfT, mem_integralMatrixBox_iff]
      exact ⟨fun h a b v hv => h v hv a b, fun h v hv a b => h a b v hv⟩
    rw [e]
    exact isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b =>
      (isOpen_integralOutside₃ S).preimage ((continuous_apply b).comp (continuous_apply a))
  fin x := by
    refine (eventually_all.2 fun a => eventually_all.2 fun b => ?_)
    obtain ⟨T, hT⟩ := exists_mem_integralOutside (x a b)
    exact T.finite_toSet.eventually_cofinite_notMem.mono fun v hv => hT v hv
  ex S y := by
    refine ⟨fun a b => FiniteAdeles₄.mk' (fun v => if h : v ∈ S then y ⟨v, h⟩ a b else 0)
      (S.finite_toSet.eventually_cofinite_notMem.mono fun v hv => ?_), fun v => ?_, fun v hv a b => ?_⟩
    · rw [dif_neg (by simpa using hv)]; simp
    · funext a b; simp [eF, v.2]
    · simp [eF, hv]
theorem O_eq : {x : FiniteAdelicMatrixSpace K j n | ∀ v, eF j n v x ∈ integralMatrixSubgroup₂ j n v} =
    Set.pi univ fun _ => Set.pi univ fun _ => (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)) := by
  ext x
  simp only [mem_ofPred_eq, mem_integralMatrixBox_iff, Set.mem_pi, mem_univ, true_implies, SetLike.mem_coe, mem_integralFiniteAdeles]
  exact ⟨fun h a b v => h v a b, fun h v a b => h a b v⟩
variable (K j n) in
def μX : Measure (FiniteAdelicMatrixSpace K j n) := Measure.addHaarMeasure ⟨⟨{x | ∀ v, eF j n v x ∈ integralMatrixSubgroup₂ j n v}, by
  rw [O_eq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles₄⟩, by
  have : IsOpen {x : FiniteAdelicMatrixSpace K j n | ∀ v, eF j n v x ∈ integralMatrixSubgroup₂ j n v} := by
    rw [O_eq]
    exact isOpen_set_pi finite_univ fun _ _ => isOpen_set_pi finite_univ fun _ _ => isOpen_integralFiniteAdeles₄
  rw [this.interior_eq]
  exact ⟨0, fun v => by simp [(integralMatrixSubgroup₂ j n v).zero_mem]⟩⟩
instance : (μX K j n).IsAddHaarMeasure := by unfold μX; infer_instance
theorem μX_O : μX K j n {x | ∀ v, eF j n v x ∈ integralMatrixSubgroup₂ j n v} = 1 := Measure.addHaarMeasure_self
variable (j n) in
theorem νF_spec (v : Pl K) : (SymplecticTransfer.normalizedAddHaar (LocalMatrixSpace K j n v) {x | ∀ a b, ‖x a b‖ ≤ 1}).IsAddHaarMeasure ∧
    SymplecticTransfer.normalizedAddHaar (LocalMatrixSpace K j n v) {x | ∀ a b, ‖x a b‖ ≤ 1} (integralMatrixSubgroup₂ j n v) = 1 :=
  SymplecticTransfer.normalizedAddHaar_spec (rdF.Bc v) le_rfl (by
    show (interior (integralMatrixSubgroup₂ j n v : Set (LocalMatrixSpace K j n v))).Nonempty
    rw [(rdF.Bo v).interior_eq]; exact ⟨0, (integralMatrixSubgroup₂ j n v).zero_mem⟩)
variable (K j n) in
def Θ : (Fin j → AdelicRowVector K (Fin n)) ≃ₜ+ (Fin j → Fin n → ArchimedeanCompletionProduct K) × FiniteAdelicMatrixSpace K j n where
  toFun x := (fun a b => (x a b).1, fun a b => (x a b).2)
  invFun p := fun a b => (p.1 a b, p.2 a b)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
theorem eulerA : EulerA := by
  intro K _ _ n j l lI hl hlI
  have := (Θ K j n).isAddHaarMeasure_map l
  have : SigmaCompactSpace (Fin j → Fin n → ArchimedeanCompletionProduct K) := inferInstance
  have : SigmaFinite lI := inferInstance
  have : (lI.prod (μX K j n)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨c, c0, hc⟩ := SymplecticTransfer.addHaar_eq_smul (l.map (Θ K j n)) (lI.prod (μX K j n))
  refine ⟨c, by positivity, fun f F hf hfs hF hev => ?_⟩
  have := fun v => (νF_spec j n (K := K) v).1
  have me := (Θ K j n).toHomeomorph.measurableEmbedding
  have e : ∫ z, f z.1 * ∏ᶠ v, F v (eF j n v z.2) ∂(l.map (Θ K j n)) = _ :=
    me.integral_map (μ := l) fun z => f z.1 * ∏ᶠ v, F v (eF j n v z.2)
  obtain ⟨S, hS⟩ : ∃ S : Finset (Pl K), ∀ v ∉ S, ∀ y, F v y = if y ∈ integralMatrixSubgroup₂ j n v then 1 else 0 := by
    refine ⟨(Filter.eventually_cofinite.1 hev).toFinset, fun v hv y => ?_⟩
    have : ∀ x, F v x = if ∀ a b, ‖x a b‖ ≤ 1 then 1 else 0 := by simpa using hv
    rw [this]; exact if_congr Iff.rfl rfl rfl
  have i := rdF.int (μX K j n) μX_O (fun v => SymplecticTransfer.normalizedAddHaar (LocalMatrixSpace K j n v) {x | ∀ a b, ‖x a b‖ ≤ 1})
    (fun v => (νF_spec j n v).2) S F (fun v => (hF v).1) hS
  refine e.symm.trans ?_
  rw [hc, integral_smul_nnreal_measure, integral_prod_mul f (fun b => ∏ᶠ v, F v (eF j n v b)), i, NNReal.smul_def,
    Complex.real_smul]
  ring
end RankinSelbergTheory.L1
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open SymplecticTransfer WhittakerFunctionals LocalHarmonicAnalysis LocalHarmonicAnalysis.Sph LocalHarmonicAnalysis.GelfandKazhdan AutomorphicRepresentationsGL LocalHarmonicAnalysis.WeilRepresentationPresentation
open LocalHarmonicAnalysis.MirabolicRankinSelberg hiding ext GG
open LocalHarmonicAnalysis.MirabolicRankinSelberg (ext)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi)
section loc
variable {F : Type} [Field F] [NumberField F] {n m j : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  {W : GLv (Fin n) v → ℂ}
structure IsSphericalEquivariant (ψ : AddChar (Fv F v) Circle) (W : GLv (Fin n) v → ℂ) : Prop where
  N : ∀ {u}, UniT u → ∀ g, W (u * g) = ψ (supA u.val) * W g
  K : ∀ {k}, k ∈ IntegralGLSubgroup v (Fin n) → ∀ g, W (g * k) = W g
theorem row_int (hψ : Unram v ψ) (h : IsSphericalEquivariant ψ W) (hm : m ≤ n) {r : Fin j} (hr : m + r + 1 < n) (g)
    (x : Fin j → Fin m → Fv F v) (hx : ∀ a : Fin j, r.val + 1 ≤ a → x a = 0) (z : W (emb hm g * lw hm (of x)) ≠ 0) :
    ‖x r‖ ≤ 1 := not_lt.1 fun l => by
  have hc : m ≤ m + r + 1 := by omega
  obtain ⟨w, w1, w2⟩ := (unram_cond hψ).exists_dot (k := 0) (y := x r) (by simpa using l)
  have p : emb hm g * lw hm (of x) = emb hr.le (emb hc g * lw hc (of x)) := by
    rw [map_mul, emb_emb, embed_lowerUnipotent hc hr.le (x := of x) fun a l => hx a (by omega)]
  have q := h.N (uniT_xk hr ((emb hc g * lw hc (of x)).val *ᵥ (LeadingInclusionMatrix (Fv F v) _ m *ᵥ w))) (emb hr.le (emb hc g * lw hc (of x)))
  rw [← embed_mul_columnUnipotent, h.K (unipotentColumn_mem_integralGL hr fun i => by
      rw [leadingInclusionMatrix_mulVec]; split_ifs
      exacts [(norm_le_pi_norm w _).trans (by simpa using w1), by simp]), ← p, supA_xk_eq_dotProduct, dotProduct_comm,
    dotProduct_mulVec, dotProduct_mulVec, vecMul_vecMul,
    show eA (m + r + 1) (Fv F v) ᵥ* ((emb hc g * lw hc (of x)).val * LeadingInclusionMatrix (Fv F v) (m + r + 1) m) = x r from funext fun i => by
      have := i.2
      rw [MirabolicRankinSelberg.lastBasisVector_vecMul₂, mul_leadingInclusionMatrix_apply hc, embed_mul_lowerUnipotent_val, Matrix.add_apply, upperLeftEmbedMatrix_apply, lowerBlockMatrix_apply, dif_neg (by simp),
        dif_pos (by simp), one_apply_ne (by simp [Fin.ext_iff]; omega), zero_add]
      simp, dotProduct_comm] at q
  exact w2 (Circle.coe_eq_one.1 ((mul_eq_right₀ z).1 q.symm))
theorem x_int (hψ : Unram v ψ) (h : IsSphericalEquivariant ψ W) (hm : m ≤ n) (hj : m + j < n) (g) (r : ℕ) :
    ∀ x : Fin j → Fin m → Fv F v, (∀ a : Fin j, r ≤ a → x a = 0) → W (emb hm g * lw hm (of x)) ≠ 0 → ∀ a b, ‖x a b‖ ≤ 1 := by
  induction r with
  | zero => intro x e _ a b; simp [e a (Nat.zero_le _)]
  | succ r ih =>
    intro x hx z
    by_cases l : r < j
    swap; · exact ih x (fun a e => absurd a.2 (by omega)) z
    have b := row_int hψ h hm (r := ⟨r, l⟩) (by simp; omega) g x hx z
    have s : ∀ a, ‖x ⟨r, l⟩ a‖ ≤ 1 := fun a => (norm_le_pi_norm _ a).trans b
    have e : of x = of (Function.update x ⟨r, l⟩ 0) + of (Pi.single ⟨r, l⟩ (x ⟨r, l⟩)) := Matrix.ext fun a b => by
      by_cases e : a = ⟨r, l⟩ <;> simp [e]
    rw [e, lowerUnipotent_add₃, ← mul_assoc, h.K (lowerBlock_mem_integralGL hm fun a b => by by_cases e : a = ⟨r, l⟩ <;> simp [e, s])] at z
    have := ih _ (fun a e => by
      by_cases e' : a = ⟨r, l⟩
      · simp [e']
      · rw [Function.update_of_ne e']; exact hx a (by have : a.val ≠ r := fun c => e' (Fin.ext c); omega)) z
    intro a c
    by_cases e : a = ⟨r, l⟩
    · rw [e]; exact s c
    · simpa [e] using this a c
open Classical in
theorem spherical_block_eq_ite (hψ : Unram v ψ) (h : IsSphericalEquivariant ψ W) (hj : m + j < n) (g : GLv (Fin m) v) (x : Fin j → Fin m → Fv F v) :
    W (blk n g x) = if ∀ a b, ‖x a b‖ ≤ 1 then W (emb (by omega) g) else 0 := by
  have hm : m ≤ n := by omega
  rw [blk_eq hm]
  split_ifs with e
  · exact h.K (lowerBlock_mem_integralGL hm e) _
  · exact by_contra fun z => e (x_int hψ h hm hj g j x (fun a l => absurd a.2 (by omega)) z)
theorem xI_eq_apply_emb_of_Sf (hψ : Unram v ψ) (h : IsSphericalEquivariant ψ W) (hj : m + j < n) (g : GLv (Fin m) v) :
    xI j W g = W (emb (by omega) g) := by
  have e : {x : Fin j → Fin m → Fv F v | ∀ a b, ‖x a b‖ ≤ 1} = MatrixNormBall v j m 0 := by simp only [MirabolicRankinSelberg.MatrixNormBall, zpow_zero]
  have : (fun x : Fin j → Fin m → Fv F v => W (blk n g x)) = (MatrixNormBall v j m 0).indicator fun _ => W (emb (by omega) g) :=
    funext fun x => by rw [spherical_block_eq_ite hψ h hj, ← e, Set.indicator_apply]; congr
  rw [xI, this, integral_indicator (isOpen_matrixNormBall 0).measurableSet, setIntegral_const]
  exact (congrArg (fun z : ENNReal => z.toReal • _) (isAddHaarMeasure_and_matrixNormBall_zero (v := v) (j := j) (m := m)).2).trans (by simp)
theorem emb_K (hm : m ≤ n) {k : GLv (Fin m) v} (h : k ∈ IntegralGLSubgroup v (Fin m)) : emb hm k ∈ IntegralGLSubgroup v (Fin n) := by
  have a : ∀ k : GLv (Fin m) v, IsIntegralMatrix₃ v k.val → IsIntegralMatrix₃ v (emb hm k).val := fun k h a b => by
    rw [emb_val, upperLeftEmbedMatrix_apply]; split_ifs
    · exact h _ _
    · exact IsIntegralMatrix₃.one a b
  exact mem_integralGLSubgroup.2 ⟨a k (mem_integralGLSubgroup.1 h).1, by rw [← map_inv]; exact a _ (mem_integralGLSubgroup.1 h).2⟩
end loc
section fam
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
def LocalIntegrand (j : ℕ) (A : ∀ v : Pl K, GLv (Fin m) v → ℂ) (B : ∀ v : Pl K, GLv (Fin n) v → ℂ) (s : ℂ) (v : Pl K)
    (h : GLv (Fin n) v) : ℂ :=
  fJ (psi v) j (A v) (B v) h * (‖h.val.det‖ : ℂ) ^ (s - ((m : ℂ) - n) / 2)
theorem unipotentQuotientIntegral_localIntegrand (A : ∀ v : Pl K, GLv (Fin m) v → ℂ) (B : ∀ v : Pl K, GLv (Fin n) v → ℂ) (s v) :
    intN (LocalIntegrand j A B s v) = PsiJ (psi v) j (A v) (B v) s := rfl
structure LocalFamilyData (ψ : ∀ v : Pl K, AddChar (Fv K v) Circle) (j : ℕ) (A : ∀ v : Pl K, GLv (Fin m) v → ℂ)
    (B : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop where
  hj : n + j < m
  gw : ∀ v, ∃ ρ : Rp (GLv (Fin m) v), IsIrreducibleGeneric₂ ρ (ψ v) ∧ A v ∈ Wh ρ (ψ v)
  cb : ∀ v, Continuous (B v)
  nb : ∀ v u, UniT u → ∀ g, B v (u * g) = ((ψ v)⁻¹ (supA u.val) : ℂ) * B v g
  ae : RankinSelbergTheory.AeS B
  ur : ∀ᶠ v in cofinite, Unram v (ψ v)
  sa : ∀ᶠ v in cofinite, IsSphericalEquivariant (ψ v) (A v) ∧ A v 1 = 1
theorem norm_det_cont (v : Pl K) : Continuous fun h : GLv (Fin n) v => ((‖h.val.det‖ : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (continuous_norm.comp
    (Continuous.matrix_det Units.continuous_val))
theorem norm_det_ne (v : Pl K) (h : GLv (Fin n) v) : ((‖h.val.det‖ : ℝ) : ℂ) ≠ 0 := by
  have : h.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).1 h.isUnit |>.ne_zero
  exact Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 this)
theorem pow_cont (v : Pl K) (e : ℂ) : Continuous fun h : GLv (Fin n) v => ((‖h.val.det‖ : ℝ) : ℂ) ^ e :=
  (norm_det_cont v).cpow continuous_const fun h => Or.inl (by
    simpa using (show 0 < ‖h.val.det‖ from norm_pos_iff.2 (by simpa using norm_det_ne v h)))
variable {ψ : ∀ v : Pl K, AddChar (Fv K v) Circle} {A : ∀ v : Pl K, GLv (Fin m) v → ℂ}
  {B : ∀ v : Pl K, GLv (Fin n) v → ℂ}
theorem LocalFamilyData.continuous_localIntegrand (D : LocalFamilyData ψ j A B) (s v) : Continuous (LocalIntegrand j A B s v) := by
  obtain ⟨ρ, S, a⟩ := D.gw v
  exact ((continuous_const.mul (S.xI_cont D.hj a)).mul (D.cb v)).mul (pow_cont v _)
theorem LocalFamilyData.xI_N (D : LocalFamilyData ψ j A B) (v) {u : GLv (Fin n) v} (hu : UniT u) (g : GLv (Fin n) v) :
    xI j (A v) (u * g) = (ψ v (supA u.val) : ℂ) * xI j (A v) g := by
  obtain ⟨ρ, S, a⟩ := D.gw v
  obtain ⟨W₁, b, e⟩ := S.red D.hj a
  rw [e, e, map_mul, whittaker_unipotent_mul₅ b (emb_uni _ hu), emb_sup]
theorem LocalFamilyData.localIntegrand_unipotent_mul (D : LocalFamilyData ψ j A B) (s v) {u : GLv (Fin n) v} (hu : UniT u) (g : GLv (Fin n) v) : LocalIntegrand j A B s v (u * g) = LocalIntegrand j A B s v g := by
  simp only [LocalIntegrand, fJ]
  rw [D.xI_N v hu, D.nb v u hu, Units.val_mul, Matrix.det_mul, hu.det, one_mul, AddChar.inv_apply']
  have : (ψ v (supA u.val) : ℂ) * ((ψ v (supA u.val))⁻¹ : Circle) = 1 := by
    rw [Circle.coe_inv_eq_conj, Complex.mul_conj, Circle.normSq_coe]; simp
  linear_combination (((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ) * xI j (A v) g * B v g *
    ((‖g.val.det‖ : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2)) * this
theorem LocalFamilyData.eventually_xI_one_eq_one_and_invariant (D : LocalFamilyData ψ j A B) : ∀ᶠ v in cofinite,
    xI j (A v) (1 : GLv (Fin n) v) = 1 ∧ ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g : GLv (Fin n) v, xI j (A v) (g * k) = xI j (A v) g := by
  filter_upwards [D.ur, D.sa] with v a b
  have e := fun g => xI_eq_apply_emb_of_Sf a b.1 D.hj g
  refine ⟨by rw [e, map_one, b.2], fun k hk g => ?_⟩
  rw [e, e, map_mul, b.1.K (emb_K _ hk)]
theorem LocalFamilyData.FF_almostEverywhereSpherical (D : LocalFamilyData ψ j A B) (s : ℂ) : RankinSelbergTheory.AeS (LocalIntegrand j A B s) := by
  filter_upwards [D.eventually_xI_one_eq_one_and_invariant, D.ae, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)] with v a b c
  have e : selfDualVolume₂ (psi v) = 1 := selfDualVolume_of_unramified c
  refine ⟨?_, fun k hk g => ?_⟩
  · simp [LocalIntegrand, fJ, e, a.1, b.1]
  · simp only [LocalIntegrand, fJ, e]
    rw [a.2 k hk, b.2 k hk, Units.val_mul, Matrix.det_mul, norm_mul, norm_det_K hk, mul_one]
end fam
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open SymplecticTransfer (IntegralGLSubgroup UniT)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem finite_mulSupport_cp_of_aeS {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS F) (a : GF K n) :
    (Function.mulSupport fun v => F v (cp v a)).Finite := by
  refine (Filter.eventually_cofinite.1 (h.and (eventually_localComponent_mem_integral₂ a))).subset fun v hv hp => hv ?_
  have := hp.1.2 (cp v a) hp.2 1
  simpa [hp.1.1] using this
def DetNormPower₂ (e : ℂ) (v : Pl K) (h : GLv (Fin n) v) : ℂ := (‖h.val.det‖ : ℂ) ^ e
theorem localFactor_aestronglyMeasurable (e : ℂ) : AeS (DetNormPower₂ (K := K) (n := n) e) := Eventually.of_forall fun v => ⟨by simp [DetNormPower₂], fun k hk g => by
  simp only [DetNormPower₂]; rw [Units.val_mul, Matrix.det_mul, norm_mul, SymplecticTransfer.norm_det_K hk, mul_one]⟩
def NormalisedUnipotentIntegral (j : ℕ) (A : ∀ v : Pl K, GLv (Fin m) v → ℂ) (v : Pl K) (h : GLv (Fin n) v) : ℂ :=
  ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ) * xI j (A v) h
variable {ψ : ∀ v : Pl K, AddChar (Fv K v) Circle} {A : ∀ v : Pl K, GLv (Fin m) v → ℂ}
  {B : ∀ v : Pl K, GLv (Fin n) v → ℂ}
theorem LocalFamilyData.aeS_XF (D : LocalFamilyData ψ j A B) : AeS (NormalisedUnipotentIntegral (n := n) j A) := by
  filter_upwards [D.eventually_xI_one_eq_one_and_invariant, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)] with v a c
  have e : selfDualVolume₂ (psi v) = 1 := selfDualVolume_of_unramified c
  exact ⟨by simp [NormalisedUnipotentIntegral, e, a.1], fun k hk g => by simp only [NormalisedUnipotentIntegral, e, a.2 k hk]⟩
theorem LocalFamilyData.finprod_localIntegrand (D : LocalFamilyData ψ j A B) (s : ℂ) (a : GF K n) : ∏ᶠ v, LocalIntegrand j A B s v (cp v a) =
    (∏ᶠ v, NormalisedUnipotentIntegral j A v (cp v a)) * (∏ᶠ v, B v (cp v a)) * ∏ᶠ v, DetNormPower₂ (s - ((m : ℂ) - n) / 2) v (cp v a) := by
  have h1 := finite_mulSupport_cp_of_aeS D.aeS_XF a
  have h2 := finite_mulSupport_cp_of_aeS D.ae a
  have h3 := finite_mulSupport_cp_of_aeS (localFactor_aestronglyMeasurable (s - ((m : ℂ) - n) / 2)) a
  rw [← finprod_mul_distrib h1 h2, ← finprod_mul_distrib ((h1.union h2).subset (Function.mulSupport_mul _ _)) h3]
  rfl
theorem cpow_finprod {P : Pl K → ℝ} (h0 : ∀ v, 0 < P v) (hf : (Function.mulSupport P).Finite) (e : ℂ) :
    ((∏ᶠ v, P v : ℝ) : ℂ) ^ e = ∏ᶠ v, (P v : ℂ) ^ e := by
  have s : (Function.mulSupport fun v => (P v : ℂ) ^ e) ⊆ hf.toFinset := fun v hv => by
    simp only [Set.Finite.coe_toFinset, Function.mem_mulSupport]
    intro c; apply hv; simp [c]
  rw [finprod_eq_prod _ hf, finprod_eq_prod_of_mulSupport_subset _ s, Complex.ofReal_prod]
  generalize hf.toFinset = S
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih, ← Complex.ofReal_prod,
      Complex.mul_cpow_ofReal_nonneg (h0 a).le (Finset.prod_nonneg fun v _ => (h0 v).le)]
theorem ad_split (g : G K n) : ad g = adI g.1 * ∏ᶠ v, ‖(cp v g.2).val.det‖ := by
  have e : g = (g.1, 1) * (1, g.2) := by simp
  conv_lhs => rw [e]
  rw [RankinSelbergTheory.ad_mul]
  congr 1
  have : ∀ v, ‖(cp v g.2).val.det‖ = ‖ev v (adelicDet ((1, g.2) : G K n)).2.val‖ := fun v => by
    rw [show (adelicDet ((1, g.2) : G K n)).2.val = g.2.val.det from rfl]
    exact congrArg _ (RingHom.map_det (ev v) g.2.val).symm
  simp only [this]
  simp [ad, abI, adelicDet]
theorem ad_cpow (g : G K n) (e : ℂ) : ((ad g : ℝ) : ℂ) ^ e = ((adI g.1 : ℝ) : ℂ) ^ e * ∏ᶠ v, DetNormPower₂ e v (cp v g.2) := by
  have p : ∀ v, 0 < ‖(cp v g.2).val.det‖ := fun v => norm_pos_iff.2 (by simpa using norm_det_ne v (cp v g.2))
  have f : (Function.mulSupport fun v => ‖(cp v g.2).val.det‖).Finite := by
    refine (Filter.eventually_cofinite.1 (eventually_localComponent_mem_integral₂ g.2)).subset fun v hv hp => hv (SymplecticTransfer.norm_det_K hp)
  rw [ad_split, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (show 0 ≤ adI g.1 from (RankinSelbergTheory.ad_pos _).le)
    (finprod_nonneg fun v => (p v).le), cpow_finprod p f]
  rfl
theorem LocalFamilyData.global_integrand_eq_pureTensor_localIntegrand (D : LocalFamilyData ψ j A B) (s : ℂ) (a b : ArchimedeanGL₃ K n → ℂ) (h : G K n) :
    (a h.1 * ∏ᶠ v, NormalisedUnipotentIntegral j A v (cp v h.2)) * (b h.1 * ∏ᶠ v, B v (cp v h.2)) * ((ad h : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2) =
    pW (fun x => a x * b x * ((adI x : ℝ) : ℂ) ^ (s - ((m : ℂ) - n) / 2)) (LocalIntegrand j A B s) h := by
  rw [pW, D.finprod_localIntegrand, ad_cpow]; ring
theorem pW_eq_zero_of_local_eq_zero {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS F) (f : ArchimedeanGL₃ K n → ℂ) {v} (e : F v = 0) (g) : pW f F g = 0 := by
  rw [pW, finprod_eq_zero _ v (by simp [e]) (finite_mulSupport_cp_of_aeS h g.2), mul_zero]
def IsEulerConstant (μ : Measure (G K n)) (DN : Set (G K n)) (ν : Measure (ArchimedeanGL₃ K n)) (c : ℝ) : Prop :=
  ∀ (f : ArchimedeanGL₃ K n → ℂ) (F : ∀ v : Pl K, GLv (Fin n) v → ℂ),
    Continuous f → (∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g) → (∀ v, Continuous (F v)) →
    (∀ v u, SymplecticTransfer.UniT u → ∀ g, F v (u * g) = F v g) → AeS F →
    (IntegrableOn (pW f F) DN μ → f ≠ 0 → (∀ v, F v ≠ 0) → Integrable f ν ∧ (∀ v, Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v)) ∧
      ∃ a, HasProd (fun v => intN (F v)) a ∧ ∫ g in DN, pW f F g ∂μ = c * (∫ x, f x ∂ν) * a) ∧
    (Integrable f ν → (∀ v, Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v)) →
      (Summable fun v => (∫ g, ‖F v g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) - 1) → IntegrableOn (pW f F) DN μ)
theorem euler_ex (E : Euler) {μ : Measure (G K n)} {DN ν} (a : μ.IsHaarMeasure) (b : IsRationalFundamentalDomain 0 μ DN) (c : IsSec ν) :
    ∃ c : ℝ, 0 < c ∧ IsEulerConstant μ DN ν c := E K n μ DN ν a b c
theorem LocalFamilyData.euler (D : LocalFamilyData ψ j A B) {μ : Measure (G K n)} {DN ν c} (E : IsEulerConstant μ DN ν c) (s : ℂ) {f : ArchimedeanGL₃ K n → ℂ}
    (hc : (∀ v, LocalIntegrand j A B s v ≠ 0) → Continuous f ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hi : IntegrableOn (pW f (LocalIntegrand j A B s)) DN μ) (h0 : f ≠ 0) :
    ∃ a, HasProd (fun v => PsiJ (psi v) j (A v) (B v) s) a ∧ ∫ g in DN, pW f (LocalIntegrand j A B s) g ∂μ = c * (∫ x, f x ∂ν) * a := by
  by_cases e : ∀ v, LocalIntegrand j A B s v ≠ 0
  · obtain ⟨c1, c2⟩ := hc e
    obtain ⟨-, -, a, x, y⟩ := (E f (LocalIntegrand j A B s) c1 c2 (D.continuous_localIntegrand s) (fun v u hu g => D.localIntegrand_unipotent_mul s v hu g) (D.FF_almostEverywhereSpherical s)).1 hi h0 e
    exact ⟨a, x, y⟩
  · obtain ⟨v, hv⟩ := not_forall_not.1 e
    refine ⟨0, hasProd_zero_of_exists_eq_zero ⟨v, ?_⟩, ?_⟩
    · rw [← unipotentQuotientIntegral_localIntegrand, hv]; simp [intN]
    · simp [pW_eq_zero_of_local_eq_zero (D.FF_almostEverywhereSpherical s) f hv]
theorem LocalFamilyData.euler' (D : LocalFamilyData ψ j A B) {μ : Measure (G K n)} {DN ν c} (E : IsEulerConstant μ DN ν c) (s : ℂ) {f : ArchimedeanGL₃ K n → ℂ}
    (hc : (∀ v, LocalIntegrand j A B s v ≠ 0) → Continuous f ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g)
    (hi : IntegrableOn (pW f (LocalIntegrand j A B s)) DN μ) (a : ℂ) (ha : HasProd (fun v => PsiJ (psi v) j (A v) (B v) s) a) :
    ∫ g in DN, pW f (LocalIntegrand j A B s) g ∂μ = c * (∫ x, f x ∂ν) * a := by
  by_cases h0 : f = 0
  · subst h0; simp [pW]
  · obtain ⟨a', x, y⟩ := D.euler E s hc hi h0
    rw [y, x.unique ha]
theorem mg0 {φ : G K n → ℂ} (h : IsSmoothBoundedCuspidal φ) : ∃ B, HasModerateGrowth₃ 0 B φ := by
  obtain ⟨B, hB⟩ := h.bd 0
  refine ⟨B, fun g => ?_⟩
  have := hB 0 le_rfl g
  rw [norm_iteratedFDeriv_zero, show (1 : ArchimedeanMatrixAlgebra₂ K n) = rI 1 from (map_one _).symm, L2.localChart_archimedeanMatrix, show ((1, 1) : G K n) = 1 from rfl, mul_one] at this
  simpa using this
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Set
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.WhittakerEstimates
open AutomorphicRepresentationsGL SymplecticTransfer
open AutomorphicComparison (GLv)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def unipotentMulIntegralSet (v : Pl K) : Set (GLv (Fin n) v) := {g | ∃ u k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * k}
def unipotentMulIntegralIndicator (v : Pl K) : GLv (Fin n) v → ℂ := (unipotentMulIntegralSet v).indicator fun _ => 1
theorem cell_open (v : Pl K) (c : GLv (Fin n) v) :
    IsOpen {g : GLv (Fin n) v | ∃ u k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * c * k} := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, k, hu, hk, rfl⟩
  have ho : IsOpen ((fun x => (u * c)⁻¹ * x) ⁻¹' (IntegralGLSubgroup v (Fin n) : Set (GLv (Fin n) v))) :=
    integralGLSubgroup_open.preimage (continuous_const.mul continuous_id)
  refine Filter.mem_of_superset (ho.mem_nhds (by simpa [mul_assoc] using hk)) fun x hx =>
    ⟨u, _, hu, hx, by simp [mul_assoc]⟩
theorem t_mem {v : Pl K} {μ : Fin n → ℤ} {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (h : tμ n v μ * k ∈ unipotentMulIntegralSet v) : μ = 0 := by
  obtain ⟨u', k', hu', hk', e⟩ := h
  exact iwasawa_unique (u := 1) (u' := u') (μ' := 0) UniT.one hu' hk hk' (by rw [one_mul, e, tμ_zero, mul_one])
theorem compl_unipotentMulIntegralSet (v : Pl K) : (unipotentMulIntegralSet (n := n) v)ᶜ = ⋃ μ : {μ : Fin n → ℤ // μ ≠ 0},
    {g | ∃ u k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * tμ n v μ.1 * k} := by
  ext g
  constructor
  · intro hg
    obtain ⟨u, μ, k, hk, hu, rfl⟩ := iwasawa_GL g
    by_cases h : μ = 0
    · subst h
      exact absurd ⟨u, k, hu, hk, by simp⟩ hg
    · exact mem_iUnion.2 ⟨⟨μ, h⟩, u, k, hu, hk, rfl⟩
  · intro h hg
    obtain ⟨⟨μ, h0⟩, u, k, hu, hk, rfl⟩ := mem_iUnion.1 h
    refine h0 (t_mem hk ?_)
    obtain ⟨u', k', hu', hk', e⟩ := hg
    exact ⟨u⁻¹ * u', k', hu.inv.mul hu', hk', by
      rw [mul_assoc u⁻¹, ← e, mul_assoc u, inv_mul_cancel_left]⟩
theorem isClopen_unipotentMulIntegralSet (v : Pl K) : IsClopen (unipotentMulIntegralSet (n := n) v) := by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff, compl_unipotentMulIntegralSet]
    exact isOpen_iUnion fun μ => cell_open v _
  · have e : unipotentMulIntegralSet (n := n) v = {g | ∃ u k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * 1 * k} := by
      simp only [unipotentMulIntegralSet, mul_one]
    rw [e]; exact cell_open v 1
theorem continuous_unipotentMulIntegralIndicator (v : Pl K) : Continuous (unipotentMulIntegralIndicator (n := n) v) :=
  (isClopen_unipotentMulIntegralSet v).continuous_indicator continuous_const
theorem unipotentMulIntegralIndicator_unipotent_mul (v : Pl K) {u : GLv (Fin n) v} (hu : UniT u) (g : GLv (Fin n) v) : unipotentMulIntegralIndicator v (u * g) = unipotentMulIntegralIndicator v g := by
  have : u * g ∈ unipotentMulIntegralSet v ↔ g ∈ unipotentMulIntegralSet v := ⟨fun ⟨u', k, h, hk, e⟩ => ⟨u⁻¹ * u', k, hu.inv.mul h, hk, by
    rw [mul_assoc, ← e, inv_mul_cancel_left]⟩, fun ⟨u', k, h, hk, e⟩ => ⟨u * u', k, hu.mul h, hk, by rw [e, mul_assoc]⟩⟩
  by_cases hg : g ∈ unipotentMulIntegralSet v
  · simp only [unipotentMulIntegralIndicator, indicator_of_mem hg, indicator_of_mem (this.2 hg)]
  · simp only [unipotentMulIntegralIndicator, indicator_of_notMem hg, indicator_of_notMem (fun z => hg (this.1 z))]
theorem unipotentMulIntegralIndicator_mul_integral (v : Pl K) {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (g : GLv (Fin n) v) : unipotentMulIntegralIndicator v (g * k) = unipotentMulIntegralIndicator v g := by
  have : g * k ∈ unipotentMulIntegralSet v ↔ g ∈ unipotentMulIntegralSet v := ⟨fun ⟨u, k', h, hk', e⟩ => ⟨u, k' * k⁻¹, h, mul_mem hk' (inv_mem hk), by
    rw [← mul_assoc, ← e, mul_inv_cancel_right]⟩, fun ⟨u, k', h, hk', e⟩ => ⟨u, k' * k, h, mul_mem hk' hk, by rw [e, mul_assoc]⟩⟩
  by_cases hg : g ∈ unipotentMulIntegralSet v
  · simp only [unipotentMulIntegralIndicator, indicator_of_mem hg, indicator_of_mem (this.2 hg)]
  · simp only [unipotentMulIntegralIndicator, indicator_of_notMem hg, indicator_of_notMem (fun z => hg (this.1 z))]
theorem mem_one (v : Pl K) : (1 : GLv (Fin n) v) ∈ unipotentMulIntegralSet v := ⟨1, 1, UniT.one, one_mem _, by simp⟩
theorem unipotentMulIntegralIndicator_one (v : Pl K) : unipotentMulIntegralIndicator (n := n) v 1 = 1 := by simp [unipotentMulIntegralIndicator, mem_one]
theorem exists_eq_mul_of_unipotentMulIntegralIndicator_ne_zero (v : Pl K) (g : GLv (Fin n) v) (h : unipotentMulIntegralIndicator v g ≠ 0) :
    unipotentMulIntegralIndicator v g = 1 ∧ ∃ u k, UniT u ∧ k ∈ IntegralGLSubgroup v (Fin n) ∧ g = u * k := by
  have hg : g ∈ unipotentMulIntegralSet v := by
    by_contra z
    exact h (indicator_of_notMem z _)
  exact ⟨by simp [unipotentMulIntegralIndicator, hg], hg⟩
set_option synthInstance.maxHeartbeats 400000 in
theorem integral_unipotentMulIntegralIndicator (v : Pl K) (s : ℂ) : AutomorphicRepresentationsGL.intN (fun g => unipotentMulIntegralIndicator (n := n) v g * RankinSelbergTheory.LocalIntegrandEulerProduct.DetNormPower₂ s v g) = 1 := by
  unfold AutomorphicRepresentationsGL.intN
  rw [tsum_eq_single 0 fun μ h => ?_]
  · have e : ∀ k : IntegralGLSubgroup v (Fin n), unipotentMulIntegralIndicator v (tμ n v 0 * k.1) * RankinSelbergTheory.LocalIntegrandEulerProduct.DetNormPower₂ s v (tμ n v 0 * k.1) = 1 := fun k => by
      rw [tμ_zero, one_mul, ← one_mul k.1, unipotentMulIntegralIndicator_mul_integral v k.2, unipotentMulIntegralIndicator_one, one_mul, one_mul, RankinSelbergTheory.LocalIntegrandEulerProduct.DetNormPower₂, norm_det_K k.2]
      simp
    simp only [e]
    have : δnh v (0 : Fin n → ℤ) = 1 := by simp [δnh]
    have _i : IsProbabilityMeasure (normalizedHaar (IntegralGLSubgroup v (Fin n)) Set.univ) := haarN_univ_prob
    simp [this]
  · have e : ∀ k : IntegralGLSubgroup v (Fin n), unipotentMulIntegralIndicator v (tμ n v μ * k.1) * RankinSelbergTheory.LocalIntegrandEulerProduct.DetNormPower₂ s v (tμ n v μ * k.1) = 0 := fun k => by
      have : tμ n v μ * k.1 ∉ unipotentMulIntegralSet v := fun z => h (t_mem k.2 z)
      simp [unipotentMulIntegralIndicator, this]
    simp [e]
end RankinSelbergTheory.WhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem archimedeanAbsDet_one : adI (1 : ArchimedeanGL₃ K n) = 1 := by
  have : ((1, 1) : G K n) = 1 := rfl
  rw [adI, this, show ad (1 : G K n) = ad (rationalToAdelicGL₄ K _ 1) by rw [map_one], RankinSelbergTheory.ad_rat]
theorem archimedeanAbsDet_mul (a b : ArchimedeanGL₃ K n) : adI (a * b) = adI a * adI b := by
  rw [adI, adI, adI, ← RankinSelbergTheory.ad_mul]; simp
theorem archimedeanAbsDet_pos (a : ArchimedeanGL₃ K n) : 0 < adI a := RankinSelbergTheory.ad_pos _
theorem continuous_archimedeanAbsDet₂ : Continuous (adI : ArchimedeanGL₃ K n → ℝ) :=
  RankinSelbergTheory.ad_cont.comp (continuous_id.prodMk continuous_const)
theorem archimedeanAbsDet_unipotent {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) : adI u = 1 := by
  have e1 : ∀ w, (u.1 w).val.det = 1 := fun w => (h.1 w).det
  have e2 : ∀ w, (u.2 w).val.det = 1 := fun w => (h.2 w).det
  simp [adI, ad, abI, adelicDet, e1, e2]
theorem archimedeanAbsDet_unipotent_mul {u : ArchimedeanGL₃ K n} (h : IsArchimedeanUnitriangular u) (x) : adI (u * x) = adI x := by rw [archimedeanAbsDet_mul, archimedeanAbsDet_unipotent h, one_mul]
theorem archimedeanCharacter_true_mul_false (u : ArchimedeanGL₃ K n) : cb true u * cb false u = 1 := by
  simp only [cb, if_true, Bool.false_eq_true, if_false, genericUnipotentCharacter]
  rw [Complex.mul_conj, Circle.normSq_coe]; simp
theorem norm_archimedeanCharacter (b) (u : ArchimedeanGL₃ K n) : ‖cb b u‖ = 1 := by
  have : ‖genericUnipotentCharacter u‖ = 1 := Circle.norm_coe _
  cases b <;> simp [cb, this]
def sat' (C : Set (ArchimedeanGL₃ K n)) : Set (ArchimedeanGL₃ K n) := {g | ∃ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ C, g = u * ρ}
theorem int_sat {ν : Measure (ArchimedeanGL₃ K n)} {C} (hC : IsCompact C) (hν : ν (sat' C) < ∞) {g : ArchimedeanGL₃ K n → ℂ} (hc : Continuous g)
    (hN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖g (u * x)‖ = ‖g x‖) (hs : ∀ x, g x ≠ 0 → x ∈ sat' C) : Integrable g ν := by
  obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hc.continuousOn
  have ht : ν (toMeasurable ν (sat' C)) < ∞ := by rwa [measure_toMeasurable]
  refine Integrable.mono' (g := (toMeasurable ν (sat' C)).indicator fun _ => |M|) ?_ hc.aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  · exact (integrable_indicator_iff (measurableSet_toMeasurable _ _)).2 (integrableOn_const ht.ne)
  · by_cases e : g x = 0
    · rw [e, norm_zero]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
    · obtain ⟨u, hu, ρ, hρ, rfl⟩ := hs x e
      rw [Set.indicator_of_mem (subset_toMeasurable _ _ (hs _ e)), hN u hu]
      exact (hM ρ hρ).trans (le_abs_self _)
theorem diff_exp {X : Type} [MeasurableSpace X] {ν : Measure X} {g : X → ℂ} {L : X → ℝ} (hg : Integrable g ν)
    (hL : Measurable L) {R : ℝ} (hR : ∀ x, g x ≠ 0 → |L x| ≤ R) :
    Differentiable ℂ fun s : ℂ => ∫ x, g x * Complex.exp (s * L x) ∂ν := by
  intro s₀
  have hm : ∀ z : ℂ, AEStronglyMeasurable (fun x => Complex.exp (z * L x)) ν := fun z =>
    (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp hL))).aestronglyMeasurable
  have bd : ∀ (z : ℂ) x, ‖g x * Complex.exp (z * L x)‖ ≤ ‖g x‖ * Real.exp (‖z‖ * |R|) := fun z x => by
    by_cases e : g x = 0
    · simp [e]
    rw [norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    calc (z * L x).re ≤ ‖z * L x‖ := Complex.re_le_norm _
      _ = ‖z‖ * |L x| := by simp
      _ ≤ ‖z‖ * |R| := mul_le_mul_of_nonneg_left ((hR x e).trans (le_abs_self _)) (norm_nonneg _)
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := ν)
    (F := fun (s : ℂ) x => g x * Complex.exp (s * L x)) (F' := fun (s : ℂ) x => g x * Complex.exp (s * L x) * L x)
    (x₀ := s₀) (bound := fun x => ‖g x‖ * Real.exp ((‖s₀‖ + 1) * |R|) * |R|) (s := Metric.ball s₀ 1)
    (Metric.ball_mem_nhds _ one_pos) (Eventually.of_forall fun z => hg.aestronglyMeasurable.mul (hm z))
    (hg.norm.mul_const _ |>.mono' (hg.aestronglyMeasurable.mul (hm s₀)) (ae_of_all _ fun x => bd s₀ x))
    ((hg.aestronglyMeasurable.mul (hm s₀)).mul (Complex.measurable_ofReal.comp hL).aestronglyMeasurable)
    (ae_of_all _ fun x z hz => ?_) ((hg.norm.mul_const _).mul_const _) (ae_of_all _ fun x z hz => ?_)
  · exact this.2.differentiableAt
  · have nz : ‖z‖ ≤ ‖s₀‖ + 1 := by
      have := norm_sub_norm_le z s₀
      have h2 : ‖z - s₀‖ < 1 := by simpa [dist_eq_norm] using hz
      linarith
    by_cases e : g x = 0
    · simp [e]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul ((bd z x).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)))
      ((hR x e).trans (le_abs_self _)) (abs_nonneg _) (by positivity)
    exact mul_le_mul_of_nonneg_right nz (abs_nonneg _)
  · have : HasDerivAt (fun s : ℂ => s * (L x : ℂ)) (L x : ℂ) z := by simpa using (hasDerivAt_id z).mul_const (L x : ℂ)
    simpa [mul_assoc] using this.cexp.const_mul (g x)
theorem archimedeanAbsDet_cpow_eq_exp (x : ArchimedeanGL₃ K n) (e : ℂ) : ((adI x : ℝ) : ℂ) ^ e = Complex.exp (e * (Real.log (adI x) : ℝ)) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (archimedeanAbsDet_pos x).ne'), Complex.ofReal_log (archimedeanAbsDet_pos x).le, mul_comm]
theorem log_bd {a : ℝ} (h : 1 / 2 ≤ a ∧ a ≤ 2) : |Real.log a| ≤ Real.log 2 := by
  have p : 0 < a := by linarith [h.1]
  refine abs_le.2 ⟨?_, Real.log_le_log p h.2⟩
  have := Real.log_le_log (by norm_num) h.1
  rwa [show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv] at this
theorem differentiable_integral_mul_archimedeanAbsDet_cpow {ν : Measure (ArchimedeanGL₃ K n)} {g : ArchimedeanGL₃ K n → ℂ} (hg : Integrable g ν) (hb : ∀ x, g x ≠ 0 → 1 / 2 ≤ adI x ∧ adI x ≤ 2)
    (e : ℂ) : Differentiable ℂ fun s : ℂ => ∫ x, g x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν := by
  have := (diff_exp hg (continuous_archimedeanAbsDet₂.measurable.log) (R := Real.log 2) fun x h => log_bd (hb x h)).comp
    (differentiable_id.sub_const e)
  simpa only [Function.comp_def, id, archimedeanAbsDet_cpow_eq_exp] using this
theorem cpow_cont (e : ℂ) : Continuous fun x : ArchimedeanGL₃ K n => ((adI x : ℝ) : ℂ) ^ e :=
  (Complex.continuous_ofReal.comp continuous_archimedeanAbsDet₂).cpow continuous_const fun x => Or.inl (by simpa using archimedeanAbsDet_pos x)
theorem rpow_lb {a r E : ℝ} (h : 1 / 2 ≤ a ∧ a ≤ 2) (hr : |r| ≤ E) : (2 : ℝ) ^ (-E) ≤ a ^ r := by
  have p : 0 < a := by linarith [h.1]
  rw [Real.rpow_def_of_pos p, Real.rpow_def_of_pos (by norm_num)]
  refine Real.exp_le_exp.2 ?_
  have l := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have : |Real.log a * r| ≤ Real.log 2 * E := by
    rw [abs_mul]; exact mul_le_mul (log_bd h) hr (abs_nonneg _) l.le
  have := (abs_le.1 this).1
  linarith
theorem low {ν : Measure (ArchimedeanGL₃ K n)} (S : Sec) (hν : IsSec ν) {Ω : Set (ArchimedeanGL₃ K n)} (hΩ : IsCompact Ω)
    (hΩa : ∀ x ∈ Ω, 1 / 2 ≤ adI x ∧ adI x ≤ 2) {f b : ArchimedeanGL₃ K n → ℂ} (hf : Continuous f) (hb : Continuous b) (f1 : f 1 = 1)
    (hfN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖) (hfb : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * b (u * x) = f x * b x)
    (hs : ∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) (hbΩ : ∀ x ∈ Ω, 1 / 2 ≤ (b x).re) :
    ∃ M : ℝ, 0 < M ∧ ∀ E r : ℝ, |r| ≤ E → Integrable (fun x => f x * b x * ((adI x : ℝ) : ℂ) ^ (r : ℂ)) ν ∧
      1 / 2 * (2 : ℝ) ^ (-E) * M ≤ (∫ x, f x * b x * ((adI x : ℝ) : ℂ) ^ (r : ℂ) ∂ν).re := by
  obtain ⟨s1, s2, s3⟩ := (S K n).2 ν hν
  have hsat : ∀ h, f h ≠ 0 → h ∈ sat' Ω := fun h e => by
    obtain ⟨u, hu, ρ, hρ, r, -⟩ := hs h e; exact ⟨u, hu, ρ, hρ, r⟩
  have If : Integrable (fun x => ‖f x‖) ν := (int_sat hΩ (s1 Ω hΩ) hf hfN hsat).norm
  refine ⟨∫ x, ‖f x‖ ∂ν, ?_, fun E r hr => ?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun x => norm_nonneg _) If]
    have O : IsOpen {x | f x ≠ 0} := isOpen_ne_fun hf continuous_const
    refine (s2 _ O ⟨1, by simp [f1]⟩).trans_le (measure_mono ?_)
    rintro _ ⟨u, hu, ρ, hρ, rfl⟩
    simpa [Function.mem_support, hfN u hu] using hρ
  have Ig : Integrable (fun x => f x * b x * ((adI x : ℝ) : ℂ) ^ (r : ℂ)) ν := by
    refine int_sat hΩ (s1 Ω hΩ) ((hf.mul hb).mul (cpow_cont _)) (fun u hu x => ?_) fun x e => hsat x (left_ne_zero_of_mul (left_ne_zero_of_mul e))
    rw [archimedeanAbsDet_unipotent_mul hu, hfb u hu]
  refine ⟨Ig, ?_⟩
  have e : (∫ x, f x * b x * ((adI x : ℝ) : ℂ) ^ (r : ℂ) ∂ν).re = ∫ x, (f x * b x * ((adI x : ℝ) : ℂ) ^ (r : ℂ)).re ∂ν :=
    (Complex.reCLM.integral_comp_comm Ig).symm
  rw [e, ← integral_const_mul]
  refine integral_mono (If.const_mul _) Ig.re fun x => ?_
  by_cases z : f x = 0
  · simp [z]
  obtain ⟨u, hu, ρ, hρ, rfl, h0⟩ := hs x z
  have hre := Complex.le_def.1 h0
  have e1 : f ρ = ((f ρ).re : ℝ) := Complex.ext rfl (by simpa using hre.2.symm)
  have e2 : ‖f ρ‖ = (f ρ).re := by rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by simpa using hre.1)]; simp
  have l := rpow_lb (hΩa ρ hρ) hr
  have p : 0 < (2 : ℝ) ^ (-E) := by positivity
  simp only []
  rw [hfb u hu, archimedeanAbsDet_unipotent_mul hu, hfN u hu, ← Complex.ofReal_cpow (archimedeanAbsDet_pos ρ).le, e2, Complex.re_mul_ofReal]
  rw [e1, Complex.re_ofReal_mul, Complex.ofReal_re]
  have q := hbΩ ρ hρ
  have r0 : 0 ≤ (f ρ).re := by simpa using hre.1
  calc 1 / 2 * (2 : ℝ) ^ (-E) * (f ρ).re = (f ρ).re * (1 / 2 * (2 : ℝ) ^ (-E)) := by ring
    _ ≤ (f ρ).re * ((b ρ).re * adI ρ ^ r) := mul_le_mul_of_nonneg_left (mul_le_mul q l p.le (by linarith)) r0
    _ = _ := by ring
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem GW_psi_of_generic_true {v : Pl K} {ρ : Rp (GLv (Fin m) v)} (h : ρ.Good) (g : Generic ρ (ψb true v)) : IsIrreducibleGeneric₂ ρ (psi v) :=
  isIrreducibleGeneric_of_generic h (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) (by simpa [ψb] using g)
theorem GW_psi_inv_of_generic_false {v : Pl K} {ρ : Rp (GLv (Fin n) v)} (h : ρ.Good) (g : Generic ρ (ψb false v)) : IsIrreducibleGeneric₂ ρ (psi v)⁻¹ :=
  isIrreducibleGeneric_of_generic h (((LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v).comp continuous_neg).congr fun x => (AddChar.inv_apply _ _).symm) (fun e => LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v (inv_eq_one.1 e)) (by simpa [ψb] using g)
theorem eventually_isSphericalEquivariant_of_admissible {π : Cusp K (Fin m)} {W : ∀ v : Pl K, GLv (Fin m) v → ℂ} (h : Adm true π W) :
    ∀ᶠ v in cofinite, IsSphericalEquivariant (psi v) (W v) ∧ W v 1 = 1 := by
  filter_upwards [h.2] with v a
  refine ⟨⟨fun hu g => ?_, fun hk g => a.2 _ hk g⟩, a.1⟩
  have := h.1 v
  simp only [ψb, if_true] at this
  exact whittaker_unipotent_mul₅ this hu g
theorem localFamilyData_of_admissible {π : Cusp K (Fin m)} {π' : Cusp K (Fin n)} (hj : n + 0 < m) (hg : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v))
    (hg' : ∀ v, IsIrreducibleGeneric₂ (π'.loc v) (psi v)⁻¹) {W W'} (h : Adm true π W) (h' : Adm false π' W') :
    LocalFamilyData psi 0 W W' := by
  have h2 : ∀ v, W' v ∈ Wh (π'.loc v) (psi v)⁻¹ := fun v => by simpa [ψb] using h'.1 v
  exact ⟨hj, fun v => ⟨_, hg v, by simpa [ψb] using h.1 v⟩, fun v => (hg' v).cont (h2 v),
    fun v u hu g => whittaker_unipotent_mul₅ (h2 v) hu g, h'.2, LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible h⟩
theorem fix_lift {T : Op K n} {U : Subgroup (GF K n)} {φ : G K n → ℂ} (h : Fix U φ) : Fix U (lift T φ) := fun u hu g => by
  have : (fun x => φ (x, (g * (1, u)).2)) = fun x => φ (x, g.2) := funext fun x => by
    exact (congrArg φ (show ((x, (g * (1, u)).2) : G K n) = (x, g.2) * (1, u) from Prod.ext (mul_one x).symm rfl)).trans (h u hu (x, g.2))
  simp only [lift, this]
  congr 1
  exact mul_one _
theorem finprod_em_eq_finprod_XF_zero {W : ∀ v : Pl K, GLv (Fin m) v → ℂ} {ψ : ∀ v : Pl K, AddChar (Fv K v) Circle} {W' : ∀ v : Pl K, GLv (Fin n) v → ℂ}
    (D : LocalFamilyData ψ 0 W W') (h : n ≤ m) (g : G K n) :
    ∏ᶠ v, W v (cp v (em h g).2) = ∏ᶠ v, NormalisedUnipotentIntegral 0 W v (cp v g.2) := by
  refine finprod_congr fun v => ?_
  obtain ⟨ρ, -, a⟩ := D.gw v
  simp only [NormalisedUnipotentIntegral, RankinSelbergTheory.RootExchange₂.cp_em_eq_emb h, zero_mul, pow_zero, Complex.ofReal_one, one_mul]
  exact (xI_zero h a _).symm
theorem em_eq (h : n ≤ m) (g : G K n) : em h g = (archimedeanEmbedding h g.1, (em h g).2) := Prod.ext (RankinSelbergTheory.RootExchange₂.fst_em h g) rfl
theorem dirLow {ν : Measure (ArchimedeanGL₃ K n)} (S : Sec) (hν : IsSec ν) {Ω : Set (ArchimedeanGL₃ K n)} (hΩ : IsCompact Ω)
    (hΩa : ∀ x ∈ Ω, 1 / 2 ≤ adI x ∧ adI x ≤ 2) {f b : ArchimedeanGL₃ K n → ℂ} (hf : Continuous f) (hb : Continuous b) (f1 : f 1 = 1)
    (hfN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖) (hbN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖b (u * x)‖ = ‖b x‖)
    (hfb : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * b (u * x) = f x * b x)
    (hs : ∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) (hbΩ : ∀ x ∈ Ω, 1 / 2 ≤ (b x).re) {c : ℝ} (c0 : 0 < c)
    (x y : ℝ) (e : ℂ) (he : e.im = 0) :
    ∃ δ, Low x y δ fun t s => (c : ℂ) * ∫ h, f h * ((adI h : ℝ) : ℂ) ^ (-(t * Complex.I)) * b h * ((adI h : ℝ) : ℂ) ^ (s - e) ∂ν := by
  obtain ⟨M, M0, hM⟩ := low S hν hΩ hΩa hf hb f1 hfN hfb hs hbΩ
  obtain ⟨s1, -, -⟩ := (S K n).2 ν hν
  have hsat : ∀ h, f h ≠ 0 → h ∈ sat' Ω := fun h e => by
    obtain ⟨u, hu, ρ, hρ, r, -⟩ := hs h e; exact ⟨u, hu, ρ, hρ, r⟩
  have hadI : ∀ h, f h ≠ 0 → 1 / 2 ≤ adI h ∧ adI h ≤ 2 := fun h e => by
    obtain ⟨u, hu, ρ, hρ, rfl, -⟩ := hs h e; rw [archimedeanAbsDet_unipotent_mul hu]; exact hΩa ρ hρ
  let E := |x - e.re| + |y - e.re|
  refine ⟨c * (1 / 2 * (2 : ℝ) ^ (-E) * M), by positivity, fun t => ?_, fun s h1 h2 => ?_⟩
  · have I : Integrable (fun h => f h * ((adI h : ℝ) : ℂ) ^ (-(t * Complex.I)) * b h) ν := by
      refine int_sat hΩ (s1 Ω hΩ) ((hf.mul (cpow_cont _)).mul hb) (fun u hu x => ?_) fun x e => hsat x (left_ne_zero_of_mul (left_ne_zero_of_mul e))
      simp only [norm_mul, archimedeanAbsDet_unipotent_mul hu, hfN u hu, hbN u hu]
    exact (differentiable_integral_mul_archimedeanAbsDet_cpow I (fun h e => hadI h (left_ne_zero_of_mul (left_ne_zero_of_mul e))) e).const_mul _
  · have er : |s.re - e.re| ≤ E := by
      refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [E]
      · have := neg_abs_le (x - e.re); have := abs_nonneg (y - e.re); linarith
      · have := le_abs_self (y - e.re); have := abs_nonneg (x - e.re); linarith
    have a : (fun h => f h * ((adI h : ℝ) : ℂ) ^ (-(s.im * Complex.I)) * b h * ((adI h : ℝ) : ℂ) ^ (s - e)) =
        fun h => f h * b h * ((adI h : ℝ) : ℂ) ^ ((s.re - e.re : ℝ) : ℂ) := funext fun h => by
      have : ((s.re - e.re : ℝ) : ℂ) = -(s.im * Complex.I) + (s - e) := Complex.ext (by simp) (by simp [he])
      rw [this, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 (archimedeanAbsDet_pos h).ne')]; ring
    simp only [a]
    have q := (hM E _ er).2
    calc c * (1 / 2 * (2 : ℝ) ^ (-E) * M) ≤ c * (∫ h, f h * b h * ((adI h : ℝ) : ℂ) ^ ((s.re - e.re : ℝ) : ℂ) ∂ν).re :=
          mul_le_mul_of_nonneg_left q c0.le
      _ ≤ c * ‖∫ h, f h * b h * ((adI h : ℝ) : ℂ) ^ ((s.re - e.re : ℝ) : ℂ) ∂ν‖ :=
          mul_le_mul_of_nonneg_left (Complex.re_le_norm _) c0.le
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos c0]
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
theorem dirLt (hK : KirillovTrick) (hF : FacEx) (hI : GlobalIntegralEntire) (hU : CuspidalUnfolding) (hE : Euler) : DirLt := by
  intro K _ _ n m π π' x y hn hnm hu hu'
  obtain ⟨hl, hs, w, wc, w1, wN, wF⟩ := hF K m π true (by omega) hu
  obtain ⟨hl', hs', w', wc', w1', wN', wF'⟩ := hF K n π' false hn hu'
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, hD⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 n
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  obtain ⟨x₀, hx₀⟩ := hU K n m hnm true μ D DN hn hμ hD hDN
  have Uo : IsOpen {h : ArchimedeanGL₃ K n | 1 / 2 < (w' h).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp wc')).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1) ⟨by simp [w1']; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, T, fc, f1, fN, fs, hgood, hwk, hsem⟩ := hK K n m hnm true Ω (mem_interior_iff_mem_nhds.1 h1)
  have fN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖ := fun u hu x => by rw [fN u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have wN'' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖w' (u * x)‖ = ‖w' x‖ := fun u hu x => by rw [wN' u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have fw : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * w' (u * x) = f x * w' x := fun u hu x => by
    rw [fN u hu, wN' u hu]; linear_combination (f x * w' x) * archimedeanCharacter_true_mul_false u
  set e : ℂ := ((m : ℂ) - n) / 2 with he
  obtain ⟨δ, hδ⟩ := dirLow L1.sec hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc wc' f1 fN' wN'' fw fs
    (fun h hh => (hΩU hh).1.le) c0 x y e (by simp [he])
  refine ⟨δ, _, hδ, fun W W' hW hW' => ?_⟩
  obtain ⟨φ, -, hφ, eφ⟩ := wF π hu hs W hW
  obtain ⟨φ', -, hφ', eφ'⟩ := wF' π' hu' hs' W' hW'
  have Dd : LocalFamilyData psi 0 W W' := localFamilyData_of_admissible (by omega) (fun v => GW_psi_of_generic_true (hl v).1 (hl v).2.2) (fun v => GW_psi_inv_of_generic_false (hl' v).1 (hl' v).2.2) hW hW'
  obtain ⟨U, Uo, Uf⟩ := hφ.lev
  obtain ⟨B', mg⟩ := mg0 hφ'
  obtain ⟨k, C, hC⟩ := hI K n m hnm true U μ D 0 x y hn Uo hμ hD
  obtain ⟨k', N, C', hC'⟩ := hsem k
  obtain ⟨B, hB⟩ := hφ.bd k'
  have sc : ∀ t, IsSmoothBoundedCuspidal (lift (T t) φ) := fun t => (hgood t).sc φ hφ
  have sem := fun t => hC' t φ B hφ hB
  have main := fun t => hC _ _ φ' B' (sc t) (fix_lift Uf) (sem t) hφ'.toAu mg
  have key : ∀ (t : ℝ) (s : ℂ) (h : G K n), PartialWhittakerCoefficient (χb K true) 1 (lift (T t) φ) (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h *
      ((ad h : ℝ) : ℂ) ^ (s - e) =
      pW (fun x => f x * ((adI x : ℝ) : ℂ) ^ (-(t * Complex.I)) * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) (LocalIntegrand 0 W W' s) h := fun t s h => by
    rw [← Dd.global_integrand_eq_pureTensor_localIntegrand s (fun x => f x * ((adI x : ℝ) : ℂ) ^ (-(t * Complex.I))) w' h, em_eq hnm.le h, hwk t φ hφ h.1, eφ]
    simp only [Bool.not_true]
    rw [eφ', pW, pW]
    simp only [w1, one_mul]
    rw [finprod_em_eq_finprod_XF_zero Dd hnm.le h]
  refine ⟨fun t => GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D (lift (T t) φ) φ', x₀, C * (C' * B) * B', N, fun t => (main t).1, fun s a b => ?_, fun s hs₀ => ?_⟩
  · have := ((main s.im).2 s a b).1
    calc _ ≤ _ := this
      _ = _ := by ring
  · have hi := fun t => hx₀ _ φ' (sc t) hφ' s hs₀
    have hk : ∀ t, (fun h => PartialWhittakerCoefficient (χb K true) 1 (lift (T t) φ) (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h *
        ((ad h : ℝ) : ℂ) ^ (s - e)) = _ := fun t => funext (key t s)
    have ee := fun t : ℝ => Dd.euler hEc s (f := fun x => f x * ((adI x : ℝ) : ℂ) ^ (-(t * Complex.I)) * w' x * ((adI x : ℝ) : ℂ) ^ (s - e))
      (fun _ => ⟨((fc.mul (cpow_cont _)).mul wc').mul (cpow_cont _), fun u hu x => by
        simp only [archimedeanAbsDet_unipotent_mul hu]; linear_combination (((adI x : ℝ) : ℂ) ^ (-(t * Complex.I)) * ((adI x : ℝ) : ℂ) ^ (s - e)) * fw u hu x⟩)
      (by simpa only [← hk t] using (hi t).1) (fun z => by
        have := congrFun z 1
        simp [f1, w1', archimedeanAbsDet_one] at this)
    obtain ⟨a, ha, -⟩ := ee 0
    refine ⟨a, ha, fun t => ?_⟩
    obtain ⟨a', ha', e2⟩ := ee t
    obtain rfl := ha'.unique ha
    refine (hi t).2.trans ?_
    rw [hk t, e2]
    simp
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.ArchimedeanUnfolding₂
open scoped ENNReal NNReal ComplexConjugate Classical
open AutomorphicRepresentationsGL SymplecticTransfer
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular)
instance instBorelSpaceUnitsComplex : BorelSpace ℂˣ := ⟨(borel_comap (f := Units.val) (t := inferInstance)).symm.trans (congrArg (@borel ℂˣ) Units.isEmbedding_val₀.eq_induced.symm)⟩
instance instBorelSpaceUnitsNNReal : BorelSpace ℝ≥0ˣ := ⟨((congrArg (MeasurableSpace.comap Units.val) (BorelSpace.measurable_eq (α := ℝ≥0))).trans
  (borel_comap (f := Units.val) (t := inferInstance)).symm).trans (congrArg (@borel ℝ≥0ˣ) Units.isEmbedding_val₀.eq_induced.symm)⟩
instance instSecondCountableTopologyUnitsComplex : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
instance instSecondCountableTopologyUnitsNNReal : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
abbrev G2 := GL (Fin 2) ℂ
def r2 (x : Fin 2 → ℂ) : ℝ := Complex.normSq (x 0) + Complex.normSq (x 1)
def sM (l : ℂ) (x : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![l * conj (x 1), -(l * conj (x 0)); x 0, x 1]
theorem r2_c (x : Fin 2 → ℂ) : (r2 x : ℂ) = x 0 * conj (x 0) + x 1 * conj (x 1) := by simp [r2, Complex.mul_conj]
theorem det_auxMatrix (l x) : (sM l x).det = l * r2 x := by rw [sM, det_fin_two_of, r2_c]; ring
theorem r2_cont : Continuous r2 := by unfold r2; fun_prop
theorem r2_nn (x) : 0 ≤ r2 x := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
theorem r2_pos (h : G2) : 0 < r2 (h.val 1) := (r2_nn _).lt_of_ne' fun e => h.det_ne_zero (by
  have := (add_eq_zero_iff_of_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)).1 e
  rw [det_fin_two, Complex.normSq_eq_zero.1 this.1, Complex.normSq_eq_zero.1 this.2]; simp)
theorem r2_ne (h : G2) : (r2 (h.val 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (r2_pos h).ne'
def tt (h : G2) : ℂˣ := Units.mk0 (h.val.det / r2 (h.val 1)) (div_ne_zero h.det_ne_zero (r2_ne h))
def rho (h : G2) : ℝ≥0ˣ := Units.mk0 ⟨r2 (h.val 1), r2_nn _⟩ fun e => (r2_pos h).ne' (congrArg NNReal.toReal e)
theorem tt_rho (h : G2) : h.val.det = tt h * ((rho h).val : ℝ) := (div_mul_cancel₀ _ (r2_ne h)).symm
theorem row_cont : Continuous fun h : G2 => h.val 1 := continuous_pi fun j => Units.continuous_val.matrix_elem 1 j
theorem tt_cont : Continuous tt := Units.isEmbedding_val₀.continuous_iff.2
  (Units.continuous_val.matrix_det.div (Complex.continuous_ofReal.comp (r2_cont.comp row_cont)) r2_ne)
theorem rho_cont : Continuous rho := Units.isEmbedding_val₀.continuous_iff.2 ((r2_cont.comp row_cont).subtype_mk _)
def uy (y : ℂ) : G2 := ⟨!![1, y; 0, 1], !![1, -y; 0, 1], by simp [one_fin_two], by simp [one_fin_two]⟩
theorem uniT_uy (y) : UniT (uy y) := fun i j => by fin_cases i <;> fin_cases j <;> simp [uy]
theorem uni_eq {u : G2} (h : UniT u) : u = uy (u.val 0 1) := Units.ext (Matrix.ext fun i j => by
  fin_cases i <;> fin_cases j <;> simp [uy, h 0 0, h 1 0, h 1 1])
theorem uy_map_add (y z) : uy (y + z) = uy y * uy z := Units.ext (by simp [uy, add_comm])
theorem continuous_uy : Continuous uy := gl_emb.continuous_iff.2 (continuous_matrix fun i j => by
  fin_cases i <;> fin_cases j <;> simp [uy] <;> fun_prop)
theorem dec (h : G2) : ∃ y, h.val = (uy y).val * sM (tt h) (h.val 1) := by
  refine ⟨(h.val 0 0 * conj (h.val 1 0) + h.val 0 1 * conj (h.val 1 1)) / r2 (h.val 1), Matrix.ext fun i j => ?_⟩
  have := r2_ne h
  have e := r2_c (h.val 1)
  fin_cases i <;> fin_cases j <;> simp [uy, sM, tt, det_fin_two, mul_apply, Fin.sum_univ_two] <;> field_simp <;>
    rw [e] <;> ring
theorem lastRow_unipotent_mul₂ (y) (h : G2) : (uy y * h).val 1 = h.val 1 := funext fun j => by simp [uy, mul_apply, Fin.sum_univ_two]
theorem tt_N {u : G2} (hu : UniT u) (h) : tt (u * h) = tt h ∧ rho (u * h) = rho h := by
  rw [uni_eq hu]
  exact ⟨Units.ext (by simp only [tt, Units.val_mk0, lastRow_unipotent_mul₂]; simp [(uniT_uy _).det]), Units.ext (by simp only [rho, lastRow_unipotent_mul₂])⟩
abbrev Q1 := ℂˣ × ℝ≥0ˣ
theorem sq_ne (r : ℝ≥0ˣ) : ((√(r.val : ℝ) : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (NNReal.coe_pos.2 r.ne_zero.bot_lt)).ne'
def tq (q : Q1) : G2 := dg ![q.1 * Units.mk0 _ (sq_ne q.2), Units.mk0 _ (sq_ne q.2)]
theorem coordinates_torus_mul (q : Q1) (h : G2) : (tt (tq q * h), rho (tq q * h)) = q * (tt h, rho h) := by
  have s : ((√(q.2.val : ℝ) : ℝ) : ℂ) * √(q.2.val : ℝ) = (q.2.val : ℝ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (NNReal.coe_nonneg _)]
  have e : r2 ((tq q * h).val 1) = q.2.val * r2 (h.val 1) := by
    simp [tq, diagonalGL_val, r2, diagonal_mul, mul_add]
  have z : ((q.2.val : ℝ) : ℂ) ≠ 0 := by simp
  refine Prod.ext (Units.ext ?_) (Units.ext (NNReal.eq e))
  have := r2_ne h
  simp only [tt, Units.val_mk0, e, Prod.fst_mul, Units.val_mul q.1]
  rw [Units.val_mul, det_mul]
  simp only [tq, diagonalGL_val, det_diagonal, Fin.prod_univ_two, cons_val_zero, cons_val_one, Units.val_mul, Units.val_mk0,
    mul_assoc _ ((√(q.2.val : ℝ) : ℝ) : ℂ), s]
  push_cast; field_simp
theorem torus_conj_unipotent (q : Q1) (y) : (tq q)⁻¹ * uy y * tq q = uy ((q.1⁻¹ : ℂˣ) * y) := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  exact Units.ext (Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;> simp [uy, tq, diagonalGL_val, mul_diagonal, diagonal_mul]; field_simp)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
instance : IsEmpty (RP K) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
def jA : (CP K → GL (Fin n) ℂ) →* ArchimedeanGL₃ K n := MonoidHom.inr _ _
theorem complexPlacesEmbedding_snd (g : ArchimedeanGL₃ K n) : jA g.2 = g := Prod.ext (Subsingleton.elim _ _) rfl
theorem continuous_complexPlacesEmbedding : Continuous (jA : _ → ArchimedeanGL₃ K n) := continuous_const.prodMk continuous_id
theorem complexPlacesEmbedding_unipotent_iff {u : CP K → GL (Fin n) ℂ} : IsArchimedeanUnitriangular (jA u : ArchimedeanGL₃ K n) ↔ ∀ v, UniT (u v) := ⟨fun h => h.2, fun h => ⟨isEmptyElim, h⟩⟩
theorem archimedeanAbsDet_eq_prod_complex (g : ArchimedeanGL₃ K n) : adI g = ∏ v, ‖(g.2 v).val.det‖ ^ 2 := by simp [adI, ad, abI, adelicDet]
def p2 (g : ArchimedeanGL₃ K 2) (v : CP K) : Q1 := (tt (g.2 v), rho (g.2 v))
def p1 (g : ArchimedeanGL₃ K 1) (v : CP K) : ℂˣ := GeneralLinearGroup.det (g.2 v)
def w2 : (CP K → Q1) →* ℝ≥0 where
  toFun q := ∏ v, ‖(q v).1.val‖₊ ^ 2
  map_one' := by simp
  map_mul' a b := by simp [mul_pow, Finset.prod_mul_distrib]
def eN (y : CP K → ℂ) : ArchUnipotent K 2 := ⟨jA fun v => uy (y v), L1.mem_archimedeanUnipotent_iff.2 (complexPlacesEmbedding_unipotent_iff.2 fun _ => uniT_uy _)⟩
def eH : (CP K → ℂ) ≃ₜ ArchUnipotent K 2 where
  toFun := eN
  invFun u v := (u.1.2 v).val 0 1
  left_inv y := rfl
  right_inv u := Subtype.ext ((congrArg jA (funext fun v => (uni_eq ((L1.mem_archimedeanUnipotent_iff.1 u.2).2 v)).symm)).trans (complexPlacesEmbedding_snd _))
  continuous_toFun := (continuous_complexPlacesEmbedding.comp (continuous_pi fun v => continuous_uy.comp (continuous_apply v))).subtype_mk _
  continuous_invFun := continuous_pi fun v => (Units.continuous_val.comp ((continuous_apply v).comp
    (continuous_snd.comp continuous_subtype_val))).matrix_elem 0 1
theorem eH_map_add (y z : CP K → ℂ) : eH (y + z) = eH y * eH z :=
  Subtype.ext ((congrArg jA (funext fun v => uy_map_add _ _)).trans (map_mul jA _ _))
instance : (Measure.map (eH (K := K)) volume).IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := Measure.IsFiniteMeasureOnCompacts.map _ eH
  toIsOpenPosMeasure := eH.continuous.isOpenPosMeasure_map eH.surjective
  map_mul_left_eq_self u := by
    obtain ⟨y, rfl⟩ := eH.surjective u
    rw [Measure.map_map (by fun_prop) eH.continuous.measurable, show (fun x => eH y * x) ∘ eH = eH ∘ fun z => y + z from
      funext fun z => (eH_map_add y z).symm, ← Measure.map_map eH.continuous.measurable (by fun_prop), map_add_left_eq_self]
theorem vol_mul (c : CP K → ℂˣ) (φ : (CP K → ℂ) → ℝ≥0∞) (hφ : Measurable φ) :
    ∫⁻ y : CP K → ℂ, φ (fun v => ((c v)⁻¹ : ℂˣ) * y v) = (∏ v, ‖(c v).val‖₊ ^ 2 : ℝ≥0) * ∫⁻ y, φ y := by
  let f : (CP K → ℂ) →ₗ[ℝ] CP K → ℂ := LinearMap.pi fun v => (Algebra.lmul ℝ ℂ ((c v)⁻¹ : ℂˣ)).comp (LinearMap.proj v)
  have d : LinearMap.det f = (∏ v, ‖(c v).val‖ ^ 2)⁻¹ := by
    rw [LinearMap.det_pi, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun v _ => by
      rw [← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]; simp
  have p : 0 < ∏ v, ‖(c v).val‖ ^ 2 := Finset.prod_pos fun v _ => pow_pos (norm_pos_iff.2 (c v).ne_zero) 2
  have := lintegral_map (μ := volume) hφ f.continuous_of_finiteDimensional.measurable
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [d]; positivity), lintegral_smul_measure, d, inv_inv,
    abs_of_pos p] at this
  refine this.symm.trans ?_
  rw [smul_eq_mul, ← ENNReal.ofReal_coe_nnreal]; simp
theorem cpt_G {M : Set (Matrix (Fin n) (Fin n) ℂ)} (h : IsCompact M) (d : ∀ x ∈ M, x.det ≠ 0) :
    IsCompact {g : ArchimedeanGL₃ K n | ∀ v, (g.2 v).val ∈ M} := by
  have := (isCompact_univ_pi fun _ : CP K => gl_emb.isInducing.isCompact_preimage' h fun x hx =>
    ⟨GeneralLinearGroup.mkOfDetNeZero x (d x hx), rfl⟩).image (continuous_complexPlacesEmbedding (K := K))
  convert this using 1
  exact Set.ext fun g => ⟨fun e => ⟨g.2, fun v _ => e v, complexPlacesEmbedding_snd g⟩, by rintro ⟨y, e, rfl⟩; exact fun v => e v trivial⟩
theorem ms2 (η : Measure (CP K → Q1)) [η.IsHaarMeasure] : ∃ ν, IsSec ν ∧ ∃ c : ℝ, 0 < c ∧ Push ν p2 w2 η c := by
  let l := Measure.map (eH (K := K)) volume
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant l
  obtain ⟨ν, s, q⟩ := L1.sec_gen_ex (N := ArchUnipotent K 2) L1.isClosed_archimedeanUnipotent Measure.haar l
  refine ⟨ν, ⟨s, _, l, inferInstance, inferInstance, q⟩, push L1.isClosed_archimedeanUnipotent q (continuous_pi fun v =>
    (tt_cont.prodMk rho_cont).comp ((continuous_apply v).comp continuous_snd))
    (fun u hu g => funext fun v => Prod.ext (tt_N ((L1.mem_archimedeanUnipotent_iff.1 hu).2 v) _).1 (tt_N ((L1.mem_archimedeanUnipotent_iff.1 hu).2 v) _).2) w2
    (continuous_finsetProd _ fun v _ => by fun_prop) (fun q => ⟨jA fun v => tq (q v), fun g => funext fun v => coordinates_torus_mul _ _,
      fun φ hφ => ?_⟩) (fun C hC => ?_) η⟩
  · rw [lintegral_map (by fun_prop) eH.continuous.measurable, lintegral_map (by fun_prop) eH.continuous.measurable]
    refine Eq.trans (lintegral_congr fun y => ?_) (vol_mul (fun v => (q v).1) (fun y => φ (eH y).1)
      (hφ.comp (continuous_subtype_val.comp eH.continuous).measurable))
    exact congrArg φ (Prod.ext (Subsingleton.elim _ _) (funext fun v => torus_conj_unipotent _ _))
  · have c1 : IsCompact (⋃ v, (fun q : CP K → Q1 => ((q v).1.val, ((q v).2.val : ℝ))) '' C) :=
      isCompact_iUnion fun v => hC.image (by fun_prop)
    generalize hS : (⋃ v, (fun q : CP K → Q1 => ((q v).1.val, ((q v).2.val : ℝ))) '' C) = S at c1
    have s0 : ∀ z ∈ S, z.1 ≠ 0 ∧ z.2 ≠ 0 := by
      subst hS; rintro _ ⟨_, ⟨v, rfl⟩, q, -, rfl⟩; simp
    have c2 : IsCompact {z : ℂ × (Fin 2 → ℂ) | (z.1, r2 z.2) ∈ S} := by
      obtain ⟨R, hR⟩ := c1.isBounded.subset_closedBall 0
      refine Metric.isCompact_of_isClosed_isBounded (c1.isClosed.preimage (continuous_fst.prodMk (r2_cont.comp continuous_snd)))
        ((Metric.isBounded_closedBall (x := 0) (r := |R| + 1)).subset fun z hz => ?_)
      have := mem_closedBall_zero_iff.1 (hR hz)
      have a := (norm_fst_le _).trans this
      have b := (le_abs_self _).trans ((norm_snd_le _).trans this)
      simp only [r2, Complex.normSq_eq_norm_sq] at a b
      have := le_abs_self R
      refine mem_closedBall_zero_iff.2 (max_le (by linarith) ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_))
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;> nlinarith [sq_nonneg (‖z.2 0‖ - 1), sq_nonneg (‖z.2 1‖ - 1)]
    refine ⟨_, cpt_G (c2.image (f := fun z => sM z.1 z.2) (continuous_matrix fun i j => by
      fin_cases i <;> fin_cases j <;> simp [sM] <;> fun_prop)) ?_, fun g hg => ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [det_auxMatrix]; exact mul_ne_zero (s0 _ hz).1 (Complex.ofReal_ne_zero.2 (s0 _ hz).2)
    · choose y hy using fun v => dec (g.2 v)
      refine ⟨(eN y).1, (eN y).2, (eN y).1⁻¹ * g, fun v => ⟨(tt (g.2 v), (g.2 v).val 1), ?_, ?_⟩, by simp⟩
      · rw [← hS]; exact mem_iUnion.2 ⟨v, _, hg, rfl⟩
      · exact ((Units.inv_mul_eq_iff_eq_mul (uy (y v))).2 (hy v)).symm
def sc (t : ℂˣ) : GL (Fin 1) ℂ := GeneralLinearGroup.scalar _ t
theorem sc_det (g : GL (Fin 1) ℂ) : sc (GeneralLinearGroup.det g) = g := Units.ext (Matrix.ext fun i j => by
  simp [sc, Subsingleton.elim i 0, Subsingleton.elim j 0])
theorem unitriangular_fin_one_eq_one {u : GL (Fin 1) ℂ} (h : UniT u) : u = 1 := Units.ext (Matrix.ext fun i j => h i j (Subsingleton.elim j i).le)
theorem p1_cont : Continuous (p1 (K := K)) := continuous_pi fun v => Units.isEmbedding_val₀.continuous_iff.2
  (show Continuous fun g : ArchimedeanGL₃ K 1 => (g.2 v).val.det from Continuous.matrix_det (by fun_prop))
theorem ms1 (η : Measure (CP K → ℂˣ)) [η.IsHaarMeasure] : ∃ ν, IsSec ν ∧ ∃ c : ℝ, 0 < c ∧ Push ν p1 (1 : _ →* ℝ≥0) η c := by
  let l : Measure (ArchUnipotent K 1) := Measure.haar
  have := L1.archimedeanUnipotent_haar_isMulRightInvariant l
  have u1 : ∀ u ∈ ArchUnipotent K 1, u = 1 := fun u hu =>
    Prod.ext (Subsingleton.elim _ _) (funext fun v => unitriangular_fin_one_eq_one ((L1.mem_archimedeanUnipotent_iff.1 hu).2 v))
  obtain ⟨ν, s, q⟩ := L1.sec_gen_ex (N := ArchUnipotent K 1) L1.isClosed_archimedeanUnipotent Measure.haar l
  refine ⟨ν, ⟨s, _, l, inferInstance, inferInstance, q⟩, push L1.isClosed_archimedeanUnipotent q p1_cont
    (fun u hu g => by rw [u1 u hu, one_mul]) 1 continuous_const (fun q => ⟨jA fun v => sc (q v), fun g => funext fun v =>
      Units.ext (by simp [p1, jA, sc]), fun φ hφ => by simp [u1 _ (Subtype.prop _)]⟩) (fun C hC => ?_) η⟩
  refine ⟨_, hC.image (f := fun q => jA fun v => sc (q v)) (continuous_complexPlacesEmbedding.comp (continuous_pi fun v => gl_emb.continuous_iff.2
    (continuous_matrix fun i j => by simp [sc, Subsingleton.elim i j]; fun_prop))), fun g hg =>
      ⟨1, one_mem _, g, ⟨_, hg, ?_⟩, by simp⟩⟩
  simp only [p1, sc_det, complexPlacesEmbedding_snd]
end RankinSelbergTheory.ArchimedeanUnfolding₂
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂ cp_jF_snd localComponent_finiteEmbedding_of_ne₂)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn)
open LocalHarmonicAnalysis.FlathNumberField (jG)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
def tI (y : ArchimedeanGL₃ K n) : ArchimedeanGL₃ K n := (L2.LongWeylElement₂ K n * iT ((y, 1) : G K n)).1
theorem antidiagonal_mul_inverseTranspose_fst (g : G K n) : (L2.LongWeylElement₂ K n * iT g).1 = tI g.1 := by
  rw [tI, Prod.fst_mul, Prod.fst_mul, L2.inverseTranspose_eq_components, L2.inverseTranspose_eq_components]
theorem cp_iT_eq_invT (v : Pl K) (g : G K n) : cp v (iT g).2 = invTranspose (cp v g.2) := by
  rw [L2.inverseTranspose_eq_components]
  refine Units.ext (Matrix.ext fun a b => ?_)
  show _ = ((cp v g.2)⁻¹).val b a
  rw [← map_inv]; rfl
theorem component_globalAntidiagonal (v : Pl K) : cp v (L2.LongWeylElement₂ K n).2 = Jn n _ := by
  show cp v (GeneralLinearGroup.map _ (Jn n K)) = _
  rw [SymplecticTransfer.map_antidiagonalMatrix, SymplecticTransfer.map_antidiagonalMatrix]
theorem cp_Jg_mul_iT (v : Pl K) (g : G K n) : cp v (L2.LongWeylElement₂ K n * iT g).2 = Jn n _ * invTranspose (cp v g.2) := by
  rw [Prod.snd_mul, map_mul, component_globalAntidiagonal, cp_iT_eq_invT]
theorem pW_Jg_mul_iT (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (g : G K n) :
    pW w W (L2.LongWeylElement₂ K n * iT g) = w (tI g.1) * ∏ᶠ v, tilde (W v) (cp v g.2) := by
  rw [pW, antidiagonal_mul_inverseTranspose_fst]
  congr 1
  exact finprod_congr fun v => by rw [cp_Jg_mul_iT, tilde_eq]
theorem inverseTranspose_antidiagonal {A : Type} [CommRing A] : invTranspose (Jn n A) = Jn n A := Units.ext (by
  show ((Jn n A)⁻¹).valᵀ = _
  rw [SymplecticTransfer.Jn_inv_eq_self, SymplecticTransfer.Jn_transpose_eq_self])
theorem inverseTranspose_inverseTranspose₂ {A : Type} [CommRing A] (g : GL (Fin n) A) : invTranspose (invTranspose g) = g := Units.ext (by
  show ((invTranspose g)⁻¹).valᵀ = _
  exact Matrix.transpose_transpose _)
theorem tilde_tilde {v : Pl K} (W : GLv (Fin n) v → ℂ) : tilde (tilde W) = W := funext fun g => by
  rw [tilde_eq, tilde_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, inverseTranspose_antidiagonal, inverseTranspose_inverseTranspose₂, ← mul_assoc, SymplecticTransfer.Jn_mul_self_eq_one, one_mul]
theorem partialWhittakerCoefficient_rightTranslate₃ (χ k) (φ : G K n → ℂ) (g x) : PartialWhittakerCoefficient χ k (SymplecticTransfer.rt x φ) g = PartialWhittakerCoefficient χ k φ (g * x) := RankinSelbergTheory.WhittakerModels.partialWhittakerCoefficient_rightTranslate₂ χ k φ g x
theorem WK_du_eq_pW (I : Inv) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {w W} (e : PartialWhittakerCoefficient (χb K true) 1 φ = pW w W) (h : n ≤ m) :
    PartialWhittakerCoefficient (χb K false) 1 (du n φ) = pW (fun x => w (tI (x * (rationalToAdelicGL₄ K _ (wm K m n)).1)))
      (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) := funext fun g => by
  rw [du, partialWhittakerCoefficient_rightTranslate₃]
  have := ((I K m φ hφ).2.2.2 true (g * rationalToAdelicGL₄ K _ (wm K m n))).1
  rw [Bool.not_true] at this
  rw [this, e]
  refine (pW_Jg_mul_iT w W _).trans ?_
  rw [pW]
  congr 1
  exact finprod_congr fun v => by
    rw [Prod.snd_mul, map_mul, RankinSelbergTheory.RootExchange₂.cp_ratG_wm h]; rfl
theorem partialWhittakerCoefficient_dual_eq_pureTensor (I : Inv) {φd : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φd) {wd} {W : ∀ v : Pl K, GLv (Fin m) v → ℂ}
    (e : PartialWhittakerCoefficient (χb K false) 1 φd = pW wd (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v)))) (h : n ≤ m) :
    PartialWhittakerCoefficient (χb K true) 1 (ti (SymplecticTransfer.rt (rationalToAdelicGL₄ K _ (wm K m n))⁻¹ φd)) =
      pW (fun x => wd (tI x * ((rationalToAdelicGL₄ K _ (wm K m n))⁻¹).1)) W := funext fun g => by
  have s := (I K m φd hφ).2.2.1 (rationalToAdelicGL₄ K _ (wm K m n))⁻¹
  have := ((I K m _ s).2.2.2 false g).1
  rw [Bool.not_false] at this
  have e1 : rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn m K) * iT g = L2.LongWeylElement₂ K m * iT g := rfl
  rw [this, partialWhittakerCoefficient_rightTranslate₃, e, pW, pW, e1, Prod.fst_mul, antidiagonal_mul_inverseTranspose_fst]
  congr 1
  refine finprod_congr fun v => ?_
  show tilde (W v) (cp v _ * partialLongWeylElement₂ m n v) = _
  rw [Prod.snd_mul, map_mul, cp_Jg_mul_iT, Prod.snd_inv, map_inv, RankinSelbergTheory.RootExchange₂.cp_ratG_wm h,
    inv_mul_cancel_right, ← tilde_eq (tilde (W v)), tilde_tilde]
theorem du_ti_rt_inv_eq_self {φd : G K m → ℂ} : du n (ti (SymplecticTransfer.rt (rationalToAdelicGL₄ K _ (wm K m n))⁻¹ φd)) = φd := funext fun g => by
  simp [du, ti, SymplecticTransfer.rt, RankinSelbergTheory.adelicInvTranspose_adelicInvTranspose]
theorem lift_pureTensor {T : Op K m} (hT : ∀ (c : ℂ) w, T (c • w) = c • T w) (wt : ArchimedeanGL₃ K m → ℂ) (A : ∀ v : Pl K, GLv (Fin m) v → ℂ) :
    lift T (pW wt A) = pW (T wt) A := funext fun g => by
  have : (fun x => pW wt A (x, g.2)) = (∏ᶠ v, A v (cp v g.2)) • wt := funext fun x => by simp [pW, mul_comm]
  show T (fun x => pW wt A (x, g.2)) g.1 = _
  rw [this, hT]
  simp [pW, mul_comm]
theorem partialWhittakerCoefficient_archimedean_translate {χ} {φ : G K m → ℂ} {w W} (e : PartialWhittakerCoefficient χ 1 φ = pW w W) (g₀ : ArchimedeanGL₃ K m) :
    PartialWhittakerCoefficient χ 1 (SymplecticTransfer.rt ((g₀, 1) : G K m) φ) = pW (fun x => w (x * g₀)) W := funext fun g => by
  rw [partialWhittakerCoefficient_rightTranslate₃, e, pW, pW]; simp
theorem ex_pt {F : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS F) (hn : ∀ v, F v ≠ 0) : ∃ a : GF K n, ∏ᶠ v, F v (cp v a) ≠ 0 := by
  have hx : ∀ v, ∃ x, F v x ≠ 0 := fun v => Function.ne_iff.1 (hn v)
  choose x hx using hx
  have key : ∀ S : Finset (Pl K), ∃ a : GF K n, ∀ v, cp v a = if v ∈ S then x v else 1 := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, fun v => by simp⟩
    | insert v S hv ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨(finitePlaceEmbeddingGL v (x v * (cp v a)⁻¹)).2 * a, fun w => ?_⟩
      by_cases e : w = v
      · subst e; simp [map_mul, cp_jF_snd]
      · rw [map_mul, localComponent_finiteEmbedding_of_ne₂ e, one_mul, ha]; simp [e]
  have hf := Filter.eventually_cofinite.1 h
  obtain ⟨a, ha⟩ := key hf.toFinset
  refine ⟨a, ?_⟩
  rw [finprod_eq_prod _ (finite_mulSupport_cp_of_aeS h a)]
  refine Finset.prod_ne_zero_iff.2 fun v _ => ?_
  rw [ha]
  split_ifs with e
  · exact hx v
  · have := (hf.mem_toFinset.not.1 e)
    simp only [Set.mem_ofPred_eq, not_not] at this
    rw [this.1]; exact one_ne_zero
theorem archimedeanEmbedding_fst (h : n ≤ m) (x : ArchimedeanGL₃ K n) (w) : (archimedeanEmbedding (K := K) h x).1 w = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (x.1 w) :=
  RankinSelbergTheory.RootExchange₂.emb_map _ h _
theorem archimedeanEmbedding_snd (h : n ≤ m) (x : ArchimedeanGL₃ K n) (w) : (archimedeanEmbedding (K := K) h x).2 w = LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (x.2 w) :=
  RankinSelbergTheory.RootExchange₂.emb_map _ h _
theorem em_arch (h : n ≤ m) (x : ArchimedeanGL₃ K n) : em h ((x, 1) : G K n) = (archimedeanEmbedding h x, 1) := Prod.ext rfl
  (AutomorphicRepresentationsGL.Loc.gl_ext fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]; simp)
theorem archimedeanEmbedding_unipotent (h : n ≤ m) {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular (archimedeanEmbedding (K := K) h u) :=
  ⟨fun w => by rw [archimedeanEmbedding_fst]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (hu.1 w), fun w => by rw [archimedeanEmbedding_snd]; exact LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_uni _ (hu.2 w)⟩
theorem cb_emI_eq (h : n ≤ m) (b) (u : ArchimedeanGL₃ K n) : cb b (archimedeanEmbedding (K := K) h u) = cb b u := by
  simp only [cb, genericUnipotentCharacter, archimedeanEmbedding_fst, archimedeanEmbedding_snd, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_sup]
theorem whittakerCoeff_archimedean_unipotent_mul (b) {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {u : ArchimedeanGL₃ K m} (hu : IsArchimedeanUnitriangular u) (g : G K m) :
    PartialWhittakerCoefficient (χb K b) 1 φ ((u, 1) * g) = cb b u * PartialWhittakerCoefficient (χb K b) 1 φ g := by
  obtain ⟨a, e⟩ := RankinSelbergTheory.WhittakerModels.character_archimedeanUnipotent b hu
  have := RankinSelbergTheory.C2.W_V (L2.ps_χb b) (RankinSelbergTheory.C2.pa_of_au hφ.toAu) a g
  rw [e] at this
  rw [← this]
  congr 2
  exact (RankinSelbergTheory.pj_eq_self_of_ad_eq_one (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_unipotent hu)).symm
theorem continuous_equivariant_comp_archimedeanEmbedding {φ : G K m → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {w₀ W} (e : PartialWhittakerCoefficient (χb K true) 1 φ = pW w₀ W) (h : n ≤ m)
    (hW : ∃ a : GF K n, ∏ᶠ v, W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (cp v a)) ≠ 0) :
    Continuous (fun x => w₀ (archimedeanEmbedding h x)) ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ x, w₀ (archimedeanEmbedding h (u * x)) = cb true u * w₀ (archimedeanEmbedding h x) := by
  obtain ⟨a, ha⟩ := hW
  have key : ∀ x, w₀ (archimedeanEmbedding h x) * ∏ᶠ v, W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (cp v a)) = PartialWhittakerCoefficient (χb K true) 1 φ (em h (x, a)) := fun x => by
    rw [e, pW, RankinSelbergTheory.RootExchange₂.fst_em]
    congr 1
    exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_em_eq_emb]
  have k' : ∀ x, w₀ (archimedeanEmbedding h x) = PartialWhittakerCoefficient (χb K true) 1 φ (em h (x, a)) / ∏ᶠ v, W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h (cp v a)) := fun x =>
    eq_div_of_mul_eq ha (key x)
  refine ⟨?_, fun u hu x => ?_⟩
  · simp only [k']
    exact (((RankinSelbergTheory.C2.W_cont (L2.ps_χb true) hφ.cont 1).comp ((RankinSelbergTheory.C2.em_cont h).comp
      (continuous_id.prodMk continuous_const)))).div_const _
  · have e1 : em h (u * x, a) = (archimedeanEmbedding h u, 1) * em h (x, a) := by
      rw [← em_arch, ← map_mul]; simp
    rw [k', k', e1, whittakerCoeff_archimedean_unipotent_mul true hφ (archimedeanEmbedding_unipotent h hu), cb_emI_eq, mul_div_assoc]
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem blockWeylElement_mem_integralGL_of_le (hm : n ≤ m) (v : Pl K) : partialLongWeylElement₂ m n v ∈ IntegralGLSubgroup v (Fin m) := by
  have a : SymplecticTransfer.IsIntegralMatrix₃ v (partialLongWeylElement₂ m n v).val := fun a b => by
    rw [LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.w_val hm]; split_ifs <;> simp
  have e : (partialLongWeylElement₂ m n v)⁻¹ = partialLongWeylElement₂ m n v := inv_eq_of_mul_eq_one_left (LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.w_sq hm)
  exact SymplecticTransfer.mem_integralGLSubgroup.2 ⟨a, by rw [e]; exact a⟩
theorem tilde_cont {v : Pl K} {W : GLv (Fin n) v → ℂ} (h : Continuous W) : Continuous (tilde W) := by
  have : tilde W = fun g => W (Jn n _ * invTranspose g) := funext (tilde_eq W)
  rw [this]
  exact h.comp (continuous_const.mul LocalHarmonicAnalysis.WhittakerTypeLFactors.continuous_inverseTranspose₂)
theorem tilde_N {v : Pl K} {W : GLv (Fin n) v → ℂ} {ψ : AddChar (Fv K v) Circle}
    (h : ∀ u, UniT u → ∀ g, W (u * g) = (ψ⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W g) (u) (hu : UniT u) (g) :
    tilde W (u * g) = (ψ (SymplecticTransfer.supA u.val) : ℂ) * tilde W g := by
  rw [tilde_eq, tilde_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, ← mul_assoc, show Jn n _ * invTranspose u = SymplecticTransfer.starGL u * Jn n _ by
      rw [SymplecticTransfer.starGL_eq, mul_assoc _ (Jn n _), SymplecticTransfer.Jn_mul_self_eq_one, mul_one], mul_assoc, h _ hu.star, SymplecticTransfer.superdiagonalSum_starGL hu,
    AddChar.inv_apply, neg_neg]
theorem tilde_K {v : Pl K} {W : GLv (Fin n) v → ℂ} (h : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) {k} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (g) :
    tilde W (g * k) = tilde W g := by
  rw [tilde_eq, tilde_eq, LocalHarmonicAnalysis.MirabolicRankinSelberg.inverseTranspose_mul₃, ← mul_assoc, h _ (inverseTranspose_mem_integralGL₂ hk)]
theorem tilde_one {v : Pl K} {W : GLv (Fin n) v → ℂ} (h : ∀ k ∈ IntegralGLSubgroup v (Fin n), ∀ g, W (g * k) = W g) (e : W 1 = 1) : tilde W 1 = 1 := by
  rw [tilde_eq, show invTranspose (1 : GLv (Fin n) v) = 1 from Units.ext (by simp [invTranspose]), mul_one, ← one_mul (Jn n _), h _ SymplecticTransfer.Jn_mem_integralGL, e]
theorem aeS_tilde {W' : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS W') : AeS fun v => tilde (W' v) := by
  filter_upwards [h] with v a
  exact ⟨tilde_one a.2 a.1, fun k hk g => tilde_K a.2 hk g⟩
theorem localFamilyData_dual {π : Cusp K (Fin m)} (hj : n + j < m) (S : ∀ v, IsIrreducibleGeneric₂ (π.loc v) (psi v)) {W} (hW : Adm true π W)
    {W' : ∀ v : Pl K, GLv (Fin n) v → ℂ} (c : ∀ v, Continuous (W' v))
    (eqv : ∀ v u, UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g) (ae : AeS W') :
    LocalFamilyData (fun v => (psi v)⁻¹) j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) fun v => tilde (W' v) := by
  have h1 : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => by simpa [ψb] using hW.1 v
  have hm : n ≤ m := by omega
  refine ⟨hj, fun v => ⟨_, (S v).contragredient_inv, (S v).dual_mem (h1 v) _⟩, fun v => tilde_cont (c v), fun v u hu g => ?_, aeS_tilde ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram.mono fun v h => unram_inv h, ?_⟩
  · rw [inv_inv]; exact tilde_N (eqv v) u hu g
  · filter_upwards [hW.2] with v a
    have ew : ∀ g, tilde (W v) (g * partialLongWeylElement₂ m n v) = tilde (W v) g := tilde_K a.2 (blockWeylElement_mem_integralGL_of_le hm v)
    refine ⟨⟨fun hu g => whittaker_unipotent_mul₅ ((S v).dual_mem (h1 v) _) hu g, fun {k} hk g => ?_⟩, ?_⟩
    · simp only [SymplecticTransfer.rt, ew]; exact tilde_K a.2 hk g
    · simp only [SymplecticTransfer.rt, ew]; exact tilde_one a.2 a.1
theorem cpt_fin (r : Pl K → ℝ) (h : ∀ᶠ v in cofinite, r v ≤ 1) : ∃ B : Set (FiniteAdeles₄ K), IsCompact B ∧
    ∀ y : FiniteAdeles₄ K, (∀ v, ‖ev v y‖ ≤ r v) → y ∈ B := by
  have ht : ∀ v, ∃ t : Fv K v, t ≠ 0 ∧ r v ≤ ‖t‖ ∧ (r v ≤ 1 → ‖t‖ = 1) := fun v => by
    by_cases e : r v ≤ 1
    · exact ⟨1, one_ne_zero, by simpa using e, fun _ => by simp⟩
    · obtain ⟨t, ht⟩ := NormedField.exists_lt_norm (Fv K v) (r v)
      exact ⟨t, norm_pos_iff.1 (lt_of_lt_of_le (by linarith [not_le.1 e]) ht.le), ht.le, fun c => absurd c e⟩
  choose t t0 t1 t2 using ht
  let d := FiniteAdeles₄.mk' t (h.mono fun v e => (t2 v e).le)
  let d' := FiniteAdeles₄.mk' (fun v => (t v)⁻¹) (h.mono fun v e => by rw [norm_inv, t2 v e, inv_one])
  refine ⟨(fun z => d * z) '' (IntegralFiniteAdeles₃ K : Set (FiniteAdeles₄ K)), isCompact_integralFiniteAdeles₄.image (continuous_const.mul continuous_id), fun y hy => ⟨d' * y, ?_, ?_⟩⟩
  · refine mem_integralFiniteAdeles.2 fun v => ?_
    rw [map_mul, ev_mk', norm_mul, norm_inv]
    have p : 0 < ‖t v‖ := norm_pos_iff.2 (t0 v)
    rw [inv_mul_le_iff₀ p, mul_one]
    exact (hy v).trans (t1 v)
  · refine ext_ev fun v => ?_
    simp only [map_mul, d, d', ev_mk', ← mul_assoc, mul_inv_cancel₀ (t0 v), one_mul]
variable {ψ : ∀ v : Pl K, AddChar (Fv K v) Circle} {A : ∀ v : Pl K, GLv (Fin m) v → ℂ}
  {B : ∀ v : Pl K, GLv (Fin n) v → ℂ}
theorem LocalFamilyData.blk_one (D : LocalFamilyData ψ j A B) (g : GF K n) (x : Fin j → Fin n → FiniteAdeles₄ K) : ∀ᶠ v in cofinite,
    A v (blk m (cp v g) fun a b => ev v (x a b)) = 1 := by
  have hj := D.hj
  filter_upwards [D.ur, D.sa, eventually_localComponent_mem_integral₂ g, eventually_all.2 fun a => eventually_all.2 fun b => ev_int (x a b)] with v a b c d
  rw [spherical_block_eq_ite a b.1 hj, if_pos d]
  have := b.1.K (emb_K (by omega) c) 1
  rw [one_mul] at this
  rw [this, b.2]
theorem LocalFamilyData.supp (D : LocalFamilyData ψ j A B) : ∃ S : Set (FiniteAdeles₄ K), IsCompact S ∧ ∀ x : Fin j → Fin n → FiniteAdeles₄ K, (∃ a b, x a b ∉ S) →
    ∃ v, ∀ g, A v (blk m g fun a b => ev v (x a b)) = 0 := by
  have hr : ∀ v, ∃ r : ℝ, (∀ (g : GLv (Fin n) v) (x : Fin j → Fin n → Fv K v), A v (blk m g x) ≠ 0 → ∀ a b, ‖x a b‖ ≤ r) ∧
      (Unram v (ψ v) → IsSphericalEquivariant (ψ v) (A v) → r ≤ 1) := fun v => by
    by_cases e : Unram v (ψ v) ∧ IsSphericalEquivariant (ψ v) (A v)
    · refine ⟨1, fun g x z => ?_, fun _ _ => le_rfl⟩
      rw [spherical_block_eq_ite e.1 e.2 D.hj] at z
      by_contra c
      exact z (if_neg c)
    · obtain ⟨ρ, S, a⟩ := D.gw v
      obtain ⟨R, hR⟩ := S.x_supp D.hj a
      exact ⟨_, fun g x z => hR g x z, fun p q => absurd ⟨p, q⟩ e⟩
  choose r r1 r2 using hr
  obtain ⟨S, c, hS⟩ := cpt_fin r (by filter_upwards [D.ur, D.sa] with v a b using r2 v a b.1)
  refine ⟨S, c, fun x ⟨a, b, h⟩ => ?_⟩
  have := mt (hS (x a b)) h
  obtain ⟨v, hv⟩ := not_forall.1 this
  exact ⟨v, fun g => by_contra fun z => hv (r1 v g _ z a b)⟩
theorem LocalFamilyData.x_cpt (D : LocalFamilyData ψ j A B) {Θ : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℝ} (hs : HasCompactSupport Θ) :
    ∃ Ω : Set (Fin j → AdelicRowVector K (Fin n)), IsCompact Ω ∧ ∀ x, x ∉ Ω → ∀ g : GF K n,
      (Θ (fun a b => (x a b).1) : ℂ) * ∏ᶠ v, A v (blk m (cp v g) fun a b => ev v (x a b).2) = 0 := by
  obtain ⟨S, Sc, hS⟩ := D.supp
  let C : Set (ArchimedeanCompletionProduct K) := ⋃ a, ⋃ b, (fun x : Fin j → Fin n → ArchimedeanCompletionProduct K => x a b) '' tsupport Θ
  have Cc : IsCompact C := isCompact_iUnion fun a => isCompact_iUnion fun b =>
    hs.isCompact.image ((continuous_apply b).comp (continuous_apply a))
  refine ⟨Set.univ.pi fun _ => Set.univ.pi fun _ => C ×ˢ S, isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => Cc.prod Sc,
    fun x hx g => ?_⟩
  by_cases e : (fun a b => (x a b).1) ∈ tsupport Θ
  · have : ∃ a b, (x a b).2 ∉ S := by
      by_contra c
      push Not at c
      exact hx fun a _ b _ => ⟨Set.mem_iUnion.2 ⟨a, Set.mem_iUnion.2 ⟨b, _, e, rfl⟩⟩, c a b⟩
    obtain ⟨v, hv⟩ := hS (fun a b => (x a b).2) this
    rw [finprod_eq_zero _ v (hv _) (Filter.eventually_cofinite.1 (D.blk_one g fun a b => (x a b).2) |>.subset fun v h c => h c), mul_zero]
  · rw [image_eq_zero_of_notMem_tsupport e]; simp
def IsAdditiveEulerConstant (l : Measure (Fin j → AdelicRowVector K (Fin n))) (lI : Measure (Fin j → Fin n → ArchimedeanCompletionProduct K)) (c : ℝ) : Prop :=
  ∀ (f : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℂ) (F : ∀ v : Pl K, (Fin j → Fin n → AdelicSymplecticBasics.Fv K v) → ℂ), Continuous f → HasCompactSupport f →
    (∀ v, Continuous (F v) ∧ HasCompactSupport (F v)) →
    (∀ᶠ v in cofinite, ∀ x, F v x = if ∀ a b, ‖x a b‖ ≤ 1 then 1 else 0) →
    ∫ x, f (fun a b => (x a b).1) * ∏ᶠ v, F v (fun a b => ev v (x a b).2) ∂l =
      c * (∫ x, f x ∂lI) * ∏ᶠ v, ∫ x, F v x ∂SymplecticTransfer.normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1}
theorem LocalFamilyData.x_int (D : LocalFamilyData ψ j A B) {l lI c} (E : IsAdditiveEulerConstant l lI c) {Θ : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℝ} (hΘ : Continuous Θ)
    (hs : HasCompactSupport Θ) (g : GF K n) :
    ∫ x, (Θ (fun a b => (x a b).1) : ℂ) * ∏ᶠ v, A v (blk m (cp v g) fun a b => ev v (x a b).2) ∂l =
      c * (∫ x, (Θ x : ℂ) ∂lI) * ∏ᶠ v, xI j (A v) (cp v g) := by
  have hj := D.hj
  refine E (fun x => (Θ x : ℂ)) (fun v x => A v (blk m (cp v g) x)) (Complex.continuous_ofReal.comp hΘ)
    (hs.comp_left Complex.ofReal_zero) (fun v => ?_) ?_
  · obtain ⟨ρ, S, a⟩ := D.gw v
    obtain ⟨Ω, hΩ, e⟩ := S.x_cpt hj a
    exact ⟨(S.blk_cont (by omega) a).comp (continuous_const.prodMk continuous_id),
      HasCompactSupport.intro hΩ fun x hx => e _ x hx⟩
  · filter_upwards [D.ur, D.sa, eventually_localComponent_mem_integral₂ g] with v a b c x
    rw [spherical_block_eq_ite a b.1 hj]
    have := b.1.K (emb_K (by omega) c) 1
    rw [one_mul] at this
    rw [this, b.2]
theorem LocalFamilyData.finprod_normalisedUnipotentIntegral (D : LocalFamilyData ψ j A B) (g : GF K n) : ∏ᶠ v, NormalisedUnipotentIntegral j A v (cp v g) =
    (∏ᶠ v : Pl K, ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ)) * ∏ᶠ v, xI j (A v) (cp v g) := by
  refine finprod_mul_distrib (Filter.eventually_cofinite.1 ?_ |>.subset fun v h c => h c)
    (Filter.eventually_cofinite.1 ?_ |>.subset fun v h c => h c)
  · filter_upwards [LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K)] with v c
    simp [selfDualVolume_of_unramified c]
  · filter_upwards [D.eventually_xI_one_eq_one_and_invariant, eventually_localComponent_mem_integral₂ g] with v a c
    have := a.2 _ c 1
    rwa [one_mul, a.1] at this
theorem sd_ne : (∏ᶠ v : Pl K, ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ)) ≠ 0 := by
  have hf : (Function.mulSupport fun v : Pl K => ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ)).Finite :=
    (Filter.eventually_cofinite.1 (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram (F := K))).subset fun v h c => h (by simp [selfDualVolume_of_unramified c])
  rw [finprod_eq_prod _ hf]
  exact Finset.prod_ne_zero_iff.2 fun v _ => LocalHarmonicAnalysis.Ja.selfDualVolume_pow_ne_zero (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_cont v) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_ne v) _
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem archimedeanDualInvolution_one : tI (1 : ArchimedeanGL₃ K n) = (L2.LongWeylElement₂ K n).1 := by
  rw [tI, show ((1, 1) : G K n) = 1 from rfl, RankinSelbergTheory.adelicInvTranspose_one, mul_one]
theorem continuous_archimedeanDualInvolution : Continuous (tI : ArchimedeanGL₃ K n → ArchimedeanGL₃ K n) :=
  continuous_fst.comp (continuous_const.mul (RankinSelbergTheory.continuous_adelicInvTranspose.comp (continuous_id.prodMk continuous_const)))
theorem tI_mul₂ (u x : ArchimedeanGL₃ K n) : tI (u * x) = (adelicOuterInvolution ((u, 1) : G K n)).1 * tI x := by
  have : ((u * x, 1) : G K n) = (u, 1) * (x, 1) := by simp
  rw [tI, this, RankinSelbergTheory.adelicInvTranspose_mul, tI, ← Prod.fst_mul, L2.star_eq_longWeylElement_conj_inverseTranspose]
  simp only [mul_assoc]
  rw [← mul_assoc (L2.LongWeylElement₂ K n) (L2.LongWeylElement₂ K n), L2.Jg_mul_self, one_mul]
theorem star_archimedean_unipotent {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) : IsArchimedeanUnitriangular (adelicOuterInvolution ((u, 1) : G K n)).1 :=
  ⟨fun w => (hu.1 w).star, fun w => (hu.2 w).star⟩
theorem cb_false_starA_eq_cb_true {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) : cb false (adelicOuterInvolution ((u, 1) : G K n)).1 = cb true u := by
  have e1 : ∀ w, supA ((adelicOuterInvolution ((u, 1) : G K n)).1.1 w).val = -supA (u.1 w).val := fun w => SymplecticTransfer.superdiagonalSum_starGL (hu.1 w)
  have e2 : ∀ w, supA ((adelicOuterInvolution ((u, 1) : G K n)).1.2 w).val = -supA (u.2 w).val := fun w => SymplecticTransfer.superdiagonalSum_starGL (hu.2 w)
  simp only [cb, genericUnipotentCharacter, e1, e2, Bool.false_eq_true, if_false, if_true, Complex.neg_re, mul_neg, Finset.sum_neg_distrib, ← neg_add,
    Circle.exp_neg, Circle.coe_inv_eq_conj, Complex.conj_conj]
theorem cpow_inv' {a : ℝ} (ha : 0 < a) (z : ℂ) : (((a⁻¹ : ℝ)) : ℂ) ^ z = (a : ℂ) ^ (-z) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg ha.le]; exact Real.pi_pos.ne), Complex.cpow_neg]
theorem globalIntegral_functional_equation {μ : Measure (G K n)} {D} (hμ : μ.IsHaarMeasure) (hD : IsRationalFundamentalDomain n μ D) (hl : n ≤ n + 1 + j) {φ : G K (n + 1 + j) → ℂ}
    (hφ : IsSmoothBoundedCuspidal φ) {φ' : G K n → ℂ} (hφ' : Au φ') {φ₁ : G K (n + 1 + j) → ℂ} {c : ℝ}
    (hX : ∀ h : G K n, PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hl (iT h)) =
      c * ((ad h : ℝ) : ℂ) ^ (-(j : ℂ)) * PartialWhittakerCoefficient (χb K false) (n + 1) φ₁ (em hl h)) (s : ℂ) :
    GlobalRankinSelbergIntegral₂ hl (χb K true) μ D φ φ' (1 - s) = c * GlobalRankinSelbergIntegral₂ hl (χb K false) μ D φ₁ (ti φ') s := by
  let F : G K n → ℂ := fun g => PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hl g) * φ' g *
    ((ad g : ℝ) : ℂ) ^ ((1 - s) - (((n + 1 + j : ℕ) : ℂ) - n) / 2)
  have inv : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g := fun γ g => by
    have a : γ ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n n K := fun i j hi _ => absurd i.2 (by omega)
    have := RankinSelbergTheory.C2.W_row (L2.ps_χb true) (RankinSelbergTheory.C2.pa_of_au hφ.toAu) (k := n) (by omega) (RankinSelbergTheory.C2.emb_row hl a) (em hl g)
    simp only [F]
    rw [map_mul, RankinSelbergTheory.RootExchange₂.em_rat, show rationalToAdelicGL₄ K _ (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hl γ) * em hl g = (LocalHarmonicAnalysis.StrongMultiplicityOne₂.rG (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hl γ) : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K _).1 * em hl g from rfl, this,
      hφ'.inv, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_rat, one_mul]
  have e := (L2.exists_fundamentalDomain_holds K n μ hμ).2.2.2 D hD F inv
  have e' : GlobalRankinSelbergIntegral₂ hl (χb K true) μ D φ φ' (1 - s) = ∫ g in D, F g ∂μ := rfl
  rw [e', ← e, GlobalRankinSelbergIntegral₂, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g => ?_)
  simp only [F]
  rw [hX g, RankinSelbergTheory.absDet_adelicInvTranspose, cpow_inv' (RankinSelbergTheory.ad_pos g), ti]
  have p : ((ad g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (RankinSelbergTheory.ad_pos g).ne'
  have : ((ad g : ℝ) : ℂ) ^ (s - (((n + 1 + j : ℕ) : ℂ) - n) / 2) = ((ad g : ℝ) : ℂ) ^ (-(j : ℂ)) *
      ((ad g : ℝ) : ℂ) ^ (-((1 - s) - (((n + 1 + j : ℕ) : ℂ) - n) / 2)) := by
    rw [← Complex.cpow_add _ _ p]; congr 1; push_cast; ring
  rw [this]; ring
theorem dualPsi {ν : Measure (ArchimedeanGL₃ K n)} (S : Sec) (hν : IsSec ν) {Ω : Set (ArchimedeanGL₃ K n)} (hΩ : IsCompact Ω)
    (hΩa : ∀ x ∈ Ω, 1 / 2 ≤ adI x ∧ adI x ≤ 2) {f b : ArchimedeanGL₃ K n → ℂ} (hf : Continuous f) (hb : Continuous b) (f1 : f 1 = 1)
    (hfN : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖) (hfb : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * b (u * x) = f x * b x)
    (hs : ∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) {β Kc : ℂ} (hβ : β ≠ 0) (hK : Kc ≠ 0)
    (hbΩ : ∀ x ∈ Ω, 1 / 2 ≤ (b x / β).re) (e : ℂ) :
    Differentiable ℂ (fun s : ℂ => ∫ x, f x * Kc * b x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν) ∧
      ∃ s : ℂ, ∫ x, f x * Kc * b x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν ≠ 0 := by
  obtain ⟨M, M0, hM⟩ := low S hν hΩ hΩa hf (hb.div_const β) f1 hfN (fun u hu x => by
    rw [← mul_div_assoc, ← mul_div_assoc, hfb u hu]) hs hbΩ
  obtain ⟨s1, -, -⟩ := (S K n).2 ν hν
  have hsat : ∀ h, f h ≠ 0 → h ∈ sat' Ω := fun h e => by
    obtain ⟨u, hu, ρ, hρ, r, -⟩ := hs h e; exact ⟨u, hu, ρ, hρ, r⟩
  have hadI : ∀ h, f h ≠ 0 → 1 / 2 ≤ adI h ∧ adI h ≤ 2 := fun h e => by
    obtain ⟨u, hu, ρ, hρ, rfl, -⟩ := hs h e; rw [archimedeanAbsDet_unipotent_mul hu]; exact hΩa ρ hρ
  have I : Integrable (fun h => f h * Kc * b h) ν := by
    refine int_sat hΩ (s1 Ω hΩ) ((hf.mul continuous_const).mul hb) (fun u hu x => ?_) fun x e =>
      hsat x (left_ne_zero_of_mul (left_ne_zero_of_mul e))
    rw [show f (u * x) * Kc * b (u * x) = f x * Kc * b x by linear_combination Kc * hfb u hu x]
  refine ⟨differentiable_integral_mul_archimedeanAbsDet_cpow I (fun h e => hadI h (left_ne_zero_of_mul (left_ne_zero_of_mul e))) e, e, fun z => ?_⟩
  have q := (hM 0 0 (by simp)).2
  have w : ∫ x, f x * Kc * b x * ((adI x : ℝ) : ℂ) ^ (e - e) ∂ν =
      (Kc * β) * ∫ x, f x * (b x / β) * ((adI x : ℝ) : ℂ) ^ ((0 : ℝ) : ℂ) ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [sub_self, Complex.ofReal_zero]
    field_simp
  rw [w] at z
  have z' := (mul_eq_zero.1 z).resolve_left (mul_ne_zero hK hβ)
  rw [z'] at q
  exact absurd q (not_le.2 (by rw [Complex.zero_re]; positivity))
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K] {n m j : ℕ}
theorem dualPair_fun (I : Inv) {T : Op K m} (gT : GoodOp T) {w : ArchimedeanGL₃ K m → ℂ} {W : ∀ v : Pl K, GLv (Fin m) v → ℂ} {φ₀ : G K m → ℂ}
    (h0 : IsSmoothBoundedCuspidal φ₀) (e₀ : PartialWhittakerCoefficient (χb K true) 1 φ₀ = pW w W) (hl : n ≤ m) (g₀ : ArchimedeanGL₃ K m) :
    ∃ ψ₀ φ : G K m → ℂ, IsSmoothBoundedCuspidal ψ₀ ∧ IsSmoothBoundedCuspidal φ ∧
      PartialWhittakerCoefficient (χb K false) 1 ψ₀ = pW (fun x => w (tI (x * (rationalToAdelicGL₄ K _ (wm K m n)).1) * g₀)) (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) ∧
      du n φ = lift T ψ₀ ∧
      PartialWhittakerCoefficient (χb K true) 1 φ = pW (fun x => T (fun y => w (tI (y * (rationalToAdelicGL₄ K _ (wm K m n)).1) * g₀))
        (tI x * ((rationalToAdelicGL₄ K _ (wm K m n))⁻¹).1)) W := by
  have h1 : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((g₀, 1) : G K m) φ₀) := (I K m _ h0).2.2.1 _
  have e₁ := partialWhittakerCoefficient_archimedean_translate e₀ g₀
  have h2 : IsSmoothBoundedCuspidal (du n (SymplecticTransfer.rt ((g₀, 1) : G K m) φ₀)) := (I K m _ (I K m _ h1).1).2.2.1 _
  have e₂ := WK_du_eq_pW I h1 e₁ hl
  have h3 := gT.sc _ h2
  have e₃ : PartialWhittakerCoefficient (χb K false) 1 (lift T (du n (SymplecticTransfer.rt ((g₀, 1) : G K m) φ₀))) =
      pW (T fun x => w (tI (x * (rationalToAdelicGL₄ K _ (wm K m n)).1) * g₀)) (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ m n v) (tilde (W v))) := by
    rw [gT.wk _ _ _ (L2.ps_χb false) h2, e₂, lift_pureTensor gT.hom]
  exact ⟨_, ti (SymplecticTransfer.rt (rationalToAdelicGL₄ K _ (wm K m n))⁻¹ (lift T (du n (SymplecticTransfer.rt ((g₀, 1) : G K m) φ₀)))), h2,
    (I K m _ ((I K m _ h3).2.2.1 _)).1, e₂, du_ti_rt_inv_eq_self, partialWhittakerCoefficient_dual_eq_pureTensor I h3 e₃ hl⟩
theorem almostEverywhereSpherical_comp_embedding (hl : n ≤ m) {W : ∀ v : Pl K, GLv (Fin m) v → ℂ} (h : AeS W) : AeS (n := n) fun v x => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hl x) := by
  filter_upwards [h] with v a
  refine ⟨by simpa using a.1, fun k hk g => ?_⟩
  rw [map_mul, a.2 _ (emb_K hl hk)]
theorem ne_pt {ψ} {W : ∀ v : Pl K, GLv (Fin m) v → ℂ} {W' : ∀ v : Pl K, GLv (Fin n) v → ℂ} (D : LocalFamilyData ψ 0 W W') (hl : n ≤ m) (a : AeS W)
    {s : ℂ} (h : ∀ v, LocalIntegrand 0 W W' s v ≠ 0) : ∃ a : GF K n, ∏ᶠ v, W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hl (cp v a)) ≠ 0 := by
  refine ex_pt (F := fun v x => W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hl x)) (almostEverywhereSpherical_comp_embedding hl a) fun v z => h v (funext fun g => ?_)
  obtain ⟨ρ, -, b⟩ := D.gw v
  simp only [LocalIntegrand, fJ, xI_zero hl b, show W v (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb hl g) = 0 from congrFun z g]
  simp
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open SymplecticTransfer (IntegralGLSubgroup UniT invTranspose Jn Unram supA)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct AdeleRingProduct)
theorem genDual (hK : KirillovDualProductForm) (hF : FacEx) (hI : GlobalIntegralEntire) (hX : RootExchange₃) (hE : Euler) : GenDual := by
  intro K _ _ n m π w' hn hnm hu wc' wN' wJ
  obtain ⟨j, rfl⟩ : ∃ j, m = n + 1 + j := ⟨m - n - 1, by omega⟩
  have hl : n ≤ n + 1 + j := by omega
  obtain ⟨-, -, w, wc, w1, wN, wF⟩ := hF K (n + 1 + j) π true (by omega) hu
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  obtain ⟨D, hD⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 n
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, hEc⟩ := euler_ex hE hμ hDN hν
  let l : Measure (Fin j → AdelicRowVector K (Fin n)) := Measure.addHaar
  let lI : Measure (Fin j → Fin n → ArchimedeanCompletionProduct K) := Measure.addHaar
  have hlh : l.IsAddHaarMeasure := inferInstance
  have hlI : lI.IsAddHaarMeasure := inferInstance
  obtain ⟨c₁, c₁0, hEA⟩ := L1.eulerA K n j l lI hlh hlI
  obtain ⟨c₂, c₂0, hXc⟩ := hX K n j true l hn hlh
  set β : ℂ := w' (tI 1) with hβd
  have hβ : β ≠ 0 := by rw [hβd, archimedeanDualInvolution_one]; exact wJ
  have bc : Continuous fun h => w' (tI h) := wc'.comp continuous_archimedeanDualInvolution
  have Uo : IsOpen {h : ArchimedeanGL₃ K n | 1 / 2 < (w' (tI h) / β).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (bc.div_const β))).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1)
    ⟨by rw [div_self hβ]; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, Θ, T, fc, f1, fN, fs, Θc, Θs, Θ0, Θ1, gT, hwk⟩ := hK K n j false Ω (mem_interior_iff_mem_nhds.1 h1)
  have fN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖ := fun u hu x => by rw [fN u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have fb : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * w' (tI (u * x)) = f x * w' (tI x) := fun u hu x => by
    rw [fN u hu, tI_mul₂, wN' _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
    linear_combination (f x * w' (tI x)) * archimedeanCharacter_true_mul_false u
  let Sd : ℂ := ∏ᶠ v : Pl K, ((selfDualVolume₂ (psi v) ^ (j * n) : ℝ) : ℂ)
  have hSd : Sd ≠ 0 := sd_ne
  have hIθ : (∫ x, (Θ x : ℂ) ∂lI) ≠ 0 := by
    rw [integral_complex_ofReal]
    refine Complex.ofReal_ne_zero.2 (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero Θc Θs Θ0
      (x := 0) (by rw [Θ1]; norm_num)).ne'
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℂ, Kc = c₁ * (∫ x, (Θ x : ℂ) ∂lI) * Sd⁻¹ := ⟨_, rfl⟩
  have Kc0 : Kc ≠ 0 := hKc ▸ mul_ne_zero (mul_ne_zero (by exact_mod_cast c₁0.ne') hIθ) (inv_ne_zero hSd)
  obtain ⟨e, he⟩ : ∃ e : ℂ, e = (((n + 1 + j : ℕ) : ℂ) - n) / 2 := ⟨_, rfl⟩
  obtain ⟨dΨ, sΨ, hsΨ⟩ := dualPsi (ν := ν) L1.sec hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc bc f1 fN' fb fs hβ Kc0
    (fun x hx => (hΩU hx).1.le) e
  obtain ⟨g₀, hg₀⟩ : ∃ g₀, g₀ = (tI (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1)⁻¹ := ⟨_, rfl⟩
  have wt1 : w (tI (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1 * g₀) = 1 := by rw [hg₀, mul_inv_cancel, w1]
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ArchimedeanGL₃ K n → ℂ, a₀ = fun x => T (fun y => w (tI (y * (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1) * g₀))
    (tI (archimedeanEmbedding hl x) * ((rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n))⁻¹).1) := ⟨_, rfl⟩
  refine ⟨fun s => c * ∫ x, a₀ x * w' x * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν,
    fun s => c₂ * (c * ∫ x, f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e) ∂ν), (dΨ.const_mul _).const_mul _, fun z => ?_, ?_⟩
  · have := congrFun z sΨ
    simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero, c₂0.ne', c0.ne', false_or] at this
    exact hsΨ this
  intro π₁ hu₁ hs₁ W φ' W' hW hA
  obtain ⟨hloc₁, -⟩ := hF K (n + 1 + j) π₁ true (by omega) hu₁
  have hg := fun v => GW_psi_of_generic_true (hloc₁ v).1 (hloc₁ v).2.2
  have D₀ : LocalFamilyData psi 0 W W' := ⟨by omega, fun v => ⟨_, hg v, by simpa [ψb] using hW.1 v⟩, hA.cont, hA.eqv, hA.ae,
    LocalHarmonicAnalysis.StrongMultiplicityOne₂.psi_unram, eventually_isSphericalEquivariant_of_admissible hW⟩
  have D₁ := localFamilyData_dual (j := j) (by omega) hg hW hA.cont hA.eqv hA.ae
  obtain ⟨φ₀, -, hφ₀, e₀⟩ := wF π₁ hu₁ hs₁ W hW
  obtain ⟨ψ₀, φ, hψ₀, hφ, e₂, e₅, e₄⟩ := dualPair_fun L2.inv gT hφ₀ e₀ hl g₀
  obtain ⟨r, B', mg⟩ := hA.mg
  obtain ⟨U, Uo', Uf⟩ := hφ.lev
  obtain ⟨k, C, hC⟩ := hI K n (n + 1 + j) hnm true U μ D r 0 0 hn Uo' hμ hD
  obtain ⟨B, hB⟩ := hφ.bd k
  have hdiff := (hC φ B φ' B' hφ Uf hB hA.au mg).1
  have val : ∀ (h : G K n) (x : Fin j → AdelicRowVector K (Fin n)), PartialWhittakerCoefficient (χb K false) 1 (lift T ψ₀) (adelicBlockElement (n + 1 + j) h x) =
      f h.1 * ((Θ fun a b => (x a b).1 : ℂ) * ∏ᶠ v, SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))
        (blk (n + 1 + j) (cp v h.2) fun a b => ev v (x a b).2)) := fun h x => by
    rw [show adelicBlockElement (n + 1 + j) h x = (archimedeanBlockElement _ h.1 fun a b => (x a b).1, (adelicBlockElement (n + 1 + j) h x).2) from
      Prod.ext (RankinSelbergTheory.RootExchange₂.fst_adelicBlockElement hl h x) rfl, hwk ψ₀ hψ₀, e₂, pW]
    simp only [one_mul, wt1]
    rw [mul_assoc]
    congr 2
    exact finprod_congr fun v => by rw [RankinSelbergTheory.RootExchange₂.cp_block_eq_blk hl]
  obtain ⟨Ωx, hΩx, hΩx0⟩ := D₁.x_cpt Θs
  obtain ⟨φ₁, hφ₁, v₁, v₂⟩ := hXc φ hφ ⟨Ωx, hΩx, fun h x hx => by
    simp only [Bool.not_true]; rw [e₅, val, hΩx0 x hx h.2, mul_zero]⟩
  have w₁ : ∀ h : G K n, PartialWhittakerCoefficient (χb K false) 1 φ₁ (em hl h) =
      (f h.1 * Kc) * ∏ᶠ v, NormalisedUnipotentIntegral j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) v (cp v h.2) := fun h => by
    have := v₁ h
    simp only [Bool.not_true] at this
    rw [this, e₅]
    simp only [val]
    rw [integral_const_mul, D₁.x_int hEA Θc Θs h.2, D₁.finprod_normalisedUnipotentIntegral h.2, hKc]
    field_simp
    rfl
  obtain ⟨x₁, hx₁⟩ := hA.u1 hnm μ D DN hμ hD hDN φ hφ
  obtain ⟨x₂, hx₂⟩ := hA.u2 hnm μ D DN hμ hD hDN φ₁ hφ₁
  have hjj : n + 1 + j - n - 1 = j := by omega
  rw [hjj]
  refine ⟨fun s => GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' s, max x₁ x₂, hdiff, fun s hs => ⟨fun a ha => ?_, ?_⟩⟩
  · obtain ⟨hi, he1⟩ := hx₁ s (lt_of_le_of_lt (le_max_left _ _) hs)
    rw [← he] at hi he1
    have key : ∀ h, PartialWhittakerCoefficient (χb K true) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !true) 1 φ' h * ((ad h : ℝ) : ℂ) ^ (s - e) =
        pW (fun x => a₀ x * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) (LocalIntegrand 0 W W' s) h := fun h => by
      rw [he, ← D₀.global_integrand_eq_pureTensor_localIntegrand s a₀ w' h, Bool.not_true, hA.wk, e₄, pW, pW, RankinSelbergTheory.RootExchange₂.fst_em, finprod_em_eq_finprod_XF_zero D₀ hl h, ha₀]
    have hc : (∀ v, LocalIntegrand 0 W W' s v ≠ 0) → Continuous (fun x => a₀ x * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) ∧
        ∀ u, IsArchimedeanUnitriangular u → ∀ g, a₀ (u * g) * w' (u * g) * ((adI (u * g) : ℝ) : ℂ) ^ (s - e) =
          a₀ g * w' g * ((adI g : ℝ) : ℂ) ^ (s - e) := fun hne => by
      obtain ⟨pt, hpt⟩ := ne_pt D₀ hl hW.2 hne
      obtain ⟨ac, aN⟩ := continuous_equivariant_comp_archimedeanEmbedding hφ e₄ hl ⟨pt, hpt⟩
      rw [ha₀]
      refine ⟨(ac.mul wc').mul (cpow_cont _), fun u hu x => ?_⟩
      simp only [archimedeanAbsDet_unipotent_mul hu]
      rw [aN u hu, wN' u hu]
      linear_combination ((T (fun y => w (tI (y * (rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n)).1) * g₀))
        (tI (archimedeanEmbedding hl x) * ((rationalToAdelicGL₄ K _ (wm K (n + 1 + j) n))⁻¹).1)) * w' x * ((adI x : ℝ) : ℂ) ^ (s - e)) * archimedeanCharacter_true_mul_false u
    have ee := D₀.euler' hEc s hc (hi.congr (ae_of_all _ key)) a ha
    refine he1.trans ?_
    rw [integral_congr_ae (ae_of_all _ key), ee]
    simp
  · obtain ⟨hi2, he2⟩ := hx₂ s (lt_of_le_of_lt (le_max_right _ _) hs)
    rw [← he] at hi2 he2
    have key2 : ∀ h, PartialWhittakerCoefficient (χb K false) 1 φ₁ (em hnm.le h) * PartialWhittakerCoefficient (χb K !false) 1 (ti φ') h * ((ad h : ℝ) : ℂ) ^ (s - e) =
        pW (fun x => f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e))
          (LocalIntegrand j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (fun v => tilde (W' v)) s) h := fun h => by
      have pj : pW w' W' (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT h) = w' (tI h.1) * ∏ᶠ v, tilde (W' v) (cp v h.2) := pW_Jg_mul_iT w' W' h
      rw [he, ← D₁.global_integrand_eq_pureTensor_localIntegrand s (fun x => f x * Kc) (fun x => w' (tI x)) h, w₁, Bool.not_false, hA.wt, hA.wk, pj]
    have hc2 : (∀ v, LocalIntegrand j (fun v => SymplecticTransfer.rt (partialLongWeylElement₂ (n + 1 + j) n v) (tilde (W v))) (fun v => tilde (W' v)) s v ≠ 0) →
        Continuous (fun x => f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e)) ∧
        ∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) * Kc * w' (tI (u * g)) * ((adI (u * g) : ℝ) : ℂ) ^ (s - e) =
          f g * Kc * w' (tI g) * ((adI g : ℝ) : ℂ) ^ (s - e) := fun _ => by
      refine ⟨((fc.mul continuous_const).mul bc).mul (cpow_cont _), fun u hu x => ?_⟩
      simp only [archimedeanAbsDet_unipotent_mul hu]
      linear_combination (Kc * ((adI x : ℝ) : ℂ) ^ (s - e)) * fb u hu x
    have h0 : (fun x => f x * Kc * w' (tI x) * ((adI x : ℝ) : ℂ) ^ (s - e)) ≠ 0 := fun z => by
      have := congrFun z 1
      simp only [f1, archimedeanAbsDet_one, Complex.ofReal_one, Complex.one_cpow, mul_one, one_mul, Pi.zero_apply] at this
      exact mul_ne_zero Kc0 hβ (by rw [hβd]; exact this)
    obtain ⟨a, ha, ea⟩ := D₁.euler hEc s hc2 (hi2.congr (ae_of_all _ key2)) h0
    refine ⟨a, ha, ?_⟩
    have v₂' : ∀ h : G K n, PartialWhittakerCoefficient (χb K true) (n + 1) φ (em hl (iT h)) =
        c₂ * ((ad h : ℝ) : ℂ) ^ (-(j : ℂ)) * PartialWhittakerCoefficient (χb K false) (n + 1) φ₁ (em hl h) := fun h => by
      simpa only [Bool.not_true] using v₂ h
    show GlobalRankinSelbergIntegral₂ hnm.le (χb K true) μ D φ φ' (1 - s) = _
    rw [globalIntegral_functional_equation hμ hD hl hφ hA.au v₂' s, he2, integral_congr_ae (ae_of_all _ key2), ea]
    simp
    ring
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.LocalIntegrandEulerProduct
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
theorem dualLt (hG : GenDual) (hF : FacEx) (hU : CuspidalUnfolding) : DualLt := by
  intro K _ _ n m π π' hn hnm hu hu'
  obtain ⟨-, -, w₀, wc, w1, wN, wF'⟩ := hF K n π' false hn hu'
  let g₀ : ArchimedeanGL₃ K n := ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K)).1)⁻¹
  have wc' : Continuous fun x => w₀ (x * g₀) := wc.comp (continuous_id.mul continuous_const)
  have wN' : ∀ u, IsArchimedeanUnitriangular u → ∀ g, w₀ (u * g * g₀) = cb false u * w₀ (g * g₀) := fun u hu g => by rw [mul_assoc, wN u hu]
  have wJ : w₀ ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K)).1 * g₀) ≠ 0 := by simp [g₀, w1]
  obtain ⟨Ψ, Ψd, hd, hne, H⟩ := hG K n m π (fun x => w₀ (x * g₀)) hn hnm hu wc' wN' wJ
  refine ⟨Ψ, Ψd, hd, hne, fun π₁ π₁' hu₁ hu₁' hs₁ hs₁' W W' hW hW' => ?_⟩
  obtain ⟨hloc, -⟩ := hF K n π₁' false hn hu₁'
  obtain ⟨φ₀, -, hφ₀, e₀⟩ := wF' π₁' hu₁' hs₁' W' hW'
  have hφ : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((g₀, 1) : G K n) φ₀) := (L2.inv K n _ hφ₀).2.2.1 _
  have hφt := (L2.inv K n _ hφ).1
  have h2 : ∀ v, W' v ∈ Wh (π₁'.loc v) (psi v)⁻¹ := fun v => by simpa [ψb] using hW'.1 v
  refine H π₁ hu₁ hs₁ W _ W' hW ⟨hφ.toAu, let ⟨B, h⟩ := mg0 hφ; ⟨0, B, h⟩, fun hnm μ D DN hμ hD hDN φ hφ1 => ?_,
    fun hnm μ D DN hμ hD hDN φ hφ1 => ?_, partialWhittakerCoefficient_archimedean_translate e₀ g₀, fun g => ?_, hW'.2,
    fun v => (GW_psi_inv_of_generic_false (hloc v).1 (hloc v).2.2).cont (h2 v), fun v u hu g => whittaker_unipotent_mul₅ (h2 v) hu g⟩
  · obtain ⟨x₀, hx⟩ := hU K n m hnm true μ D DN hn hμ hD hDN
    exact ⟨x₀, hx φ _ hφ1 hφ⟩
  · obtain ⟨x₀, hx⟩ := hU K n m hnm false μ D DN hn hμ hD hDN
    exact ⟨x₀, hx φ _ hφ1 hφt⟩
  · simpa only [Bool.not_false] using ((L2.inv K n _ hφ).2.2.2 false g).1
end RankinSelbergTheory.LocalIntegrandEulerProduct
end
end
section
end
