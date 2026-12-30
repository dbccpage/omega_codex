import Gln.Functoriality.Statements.Statements.CompletedLFunctions.AdjointLiftStatements
import Gln.Functoriality.SmallRank.LFunctions.Asai.TensorProductMain
import Gln.Functoriality.SmallRank.LFunctions.AutomorphicLFunctions.AlgebraicProperties
import Gln.Functoriality.SmallRank.LFunctions.Asai.SymmetricSquareMultisets
import Gln.Functoriality.Statements.AutomorphicForms.CuspidalRepresentations.UnitarySumFamilies
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.ClassDeterminesRepresentation
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.Functoriality.Statements.ArchimedeanExactness.SymmetricPowerRecursion
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.HeckeProductFormula
import Gln.Functoriality.Statements.AutomorphicForms.CentralCharacter.Twisting
import Gln.Functoriality.Statements.LFunctions.EpsilonFactors.StandardCharacterFactors
import Gln.Functoriality.Statements.LFunctions.InducedParameters.LocalFactors
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareGL3
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open WeilDeligneTheory CharactersWithLocalConditions SymmetricPowerDeduction.Loc
theorem cc_loc' (S : SupercuspidalCorrespondenceExists) (x : Pt) {n : ℕ} (π : Cusp x.k (Fin n)) {ω : Hecke x.k} (h : π.IsCC ω) (u : Unr (π.par x)) (w : x.W) :
    (ω.loc x.v (weilReciprocityMap x w) : ℂ) = (sat (π.par x)).prod ^ (-deg x.k x.P w) := by
  have weil := LocalCoefficients.wlf.weil
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, sat (π.par x) = l := ⟨_, (Multiset.coe_toList _).symm⟩
  have ne : ∀ i, l.get i ≠ 0 := fun i => GaloisRepresentationBasics.sat_ne u _ (by rw [hl]; simp)
  let σ : x.W →* Mat l.length ℂ :=
    { toFun := fun g => diagonal fun i => l.get i ^ (-deg x.k x.P g)
      map_one' := by simp [deg_one weil]
      map_mul' := fun a b => by
        rw [diagonal_mul_diagonal, Subgroup.coe_mul, weil.mul x _ a.2 _ b.2, neg_add]
        simp only [zpow_add₀ (ne _)] }
  have L := LocalCoefficients.locF_holds _ n π x.v
  rw [← ((LocalCoefficients.recs S).1 x).cc _ _ _ _ σ L.1.1 (L.2.2.2.2.2.1 ω h) ⟨⊥, inferInstance, fun g hg _ => by
    simp [σ, (mem_localInertiaGroup_iff_deg_eq_zero weil g.2).1 hg]⟩ (funext fun g => ?_), hl]
  · simp [σ, Finset.prod_zpow]
  · rw [parameterCharacter_eq_invariant weil]
    by_cases hg : g ∈ x.W
    · rw [show rec' x _ _ = π.par x from rfl, GaloisRepresentationBasics.Z_unr u _ hg, hl, ch, subgroupExtendByZero_of_mem₂ _ hg]
      simp [σ, Fin.sum_univ_fun_getElem l fun a => (a ^ deg x.k x.P g)⁻¹]
    · rw [Z_not _ _ _ hg, ch, subgroupExtendByZero_of_not_mem _ hg]
theorem satake_centralCharacter_eq_prod (S : SupercuspidalCorrespondenceExists) (x : Pt) {n : ℕ} (π : Cusp x.k (Fin n)) {ω : Hecke x.k} (h : π.IsCC ω) (u : Unr (π.par x)) :
    Unr (ω.cusp.par x) ∧ sat (ω.cusp.par x) = {(sat (π.par x)).prod} := by
  have weil := LocalCoefficients.wlf.weil
  rw [TotallyRealFunctoriality.CentralCharacterParameters.char_par' S x ω]
  refine GaloisRepresentationBasics.unr_of_Z (by
    intro a ha
    rw [Multiset.mem_singleton.1 ha]
    exact Multiset.prod_ne_zero fun e => GaloisRepresentationBasics.sat_ne u _ e rfl) fun t g hg => ?_
  rw [parameterOfQuasicharacter, invariant_parameterOfCharacter weil _ (isWeilCharacter_iff.1 ((LocalCoefficients.wlf.rc.ch1 _ _).2 ⟨_, ω.loc_cont _, rfl⟩)), chQ, subgroupExtendByZero_of_mem₂ _ hg,
    Multiset.map_singleton, Multiset.sum_singleton]
  exact cc_loc' S x π h u ⟨g, hg⟩
theorem sat_Y (S : SupercuspidalCorrespondenceExists) (x : Pt) {n : ℕ} (π : Cusp x.k (Fin n)) {ω : Hecke x.k} (h : π.IsCC ω) (u : Unr (π.par x)) :
    Unr ((π.dual.tw ω).par x) ∧ sat ((π.dual.tw ω).par x) = (sat (π.par x)).map fun a => (sat (π.par x)).prod * a⁻¹ := by
  have H := LocalCoefficients.wlf.laws x
  have O := LocalCoefficients.Det.parOps S n x π
  have e : (π.dual.tw ω).par x = tenP (dualP (π.par x)) (ω.cusp.par x) := by
    rw [(LocalCoefficients.Det.parOps S n x π.dual).2.1 ω, O.1, TotallyRealFunctoriality.CentralCharacterParameters.char_par' S]
  obtain ⟨o1, o2⟩ := satake_centralCharacter_eq_prod S x π h u
  rw [e]
  refine ⟨H.unramified_tensorParameter (H.unramified_dualParameter u) o1, ?_⟩
  rw [H.satakeClass_tensorParameter (GaloisRepresentationBasics.q_pos x).ne' (H.unramified_dualParameter u) o1, H.sat_dual u, o2]
  simp [Multiset.bind_singleton, mul_comm]
end CompletedLFunctionTheory.SymmetricSquareGL3
end
end
section
open NumberField Matrix Complex Filter
open scoped Quaternion Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareGL3
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ InC InJ Cls trR trC realParameterDet dimR tensorRealParameter₂)
open SymmetricPowerDeduction.Loc (tenP dualP)
open AutomorphicRepresentationsGL (restrictRealParameterToComplex)
open ArchimedeanLanglandsParameter (complexQuasiCharacter)
theorem m3 (M M' : Matrix (Fin 3) (Fin 3) ℂ) (h : M * M' = 1) : 2 * M.det * M'.trace = M.trace ^ 2 - (M * M).trace := by
  have e : M.adjugate = M.det • M' := by
    calc M.adjugate = M.adjugate * (M * M') := by rw [h, mul_one]
      _ = M.det • M' := by rw [← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul]
  have t : M.det * M'.trace = M.adjugate.trace := by rw [e, trace_smul, smul_eq_mul]
  rw [mul_assoc, t, adjugate_fin_three]
  simp [trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  ring
theorem key3 (w : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (φ : RealParameter₃) (hd : dimR φ = 3) (x : ℍˣ) (h : InC x ∨ InJ x) :
    2 * realParameterDet φ x * trR φ x⁻¹ = trR φ x ^ 2 - trR φ (x * x) := by
  have hτ : ComplexEmbedding.IsReal Complex.ofRealHom := by
    rw [ComplexEmbedding.isReal_iff]
    ext a
    simp
  obtain ⟨a, ha⟩ := (w.w3e.2.2.1 ℝ Complex.ofRealHom 3).1 hτ φ hd
  let g : ArchimedeanLanglandsParameter.W Complex.ofRealHom := ⟨x, (ArchimedeanWeilGroup.WeilGroupStructure.mem_iff _ x).2 (h.imp id fun j => ⟨hτ, j⟩)⟩
  have d := (w.w4d ℝ Complex.ofRealHom 3 a).1 hτ φ ha g
  have tr : ∀ y : ArchimedeanLanglandsParameter.W Complex.ofRealHom, (LinearMap.toMatrix' (a y)).trace = trR φ y.1 := fun y => by
    rw [← ha.2 y, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 3)), LinearMap.toMatrix_eq_toMatrix']
  have hm : LinearMap.toMatrix' (a g) * LinearMap.toMatrix' (a g⁻¹) = 1 := by
    rw [← LinearMap.toMatrix'_mul, ← map_mul, mul_inv_cancel, map_one]
    exact LinearMap.toMatrix'_id
  have hq : LinearMap.toMatrix' (a g) * LinearMap.toMatrix' (a g) = LinearMap.toMatrix' (a (g * g)) := by
    rw [← LinearMap.toMatrix'_mul, ← map_mul]
  have := m3 _ _ hm
  rw [hq, tr, tr, tr, LinearMap.det_toMatrix', d] at this
  exact this
theorem inv_val (x : ℍˣ) : (x⁻¹).val = (Quaternion.normSq x.val)⁻¹ • star x.val := by
  rw [Units.val_inv_eq_inv_val]
  exact Quaternion.inv_def _
def zc (x : ℍˣ) : ℂ := ⟨x.val.re, x.val.imI⟩
theorem zc_ne_zero {x : ℍˣ} (h : InC x) : zc x ≠ 0 := fun e => by
  have e1 := congrArg Complex.re e
  have e2 := congrArg Complex.im e
  simp only [zc, Complex.zero_re, Complex.zero_im] at e1 e2
  exact x.ne_zero (by ext <;> simp [e1, e2, h.1, h.2])
theorem complexPart_inv_mem {x : ℍˣ} (h : InC x) : InC x⁻¹ := by
  rw [InC, inv_val]
  simp [h.1, h.2]
theorem inv_mem_jCoset {x : ℍˣ} (h : InJ x) : InJ x⁻¹ := by
  rw [InJ, inv_val]
  simp [h.1, h.2]
theorem not_mem_complexPart_of_mem_jCoset {x : ℍˣ} (h : InJ x) : ¬ InC x := fun c =>
  x.ne_zero (by ext <;> simp [h.1, h.2, c.1, c.2])
theorem complexCoordinate_inv {x : ℍˣ} (h : InC x) : zc x⁻¹ = (zc x)⁻¹ := by
  have n : Quaternion.normSq x.val = Complex.normSq (zc x) := by
    rw [Quaternion.normSq_def', Complex.normSq_apply]
    simp [zc, h.1, h.2]
    ring
  apply Complex.ext
  · show (x⁻¹).val.re = _
    rw [inv_val, n, Complex.inv_re]
    simp [zc, div_eq_inv_mul]
  · show (x⁻¹).val.imI = _
    rw [inv_val, n, Complex.inv_im]
    simp [zc, div_eq_inv_mul]
theorem complexCharacter_apply_inv (l : ℤ) (u z : ℂ) (hz : z ≠ 0) : complexQuasiCharacter l u z⁻¹ = complexQuasiCharacter (-l) (-u) z := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_inv, Complex.ofReal_inv]
  congr 1
  · rw [_root_.zpow_neg, ← _root_.inv_zpow]
    congr 1
    field_simp
  · rw [Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg (norm_nonneg _)]
      exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]
    congr 1
    ring
theorem ofReal_inv_cpow₂ (r : ℝ) (u : ℂ) (h : 0 < r) : ((r⁻¹ : ℝ) : ℂ) ^ u = (r : ℂ) ^ (-u) := by
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
      rw [Complex.arg_ofReal_of_nonneg h.le]
      exact Real.pi_ne_zero.symm), ← Complex.cpow_neg]
theorem realTrace_eq_complexTrace_restrict (φ : RealParameter₃) {x : ℍˣ} (h : InC x) : trR φ x = trC (restrictRealParameterToComplex φ) x := if_pos h
theorem realTrace_of_mem_jCoset (φ : RealParameter₃) {x : ℍˣ} (h : InJ x) : trR φ x = (φ.map fun a => Sum.elim (fun c : Bool × ℝ =>
    (-1 : ℂ) ^ c.1.toNat * (‖x.val‖ : ℂ) ^ (2 * (a.2 + c.2 * I))) (fun _ => 0) a.1).sum := if_neg (not_mem_complexPart_of_mem_jCoset h)
theorem mk_inv_re_imI_eq_zc_inv {x : ℍˣ} (h : InC x) : (⟨(x.val)⁻¹.re, (x.val)⁻¹.imI⟩ : ℂ) = (zc x)⁻¹ := by
  rw [← complexCoordinate_inv h]
  simp [zc]
theorem realTrace_dual_singleton (a : SymmetricPowerDeduction.RI × ℝ) (x : ℍˣ) (h : InC x ∨ InJ x) :
    trR ({(SymmetricPowerDeduction.RI.dual a.1, -a.2)} : RealParameter₃) x = trR ({a} : RealParameter₃) x⁻¹ := by
  have N0 : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
  obtain ⟨⟨e, t⟩ | ⟨m, t⟩, y⟩ := a
  all_goals rcases h with c | j
  · rw [realTrace_eq_complexTrace_restrict _ c, realTrace_eq_complexTrace_restrict _ (complexPart_inv_mem c)]
    simp [ArchimedeanWeilGroup.trC, restrictRealParameterToComplex, SymmetricPowerDeduction.RI.dual]
    rw [mk_inv_re_imI_eq_zc_inv c, complexCharacter_apply_inv _ _ _ (zc_ne_zero c)]
    show complexQuasiCharacter 0 _ (zc x) = _
    congr 1
    ring
  · rw [realTrace_of_mem_jCoset _ j, realTrace_of_mem_jCoset _ (inv_mem_jCoset j)]
    simp [SymmetricPowerDeduction.RI.dual]
    rw [← Complex.ofReal_inv, ofReal_inv_cpow₂ _ _ N0]
    congr 1
    ring
  · rw [realTrace_eq_complexTrace_restrict _ c, realTrace_eq_complexTrace_restrict _ (complexPart_inv_mem c)]
    simp [ArchimedeanWeilGroup.trC, restrictRealParameterToComplex, SymmetricPowerDeduction.RI.dual]
    rw [mk_inv_re_imI_eq_zc_inv c, complexCharacter_apply_inv _ _ _ (zc_ne_zero c), complexCharacter_apply_inv _ _ _ (zc_ne_zero c), add_comm]
    simp only [neg_neg, neg_add]
    rfl
  · rw [realTrace_of_mem_jCoset _ j, realTrace_of_mem_jCoset _ (inv_mem_jCoset j)]
    simp [SymmetricPowerDeduction.RI.dual]
theorem tr_dual (w : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (φ : RealParameter₃) (x : ℍˣ) (h : InC x ∨ InJ x) :
    trR (φ.map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) x = trR φ x⁻¹ := by
  have ad := w.w5.2.2.2.2.1
  have z0 := w.w5.2.2.2.2.2.2.1
  have cons : ∀ (a : SymmetricPowerDeduction.RI × ℝ) (ψ : RealParameter₃) y, trR (a ::ₘ ψ) y = trR ({a} : RealParameter₃) y + trR ψ y := fun a ψ y => by
    rw [← Multiset.singleton_add, ad]
    rfl
  induction φ using Multiset.induction_on with
  | empty => simp [z0]
  | cons a φ ih => rw [Multiset.map_cons, cons, cons, ih, realTrace_dual_singleton a x h]
theorem trY (w : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (φ : RealParameter₃) (hd : dimR φ = 3) (c : SymmetricPowerDeduction.RI × ℝ) (hc : ∀ x, InC x ∨ InJ x → trR ({c} : RealParameter₃) x = realParameterDet φ x)
    (x : ℍˣ) (h : InC x ∨ InJ x) : 2 * trR (tensorRealParameter₂ (φ.map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) {c}) x = trR φ x ^ 2 - trR φ (x * x) := by
  rw [w.w5.1 _ _ x h, tr_dual w φ x h, hc x h, ← key3 w φ hd x h]
  ring
theorem complexCharacter_add₂ (l l' : ℤ) (u u' z : ℂ) (hz : z ≠ 0) : complexQuasiCharacter (l + l') (u + u') z = complexQuasiCharacter l u z * complexQuasiCharacter l' u' z := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  rw [zpow_add₀ (div_ne_zero hz n0), mul_add, Complex.cpow_add _ _ n0]
  ring
theorem complexCharacter_mul_self (l : ℤ) (u z : ℂ) (hz : z ≠ 0) : complexQuasiCharacter l u (z * z) = complexQuasiCharacter l u z ^ 2 := by
  have n0 : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, norm_mul, Complex.ofReal_mul]
  rw [Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), show z * z / (↑‖z‖ * ↑‖z‖) = z / ‖z‖ * (z / ‖z‖) by field_simp,
    mul_zpow]
  ring
theorem zc_mul_self {x : ℍˣ} (h : InC x) : zc (x * x) = zc x * zc x := by
  apply Complex.ext <;> simp [zc, h.1, h.2]
theorem trace_exteriorSquare_twisted_dual (φ : ComplexParameter₄) (hd : Multiset.card φ = 3) (x : ℍˣ) (h : InC x) :
    2 * trC ((φ.map fun a => (-a.1, -a.2)).map fun a => (a.1 + (φ.map (·.1)).sum, a.2 + (φ.map (·.2)).sum)) x =
      trC φ x ^ 2 - trC φ (x * x) := by
  obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.1 hd
  have hz := zc_ne_zero h
  have e : ∀ p : ℤ × ℂ, complexQuasiCharacter p.1 p.2 ⟨(x * x).val.re, (x * x).val.imI⟩ = complexQuasiCharacter p.1 p.2 (zc x) ^ 2 := fun p => by
    rw [← complexCharacter_mul_self _ _ _ hz, ← zc_mul_self h]
    rfl
  simp only [ArchimedeanWeilGroup.trC, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons, Multiset.sum_singleton, e]
  show 2 * (complexQuasiCharacter _ _ (zc x) + (complexQuasiCharacter _ _ (zc x) + complexQuasiCharacter _ _ (zc x))) = (complexQuasiCharacter _ _ (zc x) + (complexQuasiCharacter _ _ (zc x) + complexQuasiCharacter _ _ (zc x))) ^ 2 - _
  rw [show -a.1 + (a.1 + (b.1 + c.1)) = b.1 + c.1 by ring, show -a.2 + (a.2 + (b.2 + c.2)) = b.2 + c.2 by ring,
    show -b.1 + (a.1 + (b.1 + c.1)) = a.1 + c.1 by ring, show -b.2 + (a.2 + (b.2 + c.2)) = a.2 + c.2 by ring,
    show -c.1 + (a.1 + (b.1 + c.1)) = a.1 + b.1 by ring, show -c.2 + (a.2 + (b.2 + c.2)) = a.2 + b.2 by ring,
    complexCharacter_add₂ _ _ _ _ _ hz, complexCharacter_add₂ _ _ _ _ _ hz, complexCharacter_add₂ _ _ _ _ _ hz]
  ring
end CompletedLFunctionTheory.SymmetricSquareGL3
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Quaternion
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareGL3
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open AutomorphicRepresentationsGL.Loc
open ArchimedeanWeilGroup (RealParameter₃ ComplexParameter₄ InC InJ Cls trR trC realParameterDet dimR tensorRealParameter₂)
open SymmetricPowerDeduction.Loc (tenP dualP)
variable {k : Type} [Field k] [NumberField k]
theorem complexParameter_twistedDual (π : Cusp k (Fin 3)) {ω : Hecke k} (h : π.IsCC ω) (w : CP k) :
    (π.dual.tw ω).parC w = ((π.parC w).map fun a => (-a.1, -a.2)).map fun a =>
      (a.1 + ((π.parC w).map (·.1)).sum, a.2 + ((π.parC w).map (·.2)).sum) := by
  have L := (LocalCoefficients.locInf k 3 π).2 w
  rw [((LocalCoefficients.locInf k 3 π.dual).2 w).2.2.1 ω _ _ fun y => L.2.2.2 ω h y, L.2.1]
theorem sq_cpow {r : ℝ} (h : 0 < r) (u : ℂ) : ((r ^ 2 : ℝ) : ℂ) ^ u = (r : ℂ) ^ (2 * u) := by
  rw [two_mul, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.2 h.ne'), sq, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg h.le h.le]
theorem trace_centralCharacter_eq_det_realParameter (π : Cusp k (Fin 3)) {ω : Hecke k} (h : π.IsCC ω) (w : RP k) (e : Bool) (t y : ℝ)
    (hy : ∀ z : ℝˣ, (ω.re w z : ℂ) = chR e.toNat (y + t * Complex.I) z) (x : ℍˣ) (hx : InC x ∨ InJ x) :
    trR ({(.inl (e, t), y)} : RealParameter₃) x = realParameterDet (π.parR w) x := by
  have N0 : 0 < ‖x.val‖ := norm_pos_iff.2 x.ne_zero
  have nq := ArchimedeanWeilGroup.CentralCharacterDiagonal.sq_norm x
  have y0 : x.val.re ^ 2 + x.val.imI ^ 2 - x.val.imJ ^ 2 - x.val.imK ^ 2 = if InC x then ‖x.val‖ ^ 2 else -‖x.val‖ ^ 2 := by
    rcases hx with c | j
    · rw [if_pos c, nq, c.1, c.2]; ring
    · rw [if_neg (not_mem_complexPart_of_mem_jCoset j), nq, j.1, j.2]; ring
  let Y : ℝˣ := Units.mk0 (x.val.re ^ 2 + x.val.imI ^ 2 - x.val.imJ ^ 2 - x.val.imK ^ 2) (by
    rw [y0]; split_ifs <;> simp [x.ne_zero])
  let om : ℝˣ →* ℂ := (Units.coeHom ℂ).comp (ω.χ.comp (Loc.adelicDetHom₂.comp ((jR w).comp (GeneralLinearGroup.scalar (Fin 1)))))
  have hV : ∀ f ∈ π.1, ∀ z g, f (g * jR w (GeneralLinearGroup.scalar _ z)) = om z * f g := fun f h' z g => by
    rw [jR_scalar_eq_scA_detA, Loc.mul_adelicScalar_comm, h f h']; rfl
  obtain ⟨f, hf, f0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LocalCoefficients.inv k (Fin 3) π).2.1
  have hr : SymplecticTransfer.rt (jR w (RamanujanSelberg.blockScalarDiagonal 3 Y)) f = om Y • f := funext fun g => by
    rw [ArchimedeanWeilGroup.CentralCharacterDiagonal.diagonal_eq_scalar]; exact hV f hf Y g
  have c := (ArchimedeanWeilGroup.cenInf k 3 π (by norm_num)).1 w x Y hx rfl f hf
  rw [hr] at c
  have e1 : om Y = realParameterDet (π.parR w) x := smul_left_injective ℂ f0 c
  have e2 : om Y = chR e.toNat (y + t * Complex.I) Y := by
    rw [← hy, ← AutomorphicRepresentationsGL.hecke_det_realInclusion]; rfl
  rw [← e1, e2]
  rcases hx with c | j
  · have hY : (Y : ℝ) = ‖x.val‖ ^ 2 := y0.trans (if_pos c)
    have nz : ‖zc x‖ = ‖x.val‖ := by
      have : ‖zc x‖ ^ 2 = ‖x.val‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, nq, c.1, c.2]
        simp [zc]
        ring
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
    rw [realTrace_eq_complexTrace_restrict _ c]
    simp [ArchimedeanWeilGroup.trC, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
    show ArchimedeanLanglandsParameter.complexQuasiCharacter 0 _ (zc x) = _
    rw [AutomorphicRepresentationsGL.chR, hY, ArchimedeanLanglandsParameter.complexQuasiCharacter, nz, sign_pos (by positivity), abs_of_pos (by positivity), sq_cpow N0]
    simp
  · have hY : (Y : ℝ) = -‖x.val‖ ^ 2 := y0.trans (if_neg (not_mem_complexPart_of_mem_jCoset j))
    rw [realTrace_of_mem_jCoset _ j, AutomorphicRepresentationsGL.chR, hY, sign_neg (by simpa using N0.ne'), abs_neg, abs_of_pos (by positivity), sq_cpow N0]
    simp
theorem reY (w0 : ArchimedeanWeilGroup.ArchimedeanWeilGroupFacts) (π : Cusp k (Fin 3)) {ω : Hecke k} (h : π.IsCC ω) (w : RP k) (x : ℍˣ) (hx : InC x ∨ InJ x) :
    2 * trR ((π.dual.tw ω).parR w) x = trR (π.parR w) x ^ 2 - trR (π.parR w) (x * x) := by
  obtain ⟨e, t, y, hy⟩ := AutomorphicRepresentationsGL.char_real _ (ω.re_cont w)
  have L := (LocalCoefficients.locInf k 3 π).1 w
  have e1 : (π.dual.tw ω).parR w = tensorRealParameter₂ ((π.parR w).map fun a => (SymmetricPowerDeduction.RI.dual a.1, -a.2)) {(.inl (e, t), y)} := by
    rw [((LocalCoefficients.locInf k 3 π.dual).1 w).2.2.2.1 ω e t y fun z => by rw [AutomorphicRepresentationsGL.hecke_det_realInclusion, hy], L.2.1]
    rfl
  rw [e1]
  exact trY w0 _ (CompletedLFunctionTheory.In.dim_realParameter_cusp π w) _ (fun x hx => trace_centralCharacter_eq_det_realParameter π h w e t y hy x hx) x hx
end CompletedLFunctionTheory.SymmetricSquareGL3
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Quaternion
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory.SymmetricSquareGL3
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open WeilDeligneTheory CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open AdmissibleField.In (atEm cjC)
open ArtinSatoTate (sa saI)
open AutomorphicTensorProduct (tens)
variable {k : Fld} [NumberField k]
theorem sa_eq (S : SupercuspidalCorrespondenceExists) (ρ : UC k) (v : AutomorphicTensorProduct.Pl k) (u : Unr (ρ.1.2.par (ptV k v))) : sa ρ v = sat (ρ.1.2.par (ptV k v)) :=
  (((AutomorphicRepComparison.IsModerateCuspFunction.par_sph S ρ.1.2 v).2 ((AutomorphicRepComparison.IsModerateCuspFunction.par_sph S ρ.1.2 v).1.2 u))).symm
theorem fin_eq (X : Multiset (UC k)) (v) :
    (TotallyRealAndCMFunctoriality.isobaricLocalParameters (X.map fun ρ => (ρ, (0 : ℝ)))).fin v = X.bind fun ρ => ρ.1.2.par (ptV k v) := by
  simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map]
theorem re_eq (X : Multiset (UC k)) (w) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (X.map fun ρ => (ρ, (0 : ℝ)))).re w = X.bind fun ρ => ρ.1.2.parR w := by
  simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map]
theorem co_eq (X : Multiset (UC k)) (w) : (TotallyRealAndCMFunctoriality.isobaricLocalParameters (X.map fun ρ => (ρ, (0 : ℝ)))).co w = X.bind fun ρ => ρ.1.2.parC w := by
  simp [TotallyRealAndCMFunctoriality.isobaricLocalParameters, TotallyRealAndCMFunctoriality.cuspidalLocalParameters, Multiset.bind_map]
theorem rank_eq (X : Multiset (UC k)) : TotallyRealAndCMFunctoriality.rank (X.map fun ρ => (ρ, (0 : ℝ))) = (X.map fun ρ => ρ.1.1).sum := by
  simp [TotallyRealAndCMFunctoriality.rank, Function.comp_def]
theorem at_mem {a b c : TotallyRealAndCMFunctoriality.Fam k} (hr : ∀ w, c.re w = a.re w + b.re w) (hc : ∀ w, c.co w = a.co w + b.co w) (t : k →+* ℂ)
    {p : ℤ × ℂ} (hp : p ∈ atEm a t) : p ∈ atEm c t := by
  unfold atEm at hp ⊢
  split_ifs at hp ⊢ with h1 h2
  · rw [hr]
    obtain ⟨q, hq, e⟩ := Multiset.mem_bind.1 hp
    exact Multiset.mem_bind.2 ⟨q, Multiset.mem_add.2 (.inl hq), e⟩
  · rw [hc]
    exact Multiset.mem_add.2 (.inl hp)
  · rw [hc]
    obtain ⟨q, hq, e⟩ := Multiset.mem_map.1 hp
    exact Multiset.mem_map.2 ⟨q, Multiset.mem_add.2 (.inl hq), e⟩
theorem unr_of_sum (x : Pt) {φ ψ χ : Par x} (h : φ + ψ = χ) (u : Unr χ) : Unr φ := fun a ha =>
  u a (h ▸ Multiset.mem_add.2 (.inl ha))
theorem unr_mem (x : Pt) {X : Multiset (UC k)} {f : UC k → Par x} {χ : Par x} (h : X.bind f = χ) (u : Unr χ) {ρ} (hρ : ρ ∈ X) :
    Unr (f ρ) := fun a ha => u a (h ▸ Multiset.mem_bind.2 ⟨ρ, hρ, ha⟩)
theorem sat_bind (x : Pt) (X : Multiset (UC k)) (f : UC k → Par x) : sat (X.bind f) = X.bind fun ρ => sat (f ρ) := by
  simp only [sat, Multiset.map_bind]
theorem sat_add' (x : Pt) (φ ψ : Par x) : sat (φ + ψ) = sat φ + sat ψ := by
  simp only [sat, Multiset.map_add]
theorem norm_one (x : Pt) {φ : Par x} (u : Unr φ) (t : ∀ a ∈ φ, a.2 = 0) : ∀ a ∈ sat φ, ‖a‖ = 1 := fun a ha => by
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
  have := ((LocalCoefficients.wlf.laws x).unr_dim _ (u b hb)).2
  simp [t b hb, this]
end CompletedLFunctionTheory.SymmetricSquareGL3
end
end
section
open NumberField IsDedekindDomain Matrix Filter
open scoped Classical Quaternion
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CompletedLFunctionTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk Langlands GaloisRepresentationFacts WBC
open WeilDeligneTheory CharactersWithLocalConditions SymmetricPowerDeduction.Loc
open ArchimedeanWeilGroup (InC InJ trR trC tensorRealParameter₂)
open AdmissibleField.In (atEm)
open ArtinSatoTate (sa saI)
open AutomorphicTensorProduct (tens)
open SymmetricSquareGL3
theorem sqX : SqX := fun kit kd f2 a1 k _ hk f u => by
  have S := kit.sch
  have w0 := ArchimedeanWeilGroup.wAll
  have hp : 0 < 3 := by norm_num
  let π : UC k := ⟨⟨3, f⟩, hp, u⟩
  let P : AutomorphicTensorProduct.CF k := AutomorphicTensorProduct.cf f hp
  let ω : Hecke k := CMBaseChange.om P
  have hω : f.IsCC ω := f.exists_cc.choose_spec
  have ud : f.dual.Unitary := (LocalCoefficients.cusps k 3 f).2.2.2.2.2.1 u
  have ut : (f.dual.tw ω).Unitary := BaseChangeAndInduction.CuspFormLocalComponents₂.tw_unitary _ _ (CMBaseChange.UH_om_of_unitary u) ud
  let Y : UC k := ⟨⟨3, f.dual.tw ω⟩, hp, ut⟩
  have Te : TotallyRealAndCMFunctoriality.Tempered π := kd.c67 k hk π (Or.inl (by show 3 ≤ 6; omega))
  obtain ⟨A, rk, -, -, T⟩ := kd.c2 k hk π π
  obtain ⟨U, Tn⟩ := T (Or.inl (Eventually.of_forall Te.1))
  obtain ⟨X, rfl⟩ : ∃ X : Multiset (UC k), A = X.map fun ρ => (ρ, (0 : ℝ)) := ⟨A.map Prod.fst, by
    rw [Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id A]
    exact Multiset.map_congr rfl fun p hp => Prod.ext rfl (U p hp)⟩
  have finX : ∀ v, (X.bind fun ρ => ρ.1.2.par (ptV k v)) = tenP (f.par (ptV k v)) (f.par (ptV k v)) := fun v =>
    (fin_eq X v).symm.trans (Tn.1 v)
  have hU := CompletedLFunctionTheory.StandardCharacterFactors.unr_par S f hp
  have uT : ∀ v, Unr (f.par (ptV k v)) → Unr (tenP (f.par (ptV k v)) (f.par (ptV k v))) := fun v h =>
    (LocalCoefficients.wlf.laws _).unramified_tensorParameter h h
  have satT : ∀ v, Unr (f.par (ptV k v)) → sat (tenP (f.par (ptV k v)) (f.par (ptV k v))) =
      tens (sat (f.par (ptV k v))) (sat (f.par (ptV k v))) := fun v h => (LocalCoefficients.wlf.laws _).satakeClass_tensorParameter (GaloisRepresentationBasics.q_pos _).ne' h h
  have WX : ∀ᶠ v in cofinite, saI X v = tens (sa π v) (sa π v) := hU.mono fun v h => by
    rw [sa_eq S π v h, ← satT v h, ← finX v, sat_bind]
    exact Multiset.bind_congr fun ρ hρ => sa_eq S ρ v (unr_mem _ (finX v) (uT v h) hρ)
  have hY : ∀ᶠ v in cofinite, sa Y v = (sa π v).map fun a => (sa π v).prod * a⁻¹ := hU.mono fun v h => by
    obtain ⟨y1, y2⟩ := sat_Y S (ptV k v) f hω h
    rw [sa_eq S π v h, sa_eq S Y v y1]
    exact y2
  have Tm0 : CyclicBaseChange.A.Tm {π} := hU.mono fun v h a ha => by
    rw [saI, Multiset.singleton_bind, sa_eq S π v h] at ha
    exact norm_one _ h (Te.1 v) a ha
  have mem : Y ∈ X := a1 k hk π Y X rfl Tm0 WX hY
  obtain ⟨S0, rfl⟩ := Multiset.exists_cons_of_mem mem
  have eF : ∀ v, (TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).fin v + (f.dual.tw ω).par (ptV k v) = tenP (f.par (ptV k v)) (f.par (ptV k v)) := fun v => by
    rw [fin_eq, ← finX v, Multiset.cons_bind, add_comm]
  have eR : ∀ w, (TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).re w + (f.dual.tw ω).parR w = tensorRealParameter₂ (f.parR w) (f.parR w) := fun w => by
    have := Tn.2.1 w
    rw [SymmetricSquareGL3.re_eq, Multiset.cons_bind] at this
    rw [SymmetricSquareGL3.re_eq, add_comm]
    exact this
  have eC : ∀ w, (TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).co w + (f.dual.tw ω).parC w = ArchimedeanWeilGroup.tensorComplexParameter₂ (f.parC w) (f.parC w) := fun w => by
    have := Tn.2.2 w
    rw [SymmetricSquareGL3.co_eq, Multiset.cons_bind] at this
    rw [SymmetricSquareGL3.co_eq, add_comm]
    exact this
  refine ⟨TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ))), ?_, ⟨fun v => ?_, fun w x hx => ?_, fun w x hx => ?_⟩, fun t => ?_, fun K _ _ σ a ha => ?_⟩
  · have r0 := AutomorphicRepComparison.J.sumI_shFam_recS_of_unitary S kit.df.dim (S0.map fun ρ => (ρ, (0 : ℝ))) 0 (fun p hp' => by
      obtain ⟨ρ, -, rfl⟩ := Multiset.mem_map.1 hp'
      rfl)
    rw [AutomorphicRepComparison.J.shFam_zero] at r0
    have r6 : TotallyRealAndCMFunctoriality.rank (S0.map fun ρ => (ρ, (0 : ℝ))) = 6 := by
      have h := rk
      rw [rank_eq, Multiset.map_cons, Multiset.sum_cons] at h
      rw [rank_eq]
      change 3 + _ = 3 * 3 at h
      omega
    exact r6 ▸ r0
  · have O3 := LocalCoefficients.Det.parOps S 3 (ptV k v) f
    have e2 : tenP (dualP (f.par (ptV k v))) (ω.cusp.par (ptV k v)) = (f.dual.tw ω).par (ptV k v) := by
      rw [(LocalCoefficients.Det.parOps S 3 (ptV k v) f.dual).2.1 ω, O3.1, TotallyRealFunctoriality.CentralCharacterParameters.char_par' S]
    exact CyclicBaseChange.A.SymmSquareLocalExactness.sym2 (f.par (ptV k v)) (ω.cusp.par (ptV k v)) _ O3.2.2.2.2.1
      (fun σ s e t w => CyclicBaseChange.A.SymmSquareLocalExactness.centralCharacter_eq_det_three S _ f hω σ s e t w) (by rw [e2]; exact eF v)
  · have e := congrArg (fun φ => trR φ x) (eR w)
    beta_reduce at e
    rw [congrFun (w0.w5.2.2.2.2.1 _ _) x, Pi.add_apply, w0.w5.1 _ _ x hx] at e
    have r := reY w0 f hω w x hx
    show trR _ x = (trR (f.parR w) x ^ 2 + trR (f.parR w) (x * x)) / 2
    linear_combination e - r / 2
  · have e := congrArg (fun φ => trC φ x) (eC w)
    beta_reduce at e
    rw [congrFun (w0.w5.2.2.2.2.2.1 _ _) x, Pi.add_apply, w0.w5.2.1 _ _ x hx] at e
    have r := trace_exteriorSquare_twisted_dual (f.parC w) (CompletedLFunctionTheory.In.card_par f w) x hx
    rw [← complexParameter_twistedDual f hω w] at r
    show trC _ x = (trC (f.parC w) x ^ 2 + trC (f.parC w) (x * x)) / 2
    linear_combination e - r / 2
  · have hT : ∀ t, IsTemperedAtEmbedding (AutomorphicRepComparison.famC f) t := CompletedLFunctionTheory.RealGammaFactors.isTemperedAtEmbedding_of_exponents_eq_zero _ Te.2.1 Te.2.2
    intro p hp'
    exact CompletedLFunctionTheory.InducedParameterOperations.isTemperedAtEmbedding_tensorFamily hT hT t p (at_mem (b := AutomorphicRepComparison.famC (f.dual.tw ω)) (fun w => (eR w).symm) (fun w => (eC w).symm) t hp')
  · filter_upwards [ha] with v hv
    obtain ⟨uu, s⟩ := hv
    obtain ⟨y1, y2⟩ := sat_Y S (ptV k (plE σ v)) f hω uu
    refine ⟨unr_of_sum _ (eF _) (uT _ uu), ?_⟩
    have hs : sat ((TotallyRealAndCMFunctoriality.isobaricLocalParameters (S0.map fun ρ => (ρ, (0 : ℝ)))).fin (plE σ v)) + sat ((f.dual.tw ω).par (ptV k (plE σ v))) =
        tens (sat (f.par (ptV k (plE σ v)))) (sat (f.par (ptV k (plE σ v)))) := by
      rw [← sat_add', eF, satT _ uu]
    rw [y2] at hs
    rw [← s]
    exact CyclicBaseChange.A.SymmSquareMultisetIdentities.sym_of ((GaloisRepresentationBasics.sat_card uu).trans (LocalCoefficients.Det.parOps S 3 (ptV k (plE σ v)) f).2.2.2.2.1) (GaloisRepresentationBasics.sat_ne uu) hs
end CompletedLFunctionTheory
end
end
