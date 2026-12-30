import Gln.Functoriality.SmallRank.LFunctions.ConverseTheorem.Statement
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryConverse.WhittakerSeries
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite lastBasisVector_vecMul₂ mirabolic_decomposition₂ embed_mul_columnUnipotent uniT_xk emb_uni)
open RankinSelbergTheory.RootExchange₂ (em_rat)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def qAct (γ : GL (Fin n) K) : RationalUnipotentQuotient K n ≃ RationalUnipotentQuotient K n where
  toFun := Quotient.map' (· * γ) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  invFun := Quotient.map' (· * γ⁻¹) fun a b h => by
    rw [QuotientGroup.rightRel_apply] at h ⊢
    simpa [mul_assoc] using h
  left_inv q := by induction q using Quotient.inductionOn'; simp [Quotient.map'_mk'']
  right_inv q := by induction q using Quotient.inductionOn'; simp [Quotient.map'_mk'']
theorem qAct_out (γ : GL (Fin n) K) (q : RationalUnipotentQuotient K n) : ∃ ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K, (qAct γ q).out = ν * (q.out * γ) := by
  have e : qAct γ q = Quotient.mk'' (q.out * γ) := by
    conv_lhs => rw [← Quotient.out_eq' q]
    rfl
  have h : QuotientGroup.rightRel (CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K) (qAct γ q).out (q.out * γ) := by
    apply Quotient.exact'
    rw [Quotient.out_eq', e]
  rw [QuotientGroup.rightRel_apply] at h
  exact ⟨_, inv_mem h, by group⟩
theorem ser_rat {W : G K (n + 1) → ℂ} (hN : ∀ ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K, ∀ g, W (em n.le_succ (rationalToAdelicGL₄ K _ ν) * g) = W g)
    (γ : GL (Fin n) K) (g) : ser W (em n.le_succ (rationalToAdelicGL₄ K _ γ) * g) = ser W g := by
  refine Eq.trans ?_ (Equiv.tsum_eq (qAct γ) fun q => W (em n.le_succ (rationalToAdelicGL₄ K _ q.out) * g))
  refine tsum_congr fun q => ?_
  obtain ⟨ν, hν, e⟩ := qAct_out γ q
  rw [e, map_mul, map_mul, map_mul, map_mul, mul_assoc, mul_assoc, hN ν hν]
theorem χb_rat (b : Bool) (q : K) : χb K b (φK K q) = 1 := by
  cases b
  · simp only [RankinSelbergTheory.χb, Bool.false_eq_true, if_false, AddChar.inv_apply]
    rw [← map_neg, LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat]
  · simp only [RankinSelbergTheory.χb, if_true]
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_rat q
theorem isGaugeBounded_rational_unipotent_mul {b} {W : G K (n + 1) → ℂ} (h : IsGaugeBounded b W) {ν : GL (Fin (n + 1)) K} (hν : SymplecticTransfer.UniT ν) (g) :
    W (rationalToAdelicGL₄ K _ ν * g) = W g := by
  have := h.wh (rationalToAdelicGL₄ K _ ν) (UnitaryConverseTheorem.uni_rat hν) g
  rwa [LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map, show SymplecticTransfer.supA (GeneralLinearGroup.map (φK K) ν).val = φK K (SymplecticTransfer.supA ν.val) from
    SymplecticTransfer.superdiagonalSum_map₂ (φK K) ν.val, χb_rat, one_mul] at this
theorem uni_row {ν : GL (Fin n) K} (h : ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K) : SymplecticTransfer.UniT ν := fun i j l => by
  have := h i j (Nat.zero_le _) l
  rw [this, Matrix.one_apply]
  simp only [eq_comm]
theorem row_uni {ν : GL (Fin n) K} (h : SymplecticTransfer.UniT ν) : ν ∈ CellEstimates.MirabolicSeriesAndConstantTerms.rowGrp n 0 K := fun i j _ l => by
  have := h i j l
  rw [this, Matrix.one_apply]
  simp only [eq_comm]
theorem ser_emb {b} {W : G K (n + 1) → ℂ} (h : IsGaugeBounded b W) (γ : GL (Fin n) K) (g) :
    ser W (rationalToAdelicGL₄ K _ (emb n.le_succ γ) * g) = ser W g := by
  rw [← em_rat]
  exact ser_rat (fun ν hν g => by rw [em_rat]; exact isGaugeBounded_rational_unipotent_mul h (emb_uni _ (uni_row hν)) g) γ g
theorem whittakerSeries_rational_unipotentRadical_mul {b} {W : G K (n + 1) → ℂ} (h : IsGaugeBounded b W) (u : Fin n → K) (g) :
    ser W (rationalToAdelicGL₄ K _ (xk (Nat.lt_succ_self n) u) * g) = ser W g := by
  unfold ser
  refine tsum_congr fun q => ?_
  rw [← mul_assoc, em_rat, ← map_mul, show emb n.le_succ q.out * xk (Nat.lt_succ_self n) u = _ from
    embed_mul_columnUnipotent (Nat.lt_succ_self n) q.out u, map_mul, mul_assoc, isGaugeBounded_rational_unipotent_mul h (uniT_xk _ _)]
def lastRowLowerUnipotent (c : Fin n → K) : GL (Fin (n + 1)) K := RankinSelbergTheory.rationalInverseTranspose (xk (Nat.lt_succ_self n) c)
theorem iT_lastRowLowerUnipotent (c : Fin n → K) : iT (rationalToAdelicGL₄ K _ (lastRowLowerUnipotent c)) = rationalToAdelicGL₄ K _ (xk (Nat.lt_succ_self n) c) := by
  rw [RankinSelbergTheory.iT_ratG]
  congr 1
theorem dec (γ : GL (Fin (n + 1)) K) (e : Kˣ) (he : γ.val (Fin.last n) (Fin.last n) = e) :
    ∃ u g, γ = GeneralLinearGroup.scalar _ e * xk (Nat.lt_succ_self n) u * emb n.le_succ g *
      lastRowLowerUnipotent (fun j => -(γ.val (Fin.last n) j.castSucc) / e) := by
  set c : Fin n → K := fun j => -(γ.val (Fin.last n) j.castSucc) / e
  have h := Nat.lt_succ_self n
  have e0 : (e : K) ≠ 0 := e.ne_zero
  have row : ∀ b, (γ.val * (xM h c)ᵀ) (Fin.last n) b = if b = Fin.last n then (e : K) else 0 := fun b => by
    induction b using Fin.lastCases with
    | last =>
      have h1 : ∀ j, xM h c (Fin.last n) j = (1 : Matrix _ _ K) (Fin.last n) j := fun j => by
        rw [xM_apply_eq_dite, dif_neg (by simp)]
      simp only [Matrix.mul_apply, transpose_apply, h1, one_apply]
      simp [he]
    | cast i =>
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      simp only [transpose_apply]
      have h1 : ∀ j : Fin n, xM h c i.castSucc j.castSucc = (1 : Matrix _ _ K) i j := fun j => by
        rw [xM_apply_eq_dite, dif_neg (by simp; omega)]
        simp [one_apply]
      have h2 : xM h c i.castSucc (Fin.last n) = c i := by
        rw [xM_apply_eq_dite, dif_pos ⟨by simp, by simp⟩]; rfl
      simp only [h1, h2, one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, he]
      rw [if_neg (Fin.castSucc_lt_last i).ne]
      simp only [c]
      field_simp
      ring
  set p : GL (Fin (n + 1)) K := (GeneralLinearGroup.scalar _ e)⁻¹ * (γ * (lastRowLowerUnipotent c)⁻¹) with hpd
  have hp : SymplecticTransfer.eA (n + 1) K ᵥ* p.val = SymplecticTransfer.eA (n + 1) K := funext fun b => by
    rw [lastBasisVector_vecMul₂, hpd, ← map_inv]
    show ((Matrix.scalar (Fin (n + 1)) ((e⁻¹ : Kˣ) : K)) * (γ.val * (xM h c)ᵀ)) (Fin.last n) b = _
    rw [Matrix.scalar_apply, Matrix.diagonal_mul, row]
    by_cases hb : b = Fin.last n
    · simp [hb, SymplecticTransfer.eA, e0]
    · have : ¬ (b.val = n) := fun c => hb (Fin.ext (by simpa using c))
      simp [hb, SymplecticTransfer.eA, this]
  obtain ⟨g, u, hu⟩ := mirabolic_decomposition₂ hp
  refine ⟨u, g, ?_⟩
  have : γ = GeneralLinearGroup.scalar _ e * p * lastRowLowerUnipotent c := by simp [hpd]
  rw [this, hu]
  simp only [mul_assoc]
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open RankinSelbergTheory.EisensteinWhittakerGL2 (evU)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
theorem span_cc {K : Type} [Field K] [NumberField K] {n : ℕ} {v : AdelicSymplecticBasics.Pl K} {ρ : Rp (GLv (Fin n) v)} {ψ} {ω : (Fv K v)ˣ →* ℂˣ}
    (h : IsLocalCentralCharacter ρ ω) {W} (hW : W ∈ Submodule.span ℂ (Wh ρ ψ)) (z) (g) :
    W (GeneralLinearGroup.scalar _ z * g) = (ω z : ℂ) * W g := by
  induction hW using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Λ, hΛ, y, rfl⟩ := hx
    simp only [map_mul, Module.End.mul_apply, h z, LinearMap.smul_apply, Module.End.one_apply, map_smul, smul_eq_mul]
  | zero => simp
  | add x y _ _ a b => simp only [Pi.add_apply, a, b, mul_add]
  | smul c x _ a => simp only [Pi.smul_apply, a, smul_eq_mul]; ring
theorem localComponent_scalar₂ {K : Type} [Field K] [NumberField K] {n : ℕ} (v : AdelicSymplecticBasics.Pl K) (x : (FiniteAdeles₄ K)ˣ) :
    cp v (GeneralLinearGroup.scalar (Fin n) x) = GeneralLinearGroup.scalar _ (evU v x) :=
  (scalar_map' (ev v) x).symm
theorem restrictedTensor_scalar_mul_eq_centralCharacter {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (AdelicSymplecticBasics.Pl K)} {P : LocalFunctionSpaces S n}
    (ω : ∀ v : AdelicSymplecticBasics.Pl K, (Fv K v)ˣ →* ℂˣ)
    (hP : ∀ v : SymplecticTransfer.Pf K S, ∀ W ∈ P v, ∀ z g, W (GeneralLinearGroup.scalar _ z * g) = (ω v.1 z : ℂ) * W g)
    (x : (FiniteAdeles₄ K)ˣ) (hf : (Function.mulSupport fun v : SymplecticTransfer.Pf K S => (ω v.1 (evU v.1 x) : ℂ)).Finite)
    {ξ} (hξ : ξ ∈ Pif P) (a) :
    ξ (GeneralLinearGroup.scalar _ x * a) = (∏ᶠ v : SymplecticTransfer.Pf K S, (ω v.1 (evU v.1 x) : ℂ)) * ξ a := by
  refine Pif_ind (p := fun ξ => ξ (GeneralLinearGroup.scalar _ x * a) =
    (∏ᶠ v : SymplecticTransfer.Pf K S, (ω v.1 (evU v.1 x) : ℂ)) * ξ a) (fun W hW => ?_) (by simp)
    (fun x _ y _ hx hy => by simp only [Pi.add_apply, hx, hy, mul_add])
    (fun c x _ hx => by simp only [Pi.smul_apply, hx, smul_eq_mul]; ring) hξ
  rw [productOutside_def, productOutside_def, ← finprod_mul_distrib hf (finite_mulSupport_local_factors hW.2 a)]
  refine finprod_congr fun v => ?_
  rw [map_mul, localComponent_scalar₂]
  exact hP v _ (hW.1 v) _ _
theorem sc_K {K : Type} [Field K] [NumberField K] {n : ℕ} {v : AdelicSymplecticBasics.Pl K} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω : (Fv K v)ˣ →* ℂˣ} {f : ℤ}
    (l : RamifiedLocalData t ω f) (e : (Fv K v)ˣ) (he : ‖e.val - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r) :
    GeneralLinearGroup.scalar (Fin (n + 1)) e ∈ l.K' ∧ t.χ (ul (GeneralLinearGroup.scalar (Fin (n + 1)) e)) = 1 := by
  have q0 : (0 : ℝ) ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r := by have := SymplecticTransfer.residueCard_pos₃ v; positivity
  have hs := l.small (GeneralLinearGroup.scalar (Fin n) e) fun i j => by
    by_cases h : i = j
    · subst h; simpa [GeneralLinearGroup.scalar] using he
    · simpa [GeneralLinearGroup.scalar, Matrix.one_apply, h] using q0
  have hsub : (GeneralLinearGroup.scalar (Fin n) e).val =
      (GeneralLinearGroup.scalar (Fin (n + 1)) e).val.submatrix Fin.castSucc Fin.castSucc := Matrix.ext fun i j => by
    by_cases h : i = j
    · subst h; simp [GeneralLinearGroup.scalar]
    · simp [GeneralLinearGroup.scalar, h]
  refine ⟨?_, ?_⟩
  · rw [← SetLike.mem_coe, l.hK]
    refine ⟨⟨_, hs.1, hsub⟩, fun i => ?_, ?_⟩
    · constructor <;> simpa [GeneralLinearGroup.scalar, (Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne'] using q0
    · simpa [GeneralLinearGroup.scalar] using he
  · rw [ul, RankinSelbergTheory.RootExchange₂.toGL_eq' hsub]; exact hs.2
variable {k : Fld} [NumberField k] {n : ℕ}
def IsCloseToOneAtPlaces₂ {D : Dat k n} (L : D.L) (e : k) : Prop := ∀ u ∈ D.S, ‖toV u e - 1‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r
theorem val_localComponent_principalIdele (u : AdelicSymplecticBasics.Pl k) (e : kˣ) : (evU u (principalIdele₂ k e).2).val = toV u (e : k) := rfl
theorem kap {D : Dat k n} (L : D.L) {e : kˣ} (he : IsCloseToOneAtPlaces₂ L (e : k)) :
    (Function.mulSupport fun v : SymplecticTransfer.Pf k D.S => (D.ω.loc v.1 (evU v.1 (principalIdele₂ k e).2) : ℂ)).Finite ∧
    (D.ω.χ ((principalIdele₂ k e).1, 1) : ℂ) * ∏ᶠ v : SymplecticTransfer.Pf k D.S, (D.ω.loc v.1 (evU v.1 (principalIdele₂ k e).2) : ℂ) = 1 := by
  obtain ⟨h1, h2⟩ := RankinSelbergTheory.UnramifiedPrincipalSeriesFamily.finChar1 D.ω (principalIdele₂ k e).2
  refine ⟨(h1.preimage Subtype.val_injective.injOn).subset fun v hv => hv, ?_⟩
  have hS : ∀ u ∈ D.S, (D.ω.loc u (evU u (principalIdele₂ k e).2) : ℂ) = 1 := fun u hu => by
    have := (L u).cen (evU u (principalIdele₂ k e).2) (he u hu)
    exact congrArg Units.val this
  have e1 : ∏ᶠ v : SymplecticTransfer.Pf k D.S, (D.ω.loc v.1 (evU v.1 (principalIdele₂ k e).2) : ℂ) = ∏ᶠ v, (D.ω.loc v (evU v (principalIdele₂ k e).2) : ℂ) := by
    rw [finprod_subtype_eq_finprod_cond (f := fun v => (D.ω.loc v (evU v (principalIdele₂ k e).2) : ℂ)) (p := fun v => v ∉ D.S)]
    refine finprod_congr fun v => ?_
    by_cases hv : v ∈ D.S
    · simp [hv, hS v hv]
    · simp [hv]
  rw [e1, ← h2, ← Units.val_mul, ← map_mul, show (((principalIdele₂ k e).1, 1) * (1, (principalIdele₂ k e).2) : IdeleGroup₃ k) = principalIdele₂ k e from
    Prod.ext (mul_one _) (one_mul _), D.ω.triv]
  rfl
theorem globalWhittakerProduct_rational_scalar_mul {D : Dat k n} (L : D.L) (hcc : ∀ v (hv : v ∉ D.S), IsLocalCentralCharacter (rho D.φ v) (lch D.ω v)) {W} (hW : W ∈ D.𝒲)
    {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b) {e : kˣ} (he : IsCloseToOneAtPlaces₂ L (e : k)) (y) :
    GlobalWhittakerProduct₂ L b W ξ (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ e) * y) = GlobalWhittakerProduct₂ L b W ξ y := by
  obtain ⟨f1, f2⟩ := kap L he
  rw [← adelicScalar_principalIdele]
  set z := principalIdele₂ k e
  have hξc := restrictedTensor_scalar_mul_eq_centralCharacter (fun v => D.ω.loc v) (fun v W' hW' => span_cc (hcc v.1 v.2) hW') z.2 f1 hξ y.2
  have hWc := D.fam.cen W hW z y.1
  have hw : ∀ u ∈ D.S, (L u).w b (cp u (scA z * y).2) = (L u).w b (cp u y.2) := fun u hu => by
    obtain ⟨m1, m2⟩ := sc_K (L u) (evU u z.2) (he u hu)
    rw [Prod.snd_mul, map_mul, show (scA z : AutomorphicRepresentationsGL.GA k (Fin (n + 1))).2 = GeneralLinearGroup.scalar _ z.2 from rfl, localComponent_scalar₂,
      AutomorphicRepresentationsGL.scalar_comm, (L u).rk b _ m1, m2]
    simp
  unfold GlobalWhittakerProduct₂
  rw [Finset.prod_congr rfl hw, Prod.fst_mul, hWc, Prod.snd_mul, show (scA z : AutomorphicRepresentationsGL.GA k (Fin (n + 1))).2 = GeneralLinearGroup.scalar _ z.2 from rfl, hξc]
  linear_combination (W y.1 * ξ y.2 * ∏ u ∈ D.S, (L u).w b (cp u y.2)) * f2
theorem ser_sc {D : Dat k n} (L : D.L) (hcc : ∀ v (hv : v ∉ D.S), IsLocalCentralCharacter (rho D.φ v) (lch D.ω v)) {W} (hW : W ∈ D.𝒲)
    {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (b) {e : kˣ} (he : IsCloseToOneAtPlaces₂ L (e : k)) (y) :
    ser (GlobalWhittakerProduct₂ L b W ξ) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ e) * y) = ser (GlobalWhittakerProduct₂ L b W ξ) y := by
  unfold ser
  refine tsum_congr fun q => ?_
  rw [← adelicScalar_principalIdele, ← mul_assoc, ← adelicScalar_comm, adelicScalar_principalIdele, mul_assoc, globalWhittakerProduct_rational_scalar_mul L hcc hW hξ b he]
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
end
end
section
open NumberField Filter MeasureTheory Complex Matrix
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.Cp.MirabolicAutomorphy
open UnitaryConverseTheorem.Cp
open AutomorphicRepresentationsGL hiding WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv toV)
open LocalHarmonicAnalysis.FlathNumberField (jG ArchimedeanCompletionProduct φK)
open RankinSelbergTheory (em iT ad χb)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (emb xk xM xk_val_eq_xM xM_apply_eq_dite)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphicTensorProduct BaseChangeAndInduction
section loc
variable {K : Type} [Field K] [NumberField K] {n m : ℕ} {v : AdelicSymplecticBasics.Pl K} {t : SimpleTraceFormula.SimpleSupercuspidalType v n} {ω : (Fv K v)ˣ →* ℂˣ} {f : ℤ}
theorem q_lt (l : RamifiedLocalData t ω f) : (SymplecticTransfer.qv v)⁻¹ ^ l.r < 1 :=
  pow_lt_one₀ (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) (inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)) l.r_pos.ne'
theorem q0 (v : AdelicSymplecticBasics.Pl K) (r : ℕ) : (0 : ℝ) ≤ (SymplecticTransfer.qv v)⁻¹ ^ r := pow_nonneg (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) r
theorem K_ent (l : RamifiedLocalData t ω f) {h} (hh : h ∈ l.K') : (∀ i : Fin n, ‖h.val i.castSucc (Fin.last n)‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r ∧
    ‖h.val (Fin.last n) i.castSucc‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r) ∧ ‖h.val (Fin.last n) (Fin.last n) - 1‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r := by
  have : h ∈ TypeCongruenceSet t l.r := by rw [← l.hK]; exact hh
  exact this.2
theorem lo_K (l : RamifiedLocalData t ω f) {h : GLv (Fin (n + 1)) v} (h1 : h.val.submatrix Fin.castSucc Fin.castSucc = 1)
    (h2 : ∀ i : Fin n, h.val i.castSucc (Fin.last n) = 0) (h3 : ∀ i : Fin n, ‖h.val (Fin.last n) i.castSucc‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ l.r)
    (h4 : h.val (Fin.last n) (Fin.last n) = 1) : h ∈ l.K' := by
  rw [← SetLike.mem_coe, l.hK]
  refine ⟨⟨1, (l.small 1 fun i j => by simpa using q0 v l.r).1, by simp [h1]⟩, fun i => ⟨?_, h3 i⟩, ?_⟩
  · rw [h2]; simpa using q0 v l.r
  · rw [h4]; simpa using q0 v l.r
end loc
section
variable {k : Fld} [NumberField k] {n m : ℕ}
theorem localComponent_rational (v : AdelicSymplecticBasics.Pl k) (γ : GL (Fin m) k) : cp v (rationalToAdelicGL₄ k _ γ).2 = GeneralLinearGroup.map (toV v) γ := Units.ext rfl
theorem nLo_val (c : Fin n → k) (i j) : (lastRowLowerUnipotent c).val i j = xM (Nat.lt_succ_self n) (-c) j i := rfl
theorem nLo_K {D : Dat k n} (L : D.L) (c : Fin n → k) (hc : ∀ u ∈ D.S, ∀ i, ‖toV u (c i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r)
    {u} (hu : u ∈ D.S) : cp u (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent c)).2 ∈ (L u).K' := by
  rw [localComponent_rational]
  have e : ∀ i j, (GeneralLinearGroup.map (toV u) (lastRowLowerUnipotent c)).val i j = toV u (xM (Nat.lt_succ_self n) (-c) j i) := fun _ _ => rfl
  refine lo_K (L u) (Matrix.ext fun i j => ?_) (fun i => ?_) (fun i => ?_) ?_
  · rw [Matrix.submatrix_apply, e, xM_apply_eq_dite, dif_neg (by simp; omega)]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp [(Fin.castSucc_lt_last i).ne']
  · rw [e, xM_apply_eq_dite, dif_pos ⟨by simp, by simp⟩]
    simpa using hc u hu i
  · rw [e, xM_apply_eq_dite, dif_neg (by simp)]
    simp
structure Ctx {D : Dat k n} (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) : Prop where
  hW : W ∈ D.𝒲
  cc : ∀ v (hv : v ∉ D.S), IsLocalCentralCharacter (rho D.φ v) (lch D.ω v)
  lf : LocFam (LocalWhittakerSpaces D.φ)
  gt : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded true (GlobalWhittakerProduct₂ L true W ξ)
  gf : ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), IsGaugeBounded false (dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ))
  uv : ∃ C : ℂ, ∀ ξ ∈ Pif (LocalWhittakerSpaces D.φ), ∀ g, InRamifiedLevel L g → ser (GlobalWhittakerProduct₂ L true W ξ) g = C * ser (dualWhittaker₃ (GlobalWhittakerProduct₂ L false W ξ)) (iT g)
variable {D : Dat k n} {L : D.L} {W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ}
theorem inRamifiedLevel_rational_mul {γ : GL (Fin (n + 1)) k} (hγ : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ γ).2 ∈ (L u).K') {h} (hh : InRamifiedLevel L h) :
    InRamifiedLevel L (rationalToAdelicGL₄ k _ γ * h) := fun u hu => by
  rw [Prod.snd_mul, map_mul]
  exact mul_mem (hγ u hu) (hh u hu)
theorem U_lo (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (c : Fin n → k)
    (hc : ∀ u ∈ D.S, ∀ i, ‖toV u (c i)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r) {h} (hh : InRamifiedLevel L h) :
    ser (GlobalWhittakerProduct₂ L true W ξ) (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent c) * h) = ser (GlobalWhittakerProduct₂ L true W ξ) h := by
  obtain ⟨C, hC⟩ := H.uv
  rw [hC ξ hξ _ (inRamifiedLevel_rational_mul (fun u hu => nLo_K L c hc hu) hh), hC ξ hξ _ hh, RankinSelbergTheory.adelicInvTranspose_mul, iT_lastRowLowerUnipotent, whittakerSeries_rational_unipotentRadical_mul (H.gf ξ hξ)]
theorem U_gam (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (γ : GL (Fin (n + 1)) k)
    (hγ : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ γ).2 ∈ (L u).K') {h} (hh : InRamifiedLevel L h) :
    ser (GlobalWhittakerProduct₂ L true W ξ) (rationalToAdelicGL₄ k _ γ * h) = ser (GlobalWhittakerProduct₂ L true W ξ) h := by
  obtain ⟨u0, hu0⟩ := D.ne
  have E : ∀ u ∈ D.S, (∀ i : Fin n, ‖toV u (γ.val (Fin.last n) i.castSucc)‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r) ∧
      ‖toV u (γ.val (Fin.last n) (Fin.last n)) - 1‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r := fun u hu => by
    have := K_ent (L u) (hγ u hu)
    rw [localComponent_rational] at this
    exact ⟨fun i => (this.1 i).2, this.2⟩
  have N1 : ∀ u ∈ D.S, ‖toV u (γ.val (Fin.last n) (Fin.last n))‖ = 1 := fun u hu => by
    have h1 : ‖toV u (γ.val (Fin.last n) (Fin.last n)) - 1‖ < ‖(1 : Fv k u)‖ := by
      rw [norm_one]; exact (E u hu).2.trans_lt (q_lt (L u))
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1.ne
    rwa [sub_add_cancel, max_eq_right h1.le, norm_one] at this
  have e0 : γ.val (Fin.last n) (Fin.last n) ≠ 0 := fun h0 => by
    have := N1 u0 hu0
    rw [h0, map_zero, norm_zero] at this
    exact zero_ne_one this
  obtain ⟨a, g, eq⟩ := dec γ (Units.mk0 _ e0) rfl
  have hS : IsCloseToOneAtPlaces₂ L ((Units.mk0 _ e0 : kˣ) : k) := fun u hu => (E u hu).2
  have hc : ∀ u ∈ D.S, ∀ i : Fin n, ‖toV u (-(γ.val (Fin.last n) i.castSucc) / (Units.mk0 _ e0 : kˣ))‖ ≤ (SymplecticTransfer.qv u)⁻¹ ^ (L u).r :=
    fun u hu i => by
      rw [map_div₀, map_neg, norm_div, norm_neg, Units.val_mk0, N1 u hu, div_one]
      exact (E u hu).1 i
  calc _ = ser (GlobalWhittakerProduct₂ L true W ξ) (rationalToAdelicGL₄ k _ (GeneralLinearGroup.scalar _ (Units.mk0 _ e0)) * (rationalToAdelicGL₄ k _ (xk (Nat.lt_succ_self n) a) *
        (rationalToAdelicGL₄ k _ (emb n.le_succ g) * (rationalToAdelicGL₄ k _ (lastRowLowerUnipotent fun j => -(γ.val (Fin.last n) j.castSucc) / (Units.mk0 _ e0 : kˣ)) * h)))) := by
        conv_lhs => rw [eq]
        simp only [map_mul, mul_assoc]
    _ = _ := by
        rw [ser_sc L H.cc H.hW hξ true hS, whittakerSeries_rational_unipotentRadical_mul (H.gt ξ hξ), ser_emb (H.gt ξ hξ), U_lo H hξ _ hc hh]
def Phi (L : D.L) (W : RankinSelbergTheory.ArchimedeanGL₃ k (n + 1) → ℂ) (ξ : GLFiniteAdeles k (n + 1) → ℂ) (g : G k (n + 1)) : ℂ :=
  ser (GlobalWhittakerProduct₂ L true W ξ) ((rationalToAdelicGL₄ k _ (Classical.epsilon fun γ : GL (Fin (n + 1)) k => InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)))⁻¹ * g)
theorem phi_eq (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (γ : GL (Fin (n + 1)) k) (g) (hγ : InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) :
    Phi L W ξ g = ser (GlobalWhittakerProduct₂ L true W ξ) ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin (n + 1)) k => InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) with hγ0
  have h0 : InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) :=
    Classical.epsilon_spec (p := fun γ : GL (Fin (n + 1)) k => InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) ⟨γ, hγ⟩
  have e : (rationalToAdelicGL₄ k _ γ0)⁻¹ * g = rationalToAdelicGL₄ k _ (γ0⁻¹ * γ) * ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) := by
    rw [map_mul, map_inv]; group
  have hd : ∀ u ∈ D.S, cp u (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)).2 ∈ (L u).K' := fun u hu => by
    have e2 : (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)).2 = ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g).2 * (((rationalToAdelicGL₄ k _ γ)⁻¹ * g).2)⁻¹ := by
      rw [e, Prod.snd_mul (rationalToAdelicGL₄ k _ (γ0⁻¹ * γ)), mul_inv_cancel_right]
    rw [e2, map_mul, map_inv]
    exact mul_mem (h0 u hu) (inv_mem (hγ u hu))
  show ser (GlobalWhittakerProduct₂ L true W ξ) ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) = _
  rw [e, U_gam H hξ _ hd hγ]
theorem inRamifiedLevel_one : InRamifiedLevel L (1 : G k (n + 1)) := fun u _ => by
  show cp u 1 ∈ _
  rw [map_one]; exact one_mem _
theorem automorphicExtension_eq_whittakerSeries₂ (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (g) (hg : InRamifiedLevel L g) : Phi L W ξ g = ser (GlobalWhittakerProduct₂ L true W ξ) g := by
  rw [phi_eq H hξ 1 g (by simpa using hg), map_one, inv_one, one_mul]
theorem phi_rat (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) (η : GL (Fin (n + 1)) k) {g}
    (hW : ∃ γ : GL (Fin (n + 1)) k, InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) : Phi L W ξ (rationalToAdelicGL₄ k _ η * g) = Phi L W ξ g := by
  obtain ⟨γ, hγ⟩ := hW
  have e : (rationalToAdelicGL₄ k _ (η * γ))⁻¹ * (rationalToAdelicGL₄ k _ η * g) = (rationalToAdelicGL₄ k _ γ)⁻¹ * g := by
    rw [map_mul]; group
  rw [phi_eq H hξ γ g hγ, phi_eq H hξ (η * γ) _ (by rw [e]; exact hγ), e]
theorem whittakerSeries_rightTranslate₅ (ξ : GLFiniteAdeles k (n + 1) → ℂ) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) (x : G k (n + 1)) :
    ser (GlobalWhittakerProduct₂ L true W (SymplecticTransfer.rt h ξ)) x = ser (GlobalWhittakerProduct₂ L true W ξ) (x * ((1, h) : G k (n + 1))) := by
  unfold ser GlobalWhittakerProduct₂
  refine tsum_congr fun q => ?_
  have e : ∀ u ∈ D.S, (L u).w true (cp u (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * (x * ((1, h) : G k (n + 1)))).2) =
      (L u).w true (cp u (em n.le_succ (rationalToAdelicGL₄ k _ q.out) * x).2) := fun u hu => by
    rw [← mul_assoc, Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  rw [Finset.prod_congr rfl e]
  simp only [SymplecticTransfer.rightTranslate_apply₂, Prod.fst_mul, Prod.snd_mul, mul_one, mul_assoc]
theorem inRamifiedLevel_mul_of_mem_awayFromS {g} (hg : InRamifiedLevel L g) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) : InRamifiedLevel L (g * ((1, h) : G k (n + 1))) := fun u hu => by
  rw [Prod.snd_mul, map_mul, LocalHarmonicAnalysis.NumberFieldFlath.mem_trivialAtSubgroup_iff₂.1 hh u hu, mul_one]
  exact hg u hu
theorem automorphicExtension_rightTranslate₂ (H : Ctx L W) {ξ} (hξ : ξ ∈ Pif (LocalWhittakerSpaces D.φ)) {h} (hh : h ∈ AutomorphicRepresentationsGL.FiniteAdelicGLAwayFrom D.S (n + 1)) {g}
    (hW : ∃ γ : GL (Fin (n + 1)) k, InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) :
    Phi L W (SymplecticTransfer.rt h ξ) g = Phi L W ξ (g * ((1, h) : G k (n + 1))) := by
  set γ0 := Classical.epsilon fun γ : GL (Fin (n + 1)) k => InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g) with hγ0
  have h0 : InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) :=
    Classical.epsilon_spec (p := fun γ : GL (Fin (n + 1)) k => InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ)⁻¹ * g)) hW
  have h1 : InRamifiedLevel L ((rationalToAdelicGL₄ k _ γ0)⁻¹ * (g * ((1, h) : G k (n + 1)))) := by
    rw [← mul_assoc]; exact inRamifiedLevel_mul_of_mem_awayFromS h0 hh
  show ser (GlobalWhittakerProduct₂ L true W (SymplecticTransfer.rt h ξ)) ((rationalToAdelicGL₄ k _ γ0)⁻¹ * g) = _
  rw [whittakerSeries_rightTranslate₅ _ hh, phi_eq H hξ γ0 _ h1, mul_assoc]
end
end UnitaryConverseTheorem.Cp.MirabolicAutomorphy
end
end
