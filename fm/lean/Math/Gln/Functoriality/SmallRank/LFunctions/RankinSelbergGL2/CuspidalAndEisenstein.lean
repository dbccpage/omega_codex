import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ModerateGrowthGL2
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.Analysis.IntegralTransforms.GammaVerticalStrips
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.InverseTranspose
import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.GammaMultiplicativity
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.FunctionalEquation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.TestVectors
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct)
variable {K : Type} [Field K] [NumberField K]
theorem partialWhittakerCoefficient_rightTranslate₄ (χ : AddChar (AdeleRingProduct K) ℂ) (k : ℕ) {n : ℕ} (φ : G K n → ℂ) (a g : G K n) :
    PartialWhittakerCoefficient χ k (SymplecticTransfer.rt a φ) g = PartialWhittakerCoefficient χ k φ (g * a) := by
  simp only [PartialWhittakerCoefficient, SymplecticTransfer.rt, mul_assoc]
theorem pureWhittaker_mul_arch {n : ℕ} (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) (x : ArchimedeanGL₃ K n) (g : G K n) :
    pW w W (g * (x, 1)) = pW (fun h => w (h * x)) W g := by
  simp only [pW, Prod.fst_mul, Prod.snd_mul, mul_one]
theorem hasModerateGrowth_transposeInv {φ : G K 2 → ℂ} {r : ℕ} {B : ℝ} (h : HasModerateGrowth₃ r B φ) : HasModerateGrowth₃ r B (ti φ) := fun g => by
  have := h (iT g)
  simp only [ti]
  rwa [show dd (iT g) = dd' g from rfl, show dd' (iT g) = dd g by rw [dd', adelicInvTranspose_adelicInvTranspose], absDet_adelicInvTranspose, inv_inv,
    max_comm (dd' g)⁻¹, max_comm (ad g)⁻¹] at this
theorem isBoundedAutomorphic_transposeInv {φ : G K 2 → ℂ} (h : Au φ) : Au (ti φ) :=
  ⟨h.cont.comp continuous_adelicInvTranspose, fun γ g => by simp only [ti, adelicInvTranspose_mul, iT_ratG, h.inv]⟩
theorem aut_of (hM : FourierCoefficientMajorant) (m : ℕ) {φ' : G K 2 → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} {W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ}
    (au : Au φ') {r : ℕ} {B : ℝ} (mg : HasModerateGrowth₃ r B φ') (wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w W') (ae : AeS W')
    (cont : ∀ v, Continuous (W' v))
    (eqv : ∀ v u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g) : Aut' m φ' w W' :=
  ⟨au, ⟨r, B, mg⟩, unfoldable_of_moderateGrowth_glTwo hM au mg m true, unfoldable_of_moderateGrowth_glTwo hM (isBoundedAutomorphic_transposeInv au) (hasModerateGrowth_transposeInv mg) m false, wk,
    fun g => by
      have := RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose (χ := χb K false) au (C2.ps_b false) g
      simpa [χb, inv_inv, RankinSelbergTheory.L2.LongWeylElement₂] using this, ae, cont, eqv⟩
theorem aeS_of_aeS {n : ℕ} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ} (h : AeS W) : AeS W := h
theorem exists_inv_dd_mul_le (a : G K 2) : ∃ C ≥ (1 : ℝ), ∀ g, (dd (g * a))⁻¹ ≤ C * (dd g)⁻¹ := by
  obtain ⟨A, A1, h⟩ := mv_cpt (ι := Fin 2) (K := K) (isCompact_singleton (x := a⁻¹))
  refine ⟨max 1 (A * Real.exp (tG a)), le_max_left _ _, fun g => ?_⟩
  have m1 : mv g ≤ A * mv (g * a) := by simpa [mul_assoc] using h a⁻¹ rfl (g * a)
  have d0 := normalizedMinimalVector_pos g
  have d1 := normalizedMinimalVector_pos (g * a)
  rw [normalizedMinimalVector_eq, normalizedMinimalVector_eq, logNormDet_mul] at *
  have E0 := Real.exp_pos (-tG g)
  have E1 := Real.exp_pos (tG a)
  rw [inv_le_iff_one_le_mul₀' d1, ← mul_assoc]
  calc (1 : ℝ) = (Real.exp (-tG g) * mv g)⁻¹ * (Real.exp (-tG g) * mv g) :=
        (inv_mul_cancel₀ (by have := mv_pos g; positivity)).symm
    _ ≤ (Real.exp (-tG g) * mv g)⁻¹ * (Real.exp (-tG g) * (A * mv (g * a))) := by gcongr
    _ = (A * Real.exp (tG a)) * (Real.exp (-tG g) * mv g)⁻¹ * (Real.exp (-(tG g + tG a)) * mv (g * a)) := by
        rw [neg_add, Real.exp_add, Real.exp_neg (tG a)]; field_simp
    _ ≤ _ := by
        have := mv_pos g; have := mv_pos (g * a)
        have hX : 0 ≤ (Real.exp (-tG g) * mv g)⁻¹ := by positivity
        have hY : 0 ≤ Real.exp (-(tG g + tG a)) * mv (g * a) := by positivity
        have k := mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (A * Real.exp (tG a))) (mul_nonneg hX hY)
        linarith [k]
theorem hasModerateGrowth_rightTranslate {φ : G K 2 → ℂ} {r : ℕ} {B : ℝ} (h : HasModerateGrowth₃ r B φ) (a : G K 2) : ∃ B', HasModerateGrowth₃ r B' (SymplecticTransfer.rt a φ) := by
  obtain ⟨C, C1, hC⟩ := exists_inv_dd_mul_le a
  obtain ⟨C', C1', hC'⟩ := exists_inv_dd_mul_le (iT a)
  set D := max (max C C') (max (ad a) (ad a)⁻¹)
  have D1 : 1 ≤ D := C1.trans ((le_max_left _ _).trans (le_max_left _ _))
  refine ⟨B * D ^ r, fun g => ?_⟩
  have M1 : C2.MM (g * a) ≤ D * C2.MM g := by
    have m0 := C2.zero_le_MM g
    have D0 : 0 ≤ D := zero_le_one.trans D1
    have a0 := ad_pos a; have g0 := ad_pos g
    have q1 : (1 : ℝ) ≤ C2.MM g := by unfold C2.MM; exact le_max_of_le_left (le_max_left _ _)
    have q2 : (dd g)⁻¹ ≤ C2.MM g := by unfold C2.MM; exact le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
    have q3 : (dd' g)⁻¹ ≤ C2.MM g := by unfold C2.MM; exact le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
    have q4 : ad g ≤ C2.MM g := by unfold C2.MM; exact le_max_of_le_right (le_max_left _ _)
    have q5 : (ad g)⁻¹ ≤ C2.MM g := by unfold C2.MM; exact le_max_of_le_right (le_max_right _ _)
    have r1 : C ≤ D := (le_max_left _ _).trans (le_max_left _ _)
    have r2 : C' ≤ D := (le_max_right _ _).trans (le_max_left _ _)
    have r3 : ad a ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have r4 : (ad a)⁻¹ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have e' : dd' (g * a) = dd (iT g * iT a) := by rw [dd', adelicInvTranspose_mul]
    have s2 : (dd (g * a))⁻¹ ≤ D * C2.MM g :=
      (hC g).trans (mul_le_mul r1 q2 (inv_nonneg.2 (normalizedMinimalVector_pos g).le) D0)
    have s3 : (dd' (g * a))⁻¹ ≤ D * C2.MM g := by
      rw [e']; exact (hC' (iT g)).trans (mul_le_mul r2 q3 (inv_nonneg.2 (dd'_pos g).le) D0)
    have s4 : ad (g * a) ≤ D * C2.MM g := by
      rw [ad_mul, mul_comm]; exact mul_le_mul r3 q4 g0.le D0
    have s5 : (ad (g * a))⁻¹ ≤ D * C2.MM g := by
      rw [ad_mul, mul_inv, mul_comm]; exact mul_le_mul r4 q5 (inv_nonneg.2 g0.le) D0
    have s1 : (1 : ℝ) ≤ D * C2.MM g := one_le_mul_of_one_le_of_one_le D1 q1
    unfold C2.MM at s1 s2 s3 s4 s5 ⊢
    exact max_le (max_le s1 (max_le s2 s3)) (max_le s4 s5)
  have := h (g * a)
  have : ‖φ (g * a)‖ ≤ B * C2.MM (g * a) ^ r := this
  simp only [SymplecticTransfer.rt]
  have B0 : 0 ≤ B := by
    have := (norm_nonneg _).trans this
    exact nonneg_of_mul_nonneg_left this (pow_pos (one_pos.trans_le ((le_max_left _ _).trans (le_max_left _ _))) r)
  calc _ ≤ B * C2.MM (g * a) ^ r := this
    _ ≤ B * (D * C2.MM g) ^ r := by gcongr; exact C2.zero_le_MM _
    _ = _ := by rw [mul_pow]; unfold C2.MM; ring
theorem automorphicDatum_arch_rightTranslate (hM : FourierCoefficientMajorant) (m : ℕ) {φ' : G K 2 → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} {W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ}
    (au : Au φ') {r : ℕ} {B : ℝ} (mg : HasModerateGrowth₃ r B φ') (wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w W') (ae : AeS W')
    (cont : ∀ v, Continuous (W' v))
    (eqv : ∀ v u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g) (x : ArchimedeanGL₃ K 2) :
    Aut' m (SymplecticTransfer.rt (x, 1) φ') (fun h => w (h * x)) W' := by
  obtain ⟨B', mg'⟩ := hasModerateGrowth_rightTranslate mg (x, 1)
  exact aut_of hM m ⟨au.cont.comp (continuous_mul_right _), fun γ g => by simp only [SymplecticTransfer.rt, mul_assoc, au.inv]⟩ mg'
    (funext fun g => by rw [partialWhittakerCoefficient_rightTranslate₄, wk, pureWhittaker_mul_arch]) ae cont eqv
theorem sgn_one {φ' : G K 2 → ℂ} (hinv : ∀ g, φ' (rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1)) * g) = φ' g)
    {w : ArchimedeanGL₃ K 2 → ℂ} {W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ} (wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w W') {x : ArchimedeanGL₃ K 2}
    (hx : w x ≠ 0) (hw : w ((rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1))).1 * x) = w x) (h1 : ∀ v, W' v 1 = 1)
    {c : Pl K → ℂ} (hc : ∀ v, W' v (GeneralLinearGroup.scalar (Fin 2) (-1)) = c v) : ∏ᶠ v, c v = 1 := by
  set z := rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1))
  have ms : ∀ {A : Type} [CommRing A] (f : K →+* A), GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 2) (-1)) =
      GeneralLinearGroup.scalar (Fin 2) (-1) := fun f => Units.ext (Matrix.ext fun a b => by by_cases e : a = b <;> simp [e])
  have k : ∀ {A : Type} [CommRing A] (f : K →+* A) (y : GL (Fin 2) A),
      y * GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 2) (-1)) =
        GeneralLinearGroup.map f (GeneralLinearGroup.scalar (Fin 2) (-1)) * y := fun f y => by
    rw [ms, GeneralLinearGroup.scalar_commute]
  have zc : ∀ g : G K 2, g * z = z * g := fun g =>
    Prod.ext (Prod.ext (funext fun w => k _ _) (funext fun w => k _ _)) (k _ _)
  have e0 : ∀ g, PartialWhittakerCoefficient (χb K false) 1 φ' (z * g) = PartialWhittakerCoefficient (χb K false) 1 φ' g := fun g => by
    simp only [PartialWhittakerCoefficient]
    refine integral_congr_ae (.of_forall fun u => ?_)
    show φ' (u.1.1 * (z * g)) * _ = φ' (u.1.1 * g) * _
    rw [← mul_assoc, zc, mul_assoc, hinv]
  have e := e0 (x, 1)
  rw [wk] at e
  simp only [pW, Prod.fst_mul, Prod.snd_mul, mul_one, Prod.snd_one, map_one, h1, finprod_one] at e
  have cz : ∀ v, cp v z.2 = GeneralLinearGroup.scalar (Fin 2) (-1) := fun v => Eq.trans (Units.ext rfl) (ms (AdelicSymplecticBasics.toV v))
  simp only [cz, hc, hw] at e
  exact (mul_right_eq_self₀.1 e).resolve_right hx
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem areFiniteLocalFactors_iff_isLocalFactorData₂ {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {P Pd ε} :
    AreFiniteLocalFactors π π' P Pd ε ↔ IsLocalFactorData π π' P Pd ε := forall_congr' fun v => by rw [standard_characters_eq]; rfl
theorem gam_iff' {k : CharactersWithLocalConditions.Fld} [NumberField k] {π : Cusp k (Fin n)} {π' : Cusp k (Fin m)} {a b : ℂ → ℂ} :
    Gam π π' a b ↔ (Differentiable ℂ a ∧ Differentiable ℂ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ ∀ P Pd ε, IsLocalFactorData π π' P Pd ε →
      ∃ f g Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧ Differentiable ℂ Q ∧ Q ≠ 0 ∧ LfK P Q f ∧
        LfK Pd (fun s => Q (1 - s)) g ∧ ∀ s, f s * b s = a s * (∏ᶠ v, ε v s) * g (1 - s)) := by
  simp only [Gam, areFiniteLocalFactors_iff_isLocalFactorData₂]; rfl
theorem whittaker_scalar_neg_one {v : Pl K} {ρ : Rp (GLv (Fin n) v)} {ψ W} (S : IsIrreducibleGeneric₂ ρ ψ) (h : W ∈ Wh ρ ψ) :
    W (GeneralLinearGroup.scalar _ (-1)) = centralCharacterNegOne ρ * W 1 := by
  obtain ⟨Λ, S⟩ := S
  have := LocalHarmonicAnalysis.RankinSelbergGammaFactors.X.sgn_spec (ψ := ψ) ⟨Λ, LocalHarmonicAnalysis.WhittakerTypeLFactors.whittakerTypeFunctional_of_mirabolic S⟩
  obtain ⟨Λ', -, y, rfl⟩ := h
  simp [this]
open Classical in
def CuspidalEisensteinData.ext {π : Cusp K (Fin n)} {π' : Cusp K (Fin m)} (D : Dat π π') (T : Finset (Pl K)) : Dat π π' where
  S := D.S ∪ T
  α := D.α
  β := D.β
  C := D.C
  W := D.W
  W' := D.W'
  g := D.g
  g' := D.g'
  u v h := D.u v (Finset.notMem_union.1 h).1
  h v h := D.h v (Finset.notMem_union.1 h).1
  h' v h := D.h' v (Finset.notMem_union.1 h).1
  b v h := D.b v (Finset.notMem_union.1 h).1
  b' v h := D.b' v (Finset.notMem_union.1 h).1
  w v h := D.w v (Finset.notMem_union.1 h).1
  w' v h := D.w' v (Finset.notMem_union.1 h).1
theorem isArchWhittakerOfType_of_spherical [IsTotallyComplex K] {u₁ u₂ : ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} (e : ℕ) (h : IsSphericalWhittakerComplex u₁ u₂ w) : IsArchWhittakerOfType e u₁ u₂ w := by
  have E : IsEmpty (RP K) := ⟨fun v => (NumberField.InfinitePlace.not_isReal_iff_isComplex.2
    (IsTotallyComplex.isComplex v.1)) v.2⟩
  refine ⟨h.1, fun u t k x y hu hx hy ht ht' hk hk' => ?_⟩
  rw [h.2 u t k y hu hy ht' hk']
  simp only [Fintype.prod_empty, mul_one]
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Finset
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open AutomorphicComparison (GLv Rp)
open AutomorphicRepresentationsGL.Loc (cp)
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
theorem ψf' (v : Pl K) : ψb false v = (psi v)⁻¹ := by simp [ψb]
theorem cusp_side (hM : FourierCoefficientMajorant) (hF : FacEx) (hEnt : ConjugateRankinSelbergEntire) {N : ℕ} (hN : 2 < N) {ρ : Cusp K (Fin N)} {π : Cusp K (Fin 2)}
    (uρ : ρ.Unitary) (uπ : π.Unitary) (D : Dat ρ π) {P Pd : Pl K → ℂ[X]} {ε : Pl K → ℂ → ℂ} (J : IsLocalFactorData ρ π P Pd ε)
    {w : ArchimedeanGL₃ K 2 → ℂ} (hfac : Fac false π w) {x0 : ArchimedeanGL₃ K 2} (hx : w ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0) ≠ 0)
    (hz : w ((rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1))).1 * ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0)) =
      w ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0)) {Ψ Ψd : ℂ → ℂ}
    (hd : ∀ W φ' W', Adm true ρ W → Aut' N φ' (fun h => w (h * x0)) W' →
      HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (N - 2 - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ N 2 v) (tilde (W v))) (tilde (W' v))) :
    Pack Ψ Ψd 1 P Pd fun s => ∏ᶠ v, ε v s := by
  have g2 := fun v => gw hF two_pos uπ v
  have pk := pack_lt hEnt D two_pos hN uρ uπ J (Ψ := Ψ) (Ψd := Ψd) fun W W' hW hW' => by
    obtain ⟨φ, -, hsc, hwk⟩ := hfac W' hW'
    obtain ⟨B, hB⟩ := RankinSelbergTheory.LocalIntegrandEulerProduct.mg0 hsc
    refine hd W _ W' hW (automorphicDatum_arch_rightTranslate hM N hsc.toAu hB hwk hW'.2 (fun v => (g2 v).inv.cont (ψf' v ▸ hW'.1 v))
      (fun v u hu g => whittaker_unipotent_mul₅ (ψf' v ▸ hW'.1 v) hu g) x0)
  classical
  choose W1 a1 b1 using fun v => (g2 v).inv.one
  let W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ := fun v => if v ∈ D.S then W1 v else D.W' v
  have p : ∀ v, W' v ∈ Wh (π.loc v) (psi v)⁻¹ ∧ W' v 1 = 1 := fun v => by
    simp only [W']; split_ifs with e
    exacts [⟨a1 v, b1 v⟩, ⟨(D.w' v e).1, cs_one (D.w' v e).2⟩]
  obtain ⟨φ, -, s, hwk⟩ := hfac W' (D.adm' (fun v => (p v).1) fun v hv => if_neg hv)
  have sg := sgn_one (φ' := SymplecticTransfer.rt (x0, 1) φ) (fun g => by simp only [SymplecticTransfer.rt, mul_assoc, s.inv])
    (w := fun h => w (h * x0)) (funext fun g => by rw [partialWhittakerCoefficient_rightTranslate₄, hwk, pureWhittaker_mul_arch]) (x := (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1)
    (by simpa using hx) (by simpa [mul_assoc] using hz) (fun v => (p v).2)
    (c := fun v => centralCharacterNegOne (π.loc v)) fun v => by rw [whittaker_scalar_neg_one (g2 v).inv (p v).1, (p v).2, mul_one]
  have fin : (Function.mulSupport fun v => centralCharacterNegOne (π.loc v)).Finite :=
    D.S.finite_toSet.subset fun v h => by_contra fun l => h (sgn_sph (D.g' v).good (D.h' v l).1)
  have e1 : ∏ᶠ v, centralCharacterNegOne (π.loc v) ^ (N - 1) = 1 := by rw [← finprod_pow fin, sg, one_pow]
  rwa [e1] at pk
theorem eis_side (hM : FourierCoefficientMajorant) (hF : FacEx) (hCr : CrudeSatakeBound) (hL : InducedLocalFunctionalEquation) {N : ℕ} (hN : 2 < N) {ρ : Cusp K (Fin N)}
    {χ : Cusp K (Fin 1)} (uρ : ρ.Unitary) (uχ : χ.Unitary) {u₁ u₂ : ℂ} (hu : |(u₁ - u₂).re| < 1) {w : ArchimedeanGL₃ K 2 → ℂ}
    {φE : G K 2 → ℂ} {WE : ∀ v : Pl K, GLv (Fin 2) v → ℂ} (au : Au φE) {r : ℕ} {B : ℝ} (mg : HasModerateGrowth₃ r B φE)
    (wk : PartialWhittakerCoefficient (χb K false) 1 φE = pW w WE)
    (loc : ∀ v, WE v ∈ Wh (Ich χ u₁ u₂ v) (psi v)⁻¹ ∧ WE v 1 = 1 ∧ Continuous (WE v) ∧
      ∀ u, SymplecticTransfer.UniT u → ∀ g, WE v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * WE v g)
    (cs : ∀ β : Pl K → Fin 1 → ℂ, (∀ᶠ v in cofinite, HeckeM (χ.loc v) (β v)) →
      ∀ᶠ v in cofinite, SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (β v 0) u₁ u₂) (WE v))
    (x0 : ArchimedeanGL₃ K 2) {Ψ Ψd : ℂ → ℂ} (d : Differentiable ℂ Ψd)
    (hd : ∀ W φ' W', Adm true ρ W → Aut' N φ' (fun h => w (h * x0)) W' →
      HasDualCommonContinuation 1 Ψ Ψd (fun v => PsiJ (psi v) 0 (W v) (W' v))
        fun v => PsiJ (psi v) (N - 2 - 1) (SymplecticTransfer.rt (partialLongWeylElement₂ N 2 v) (tilde (W v))) (tilde (W' v)))
    {a₁ b₁ : ℂ → ℂ} (hG : ∀ P Pd ε, IsLocalFactorData ρ χ P Pd ε → ∃ f g Q : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
      Differentiable ℂ Q ∧ Q ≠ 0 ∧ LfK P Q f ∧ LfK Pd (fun s => Q (1 - s)) g ∧
        ∀ s, f s * b₁ s = a₁ s * (∏ᶠ v, ε v s) * g (1 - s)) :
    ∃ C : ℂ → ℂ, Differentiable ℂ C ∧ C ≠ 0 ∧ ∀ᶠ s in lR,
      C s * (a₁ (s + u₁) * a₁ (s + u₂) * Ψ s - 1 * Ψd (1 - s) * (b₁ (s + u₁) * b₁ (s + u₂))) = 0 := by
  classical
  obtain ⟨D0⟩ := exDat hF hCr (by omega : 0 < N) one_pos uρ uχ
  have hcs := cs D0.β (D0.S.finite_toSet.compl_mem_cofinite |> Filter.Eventually.mono <| fun v hv => D0.h' v hv)
  set T := (Filter.eventually_cofinite.1 hcs).toFinset
  set D := RankinSelbergTheory.GlobalIntegralRelations.CuspidalEisensteinData.ext D0 T
  obtain ⟨P₁, Pd₁, ε₁, J₁⟩ := exJ D (by omega) one_pos
  obtain ⟨f₁, g₁, Q₁, hf₁, hg₁, hQ₁, Q₁0, lf₁, lg₁, fe₁⟩ := hG P₁ Pd₁ ε₁ J₁
  have nT : ∀ v ∉ D.S, SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (D.β v 0) u₁ u₂) (WE v) := fun v hv => by
    have h2 := (Finset.notMem_union.1 hv).2
    have h3 : SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (bt2 v (D0.β v 0) u₁ u₂) (WE v) := by simpa [T] using h2
    exact h3
  have aes : AeS WE := RankinSelbergTheory.C4.ae_spherical_of_isCasselmanShalika (S := D.S) nT
  have pk := functionalEquationData_shift_product D hN J₁ u₁ u₂ (η := fun _ => 1) (Ψ := Ψ) (Ψd := Ψd) hQ₁ Q₁0 hf₁ lf₁ (fun v => by
      obtain ⟨W, hW, h1, e', q, r⟩ := hL K N ρ χ u₁ u₂ v (P₁ v) (Pd₁ v) (ε₁ v) (WE v) hN uρ uχ hu (J₁ v) (loc v).1
        (loc v).2.1
      exact ⟨W, hW, h1, e', q, fun s => by rw [r s, one_mul]; rfl⟩)
    (fun v hv => ⟨nT v hv, rfl⟩) (fun _ => one_ne_zero) fun W hW => hd W _ WE hW
      (automorphicDatum_arch_rightTranslate hM N au mg wk aes (fun v => (loc v).2.2.1) (fun v => (loc v).2.2.2) x0)
  rw [finprod_one] at pk
  have lg2 : LfK (P2 Pd₁ (-u₁) (-u₂)) (fun s => Q₁ (1 - s + u₁) * Q₁ (1 - s + u₂))
      fun s => g₁ (s + -u₁) * g₁ (s + -u₂) := by
    convert isFinitePart_mul_shift lg₁ (-u₁) (-u₂) using 2
    ring_nf
  have dG : Differentiable ℂ fun s => g₁ (s + -u₁) * g₁ (s + -u₂) := by fun_prop
  have dQ : Differentiable ℂ fun s => Q₁ (s + u₁) * Q₁ (s + u₂) := by fun_prop
  have dQ1 : Differentiable ℂ fun s => Q₁ (s + u₁) := by fun_prop
  have dQ2 : Differentiable ℂ fun s => Q₁ (s + u₂) := by fun_prop
  refine rel (Q := fun s => Q₁ (s + u₁) * Q₁ (s + u₂)) pk d dG dQ (mul_ne dQ1 dQ2 (shift_ne Q₁0 u₁) (shift_ne Q₁0 u₂))
    (isFinitePart_mul_shift lf₁ u₁ u₂) lg2 one_ne_zero fun s => ?_
  have h1 := fe₁ (s + u₁)
  have h2 := fe₁ (s + u₂)
  have fin : ∀ c, (Function.mulSupport fun v => ε₁ v c).Finite := fun c =>
    D.S.finite_toSet.subset fun v h => by_contra fun l => h (by show ε₁ v c = 1; rw [(D.unr (by omega) one_pos J₁ v l).2.2]; rfl)
  rw [finprod_mul_distrib (fin _) (fin _)]
  have e1 : 1 - s + -u₁ = 1 - (s + u₁) := by ring
  have e2 : 1 - s + -u₂ = 1 - (s + u₂) := by ring
  show f₁ (s + u₁) * f₁ (s + u₂) * (b₁ (s + u₁) * b₁ (s + u₂)) =
    a₁ (s + u₁) * a₁ (s + u₂) * ((∏ᶠ v, ε₁ v (s + u₁)) * ∏ᶠ v, ε₁ v (s + u₂)) * (g₁ (1 - s + -u₁) * g₁ (1 - s + -u₂))
  rw [e1, e2]
  linear_combination (f₁ (s + u₂) * b₁ (s + u₂)) * h1 + (a₁ (s + u₁) * (∏ᶠ v, ε₁ v (s + u₁)) * g₁ (1 - (s + u₁))) * h2
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
theorem archMultiplicativityGLnGL2_of_localFunctionalEq (hGD : GenDual) (hBes : MaassFixedVectorBesselFactorisation) (hF : FacEx) (hCr : CrudeSatakeBound) (hEnt : ConjugateRankinSelbergEntire) (hM : FourierCoefficientMajorant) (hE : EisensteinWithArchWhittaker)
    (hL : InducedLocalFunctionalEquation) : ArchMultiplicativityGLnGL2 := by
  intro k _ _ N ρ π χ e u₁ u₂ a b a₁ b₁ hN uρ uπ uχ hMI hu hS hG hG₁ s
  have hN' : 2 < N := by omega
  obtain ⟨w, hw, hfac⟩ := hBes k π e u₁ u₂ uπ hMI hu
  have hwg := isArchWhittakerOfType_of_spherical e hw
  obtain ⟨x0, hx0, hz⟩ := archWhittaker_ne_zero_and_neg_one_invariant hwg
  obtain ⟨Ψ, Ψd, d, d0, hGD'⟩ := hGD k 2 N ρ (fun h => w (h * x0)) two_pos hN' uρ
    (hwg.1.comp (continuous_mul_right x0)) (fun u hu g => by simp only [mul_assoc]; exact archWhittaker_unipotent_mul hwg hu _)
    (by simpa using hx0)
  have same : SameInf ρ ρ := (hF k N ρ true (by omega) uρ).2.1
  have hd := fun W φ' W' hW haut => hGD' ρ uρ same W φ' W' hW haut
  obtain ⟨D⟩ := exDat hF hCr (by omega : 0 < N) two_pos uρ uπ
  obtain ⟨P, Pd, ε, J⟩ := exJ D (by omega) two_pos
  have pk := cusp_side hM hF hEnt hN' uρ uπ D J hfac hx0 hz hd
  rw [gam_iff'] at hG hG₁
  obtain ⟨ha, hb, a0, b0, hG⟩ := hG
  obtain ⟨f, g, Q, hf, hg, hQ, Q0, lf, lg, fe⟩ := hG P Pd ε J
  obtain ⟨C₁, dC₁, C₁0, h1⟩ := rel pk d hg hQ Q0 lf lg one_ne_zero fe
  obtain ⟨φE, WE, au, ⟨r, B, mg⟩, -, wk, loc, cs⟩ := hE k χ e u₁ u₂ w uχ hS hu hwg
  obtain ⟨ha₁, hb₁, -, -, hG₁⟩ := hG₁
  obtain ⟨C₂, dC₂, C₂0, h2⟩ := eis_side hM hF hCr hL hN' uρ uχ hu au mg wk loc cs x0 d hd hG₁
  exact combine d d0 dC₁ dC₂ C₁0 C₂0 ha hb (A := fun s => a₁ (s + u₁) * a₁ (s + u₂))
    (B := fun s => b₁ (s + u₁) * b₁ (s + u₂)) (by fun_prop) (by fun_prop) h1 h2 s
theorem archMultiplicativityGLnGL2_of_global (hGD : GenDual) (hBes : MaassFixedVectorBesselFactorisation) (hF : FacEx) (hCr : CrudeSatakeBound) (hEnt : ConjugateRankinSelbergEntire) (hM : FourierCoefficientMajorant) (hE : EisensteinWithArchWhittaker) : ArchMultiplicativityGLnGL2 :=
  archMultiplicativityGLnGL2_of_localFunctionalEq hGD hBes hF hCr hEnt hM hE (RankinSelbergTheory.LocalTestVectors.locP hF)
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
variable {K : Type} [Field K] [NumberField K] {Ψ Ψd : ℂ → ℂ} {P Pd : Pl K → ℂ[X]}
theorem pack_abs' {X : Pl K → Type} {ok : ∀ v, X v → Prop} {Z Zd : ∀ v, X v → ℂ → ℂ} {E Ed Q0 f : ℂ → ℂ}
    {S : Finset (Pl K)} {x0 : ∀ v, X v} {ε : Pl K → ℂ → ℂ} {η : Pl K → ℂ} (hE : IsInverseEulerProduct P E) (hEd : IsInverseEulerProduct Pd Ed)
    (q0 : Differentiable ℂ Q0) (n0 : Q0 ≠ 0) (hf : Differentiable ℂ f) (lf : LfK P Q0 f)
    (mo : ∀ v, Ja.Mono v (ε v)) (h0 : ∀ v, η v ≠ 0)
    (fe : ∀ v x, ok v x → ∃ e e', Quot v (P v) (Z v x) e ∧ Quot v (Pd v) (Zd v x) e' ∧ ∀ s, e' (1 - s) = η v * ε v s * e s)
    (one : ∀ v, ∃ x, ok v x ∧ ∀ s, Z v x s = 1) (b : ∀ v ∉ S, ok v (x0 v) ∧ η v = 1 ∧ ε v = 1)
    (c : ∀ᶠ s in lR, ∀ v ∉ S, Z v (x0 v) s * (P v).eval (Xs v s) = 1 ∧ Zd v (x0 v) s * (Pd v).eval (Xs v s) = 1)
    (d : ∀ W : ∀ v, X v, (∀ v, ok v (W v)) → (∀ v ∉ S, W v = x0 v) → ∃ Q1 : ℂ → ℂ, Differentiable ℂ Q1 ∧ Q1 ≠ 0 ∧
      HasDualCommonContinuation Q1 Ψ Ψd (fun v => Z v (W v)) fun v => Zd v (W v)) :
    Pack Ψ Ψd (∏ᶠ v, η v) P Pd fun s => ∏ᶠ v, ε v s := by
  classical
  choose x x1 x2 using one
  let W : ∀ v, X v := fun v => if v ∈ S then x v else x0 v
  obtain ⟨Q1, q1, n1, hd⟩ := d W (fun v => by simp only [W]; split_ifs with h; exacts [x1 v, (b v h).1]) fun v h => if_neg h
  refine pack_abs (ok := fun v y => ok v y ∧ (v ∈ S → y = x v)) hE hEd q0 q1 n0 n1 hf lf mo h0 (fun v y o => fe v y o.1)
    (fun v => ⟨x v, ⟨x1 v, fun _ => rfl⟩, x2 v⟩) (fun v hv => ⟨⟨(b v hv).1, fun h => absurd h hv⟩, (b v hv).2⟩) c
    fun W' p q => ?_
  have : W' = W := funext fun v => by
    by_cases hv : v ∈ S
    · simp only [W, if_pos hv]; exact (p v).2 hv
    · simp only [W, if_neg hv]; exact q v hv
  rw [this]; exact hd
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL LocalHarmonicAnalysis.StrongMultiplicityOne₂ RankinSelbergTheory.C4 Polynomial
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K]
theorem automorphicDatum_zero_arch_rightTranslate {φ' : G K 2 → ℂ} {w : ArchimedeanGL₃ K 2 → ℂ} {W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ}
    (au : Au φ') {r : ℕ} {B : ℝ} (mg : HasModerateGrowth₃ r B φ') (wk : PartialWhittakerCoefficient (χb K false) 1 φ' = pW w W') (ae : AeS W')
    (cont : ∀ v, Continuous (W' v))
    (eqv : ∀ v u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g) (x : ArchimedeanGL₃ K 2) :
    Aut' 0 (SymplecticTransfer.rt (x, 1) φ') (fun h => w (h * x)) W' := by
  obtain ⟨B', mg'⟩ := hasModerateGrowth_rightTranslate mg (x, 1)
  have au' : Au (SymplecticTransfer.rt (x, 1) φ') := ⟨au.cont.comp (continuous_mul_right _), fun γ g => by simp only [SymplecticTransfer.rt, mul_assoc, au.inv]⟩
  exact ⟨au', ⟨r, B', mg'⟩, fun h => absurd h (by omega), fun h => absurd h (by omega),
    funext fun g => by rw [partialWhittakerCoefficient_rightTranslate₄, wk, pureWhittaker_mul_arch],
    fun g => by
      have := RankinSelbergTheory.L2.whittakerCoeff_inverseTranspose (χ := χb K false) au' (C2.ps_b false) g
      simpa [χb, inv_inv, RankinSelbergTheory.L2.LongWeylElement₂] using this, ae, cont, eqv⟩
theorem central_exp_rightTranslate {φ : G K 2 → ℂ} {z : ℂ} (h : ∀ (τ : ℝ) g, φ (scA (aI τ) * g) = Complex.exp (z * τ) * φ g) (a : G K 2) :
    ∀ (τ : ℝ) g, SymplecticTransfer.rt a φ (scA (aI τ) * g) = Complex.exp (z * τ) * SymplecticTransfer.rt a φ g := fun τ g => by
  simp only [SymplecticTransfer.rt, mul_assoc, h]
theorem quad_ne (c : ℂ) : (fun s : ℂ => (s - 1 - c) * (s - c)) ≠ 0 := fun e => by
  have := congrFun e (c + 2); simp only [Pi.zero_apply] at this; ring_nf at this; norm_num at this
theorem cusp_side22 (hF : FacEx) (hEnt : ConjugateRankinSelbergEntire) {ρ π : Cusp K (Fin 2)} (uρ : ρ.Unitary) (uπ : π.Unitary) (D : Dat ρ π)
    {P Pd : Pl K → ℂ[X]} {ε : Pl K → ℂ → ℂ} (J : IsLocalFactorData ρ π P Pd ε)
    {w : ArchimedeanGL₃ K 2 → ℂ} (hfac : Fac false π w) {x0 : ArchimedeanGL₃ K 2} (hx : w ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0) ≠ 0)
    (hz : w ((rationalToAdelicGL₄ K _ (GeneralLinearGroup.scalar (Fin 2) (-1))).1 * ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0)) =
      w ((rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1 * x0)) {Ψ Ψd : ℂ → ℂ}
    (hd : ∀ W φ' W' Φ (z : ℂ), Adm true ρ W → Aut' 0 φ' (fun h => w (h * x0)) W' →
      (∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) → AdmΦ Φ → ∃ c : ℂ,
        HasDualCommonContinuation (fun s => (s - 1 - c) * (s - c)) Ψ Ψd (fun v => PsiE (W v) (W' v) (Φ v))
          fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))) :
    Pack Ψ Ψd 1 P Pd fun s => ∏ᶠ v, ε v s := by
  classical
  have g2 := fun v => gw hF two_pos uπ v
  obtain ⟨⟨E, e⟩, E', e'⟩ := D.ep two_pos two_pos J
  obtain ⟨Q, k⟩ : ∃ Q, IsPoleCancellingFactor ρ π Q := by
    by_cases z : ∃ t, IsTwistedConjugate ρ π t
    · exact let ⟨t, z⟩ := z; ⟨_, .inr ⟨t, z, rfl⟩⟩
    · exact ⟨1, .inl ⟨not_exists.1 z, rfl⟩⟩
  obtain ⟨f, f1, -, f2⟩ := (hEnt K 2 2 ρ π P Pd ε two_pos two_pos uρ uπ J).2 rfl Q k
  obtain ⟨zc, -, cen⟩ := uπ
  have one : ∀ v, ∃ x : LocalWhittakerSchwartzTriple 2 v, okE ρ π v x ∧ ∀ s, PsiE x.1 x.2.1 x.2.2 s = 1 := fun v => by
    obtain ⟨W', a, b⟩ := (D.g' v).inv.one
    obtain ⟨W, c, Φ, c', d⟩ := exists_whittaker_integral_one_of_eq two_pos (D.g v) (D.g' v).inv a b
    exact ⟨(W, W', Φ), ⟨c, a, c'⟩, fun s => (congrFun psiE_eq_zeta s).trans (d.zt _ s).2⟩
  have dd : ∀ W : ∀ v, LocalWhittakerSchwartzTriple 2 v, (∀ v, okE ρ π v (W v)) → (∀ v ∉ D.S, W v = (D.W v, D.W' v, integralVectorIndicator 2 v)) →
      ∃ Q1 : ℂ → ℂ, Differentiable ℂ Q1 ∧ Q1 ≠ 0 ∧ HasDualCommonContinuation Q1 Ψ Ψd (fun v => PsiE (W v).1 (W v).2.1 (W v).2.2)
        fun v => PsiE (tilde (W v).1) (tilde (W v).2.1) (hat (psi v) (W v).2.2) := fun W p q => by
    have hW' : Adm false π fun v => (W v).2.1 := D.adm' (fun v => (p v).2.1) fun v hv => congrArg (·.2.1) (q v hv)
    obtain ⟨φ, hφ, hsc, hwk⟩ := hfac _ hW'
    obtain ⟨B, hB⟩ := RankinSelbergTheory.LocalIntegrandEulerProduct.mg0 hsc
    obtain ⟨c, hc⟩ := hd (fun v => (W v).1) _ _ (fun v => (W v).2.2) zc
      (D.adm (fun v => (p v).1) fun v hv => congrArg Prod.fst (q v hv))
      (automorphicDatum_zero_arch_rightTranslate hsc.toAu hB hwk hW'.2 (fun v => (g2 v).inv.cont (ψf' v ▸ hW'.1 v))
        (fun v u hu g => whittaker_unipotent_mul₅ (ψf' v ▸ hW'.1 v) hu g) x0)
      (central_exp_rightTranslate (cen φ hφ) _) (admΦ (fun v => (p v).2.2) fun v hv => congrArg (·.2.2) (q v hv))
    exact ⟨_, by fun_prop, quad_ne c, hc⟩
  have pk := pack_abs' (ok := okE ρ π) (Z := fun v x => PsiE x.1 x.2.1 x.2.2) (Ψ := Ψ) (Ψd := Ψd)
    (Zd := fun v x => PsiE (tilde x.1) (tilde x.2.1) (hat (psi v) x.2.2)) (S := D.S)
    (x0 := fun v => (D.W v, D.W' v, integralVectorIndicator 2 v)) e e' (kill_d k).1 (kill_d k).2 f1 f2
    (D.mono two_pos two_pos J) (fun v => pow_ne_zero _ (MirabolicRankinSelberg.sgn_ne (D.g' v).good))
    (fun v x o => functional_equation_equal_rank (psi_cont v) (psi_ne v) (le_eq (J v)) o.1 o.2.1 o.2.2)
    one (fun v hv => ⟨⟨(D.w v hv).1, (D.w' v hv).1, integralIndicator_mem_schwartzBruhat₂⟩, by rw [sgn_sph (D.g' v).good (D.h' v hv).1, one_pow],
      (D.unr two_pos two_pos J v hv).2.2⟩) (D.unramified_zetaIntegral_mul_eval_eq_one two_pos J) dd
  choose W1 a1 b1 using fun v => (g2 v).inv.one
  let W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ := fun v => if v ∈ D.S then W1 v else D.W' v
  have p : ∀ v, W' v ∈ Wh (π.loc v) (psi v)⁻¹ ∧ W' v 1 = 1 := fun v => by
    simp only [W']; split_ifs with e
    exacts [⟨a1 v, b1 v⟩, ⟨(D.w' v e).1, cs_one (D.w' v e).2⟩]
  obtain ⟨φ, -, s, hwk⟩ := hfac W' (D.adm' (fun v => (p v).1) fun v hv => if_neg hv)
  have sg := sgn_one (φ' := SymplecticTransfer.rt (x0, 1) φ) (fun g => by simp only [SymplecticTransfer.rt, mul_assoc, s.inv])
    (w := fun h => w (h * x0)) (funext fun g => by rw [partialWhittakerCoefficient_rightTranslate₄, hwk, pureWhittaker_mul_arch]) (x := (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn 2 K)).1)
    (by simpa using hx) (by simpa [mul_assoc] using hz) (fun v => (p v).2)
    (c := fun v => centralCharacterNegOne (π.loc v)) fun v => by rw [whittaker_scalar_neg_one (g2 v).inv (p v).1, (p v).2, mul_one]
  have fin : (Function.mulSupport fun v => centralCharacterNegOne (π.loc v)).Finite :=
    D.S.finite_toSet.subset fun v h => by_contra fun l => h (sgn_sph (D.g' v).good (D.h' v l).1)
  have e1 : ∏ᶠ v, centralCharacterNegOne (π.loc v) ^ (2 - 1) = 1 := by rw [← finprod_pow fin, sg, one_pow]
  rwa [e1] at pk
end RankinSelbergTheory.GlobalIntegralRelations
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Finset
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.GlobalIntegralRelations
open SymplecticTransfer LocalHarmonicAnalysis AutomorphicRepresentationsGL Polynomial RankinSelbergTheory.C4
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR ev_lR Xs residueCardNegPow_ne_zero poly_ev qc0 La quot_iff)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi psi_cont psi_ne psi_unram)
open AutomorphicComparison (GLv Rp)
variable {K : Type} [Field K] [NumberField K]
theorem euler_data_glTwo_eisenstein {ρ : Cusp K (Fin 2)} {χ : Cusp K (Fin 1)} (D : Dat ρ χ) {P₁ Pd₁ : Pl K → ℂ[X]}
    {ε₁ : Pl K → ℂ → ℂ} (J : IsLocalFactorData ρ χ P₁ Pd₁ ε₁) (u₁ u₂ : ℂ) {Ψ Ψd : ℂ → ℂ} {W' : ∀ v : Pl K, GLv (Fin 2) v → ℂ}
    {Q₁ f₁ : ℂ → ℂ} (hQ : Differentiable ℂ Q₁) (Q0 : Q₁ ≠ 0) (hf : Differentiable ℂ f₁) (lf : LfK P₁ Q₁ f₁)
    (hloc : ∀ v, ∃ W ∈ Wh (ρ.loc v) (psi v), ∃ Φ ∈ SymplecticTransfer.SchwartzBruhatSpace 2 v, (∀ s, PsiE W (W' v) Φ s = 1) ∧ ∃ e',
      Quot v (P2 Pd₁ (-u₁) (-u₂) v) (PsiE (tilde W) (tilde (W' v)) (hat (psi v) Φ)) e' ∧
        ∀ s, e' (1 - s) = (ε₁ v (s + u₁) * ε₁ v (s + u₂)) * (P2 P₁ u₁ u₂ v).eval (Xs v s))
    (hunr : ∀ v ∉ D.S, IsCasselmanShalika (psi v)⁻¹ (bt2 v (D.β v 0) u₁ u₂) (W' v))
    (hd : ∀ W Φ, Adm true ρ W → AdmΦ Φ → ∃ c : ℂ, HasDualCommonContinuation (fun s => (s - 1 - c) * (s - c)) Ψ Ψd
      (fun v => PsiE (W v) (W' v) (Φ v)) fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φ v))) :
    Pack Ψ Ψd 1 (P2 P₁ u₁ u₂) (P2 Pd₁ (-u₁) (-u₂)) fun s => ∏ᶠ v, ε₁ v (s + u₁) * ε₁ v (s + u₂) := by
  classical
  have hn : 0 < 2 := two_pos
  have hm : 0 < 1 := one_pos
  choose W1 a1 Φ1 b1 a2 a3 using hloc
  obtain ⟨⟨E, e⟩, E', e'⟩ := D.ep hn hm J
  have nq : ∀ (v : Pl K) (u : ℂ), ‖(qv v : ℂ) ^ (-u)‖ = qv v ^ (-u.re) := fun v u => by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ v)]; simp
  have c : ∀ᶠ s in lR, ∀ v ∉ D.S, PsiE (D.W v) (W' v) (integralVectorIndicator 2 v) s * (P2 P₁ u₁ u₂ v).eval (Xs v s) = 1 ∧
      PsiE (tilde (D.W v)) (tilde (W' v)) (hat (psi v) (integralVectorIndicator 2 v)) s * (P2 Pd₁ (-u₁) (-u₂) v).eval (Xs v s) = 1 := by
    filter_upwards [ev_lR.2 ⟨D.C + |u₁.re| + |u₂.re| + 1, fun s h => h⟩] with s hs v hv
    have i := hecke_ne (D.h v hv)
    have i' := hecke_ne (D.h' v hv)
    have ib : ∀ j, bt2 v (D.β v 0) u₁ u₂ j ≠ 0 := fun j => by
      fin_cases j <;> simp [bt2, i' 0, Complex.cpow_eq_zero_iff, (residueCard_pos₃ v).ne']
    have q1 := one_lt_residueCard₇ v
    have key : ∀ (a : ℂ) (u : ℂ), ‖a‖ ≤ qv v ^ D.C → |u.re| ≤ |u₁.re| + |u₂.re| → ‖a * (qv v : ℂ) ^ (-u)‖ < qv v ^ s.re := by
      intro a u ha hu
      rw [norm_mul, nq]
      calc _ ≤ qv v ^ D.C * qv v ^ (-u.re) := mul_le_mul_of_nonneg_right ha (by positivity)
        _ = qv v ^ (D.C + -u.re) := (Real.rpow_add (residueCard_pos₃ v) _ _).symm
        _ < _ := Real.rpow_lt_rpow_of_exponent_lt q1 (by linarith [neg_abs_le u.re, le_abs_self u.re])
    have lt : ∀ i j, ‖D.α v i * bt2 v (D.β v 0) u₁ u₂ j‖ < qv v ^ s.re := fun a j => by
      fin_cases j
      · simpa [bt2, mul_assoc] using key _ u₁ (D.b v hv a 0) (by linarith [abs_nonneg u₂.re])
      · simpa [bt2, mul_assoc] using key _ u₂ (D.b v hv a 0) (by linarith [abs_nonneg u₁.re])
    have lt' : ∀ i j, ‖(D.α v)⁻¹ i * (bt2 v (D.β v 0) u₁ u₂)⁻¹ j‖ < qv v ^ s.re := fun a j => by
      fin_cases j
      · refine lt_of_eq_of_lt ?_ (key _ (-u₁) (D.b' v hv a 0) (by simp only [Complex.neg_re, abs_neg]; linarith [abs_nonneg u₂.re]))
        congr 1
        show (D.α v a)⁻¹ * (D.β v 0 * (qv v : ℂ) ^ (-u₁))⁻¹ = _
        simp only [Pi.inv_apply, neg_neg]; rw [mul_inv, Complex.cpow_neg, inv_inv]; ring
      · refine lt_of_eq_of_lt ?_ (key _ (-u₂) (D.b' v hv a 0) (by simp only [Complex.neg_re, abs_neg]; linarith [abs_nonneg u₁.re]))
        congr 1
        show (D.α v a)⁻¹ * (D.β v 0 * (qv v : ℂ) ^ (-u₂))⁻¹ = _
        simp only [Pi.inv_apply, neg_neg]; rw [mul_inv, Complex.cpow_neg, inv_inv]; ring
    have un := D.unr hn hm J v hv
    refine ⟨?_, ?_⟩
    · rw [psiE_eq_inv_eulerFactor (D.w v hv).2 (hunr v hv) i ib lt, P2_eval, un.1, rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval]
      rw [← eulerFactor_pair_shift v (D.α v) (D.β v) u₁ u₂ s]
      exact inv_mul_cancel₀ (eul_ne lt)
    · rw [hat_one (D.u v hv), psiE_eq_inv_eulerFactor (cs_tilde (D.w v hv).2 i) (cs_tilde (hunr v hv) ib) (fun a => inv_ne_zero (i a))
        (fun a => inv_ne_zero (ib a)) lt', P2_eval, un.2.1, rankinSelbergEulerPolynomial_eval, rankinSelbergEulerPolynomial_eval, ← eulerFactor_inv_pair_shift v (D.α v) (D.β v) u₁ u₂ s]
      exact inv_mul_cancel₀ (eul_ne lt')
  have pk := pack_abs' (X := fun v => (GLv (Fin 2) v → ℂ) × ((Fin 2 → AdelicSymplecticBasics.Fv K v) → ℂ))
    (ok := fun v x => x = (W1 v, Φ1 v) ∨ (v ∉ D.S ∧ x = (D.W v, integralVectorIndicator 2 v)))
    (Z := fun v x => PsiE x.1 (W' v) x.2) (Ψ := Ψ) (Ψd := Ψd) (η := fun _ => 1)
    (Zd := fun v x => PsiE (tilde x.1) (tilde (W' v)) (hat (psi v) x.2)) (S := D.S) (x0 := fun v => (D.W v, integralVectorIndicator 2 v))
    (eulerProduct_mul_shift e u₁ u₂) (eulerProduct_mul_shift e' (-u₁) (-u₂)) (hQ.comp (by fun_prop) |>.mul (hQ.comp (by fun_prop)))
    (mul_ne (hQ.comp (by fun_prop)) (hQ.comp (by fun_prop)) (shift_ne Q0 u₁) (shift_ne Q0 u₂))
    ((hf.comp (by fun_prop)).mul (hf.comp (by fun_prop))) (isFinitePart_mul_shift lf u₁ u₂)
    (fun v => mono_sh (D.mono hn hm J v) u₁ u₂) (fun _ => one_ne_zero) (fun v x o => ?_) (fun v => ⟨_, .inl rfl, a2 v⟩)
    (fun v hv => ⟨.inr ⟨hv, rfl⟩, rfl, by
      have := (D.unr hn hm J v hv).2.2; funext s; simp [this]⟩) c fun W p q => ?_
  · rwa [finprod_one] at pk
  · rcases o with rfl | ⟨hv, rfl⟩
    · obtain ⟨e1, q1, r1⟩ := a3 v
      exact ⟨fun s => (P2 P₁ u₁ u₂ v).eval (Xs v s), e1, quot_iff.2 ⟨isLaurent_polynomial_eval _, .of_forall fun s => by
        show _ = PsiE (W1 v) (W' v) (Φ1 v) s * _; rw [a2 v s, one_mul]⟩, q1, fun s => by rw [r1 s, one_mul]⟩
    · refine ⟨fun _ => 1, fun _ => 1, quot_iff.2 ⟨isLaurent_one, c.mono fun s h => (h v hv).1.symm⟩,
        quot_iff.2 ⟨isLaurent_one, c.mono fun s h => (h v hv).2.symm⟩, fun s => ?_⟩
      rw [(D.unr hn hm J v hv).2.2]; simp
  · have aW : Adm true ρ fun v => (W v).1 := D.adm (fun v => by
      rcases p v with e | ⟨hv, e⟩ <;> rw [e]
      exacts [a1 v, (D.w v hv).1]) fun v hv => congrArg Prod.fst (q v hv)
    have aΦ : AdmΦ fun v => (W v).2 := admΦ (fun v => by
      rcases p v with e | ⟨hv, e⟩ <;> rw [e]
      exacts [b1 v, integralIndicator_mem_schwartzBruhat₂]) fun v hv => congrArg Prod.snd (q v hv)
    obtain ⟨cc, hc⟩ := hd _ _ aW aΦ
    exact ⟨_, by fun_prop, quad_ne cc, hc⟩
end RankinSelbergTheory.GlobalIntegralRelations
end
end
