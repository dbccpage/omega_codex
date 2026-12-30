import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Gln.Functoriality.SmallRank.LFunctions.MirabolicIntegrals.MirabolicSubgroup
import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.SchwartzBruhatFinitePlaces
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section gen
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem comm_conj {M : Type} [Monoid M] (u : Mˣ) {t Γ : M} (h : Commute t ((u⁻¹).val * Γ * u.val)) :
    Commute (u.val * t * (u⁻¹).val) Γ := by
  have h' : t * ((u⁻¹).val * Γ * u.val) = (u⁻¹).val * Γ * u.val * t := h
  show u.val * t * (u⁻¹).val * Γ = Γ * (u.val * t * (u⁻¹).val)
  calc u.val * t * (u⁻¹).val * Γ = u.val * (t * ((u⁻¹).val * Γ * u.val)) * (u⁻¹).val := by
        simp only [mul_assoc, Units.mul_inv, mul_one]
    _ = u.val * ((u⁻¹).val * Γ * u.val * t) * (u⁻¹).val := by rw [h']
    _ = Γ * (u.val * t * (u⁻¹).val) := by
        simp only [mul_assoc, Units.mul_inv_cancel_left]
theorem comm_conj' {M : Type} [Monoid M] (u : Mˣ) {s Γ : M} (h : Commute s Γ) :
    Commute ((u⁻¹).val * s * u.val) ((u⁻¹).val * Γ * u.val) := by
  have := comm_conj u⁻¹ (t := s) (Γ := (u⁻¹).val * Γ * u.val) (by
    have e : ((u⁻¹)⁻¹).val * ((u⁻¹).val * Γ * u.val) * (u⁻¹).val = Γ := by
      simp only [inv_inv, mul_assoc, Units.mul_inv, mul_one, Units.mul_inv_cancel_left]
    rw [e]; exact h)
  simpa only [inv_inv] using this
theorem map_conj (x : GL (Fin n) K) (γ : SquareMatrix₅ K n) :
    ((x⁻¹).val * γ * x.val).map (φK K) = (jG (rationalToAdelicGL₄ K _ x)⁻¹).val * γ.map (φK K) * (jG (rationalToAdelicGL₄ K _ x)).val := by
  have e1 : (jG (rationalToAdelicGL₄ K _ x)).val = x.val.map (φK K) := matrix_rational_eq_map x
  have e2 : (jG (rationalToAdelicGL₄ K _ x)⁻¹).val = (x⁻¹).val.map (φK K) := by rw [← map_inv]; exact matrix_rational_eq_map x⁻¹
  rw [e1, e2, Matrix.map_mul, Matrix.map_mul]
theorem cz1 (x : GL (Fin n) K) (γ : SquareMatrix₅ K n) {t : G K n} (ht : t ∈ AdelicCentraliser ((x⁻¹).val * γ * x.val)) :
    rationalToAdelicGL₄ K _ x * t * (rationalToAdelicGL₄ K _ x)⁻¹ ∈ AdelicCentraliser γ := by
  have h : Commute (adelicMatrixHom₂ t) (((x⁻¹).val * γ * x.val).map (φK K)) := ht
  rw [map_conj] at h
  have := comm_conj (jG (rationalToAdelicGL₄ K _ x)) h
  have e : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x * t * (rationalToAdelicGL₄ K _ x)⁻¹) = (jG (rationalToAdelicGL₄ K _ x)).val * adelicMatrixHom₂ t * ((jG (rationalToAdelicGL₄ K _ x))⁻¹).val := by
    rw [map_mul, map_mul, ← map_inv jG]; rfl
  show Commute (adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x * t * (rationalToAdelicGL₄ K _ x)⁻¹)) (γ.map (φK K))
  rw [e]; exact this
theorem cz2 (x : GL (Fin n) K) (γ : SquareMatrix₅ K n) {s : G K n} (hs : s ∈ AdelicCentraliser γ) :
    (rationalToAdelicGL₄ K _ x)⁻¹ * s * rationalToAdelicGL₄ K _ x ∈ AdelicCentraliser ((x⁻¹).val * γ * x.val) := by
  have h : Commute (adelicMatrixHom₂ s) (γ.map (φK K)) := hs
  have := comm_conj' (jG (rationalToAdelicGL₄ K _ x)) h
  have e : adelicMatrixHom₂ ((rationalToAdelicGL₄ K _ x)⁻¹ * s * rationalToAdelicGL₄ K _ x) = ((jG (rationalToAdelicGL₄ K _ x))⁻¹).val * adelicMatrixHom₂ s * (jG (rationalToAdelicGL₄ K _ x)).val := by
    rw [map_mul, map_mul, ← map_inv jG]; rfl
  show Commute (adelicMatrixHom₂ ((rationalToAdelicGL₄ K _ x)⁻¹ * s * rationalToAdelicGL₄ K _ x)) (((x⁻¹).val * γ * x.val).map (φK K))
  rw [e, map_conj, map_inv]; exact this
def cz (x : GL (Fin n) K) (γ : SquareMatrix₅ K n) : AdelicCentraliser ((x⁻¹).val * γ * x.val) ≃ₜ* AdelicCentraliser γ where
  toFun t := ⟨rationalToAdelicGL₄ K _ x * t.1 * (rationalToAdelicGL₄ K _ x)⁻¹, cz1 x γ t.2⟩
  invFun s := ⟨(rationalToAdelicGL₄ K _ x)⁻¹ * s.1 * rationalToAdelicGL₄ K _ x, cz2 x γ s.2⟩
  left_inv t := Subtype.ext (by simp [mul_assoc])
  right_inv s := Subtype.ext (by simp [mul_assoc])
  map_mul' a b := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
  continuous_invFun := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).mul continuous_const) _
def cq (x : GL (Fin n) K) (γ : SquareMatrix₅ K n) : RationalCentraliser ((x⁻¹).val * γ * x.val) ≃ RationalCentraliser γ where
  toFun a := ⟨x * a.1 * x⁻¹, by
    have := comm_conj x a.2
    rw [Units.val_mul, Units.val_mul]; exact this⟩
  invFun b := ⟨x⁻¹ * b.1 * x, by
    have := comm_conj' x b.2
    rw [Units.val_mul, Units.val_mul]; exact this⟩
  left_inv a := Subtype.ext (by simp [mul_assoc])
  right_inv a := Subtype.ext (by simp [mul_assoc])
end gen
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section tw
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tw (g : G K n) (p : AdelicRowColumn K n) : AdelicRowColumn K n := Sum.elim (p ∘ .inl ᵥ* adelicMatrixHom₂ g) (adelicMatrixHom₂ g⁻¹ *ᵥ p ∘ .inr)
theorem tw_elim (g : G K n) (a b : AdelicRowVector K (Fin n)) : tw g (Sum.elim a b) = Sum.elim (a ᵥ* adelicMatrixHom₂ g) (adelicMatrixHom₂ g⁻¹ *ᵥ b) := by
  simp only [tw, Sum.elim_comp_inl, Sum.elim_comp_inr]
theorem tw_cont (g : G K n) : Continuous (tw g) := by
  have hl : Continuous fun p : AdelicRowColumn K n => p ∘ Sum.inl := continuous_pi fun j => continuous_apply _
  have hr : Continuous fun p : AdelicRowColumn K n => p ∘ Sum.inr := continuous_pi fun j => continuous_apply _
  refine continuous_pi fun i => ?_
  rcases i with i | i
  · exact (continuous_apply i).comp (hl.matrix_vecMul continuous_const)
  · exact (continuous_apply i).comp (continuous_const.matrix_mulVec hr)
def twH (g : G K n) : AdelicRowColumn K n ≃ₜ AdelicRowColumn K n where
  toFun := tw g
  invFun := tw g⁻¹
  left_inv p := by
    show tw g⁻¹ (Sum.elim _ _) = p
    rw [tw_elim, Matrix.vecMul_vecMul, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    simp
  right_inv p := by
    show tw g (Sum.elim _ _) = p
    rw [tw_elim, Matrix.vecMul_vecMul, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    simp
  continuous_toFun := tw_cont g
  continuous_invFun := tw_cont g⁻¹
theorem vG_ratG_eq_map {ι : Type} [Fintype ι] [DecidableEq ι] (a : GL ι K) : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ a) = a.val.map (φK K) := by
  have := congrArg Units.val (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map a); exact this
theorem mpS (a b : Type) [Fintype a] [Fintype b] : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : a ⊕ b => AdeleRingProduct K)
    (μV K (a ⊕ b)) ((μV K a).prod (μV K b)) :=
  measurePreserving_sumPiEquivProdPi fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)
theorem tw_mp (x : GL (Fin n) K) : MeasurePreserving (tw (rationalToAdelicGL₄ K _ x)) (μV K _) (μV K _) := by
  have e := mpS (K := K) (Fin n) (Fin n)
  have h1 : MeasurePreserving (fun y => RankinSelbergTheory.act y (rationalToAdelicGL₄ K _ x)) (μV K (Fin n)) (μV K (Fin n)) := _root_.RankinSelbergTheory.MirabolicNormOneGroup.act_mp (RankinSelbergTheory.ad_rat x)
  have h2 : MeasurePreserving (fun y => RankinSelbergTheory.act y (RankinSelbergTheory.iT (rationalToAdelicGL₄ K _ x))) (μV K (Fin n)) (μV K (Fin n)) :=
    _root_.RankinSelbergTheory.MirabolicNormOneGroup.act_mp (by rw [RankinSelbergTheory.iT_ratG]; exact RankinSelbergTheory.ad_rat _)
  have := (e.symm).comp ((h1.prod h2).comp e)
  convert this using 1
  funext p
  refine funext fun i => ?_
  rcases i with i | i
  · rfl
  · show (adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x)⁻¹ *ᵥ p ∘ .inr) i = ((p ∘ .inr) ᵥ* adelicMatrixHom₂ (RankinSelbergTheory.iT (rationalToAdelicGL₄ K _ x))) i
    rw [RankinSelbergTheory.vG_iT_eq_transpose, Matrix.vecMul_transpose]
theorem vecMul_dotProduct_mulVec_of_mul_eq_one₂ {M M' : Matrix (Fin n) (Fin n) (AdeleRingProduct K)} (h : M * M' = 1) (a b : AdelicRowVector K (Fin n)) : (a ᵥ* M) ⬝ᵥ (M' *ᵥ b) = a ⬝ᵥ b := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
theorem rowColumnPairFourier_comp_rational_translate (x : GL (Fin n) K) (c : K) (Ψ : AdelicRowColumn K n → ℂ) : RowColumnPairFourier c (Ψ ∘ tw (rationalToAdelicGL₄ K _ x)) = RowColumnPairFourier c Ψ ∘ tw (rationalToAdelicGL₄ K _ x) := by
  funext p
  show _ = ∫ q, Ψ q * _ ∂_
  rw [← (tw_mp x).integral_comp (twH (rationalToAdelicGL₄ K _ x)).measurableEmbedding]
  refine integral_congr_ae (.of_forall fun q => ?_)
  have hM : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x) * adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  show Ψ _ * _ = Ψ _ * χK K (φK K c * ((tw _ p) ∘ .inl ⬝ᵥ (tw _ q) ∘ .inr + (tw _ q) ∘ .inl ⬝ᵥ (tw _ p) ∘ .inr))
  simp only [tw, Sum.elim_comp_inl, Sum.elim_comp_inr, vecMul_dotProduct_mulVec_of_mul_eq_one₂ hM]
def X2 (x : GL (Fin n) K) : GL (Fin n ⊕ Fin n) K where
  val := fromBlocks x.val 0 0 (x⁻¹).valᵀ
  inv := fromBlocks (x⁻¹).val 0 0 x.valᵀ
  val_inv := by
    rw [fromBlocks_multiply, ← transpose_mul, ← Units.val_mul]; simp
  inv_val := by
    rw [fromBlocks_multiply, ← transpose_mul, ← Units.val_mul]; simp
theorem isAdelicSchwartzBruhat_comp_rational_translate (sg : SchwartzClosure) (x : GL (Fin n) K) {Ψ : AdelicRowColumn K n → ℂ} (h : IsAdelicSchwartzBruhat Ψ) : IsAdelicSchwartzBruhat (Ψ ∘ tw (rationalToAdelicGL₄ K _ x)) := by
  have := (sg K (Fin n ⊕ Fin n) (Fin n ⊕ Fin n)).1 Ψ (rationalToAdelicGL₄ K _ (X2 x)) h
  convert this using 1
  funext p
  show Ψ _ = Ψ _
  congr 1
  rw [vG_ratG_eq_map]
  show _ = p ᵥ* (fromBlocks x.val 0 0 (x⁻¹).valᵀ).map (φK K)
  rw [Matrix.fromBlocks_map, Matrix.vecMul_fromBlocks, tw, vG_ratG_eq_map, ← map_inv, vG_ratG_eq_map]
  simp [Matrix.transpose_map, Matrix.vecMul_transpose]
theorem torusSum_conj (C : UnitaryIdeleCharacterPair K) (γ : SquareMatrix₅ K n) (x : GL (Fin n) K) (ν : Measure (AdelicCentraliser ((x⁻¹).val * γ * x.val))) (v w : Fin n → K) (Ψ : AdelicRowColumn K n → ℂ) :
    TorusSum C ((x⁻¹).val * γ * x.val) ν v w Ψ =
      TorusSum C γ (ν.map (cz x γ)) (v ᵥ* (x⁻¹).val) (x.val *ᵥ w) (Ψ ∘ tw (rationalToAdelicGL₄ K _ x)) := by
  have hemb : MeasurableEmbedding (cz x γ) := (cz x γ).toHomeomorph.measurableEmbedding
  unfold TorusSum
  rw [← (cq x γ).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [hemb.integral_map]
  have hd : (cq x γ a).1.val.det = a.1.val.det := by
    show (x * a.1 * x⁻¹).val.det = _
    rw [Units.val_mul, Units.val_mul]; exact Matrix.det_units_conj x a.1.val
  rw [hd]
  congr 1
  refine integral_congr_ae (.of_forall fun t => ?_)
  set X := rationalToAdelicGL₄ K _ x with hX
  have hc : (cz x γ t).1 = X * t.1 * X⁻¹ := rfl
  have hq : (cq x γ a).1.val = x.val * a.1.val * (x⁻¹).val := rfl
  have hm : C.mu (cz x γ t).1 = C.mu t.1 := by
    unfold UnitaryIdeleCharacterPair.mu
    have : adelicDet (X * t.1 * X⁻¹) = adelicDet t.1 := by
      rw [adelicDet_mul, adelicDet_mul, adelicDet_inv, mul_comm (adelicDet X), mul_inv_cancel_right]
    rw [hc, this]
  have el : (rv ((v ᵥ* (x⁻¹).val) ᵥ* (cq x γ a).1.val) ᵥ* adelicMatrixHom₂ (cz x γ t).1) ᵥ* adelicMatrixHom₂ X = rv (v ᵥ* a.1.val) ᵥ* adelicMatrixHom₂ t.1 := by
    have e1 : (v ᵥ* (x⁻¹).val) ᵥ* (cq x γ a).1.val = (v ᵥ* a.1.val) ᵥ* (x⁻¹).val := by
      rw [hq, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.one_mul]
    have e2 : adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x⁻¹) = adelicMatrixHom₂ X⁻¹ := by rw [map_inv]
    rw [e1, rationalVector_vecMul, ← matrix_rational_eq_map, e2, hc, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, ← map_mul, ← map_mul]
    congr 2; group
  have er : adelicMatrixHom₂ X⁻¹ *ᵥ (adelicMatrixHom₂ (cz x γ t).1⁻¹ *ᵥ rv (x.val *ᵥ w)) = adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w := by
    rw [rationalVector_mulVec₂, ← matrix_rational_eq_map, ← hX, hc, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]
    congr 2; group
  show Ψ _ * C.mu t.1 = (Ψ ∘ tw X) _ * C.mu (cz x γ t).1
  rw [hm]
  congr 1
  show _ = Ψ (tw X _)
  rw [tw_elim, el, er]
theorem Bm_conj_eq_mul (x : GL (Fin n) K) (v : Fin n → K) (γ : SquareMatrix₅ K n) :
    CyclicRowMatrix v ((x⁻¹).val * γ * x.val) = CyclicRowMatrix (v ᵥ* (x⁻¹).val) γ * x.val := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply_eq_vecMul]
  show (v ᵥ* ((x⁻¹).val * γ * x.val) ^ i.val) j = (((v ᵥ* (x⁻¹).val) ᵥ* γ ^ i.val) ᵥ* x.val) j
  rw [Units.conj_pow', Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, Matrix.mul_assoc]
def yT (x : GL (Fin n) K) : GL (Fin n) K where
  val := (x⁻¹).valᵀ
  inv := x.valᵀ
  val_inv := by rw [← transpose_mul, ← Units.val_mul]; simp
  inv_val := by rw [← transpose_mul, ← Units.val_mul]; simp
theorem reg_conj {x : GL (Fin n) K} {v w : Fin n → K} {γ : SquareMatrix₅ K n} (h : Reg (mk ((x⁻¹).val * γ * x.val) v w)) :
    Reg (mk γ (v ᵥ* (x⁻¹).val) (x.val *ᵥ w)) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, ?_⟩
  · have : IsUnit (CyclicRowMatrix v ((x⁻¹).val * γ * x.val)).det := h1
    rw [Bm_conj_eq_mul, Matrix.det_mul] at this
    exact isUnit_of_mul_isUnit_left this
  · have e : ∀ (δ : SquareMatrix₅ K n) (u u' : Fin n → K), D2 (mk δ u u') = (CyclicRowMatrix u' δᵀ).det := fun δ u u' => by
      rw [← D2_eq]; rfl
    rw [e] at h2 ⊢
    have e2 : ((x⁻¹).val * γ * x.val)ᵀ = ((yT x)⁻¹).val * γᵀ * (yT x).val := by
      show _ = x.valᵀ * γᵀ * (x⁻¹).valᵀ
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [e2, Bm_conj_eq_mul, Matrix.det_mul] at h2
    have e3 : w ᵥ* ((yT x)⁻¹).val = x.val *ᵥ w := Matrix.vecMul_transpose _ _
    rw [e3] at h2
    exact isUnit_of_mul_isUnit_left h2
theorem map_eR_vG_jF (v : AdelicSymplecticBasics.Pl K) (t : GLv (Fin n) v) (w) : (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)).map (LocalHarmonicAnalysis.FlathNumberField.eR w) = 1 :=
  Matrix.ext fun a b => rfl
theorem map_eC_vG_jF (v : AdelicSymplecticBasics.Pl K) (t : GLv (Fin n) v) (w) : (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)).map (LocalHarmonicAnalysis.FlathNumberField.eC w) = 1 :=
  Matrix.ext fun a b => rfl
theorem map_component_localInclusion_of_ne {v w : AdelicSymplecticBasics.Pl K} (h : w ≠ v) (t : GLv (Fin n) v) : (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)).map (LocalHarmonicAnalysis.FlathNumberField.eV w) = 1 := by
  refine Matrix.ext fun a b => ?_
  have : ev w (upd v ((1 : Matrix (Fin n) (Fin n) (FiniteAdeles₄ K)) a b) (t.val a b)) = (1 : Matrix (Fin n) (Fin n) (Fv K w)) a b := by
    rw [ev_update_ne h, Matrix.one_apply, Matrix.one_apply, apply_ite (ev w), map_one, map_zero]
  exact this
abbrev xv (v : AdelicSymplecticBasics.Pl K) (x : GL (Fin n) K) : GLv (Fin n) v := GeneralLinearGroup.map (algebraMap K (Fv K v)) x
theorem localInclusion_mul_rational_eq_conj (v : AdelicSymplecticBasics.Pl K) (t : GLv (Fin n) v) (x : GL (Fin n) K) :
    finitePlaceEmbeddingGL v t * rationalToAdelicGL₄ K _ x = rationalToAdelicGL₄ K _ x * finitePlaceEmbeddingGL v ((xv v x)⁻¹ * t * xv v x) := by
  apply RankinSelbergTheory.vG_injective
  rw [map_mul, map_mul]
  have hx : ∀ w, (adelicMatrixHom₂ (rationalToAdelicGL₄ K _ x)).map (LocalHarmonicAnalysis.FlathNumberField.eV w) = (xv w x).val := fun w => by
    rw [matrix_rational_eq_map]; exact Matrix.ext fun a b => rfl
  refine LocalHarmonicAnalysis.FlathNumberField.mat_ext' (fun w => ?_) (fun w => ?_) (fun w => ?_)
  · rw [Matrix.map_mul, Matrix.map_mul, map_eR_vG_jF, map_eR_vG_jF, one_mul, mul_one]
  · rw [Matrix.map_mul, Matrix.map_mul, map_eC_vG_jF, map_eC_vG_jF, one_mul, mul_one]
  · by_cases e : w = v
    · subst e
      rw [Matrix.map_mul, Matrix.map_mul, map_component_localInclusion_self, map_component_localInclusion_self, hx, ← Units.val_mul, ← Units.val_mul]
      congr 1; group
    · rw [Matrix.map_mul, Matrix.map_mul, map_component_localInclusion_of_ne e, map_component_localInclusion_of_ne e, one_mul, mul_one]
theorem charpoly_units_conj_eq {F : Type} [Field F] (x t : GL (Fin n) F) : (x⁻¹ * t * x).val.charpoly = t.val.charpoly := by
  rw [Units.val_mul, Units.val_mul, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
theorem iso_conj {v : AdelicSymplecticBasics.Pl K} {η : (Fv K v)ˣ →* ℂˣ} {γ : SquareMatrix₅ K n} {x : GL (Fin n) K} {Ψ : AdelicRowColumn K n → ℂ}
    (h : IsTorusUnitEquivariant v η ((x⁻¹).val * γ * x.val) Ψ) : IsTorusUnitEquivariant v η γ (Ψ ∘ tw (rationalToAdelicGL₄ K _ x)) := by
  intro t hc hr y z
  set t' := (xv v x)⁻¹ * t * xv v x with ht'
  set X := rationalToAdelicGL₄ K _ x with hX
  have e0 : gL v ((x⁻¹).val * γ * x.val) = ((xv v x)⁻¹).val * gL v γ * (xv v x).val := by
    have : ((xv v x)⁻¹).val = (x⁻¹).val.map (algebraMap K (Fv K v)) := by rw [← map_inv]; rfl
    rw [this]; unfold gL; rw [Matrix.map_mul, Matrix.map_mul]; rfl
  have c' : Commute t'.val (gL v ((x⁻¹).val * γ * x.val)) := by
    rw [e0, ht', Units.val_mul, Units.val_mul]; exact comm_conj' (xv v x) hc
  have r' : ∀ z ∈ t'.val.charpoly.roots, ‖z‖ = 1 := by
    have : t'.val.charpoly = t.val.charpoly := by
      exact charpoly_units_conj_eq (xv v x) t
    rwa [this]
  have d' : GeneralLinearGroup.det t' = GeneralLinearGroup.det t := by
    rw [ht', map_mul, map_mul, map_inv, mul_comm (GeneralLinearGroup.det (xv v x))⁻¹, inv_mul_cancel_right]
  have j1 := localInclusion_mul_rational_eq_conj v t x
  rw [← ht'] at j1
  have j2 : X⁻¹ * finitePlaceEmbeddingGL v t = finitePlaceEmbeddingGL v t' * X⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← j1, mul_inv_cancel_right]
  have hh := h t' c' r' (y ᵥ* adelicMatrixHom₂ X) (adelicMatrixHom₂ X⁻¹ *ᵥ z)
  rw [d'] at hh
  constructor
  · show Ψ (tw X (Sum.elim _ _)) = _ * Ψ (tw X (Sum.elim _ _))
    rw [tw_elim, tw_elim, Matrix.vecMul_vecMul, ← map_mul, j1, map_mul, ← Matrix.vecMul_vecMul]
    exact hh.1
  · show Ψ (tw X (Sum.elim _ _)) = _ * Ψ (tw X (Sum.elim _ _))
    rw [tw_elim, tw_elim, Matrix.mulVec_mulVec, ← map_mul, j2, map_mul, ← Matrix.mulVec_mulVec]
    exact hh.2
theorem vTc (sg : SchwartzClosure) : VTc := by
  intro K _ _ n C S γ x hV η v₀ w₀ ν Ψ c hr hν hΨ hS hc
  rw [torusSum_conj, torusSum_conj, ← rowColumnPairFourier_comp_rational_translate]
  exact hV η _ _ (ν.map (cz x γ)) (Ψ ∘ tw (rationalToAdelicGL₄ K _ x)) c (reg_conj hr) ((cz x γ).isHaarMeasure_map ν) (isAdelicSchwartzBruhat_comp_rational_translate sg x hΨ)
    (fun v hv => ⟨(hS v hv).1, iso_conj (hS v hv).2⟩) hc
end tw
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open Matrix Polynomial
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.VoronoiConjugation
variable {F : Type} [Field F] {n a b : ℕ}
theorem isUnit_det_Bm_of_cyclic {v : Fin n → F} {γ : Matrix (Fin n) (Fin n) F} (h : ∀ r : F[X], v ᵥ* aeval γ r = 0 → γ.charpoly ∣ r) :
    IsUnit (CyclicRowMatrix v γ).det := by
  by_contra hu
  have h0 : (CyclicRowMatrix v γ).det = 0 := by simpa using hu
  obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hdeg0 := Polynomial.degree_sum_fin_lt c
  set r : F[X] := ∑ i : Fin n, C (c i) * Polynomial.X ^ (i : ℕ) with hr
  have hv : v ᵥ* aeval γ r = c ᵥ* CyclicRowMatrix v γ := by
    rw [hr, map_sum, Matrix.vecMul_sum, Matrix.vecMul_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.vecMul_smul]
    rfl
  have hd : γ.charpoly ∣ r := h r (hv.trans e)
  have hdeg : r.degree < γ.charpoly.degree := by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]; exact hdeg0
  have hz : r = 0 := Polynomial.eq_zero_of_dvd_of_degree_lt hd hdeg
  apply hc
  funext i
  have := congrArg (fun p => Polynomial.coeff p i) hz
  simp only [hr, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  simpa [Fin.val_inj] using this
theorem aeval_tr (M : Matrix (Fin n) (Fin n) F) (r : F[X]) : aeval Mᵀ r = (aeval M r)ᵀ := by
  rw [Polynomial.aeval_eq_sum_range, Polynomial.aeval_eq_sum_range, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_smul, Matrix.transpose_pow]
theorem comp₀ {S : Type} [CommRing S] [Algebra F S] (pb : PowerBasis F S) {P : F[X]} (hmin : minpoly F pb.gen = P) (ha : pb.dim = a) :
    ∃ (δ : Matrix (Fin a) (Fin a) F) (v : Fin a → F), δ.charpoly = P ∧ ∀ r : F[X], v ᵥ* aeval δ r = 0 → P ∣ r := by
  subst ha
  let L : Matrix (Fin pb.dim) (Fin pb.dim) F := Algebra.leftMulMatrix pb.basis pb.gen
  refine ⟨Lᵀ, pb.basis.repr 1, ?_, fun r h => ?_⟩
  · rw [Matrix.charpoly_transpose]
    exact (charpoly_leftMulMatrix pb).trans hmin
  · rw [aeval_tr, Matrix.vecMul_transpose] at h
    have e1 : aeval L r = Algebra.leftMulMatrix pb.basis (aeval pb.gen r) :=
      Polynomial.aeval_algHom_apply (Algebra.leftMulMatrix pb.basis) pb.gen r
    rw [e1, Algebra.leftMulMatrix_mulVec_repr, mul_one] at h
    have e2 : pb.basis.repr (aeval pb.gen r) = 0 := Finsupp.ext (congrFun h)
    have e3 : aeval pb.gen r = 0 := (LinearEquiv.map_eq_zero_iff _).1 e2
    rw [← hmin]; exact minpoly.dvd F _ e3
theorem comp {P : F[X]} (hm : P.Monic) (hd : P.natDegree = a) :
    ∃ (δ : Matrix (Fin a) (Fin a) F) (v : Fin a → F), δ.charpoly = P ∧ ∀ r : F[X], v ᵥ* aeval δ r = 0 → P ∣ r :=
  comp₀ (AdjoinRoot.powerBasis' hm) (AdjoinRoot.minpoly_powerBasis_gen_of_monic hm) hd
theorem fromBlocks_diagonal_pow_eq₂ (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) (k : ℕ) :
    (fromBlocks A 0 0 B) ^ k = fromBlocks (A ^ k) 0 0 (B ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, fromBlocks_multiply]; simp [pow_succ]
theorem aeval_fromBlocks_diagonal (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) (r : F[X]) :
    aeval (fromBlocks A 0 0 B) r = fromBlocks (aeval A r) 0 0 (aeval B r) := by
  induction r using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq, fromBlocks_add, add_zero]
  | monomial k c =>
    simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, fromBlocks_diagonal_pow_eq₂, fromBlocks_smul, smul_zero]
theorem charpoly_fromBlocks_diagonal (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) :
    (fromBlocks A 0 0 B).charpoly = A.charpoly * B.charpoly := by
  have : charmatrix (fromBlocks A 0 0 B) = fromBlocks (charmatrix A) 0 0 (charmatrix B) := by
    ext i j : 1
    rcases i with i | i <;> rcases j with j | j <;> simp [charmatrix_apply, Matrix.diagonal_apply]
  rw [Matrix.charpoly, this, Matrix.det_fromBlocks_zero₂₁]; rfl
abbrev blk (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) : Matrix (Fin (a + b)) (Fin (a + b)) F :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
theorem charpoly_blockSum₂ (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) : (blk A B).charpoly = A.charpoly * B.charpoly := by
  rw [Matrix.charpoly_reindex, charpoly_fromBlocks_diagonal]
theorem blk_unit {A : Matrix (Fin a) (Fin a) F} {B : Matrix (Fin b) (Fin b) F} {v₁ : Fin a → F} {v₂ : Fin b → F}
    (h₁ : ∀ r : F[X], v₁ ᵥ* aeval A r = 0 → A.charpoly ∣ r) (h₂ : ∀ r : F[X], v₂ ᵥ* aeval B r = 0 → B.charpoly ∣ r)
    (hc : IsCoprime A.charpoly B.charpoly) : IsUnit (CyclicRowMatrix (Sum.elim v₁ v₂ ∘ finSumFinEquiv.symm) (blk A B)).det := by
  refine isUnit_det_Bm_of_cyclic fun r h => ?_
  have e1 : aeval (blk A B) r = reindex finSumFinEquiv finSumFinEquiv (aeval (fromBlocks A 0 0 B) r) :=
    Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv F F finSumFinEquiv).toAlgHom (fromBlocks A 0 0 B) r
  rw [e1, aeval_fromBlocks_diagonal, Matrix.reindex_apply, Matrix.submatrix_vecMul_equiv] at h
  have h' : Sum.elim v₁ v₂ ᵥ* fromBlocks (aeval A r) 0 0 (aeval B r) = 0 := by
    funext i
    have := congrFun h (finSumFinEquiv i)
    have hv : ((Sum.elim v₁ v₂ ∘ ⇑finSumFinEquiv.symm) ∘ ⇑finSumFinEquiv) = Sum.elim v₁ v₂ := by funext x; simp
    simpa [hv] using this
  rw [Matrix.vecMul_fromBlocks] at h'
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.vecMul_zero, add_zero, zero_add] at h'
  have a1 : v₁ ᵥ* aeval A r = 0 := funext fun i => congrFun h' (.inl i)
  have a2 : v₂ ᵥ* aeval B r = 0 := funext fun i => congrFun h' (.inr i)
  rw [charpoly_blockSum₂]
  exact hc.mul_dvd (h₁ r a1) (h₂ r a2)
theorem spl_dvd {E : Type} [Field E] {m : ℕ} {l : Fin m → E} (hl : Function.Injective l) {Q : E[X]} (hm : Q.Monic) (hd : Q.natDegree = a)
    (h : Q ∣ ∏ i, (Polynomial.X - C (l i))) : ∃ l' : Fin a → E, Function.Injective l' ∧ Q = ∏ i, (Polynomial.X - C (l' i)) := by
  have hs : (∏ i, (Polynomial.X - C (l i))).Splits := Polynomial.Splits.prod fun i _ => Polynomial.Splits.X_sub_C _
  have h0 : (∏ i, (Polynomial.X - C (l i))) ≠ 0 := (Polynomial.monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _).ne_zero
  have hQ : Q.Splits := hs.of_dvd h0 h
  have hr : (∏ i, (Polynomial.X - C (l i))).roots = Finset.univ.val.map l := by
    have e : (∏ i, (Polynomial.X - C (l i))) = ((Finset.univ.val.map l).map fun x => Polynomial.X - C x).prod := by
      rw [Multiset.map_map]; rfl
    rw [e, Polynomial.roots_multiset_prod_X_sub_C]
  have hn : Q.roots.Nodup := by
    refine Multiset.nodup_of_le (Polynomial.roots.le_of_dvd h0 h) ?_
    rw [hr]; exact (Multiset.nodup_map_iff_of_injective hl).2 Finset.univ.nodup
  set T := Q.roots.toFinset with hT
  have hv : T.val = Q.roots := hn.dedup
  have hc : T.card = a := by
    rw [← hd, hQ.natDegree_eq_card_roots, ← hv]; rfl
  let e : T ≃ Fin a := Finset.equivFinOfCardEq hc
  refine ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), ?_⟩
  have e1 : Q = ∏ x ∈ T, (Polynomial.X - C x) := by
    conv_lhs => rw [hQ.eq_prod_roots_of_monic hm, ← hv]
    rfl
  rw [e1, ← Finset.prod_coe_sort, ← e.symm.prod_comp]
end CyclicBaseChange.E.VoronoiConjugation
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section gen
variable {K : Type} [Field K] [NumberField K]
theorem torusVoronoi_of_regular_imp {n : ℕ} {C : UnitaryIdeleCharacterPair K} {S : Finset (AdelicSymplecticBasics.Pl K)} {γ : SquareMatrix₅ K n} (h : (∃ v w, Reg (mk γ v w)) → TorusVoronoiFormula C S γ) : TorusVoronoiFormula C S γ :=
  fun η v₀ w₀ ν Ψ c r => h ⟨v₀, w₀, r⟩ η v₀ w₀ ν Ψ c r
theorem rowColumnPairFourier_rank_zero (c : K) (Ψ : AdelicRowColumn K 0 → ℂ) : RowColumnPairFourier c Ψ = Ψ := by
  funext p
  unfold RowColumnPairFourier
  have hm : μV K (Fin 0 ⊕ Fin 0) = Measure.dirac p := Measure.pi_of_empty _ p
  rw [hm, integral_dirac]
  simp [dotProduct]
theorem vt0 (C : UnitaryIdeleCharacterPair K) (S : Finset (AdelicSymplecticBasics.Pl K)) (γ : SquareMatrix₅ K 0) : TorusVoronoiFormula C S γ := fun η v₀ w₀ ν Ψ c _ _ _ _ _ => by rw [rowColumnPairFourier_rank_zero]
theorem spl_of {v : AdelicSymplecticBasics.Pl K} {m a : ℕ} {γ : SquareMatrix₅ K m} {δ : SquareMatrix₅ K a} (hγ : SplSep (gL v γ)) (hd : δ.charpoly ∣ γ.charpoly) :
    SplSep (gL v δ) := by
  obtain ⟨l, hl, e⟩ := hγ
  have cm : ∀ {k : ℕ} (M : SquareMatrix₅ K k), (gL v M).charpoly = M.charpoly.map (algebraMap K (Fv K v)) :=
    fun M => Matrix.charpoly_map M _
  obtain ⟨l', h', e'⟩ := spl_dvd hl (Q := (gL v δ).charpoly) (a := a) (Matrix.charpoly_monic _)
    (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]) (by rw [← e, cm, cm]; exact Polynomial.map_dvd _ hd)
  exact ⟨l', h', e'⟩
theorem step (c : VTc) (p : VTp) {a b : ℕ} {C : UnitaryIdeleCharacterPair K} {S : Finset (AdelicSymplecticBasics.Pl K)} (γ : SquareMatrix₅ K (a + b)) {P₁ P₂ : Polynomial K}
    (m1 : P₁.Monic) (m2 : P₂.Monic) (d1 : P₁.natDegree = a) (d2 : P₂.natDegree = b) (e : γ.charpoly = P₁ * P₂)
    (hsep : γ.charpoly.Separable) (hsp : ∀ v ∈ S, SplSep (gL v γ)) (h1 : ∀ δ : SquareMatrix₅ K a, δ.charpoly = P₁ → TorusVoronoiFormula C S δ)
    (h2 : ∀ δ : SquareMatrix₅ K b, δ.charpoly = P₂ → TorusVoronoiFormula C S δ) : TorusVoronoiFormula C S γ := by
  refine torusVoronoi_of_regular_imp fun ⟨v₀, w₀, hr⟩ => ?_
  obtain ⟨A, v₁, cA, yA⟩ := comp m1 d1
  obtain ⟨B, v₂, cB, yB⟩ := comp m2 d2
  have hs' : (A.charpoly * B.charpoly).Separable := by rw [cA, cB, ← e]; exact hsep
  have hco : IsCoprime A.charpoly B.charpoly := ((squarefree_mul_iff.1 hs'.squarefree).1).isCoprime
  have hu := blk_unit (v₁ := v₁) (v₂ := v₂) (by rw [cA]; exact yA) (by rw [cB]; exact yB) hco
  obtain ⟨x, hx⟩ := cyc_conj (v := v₀) (γ := γ) hr.1 hu (by rw [charpoly_blockSum₂, cA, cB, e])
  rw [hx]
  exact c K (a + b) C S (blk A B) x (p K a b C S A B hs' (fun v hv =>
    ⟨spl_of (hsp v hv) (by rw [e, cA]; exact dvd_mul_right _ _), spl_of (hsp v hv) (by rw [e, cB]; exact dvd_mul_left _ _)⟩) (h1 A cA) (h2 B cB))
end gen
theorem vTi (c : VTc) (p : VTp) : VTi := by
  intro K _ _ n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C S hirr γ hsep hsp
    by_cases hi : Irreducible γ.charpoly
    · exact hirr n le_rfl γ hi hsp
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact vt0 C S γ
    have hm := γ.charpoly_monic
    have hdeg : γ.charpoly.natDegree = n := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    have ne1 : γ.charpoly ≠ 1 := by
      intro h; rw [h, Polynomial.natDegree_one] at hdeg; omega
    obtain ⟨f, g, mf, mg, e, nf, ng⟩ : ∃ f g : Polynomial K, f.Monic ∧ g.Monic ∧ f * g = γ.charpoly ∧ f.natDegree ≠ 0 ∧ g.natDegree ≠ 0 := by
      by_contra hcon
      apply hi
      rw [hm.irreducible_iff_natDegree]
      refine ⟨ne1, fun f g mf mg e => ?_⟩
      by_contra h'
      rw [not_or] at h'
      exact hcon ⟨f, g, mf, mg, e, h'.1, h'.2⟩
    obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b, f.natDegree = a ∧ g.natDegree = b ∧ n = a + b :=
      ⟨_, _, rfl, rfl, by rw [← hdeg, ← e, mf.natDegree_mul mg]⟩
    subst hab
    have ha0 : a ≠ 0 := ha ▸ nf
    have hb0 : b ≠ 0 := hb ▸ ng
    refine step c p γ mf mg ha hb e.symm hsep hsp (fun δ hδ => ?_) (fun δ hδ => ?_)
    · exact ih a (by omega) C S (fun m hm' => hirr m (by omega)) δ
        (by rw [hδ]; rw [← e] at hsep; exact hsep.of_mul_left)
        (fun v hv => spl_of (hsp v hv) (by rw [hδ, ← e]; exact dvd_mul_right _ _))
    · exact ih b (by omega) C S (fun m hm' => hirr m (by omega)) δ
        (by rw [hδ]; rw [← e] at hsep; exact hsep.of_mul_right)
        (fun v hv => spl_of (hsp v hv) (by rw [hδ, ← e]; exact dvd_mul_left _ _))
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section ring
variable {R S' : Type} [CommRing R] [CommRing S'] {a b : ℕ}
abbrev bk (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) : Matrix (Fin (a + b)) (Fin (a + b)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks M 0 0 N)
theorem blockDiag_mul_blockDiag (M M' : Matrix (Fin a) (Fin a) R) (N N' : Matrix (Fin b) (Fin b) R) : bk M N * bk M' N' = bk (M * M') (N * N') := by
  simp only [bk, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]; simp
theorem blockDiag_one_one₃ : bk (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp [bk]
theorem blockDiag_map_ringHom (f : R →+* S') (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) : (bk M N).map f = bk (M.map f) (N.map f) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [reindex_apply]
theorem blockDiag_pair_inj {M M' : Matrix (Fin a) (Fin a) R} {N N' : Matrix (Fin b) (Fin b) R} (h : bk M N = bk M' N') : M = M' ∧ N = N' := by
  have := (reindex finSumFinEquiv finSumFinEquiv).injective h
  have := Matrix.fromBlocks_inj.1 this
  exact ⟨this.1, this.2.2.2⟩
theorem det_blockDiag_pair (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) : (bk M N).det = M.det * N.det := by
  rw [bk, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
abbrev cat {α : Type} (x : Fin a → α) (y : Fin b → α) : Fin (a + b) → α := Sum.elim x y ∘ finSumFinEquiv.symm
theorem append_vecMul_blockDiag (x : Fin a → R) (y : Fin b → R) (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    cat x y ᵥ* bk M N = cat (x ᵥ* M) (y ᵥ* N) := by
  have e : (cat x y ∘ ⇑finSumFinEquiv.symm.symm) = Sum.elim x y := by funext i; simp
  rw [bk, reindex_apply, Matrix.submatrix_vecMul_equiv, e, Matrix.vecMul_fromBlocks]
  simp
theorem cat_mv (x : Fin a → R) (y : Fin b → R) (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    bk M N *ᵥ cat x y = cat (M *ᵥ x) (N *ᵥ y) := by
  have e : (cat x y ∘ ⇑finSumFinEquiv.symm.symm) = Sum.elim x y := by funext i; simp
  rw [bk, reindex_apply, Matrix.submatrix_mulVec_equiv, e, Matrix.fromBlocks_mulVec]
  simp
theorem blk_of_comm {Z : Matrix (Fin (a + b)) (Fin (a + b)) R}
    (h : Commute Z (bk (1 : Matrix (Fin a) (Fin a) R) (0 : Matrix (Fin b) (Fin b) R))) : ∃ M N, Z = bk M N := by
  obtain ⟨Z₀, rfl⟩ : ∃ Z₀, Z = reindex finSumFinEquiv finSumFinEquiv Z₀ :=
    ⟨Z.submatrix finSumFinEquiv finSumFinEquiv, by simp [reindex_apply]⟩
  have h' : Z₀ * fromBlocks 1 0 0 0 = fromBlocks 1 0 0 0 * Z₀ := by
    have := h.eq
    simp only [bk, reindex_apply, submatrix_mul_equiv] at this
    exact (reindex finSumFinEquiv finSumFinEquiv).injective this
  obtain ⟨A, B, C', D, rfl⟩ : ∃ A B C' D, Z₀ = fromBlocks A B C' D := ⟨_, _, _, _, (fromBlocks_toBlocks Z₀).symm⟩
  rw [fromBlocks_multiply, fromBlocks_multiply] at h'
  have := Matrix.fromBlocks_inj.1 h'
  have h1 : B = 0 := by simpa using this.2.1.symm
  have h2 : C' = 0 := by simpa using this.2.2.1
  subst h1; subst h2
  exact ⟨A, D, rfl⟩
def bd : GL (Fin a) R × GL (Fin b) R →* GL (Fin (a + b)) R where
  toFun p := ⟨bk p.1.val p.2.val, bk (p.1⁻¹).val (p.2⁻¹).val, by
    rw [blockDiag_mul_blockDiag, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, mul_inv_cancel, Units.val_one, Units.val_one, blockDiag_one_one₃], by
    rw [blockDiag_mul_blockDiag, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel, inv_mul_cancel, Units.val_one, Units.val_one, blockDiag_one_one₃]⟩
  map_one' := Units.ext (by simp only [Prod.fst_one, Prod.snd_one, Units.val_one]; exact blockDiag_one_one₃)
  map_mul' p q := Units.ext (by
    show bk (p.1 * q.1).val (p.2 * q.2).val = bk p.1.val p.2.val * bk q.1.val q.2.val
    rw [blockDiag_mul_blockDiag, Units.val_mul, Units.val_mul])
theorem bd_val (p : GL (Fin a) R × GL (Fin b) R) : (bd p).val = bk p.1.val p.2.val := rfl
theorem bd_inv (p : GL (Fin a) R × GL (Fin b) R) : ((bd p)⁻¹).val = bk (p.1⁻¹).val (p.2⁻¹).val := rfl
end ring
section fld
variable {F R : Type} [Field F] [CommRing R] {a b : ℕ}
theorem aeval_blockDiag_pair (A : Matrix (Fin a) (Fin a) F) (B : Matrix (Fin b) (Fin b) F) (r : Polynomial F) :
    Polynomial.aeval (bk A B) r = bk (Polynomial.aeval A r) (Polynomial.aeval B r) := by
  have e1 : Polynomial.aeval (bk A B) r = reindex finSumFinEquiv finSumFinEquiv (Polynomial.aeval (fromBlocks A 0 0 B) r) :=
    Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv F F finSumFinEquiv).toAlgHom (fromBlocks A 0 0 B) r
  rw [e1, aeval_fromBlocks_diagonal]
theorem exE {A : Matrix (Fin a) (Fin a) F} {B : Matrix (Fin b) (Fin b) F} (h : IsCoprime A.charpoly B.charpoly) :
    ∃ r : Polynomial F, Polynomial.aeval (bk A B) r = bk 1 0 := by
  obtain ⟨u, w, e⟩ := h
  refine ⟨w * B.charpoly, ?_⟩
  rw [aeval_blockDiag_pair]
  have h1 : Polynomial.aeval A (w * B.charpoly) = 1 := by
    have := congrArg (Polynomial.aeval A) e
    rwa [map_add, map_mul, Matrix.aeval_self_charpoly, mul_zero, zero_add, map_one] at this
  have h2 : Polynomial.aeval B (w * B.charpoly) = 0 := by
    rw [map_mul, Matrix.aeval_self_charpoly, mul_zero]
  rw [h1, h2]
theorem comm_aeval (φ : F →+* R) {n : ℕ} {Z : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin n) F} (h : Commute Z (B.map φ))
    (r : Polynomial F) : Commute Z ((Polynomial.aeval B r).map φ) := by
  have hm : ∀ M : Matrix (Fin n) (Fin n) F, M.map φ = φ.mapMatrix M := fun _ => rfl
  rw [hm] at h ⊢
  induction r using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact hp.add_right hq
  | monomial k c =>
    rw [Polynomial.aeval_monomial, map_mul, map_pow]
    refine Commute.mul_right ?_ (h.pow_right k)
    have : φ.mapMatrix (algebraMap F (Matrix (Fin n) (Fin n) F) c) = Matrix.scalar (Fin n) (φ c) := by
      ext i j
      simp [Matrix.algebraMap_matrix_apply, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite φ]
    rw [this]
    exact (Matrix.scalar_commute (φ c) (fun r' => mul_comm _ _) Z).symm
theorem split (φ : F →+* R) {A : Matrix (Fin a) (Fin a) F} {B : Matrix (Fin b) (Fin b) F} (h : IsCoprime A.charpoly B.charpoly)
    (Z : GL (Fin (a + b)) R) (hZ : Commute Z.val ((bk A B).map φ)) :
    ∃ p : GL (Fin a) R × GL (Fin b) R, Commute p.1.val (A.map φ) ∧ Commute p.2.val (B.map φ) ∧ bd p = Z := by
  obtain ⟨r, hr⟩ := exE h
  have c1 : Commute Z.val (bk (1 : Matrix (Fin a) (Fin a) R) (0 : Matrix (Fin b) (Fin b) R)) := by
    have := comm_aeval φ hZ r
    rw [hr, blockDiag_map_ringHom] at this
    simpa using this
  have c2 := c1.units_inv_left
  obtain ⟨M, N, e1⟩ := blk_of_comm c1
  obtain ⟨M', N', e2⟩ := blk_of_comm c2
  have f1 : bk (M * M') (N * N') = bk 1 1 := by
    rw [← blockDiag_mul_blockDiag, ← e1, ← e2, ← Units.val_mul, mul_inv_cancel, Units.val_one, blockDiag_one_one₃]
  have f2 : bk (M' * M) (N' * N) = bk 1 1 := by
    rw [← blockDiag_mul_blockDiag, ← e1, ← e2, ← Units.val_mul, inv_mul_cancel, Units.val_one, blockDiag_one_one₃]
  have g1 := blockDiag_pair_inj f1
  have g2 := blockDiag_pair_inj f2
  have hZ' := hZ.eq
  rw [blockDiag_map_ringHom, e1, blockDiag_mul_blockDiag, blockDiag_mul_blockDiag] at hZ'
  have g3 := blockDiag_pair_inj hZ'
  exact ⟨(⟨M, M', g1.1, g2.1⟩, ⟨N, N', g1.2, g2.2⟩), g3.1, g3.2, Units.ext e1.symm⟩
end fld
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section gen
variable {K : Type} [Field K] [NumberField K] {a b n : ℕ}
open LocalHarmonicAnalysis.FlathNumberField (tG jG_tG_eq_self tG_jG_eq_self isClosedEmbedding_jG continuous_vG)
theorem val_adelicGL (g : G K n) : (jG g).val = adelicMatrixHom₂ g := rfl
theorem val_jG_inv (g : G K n) : ((jG g)⁻¹).val = adelicMatrixHom₂ g⁻¹ := by rw [← map_inv]; rfl
def dg : G K a × G K b →* G K (a + b) where
  toFun p := tG (bd (jG p.1, jG p.2))
  map_one' := isClosedEmbedding_jG.injective (by
    rw [jG_tG_eq_self, map_one]
    exact map_one (jG : G K (a + b) →* _) ▸ (by simp [Prod.fst_one, Prod.snd_one]; exact map_one bd))
  map_mul' p q := isClosedEmbedding_jG.injective (by
    rw [map_mul, jG_tG_eq_self, jG_tG_eq_self, jG_tG_eq_self, ← map_mul]
    congr 1
    simp [Prod.ext_iff])
theorem adelicGL_leviEmbedding (p : G K a × G K b) : jG (dg p) = bd (jG p.1, jG p.2) := jG_tG_eq_self _
theorem matrix_leviEmbedding_eq_blockDiag (p : G K a × G K b) : adelicMatrixHom₂ (dg p) = bk (adelicMatrixHom₂ p.1) (adelicMatrixHom₂ p.2) := congrArg Units.val (adelicGL_leviEmbedding p)
theorem sub1 {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    (bk M N).submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl) = M := by
  ext i j; simp [reindex_apply]
theorem sub2 {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) :
    (bk M N).submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) = N := by
  ext i j; simp [reindex_apply]
theorem continuous_blockDiag_pair {X : Type} [TopologicalSpace X] {f : X → Matrix (Fin a) (Fin a) (AdeleRingProduct K)} {g : X → Matrix (Fin b) (Fin b) (AdeleRingProduct K)}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => bk (f x) (g x) :=
  (Continuous.matrix_fromBlocks hf continuous_const continuous_const hg).matrix_submatrix _ _
theorem continuous_leviEmbedding₂ : Continuous (dg : G K a × G K b → G K (a + b)) := by
  refine isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)
  · have : (Units.val ∘ jG ∘ (dg : G K a × G K b → G K (a + b))) = fun p => bk (adelicMatrixHom₂ p.1) (adelicMatrixHom₂ p.2) := funext matrix_leviEmbedding_eq_blockDiag
    rw [this]
    exact continuous_blockDiag_pair (continuous_vG.comp continuous_fst) (continuous_vG.comp continuous_snd)
  · have : (fun p => ((((jG ∘ (dg : G K a × G K b → G K (a + b))) p)⁻¹ : GL _ _).val)) = fun p : G K a × G K b => bk (adelicMatrixHom₂ p.1⁻¹) (adelicMatrixHom₂ p.2⁻¹) := by
      funext p
      show ((jG (dg p))⁻¹).val = _
      rw [adelicGL_leviEmbedding, bd_inv, val_jG_inv, val_jG_inv]
    rw [this]
    exact continuous_blockDiag_pair (continuous_vG.comp (continuous_fst.inv)) (continuous_vG.comp (continuous_snd.inv))
theorem det_leviEmbedding (p : G K a × G K b) : adelicDet (dg p) = adelicDet p.1 * adelicDet p.2 := by
  apply LocalHarmonicAnalysis.FlathNumberField.injective_vI
  rw [map_mul, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, ← LocalHarmonicAnalysis.FlathNumberField.det_jG_eq_vI_detA, val_adelicGL, val_adelicGL, val_adelicGL, matrix_leviEmbedding_eq_blockDiag, det_blockDiag_pair]
variable {γ : SquareMatrix₅ K a} {δ : SquareMatrix₅ K b}
theorem leviEmbedding_mem_adelicCentraliser {s : G K a} {t : G K b} (hs : s ∈ AdelicCentraliser γ) (ht : t ∈ AdelicCentraliser δ) : dg (s, t) ∈ AdelicCentraliser (bk γ δ) := by
  have h1 : adelicMatrixHom₂ s * γ.map (φK K) = γ.map (φK K) * adelicMatrixHom₂ s := hs
  have h2 : adelicMatrixHom₂ t * δ.map (φK K) = δ.map (φK K) * adelicMatrixHom₂ t := ht
  show adelicMatrixHom₂ (dg (s, t)) * (bk γ δ).map (φK K) = (bk γ δ).map (φK K) * adelicMatrixHom₂ (dg (s, t))
  rw [matrix_leviEmbedding_eq_blockDiag, blockDiag_map_ringHom, blockDiag_mul_blockDiag, blockDiag_mul_blockDiag, h1, h2]
def CentraliserBlockHom (γ : SquareMatrix₅ K a) (δ : SquareMatrix₅ K b) : AdelicCentraliser γ × AdelicCentraliser δ →* AdelicCentraliser (bk γ δ) where
  toFun p := ⟨dg (p.1.1, p.2.1), leviEmbedding_mem_adelicCentraliser p.1.2 p.2.2⟩
  map_one' := Subtype.ext (map_one dg)
  map_mul' p q := Subtype.ext (map_mul dg (p.1.1, p.2.1) (q.1.1, q.2.1))
theorem Dh_bijective_of_isCoprime (h : IsCoprime γ.charpoly δ.charpoly) : Function.Bijective (CentraliserBlockHom γ δ) := by
  constructor
  · intro p q e
    have e1 : adelicMatrixHom₂ (dg (p.1.1, p.2.1)) = adelicMatrixHom₂ (dg (q.1.1, q.2.1)) := congrArg (fun x => adelicMatrixHom₂ x.1) e
    rw [matrix_leviEmbedding_eq_blockDiag, matrix_leviEmbedding_eq_blockDiag] at e1
    obtain ⟨f1, f2⟩ := blockDiag_pair_inj e1
    exact Prod.ext (Subtype.ext (RankinSelbergTheory.vG_injective f1)) (Subtype.ext (RankinSelbergTheory.vG_injective f2))
  · intro g
    have hg : Commute (jG g.1).val ((bk γ δ).map (φK K)) := g.2
    obtain ⟨p, c1, c2, e⟩ := split (φK K) h (jG g.1) hg
    have m1 : tG p.1 ∈ AdelicCentraliser γ := by
      show Commute (jG (tG p.1)).val _
      rw [jG_tG_eq_self]; exact c1
    have m2 : tG p.2 ∈ AdelicCentraliser δ := by
      show Commute (jG (tG p.2)).val _
      rw [jG_tG_eq_self]; exact c2
    refine ⟨(⟨_, m1⟩, ⟨_, m2⟩), Subtype.ext (isClosedEmbedding_jG.injective ?_)⟩
    show jG (dg (tG p.1, tG p.2)) = _
    rw [adelicGL_leviEmbedding, jG_tG_eq_self, jG_tG_eq_self]; exact e
theorem continuous_Dh_symm_of_isCoprime (h : IsCoprime γ.charpoly δ.charpoly) : Continuous (MulEquiv.ofBijective (CentraliserBlockHom γ δ) (Dh_bijective_of_isCoprime h)).symm := by
  set e := MulEquiv.ofBijective (CentraliserBlockHom γ δ) (Dh_bijective_of_isCoprime h) with he
  have k0 : ∀ g : AdelicCentraliser (bk γ δ), bk (adelicMatrixHom₂ (e.symm g).1.1) (adelicMatrixHom₂ (e.symm g).2.1) = adelicMatrixHom₂ g.1 := fun g => by
    have : (CentraliserBlockHom γ δ (e.symm g)).1 = g.1 := congrArg Subtype.val (e.apply_symm_apply g)
    rw [← this]; exact (matrix_leviEmbedding_eq_blockDiag ((e.symm g).1.1, (e.symm g).2.1)).symm
  have k1 : ∀ g : AdelicCentraliser (bk γ δ), adelicMatrixHom₂ (e.symm g).1.1 = (adelicMatrixHom₂ g.1).submatrix (finSumFinEquiv ∘ Sum.inl) (finSumFinEquiv ∘ Sum.inl) :=
    fun g => by rw [← k0, sub1]
  have k2 : ∀ g : AdelicCentraliser (bk γ δ), adelicMatrixHom₂ (e.symm g).2.1 = (adelicMatrixHom₂ g.1).submatrix (finSumFinEquiv ∘ Sum.inr) (finSumFinEquiv ∘ Sum.inr) :=
    fun g => by rw [← k0, sub2]
  have cg : Continuous fun g : AdelicCentraliser (bk γ δ) => adelicMatrixHom₂ g.1 := continuous_vG.comp continuous_subtype_val
  have cg' : Continuous fun g : AdelicCentraliser (bk γ δ) => adelicMatrixHom₂ (g⁻¹).1 := cg.comp continuous_inv
  have hi : ∀ g, e.symm g⁻¹ = (e.symm g)⁻¹ := fun g => map_inv e.symm g
  have i1 : ∀ g, ((jG (e.symm g).1.1)⁻¹).val = adelicMatrixHom₂ (e.symm g⁻¹).1.1 := fun g => by
    rw [val_jG_inv, hi]; rfl
  have i2 : ∀ g, ((jG (e.symm g).2.1)⁻¹).val = adelicMatrixHom₂ (e.symm g⁻¹).2.1 := fun g => by
    rw [val_jG_inv, hi]; rfl
  refine Continuous.prodMk (Continuous.subtype_mk (isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)) _)
    (Continuous.subtype_mk (isClosedEmbedding_jG.isInducing.continuous_iff.2 (Units.continuous_iff.2 ⟨?_, ?_⟩)) _)
  · exact (cg.matrix_submatrix _ _).congr fun g => (k1 g).symm
  · exact (cg'.matrix_submatrix _ _).congr fun g => ((i1 g).trans (k1 g⁻¹)).symm
  · exact (cg.matrix_submatrix _ _).congr fun g => (k2 g).symm
  · exact (cg'.matrix_submatrix _ _).congr fun g => ((i2 g).trans (k2 g⁻¹)).symm
def CentraliserBlockEquiv (h : IsCoprime γ.charpoly δ.charpoly) : AdelicCentraliser γ × AdelicCentraliser δ ≃ₜ* AdelicCentraliser (bk γ δ) :=
  { MulEquiv.ofBijective (CentraliserBlockHom γ δ) (Dh_bijective_of_isCoprime h) with
    continuous_toFun := Continuous.subtype_mk (continuous_leviEmbedding₂.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))) _
    continuous_invFun := continuous_Dh_symm_of_isCoprime h }
theorem Dz_val_eq_dg (h : IsCoprime γ.charpoly δ.charpoly) (p : AdelicCentraliser γ × AdelicCentraliser δ) : (CentraliserBlockEquiv h p).1 = dg (p.1.1, p.2.1) := rfl
def RationalCentraliserBlockEquiv (h : IsCoprime γ.charpoly δ.charpoly) : RationalCentraliser γ × RationalCentraliser δ ≃ RationalCentraliser (bk γ δ) :=
  Equiv.ofBijective (fun p => ⟨bd (p.1.1, p.2.1), by
    show bk p.1.1.val p.2.1.val * bk γ δ = bk γ δ * bk p.1.1.val p.2.1.val
    rw [blockDiag_mul_blockDiag, blockDiag_mul_blockDiag, p.1.2.eq, p.2.2.eq]⟩) (by
  constructor
  · intro p q e
    have e1 : bk p.1.1.val p.2.1.val = bk q.1.1.val q.2.1.val := congrArg (fun x => x.1.val) e
    obtain ⟨f1, f2⟩ := blockDiag_pair_inj e1
    exact Prod.ext (Subtype.ext (Units.ext f1)) (Subtype.ext (Units.ext f2))
  · intro g
    have hm : ∀ {k : ℕ} (M : SquareMatrix₅ K k), M.map (RingHom.id K) = M := fun M => Matrix.ext fun _ _ => rfl
    obtain ⟨p, c1, c2, e⟩ := split (RingHom.id K) h g.1 (by rw [hm]; exact g.2)
    rw [hm] at c1 c2
    exact ⟨(⟨p.1, c1⟩, ⟨p.2, c2⟩), Subtype.ext e⟩)
theorem Dq_val_eq_bk (h : IsCoprime γ.charpoly δ.charpoly) (p : RationalCentraliser γ × RationalCentraliser δ) : (RationalCentraliserBlockEquiv h p).1.val = bk p.1.1.val p.2.1.val := rfl
theorem adelicCentraliser_isClosed (γ : SquareMatrix₅ K n) : IsClosed (AdelicCentraliser γ : Set (G K n)) :=
  isClosed_eq (continuous_vG.mul continuous_const) (continuous_const.mul continuous_vG)
instance (γ : SquareMatrix₅ K n) : LocallyCompactSpace (AdelicCentraliser γ) := (adelicCentraliser_isClosed γ).isClosedEmbedding_subtypeVal.locallyCompactSpace
example (γ : SquareMatrix₅ K n) : (Measure.haar : Measure (AdelicCentraliser γ)).IsHaarMeasure := inferInstance
instance (γ : SquareMatrix₅ K n) : Countable (RationalCentraliser γ) := by
  have : Countable K := inferInstance
  have : Countable (Matrix (Fin n) (Fin n) K) := inferInstanceAs (Countable (Fin n → Fin n → K))
  have : Countable (GL (Fin n) K) := Units.val_injective.countable (f := (Units.val : GL (Fin n) K → _))
  infer_instance
end gen
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section fub
variable {Q₁ Q₂ T₁ T₂ : Type} [Countable Q₁] [Countable Q₂] [MeasurableSpace T₁] [MeasurableSpace T₂]
  {ν₁ : Measure T₁} {ν₂ : Measure T₂} [SFinite ν₁] [SFinite ν₂]
theorem rep (h : Q₁ → Q₂ → T₁ × T₂ → ℂ) (hi : ∀ p q, Integrable (h p q) (ν₁.prod ν₂))
    (hs : Summable fun x : Q₁ × Q₂ => ∫ y, ‖h x.1 x.2 y‖ ∂ν₁.prod ν₂) :
    ∑' x : Q₁ × Q₂, ∫ y, h x.1 x.2 y ∂ν₁.prod ν₂ = ∑' q, ∫ t₂, ∑' p, ∫ t₁, h p q (t₁, t₂) ∂ν₁ ∂ν₂ := by
  have hI : Summable fun x : Q₁ × Q₂ => ∫ y, h x.1 x.2 y ∂ν₁.prod ν₂ :=
    Summable.of_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun _ => norm_integral_le_integral_norm _)
  have hs' : Summable fun x : Q₂ × Q₁ => ∫ y, ‖h x.2 x.1 y‖ ∂ν₁.prod ν₂ := (Equiv.prodComm Q₂ Q₁).summable_iff.2 hs
  have hI' : Summable fun x : Q₂ × Q₁ => ∫ y, h x.2 x.1 y ∂ν₁.prod ν₂ := (Equiv.prodComm Q₂ Q₁).summable_iff.2 hI
  rw [← (Equiv.prodComm Q₂ Q₁).tsum_eq]
  show ∑' x : Q₂ × Q₁, ∫ y, h x.2 x.1 y ∂ν₁.prod ν₂ = _
  rw [hI'.tsum_prod]
  refine tsum_congr fun q => ?_
  simp only [integral_prod_symm _ (hi _ q)]
  rw [integral_tsum_of_summable_integral_norm]
  · exact fun p => (hi p q).integral_prod_right
  · refine (hs'.prod_factor q).of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) fun p => ?_
    rw [integral_prod_symm _ (hi p q).norm]
    exact integral_mono (hi p q).integral_prod_right.norm (hi p q).norm.integral_prod_right fun t => norm_integral_le_integral_norm _
theorem fubini_tsum_integral_prod_congr_left {h h' : Q₁ → Q₂ → T₁ × T₂ → ℂ} (hi : ∀ p q, Integrable (h p q) (ν₁.prod ν₂))
    (hs : Summable fun x : Q₁ × Q₂ => ∫ y, ‖h x.1 x.2 y‖ ∂ν₁.prod ν₂) (hi' : ∀ p q, Integrable (h' p q) (ν₁.prod ν₂))
    (hs' : Summable fun x : Q₁ × Q₂ => ∫ y, ‖h' x.1 x.2 y‖ ∂ν₁.prod ν₂)
    (e : ∀ q t₂, ∑' p, ∫ t₁, h p q (t₁, t₂) ∂ν₁ = ∑' p, ∫ t₁, h' p q (t₁, t₂) ∂ν₁) :
    ∑' x : Q₁ × Q₂, ∫ y, h x.1 x.2 y ∂ν₁.prod ν₂ = ∑' x : Q₁ × Q₂, ∫ y, h' x.1 x.2 y ∂ν₁.prod ν₂ := by
  rw [rep h hi hs, rep h' hi' hs']
  simp only [e]
theorem swp (f : T₁ × T₂ → ℂ) : ∫ y, f y.swap ∂ν₂.prod ν₁ = ∫ y, f y ∂ν₁.prod ν₂ := integral_prod_swap f
theorem fubini_tsum_integral_prod_congr_right {h h' : Q₁ → Q₂ → T₁ × T₂ → ℂ} (hi : ∀ p q, Integrable (h p q) (ν₁.prod ν₂))
    (hs : Summable fun x : Q₁ × Q₂ => ∫ y, ‖h x.1 x.2 y‖ ∂ν₁.prod ν₂) (hi' : ∀ p q, Integrable (h' p q) (ν₁.prod ν₂))
    (hs' : Summable fun x : Q₁ × Q₂ => ∫ y, ‖h' x.1 x.2 y‖ ∂ν₁.prod ν₂)
    (e : ∀ p t₁, ∑' q, ∫ t₂, h p q (t₁, t₂) ∂ν₂ = ∑' q, ∫ t₂, h' p q (t₁, t₂) ∂ν₂) :
    ∑' x : Q₁ × Q₂, ∫ y, h x.1 x.2 y ∂ν₁.prod ν₂ = ∑' x : Q₁ × Q₂, ∫ y, h' x.1 x.2 y ∂ν₁.prod ν₂ := by
  have tr : ∀ (g : Q₁ → Q₂ → T₁ × T₂ → ℂ), ∑' x : Q₁ × Q₂, ∫ y, g x.1 x.2 y ∂ν₁.prod ν₂ =
      ∑' x : Q₂ × Q₁, ∫ y, g x.2 x.1 y.swap ∂ν₂.prod ν₁ := fun g => by
    rw [← (Equiv.prodComm Q₂ Q₁).tsum_eq]
    refine tsum_congr fun x => ?_
    exact (swp (ν₁ := ν₁) (ν₂ := ν₂) _).symm
  have sm : ∀ (g : Q₁ → Q₂ → T₁ × T₂ → ℂ), (Summable fun x : Q₁ × Q₂ => ∫ y, ‖g x.1 x.2 y‖ ∂ν₁.prod ν₂) →
      Summable fun x : Q₂ × Q₁ => ∫ y, ‖g x.2 x.1 y.swap‖ ∂ν₂.prod ν₁ := fun g hg => by
    refine ((Equiv.prodComm Q₂ Q₁).summable_iff.2 hg).congr fun x => ?_
    have := integral_prod_swap (μ := ν₁) (ν := ν₂) (fun y => ‖g x.2 x.1 y‖)
    exact this.symm
  rw [tr h, tr h']
  exact fubini_tsum_integral_prod_congr_left (fun q p => (hi p q).swap) (sm h hs) (fun q p => (hi' p q).swap) (sm h' hs') e
end fub
section fld
variable {F : Type} [Field F] {a b n : ℕ}
theorem vecMul_aeval_sum_eq_vecMul_Bm (v : Fin n → F) (γ : Matrix (Fin n) (Fin n) F) (c : Fin n → F) :
    v ᵥ* Polynomial.aeval γ (∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)) = c ᵥ* CyclicRowMatrix v γ := by
  rw [map_sum, Matrix.vecMul_sum, Matrix.vecMul_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Matrix.vecMul_smul]
  rfl
theorem eq_zero_of_vecMul_aeval_eq_zero {v : Fin n → F} {γ : Matrix (Fin n) (Fin n) F} (h : IsUnit (CyclicRowMatrix v γ).det) {R : Polynomial F} (hd : R.degree < n)
    (hz : v ᵥ* Polynomial.aeval γ R = 0) : R = 0 := by
  by_contra R0
  have hnd : R.natDegree < n := (Polynomial.natDegree_lt_iff_degree_lt R0).2 hd
  have e : R = ∑ i : Fin n, Polynomial.C (R.coeff i) * Polynomial.X ^ (i : ℕ) := by
    conv_lhs => rw [R.as_sum_range' n hnd]
    rw [Fin.sum_univ_eq_sum_range (fun i => Polynomial.C (R.coeff i) * Polynomial.X ^ i) n]
    exact Finset.sum_congr rfl fun i _ => (Polynomial.C_mul_X_pow_eq_monomial).symm
  rw [e, vecMul_aeval_sum_eq_vecMul_Bm] at hz
  have c0 := Matrix.eq_zero_of_vecMul_eq_zero h.ne_zero hz
  apply R0
  rw [e]
  exact Finset.sum_eq_zero fun i _ => by rw [show R.coeff i = 0 from congrFun c0 i]; simp
theorem sing {v : Fin n → F} {γ : Matrix (Fin n) (Fin n) F} (h : ¬ IsUnit (CyclicRowMatrix v γ).det) :
    ∃ r : Polynomial F, r ≠ 0 ∧ r.degree < n ∧ v ᵥ* Polynomial.aeval γ r = 0 := by
  have h0 : (CyclicRowMatrix v γ).det = 0 := by simpa using h
  obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine ⟨∑ i : Fin n, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ), fun r0 => hc (funext fun i => ?_), Polynomial.degree_sum_fin_lt c, (vecMul_aeval_sum_eq_vecMul_Bm v γ c).trans e⟩
  have := congrArg (fun p => Polynomial.coeff p i) r0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
  simpa [Fin.val_inj] using this
theorem isUnit_det_cyclicRowMatrix_of_blockDiag {A : Matrix (Fin a) (Fin a) F} {B : Matrix (Fin b) (Fin b) F} {v₁ : Fin a → F} {v₂ : Fin b → F}
    (h : IsUnit (CyclicRowMatrix (cat v₁ v₂) (bk A B)).det) : IsUnit (CyclicRowMatrix v₁ A).det ∧ IsUnit (CyclicRowMatrix v₂ B).det := by
  constructor
  · by_contra hu
    obtain ⟨r, r0, hd, hz⟩ := sing hu
    have m0 : B.charpoly ≠ 0 := B.charpoly_monic.ne_zero
    have : r * B.charpoly = 0 := by
      refine eq_zero_of_vecMul_aeval_eq_zero h ?_ ?_
      · rw [Polynomial.degree_mul, Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
        have := WithBot.add_lt_add_right (WithBot.natCast_ne_bot b) hd
        simpa using this
      · rw [aeval_blockDiag_pair, append_vecMul_blockDiag, map_mul, map_mul, Matrix.aeval_self_charpoly B, mul_zero, ← Matrix.vecMul_vecMul, hz]
        simp only [Matrix.zero_vecMul, Matrix.vecMul_zero]
        funext i
        obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
        rcases i with i | i <;> simp
    exact (mul_ne_zero r0 m0) this
  · by_contra hu
    obtain ⟨r, r0, hd, hz⟩ := sing hu
    have m0 : A.charpoly ≠ 0 := A.charpoly_monic.ne_zero
    have : r * A.charpoly = 0 := by
      refine eq_zero_of_vecMul_aeval_eq_zero h ?_ ?_
      · rw [Polynomial.degree_mul, Matrix.charpoly_degree_eq_dim, Fintype.card_fin, add_comm a b]
        have := WithBot.add_lt_add_right (WithBot.natCast_ne_bot a) hd
        simpa using this
      · rw [aeval_blockDiag_pair, append_vecMul_blockDiag, map_mul, map_mul, Matrix.aeval_self_charpoly A, mul_zero, ← Matrix.vecMul_vecMul, hz]
        simp only [Matrix.zero_vecMul, Matrix.vecMul_zero]
        funext i
        obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
        rcases i with i | i <;> simp
    exact (mul_ne_zero r0 m0) this
theorem transpose_blockDiag_pair {R : Type} [CommRing R] (M : Matrix (Fin a) (Fin a) R) (N : Matrix (Fin b) (Fin b) R) : (bk M N)ᵀ = bk Mᵀ Nᵀ := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;> simp [reindex_apply]
theorem reg_blk {A : Matrix (Fin a) (Fin a) F} {B : Matrix (Fin b) (Fin b) F} {v₁ w₁ : Fin a → F} {v₂ w₂ : Fin b → F}
    (h : Reg (mk (bk A B) (cat v₁ v₂) (cat w₁ w₂))) : Reg (mk A v₁ w₁) ∧ Reg (mk B v₂ w₂) := by
  have e : ∀ {k : ℕ} (δ : Matrix (Fin k) (Fin k) F) (u u' : Fin k → F), D2 (mk δ u u') = (CyclicRowMatrix u' δᵀ).det := fun δ u u' => by
    rw [← D2_eq]; rfl
  obtain ⟨h1, h2⟩ := h
  rw [e, transpose_blockDiag_pair] at h2
  have r1 := isUnit_det_cyclicRowMatrix_of_blockDiag (A := A) (B := B) (v₁ := v₁) (v₂ := v₂) h1
  have r2 := isUnit_det_cyclicRowMatrix_of_blockDiag h2
  exact ⟨⟨r1.1, by rw [e]; exact r2.1⟩, ⟨r1.2, by rw [e]; exact r2.2⟩⟩
end fld
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section pf
variable {K : Type} [Field K] [NumberField K] {a b : ℕ}
abbrev BlockRowColumnIndex (a b : ℕ) := (Fin a ⊕ Fin a) ⊕ (Fin b ⊕ Fin b)
def P1 (c : K) (Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ) (p : AdelicRowVector K (BlockRowColumnIndex a b)) : ℂ := RowColumnPairFourier c (fun x => Ξ (Sum.elim x (p ∘ .inr))) (p ∘ .inl)
def P2 (c : K) (Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ) (p : AdelicRowVector K (BlockRowColumnIndex a b)) : ℂ := RowColumnPairFourier c (fun y => Ξ (Sum.elim (p ∘ .inl) y)) (p ∘ .inr)
theorem dot_elim {R : Type} [CommRing R] {m : ℕ} (x : Fin m ⊕ Fin m → R) (A B : Fin m → R) :
    x ⬝ᵥ Sum.elim A B = x ∘ .inl ⬝ᵥ A + x ∘ .inr ⬝ᵥ B := by
  simp [dotProduct, Fintype.sum_sum_type]
theorem FW_eq_FT_sumElim (c : K) (g : AdelicRowColumn K a → ℂ) (q : AdelicRowColumn K a) :
    RowColumnPairFourier c g q = RankinSelbergTheory.FT g (Sum.elim (φK K c • q ∘ .inr) (φK K c • q ∘ .inl)) := by
  unfold RowColumnPairFourier RankinSelbergTheory.FT
  refine integral_congr_ae (.of_forall fun x => ?_)
  show _ * _ = _ * _
  rw [dot_elim, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_add, add_comm (x ∘ .inl ⬝ᵥ _),
    dotProduct_comm (x ∘ .inl), dotProduct_comm (x ∘ .inr), add_comm]
theorem schwartz_P1 (sg : SchwartzClosure) {c : K} (hc : c ≠ 0) {Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ} (h : IsAdelicSchwartzBruhat Ξ) : IsAdelicSchwartzBruhat (P1 c Ξ) := by
  have h3 := ((sg K (Fin a ⊕ Fin a) (Fin b ⊕ Fin b)).2.2.1 Ξ h).2
  let d : BlockRowColumnIndex a b → K := Sum.elim (fun _ => c) (fun _ => 1)
  have hd : ∀ i, d i ≠ 0 := fun i => by rcases i with i | i; exacts [hc, one_ne_zero]
  let Dm : GL (BlockRowColumnIndex a b) K := ⟨diagonal d, diagonal fun i => (d i)⁻¹, by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hd i), by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact inv_mul_cancel₀ (hd i)⟩
  have h1 := (sg K (BlockRowColumnIndex a b) (BlockRowColumnIndex a b)).1 _ (rationalToAdelicGL₄ K _ Dm) h3
  let σ : BlockRowColumnIndex a b ≃ BlockRowColumnIndex a b := Equiv.sumCongr (Equiv.sumComm _ _) (Equiv.refl _)
  have h2 := (sg K (BlockRowColumnIndex a b) (BlockRowColumnIndex a b)).2.1 _ σ.symm h1
  convert h2 using 1
  funext p
  have hq : (p ∘ σ.symm.symm) ᵥ* adelicMatrixHom₂ (rationalToAdelicGL₄ K _ Dm) = fun i => p (σ i) * φK K (d i) := by
    rw [vG_ratG_eq_map]
    show _ ᵥ* (diagonal d).map (φK K) = _
    rw [Matrix.diagonal_map (map_zero _)]
    funext i
    rw [Matrix.vecMul_diagonal]
    rfl
  show P1 c Ξ p = RankinSelbergTheory.FT (fun x => Ξ (Sum.elim x (((p ∘ σ.symm.symm) ᵥ* adelicMatrixHom₂ (rationalToAdelicGL₄ K _ Dm)) ∘ .inr)))
    (((p ∘ σ.symm.symm) ᵥ* adelicMatrixHom₂ (rationalToAdelicGL₄ K _ Dm)) ∘ .inl)
  rw [hq, P1, FW_eq_FT_sumElim]
  have e1 : ((fun i => p (σ i) * φK K (d i)) ∘ Sum.inr : Fin b ⊕ Fin b → AdeleRingProduct K) = p ∘ .inr := by
    funext i; simp [σ, d]
  have e2 : ((fun i => p (σ i) * φK K (d i)) ∘ Sum.inl : Fin a ⊕ Fin a → AdeleRingProduct K) =
      Sum.elim (φK K c • (p ∘ .inl) ∘ .inr) (φK K c • (p ∘ .inl) ∘ .inl) := by
    funext i; rcases i with i | i <;> simp [σ, d, mul_comm]
  rw [e1, e2]
theorem sch_P2_of_schwartzClosure (sg : SchwartzClosure) {c : K} (hc : c ≠ 0) {Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ} (h : IsAdelicSchwartzBruhat Ξ) : IsAdelicSchwartzBruhat (P2 c Ξ) := by
  have h1 := (sg K (BlockRowColumnIndex a b) (BlockRowColumnIndex b a)).2.1 Ξ (Equiv.sumComm _ _) h
  have h2 := schwartz_P1 sg hc h1
  have h3 := (sg K (BlockRowColumnIndex b a) (BlockRowColumnIndex a b)).2.1 _ (Equiv.sumComm _ _) h2
  convert h3 using 1
  funext p
  have e : ∀ (x : AdelicRowVector K (Fin b ⊕ Fin b)) (z : AdelicRowVector K (Fin a ⊕ Fin a)), (Sum.elim x z) ∘ (Equiv.sumComm (Fin b ⊕ Fin b) (Fin a ⊕ Fin a)).symm =
      Sum.elim z x := fun x z => by
    funext i; rcases i with i | i <;> rfl
  show _ = RowColumnPairFourier c (fun x => Ξ ((Sum.elim x _) ∘ _)) _
  simp only [e]
  rfl
def ρ (a b : ℕ) : Fin (a + b) ⊕ Fin (a + b) ≃ BlockRowColumnIndex a b :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)
def BlockReindexEquiv (K : Type) [Field K] [NumberField K] (a b : ℕ) : AdelicRowVector K (BlockRowColumnIndex a b) ≃ᵐ AdelicRowColumn K (a + b) :=
  MeasurableEquiv.arrowCongr' (ρ a b).symm (MeasurableEquiv.refl _)
theorem Je_apply_eq_comp (p : AdelicRowVector K (BlockRowColumnIndex a b)) : BlockReindexEquiv K a b p = p ∘ ρ a b := rfl
theorem Je_sumElim_eq_sumElim_cat (x₁ x₂ : AdelicRowVector K (Fin a)) (y₁ y₂ : AdelicRowVector K (Fin b)) :
    BlockReindexEquiv K a b (Sum.elim (Sum.elim x₁ x₂) (Sum.elim y₁ y₂)) = Sum.elim (cat x₁ y₁) (cat x₂ y₂) := by
  funext i
  rcases i with i | i <;> obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i <;> rcases i with i | i <;> simp [Je_apply_eq_comp, ρ]
theorem measurePreserving_Je : MeasurePreserving (BlockReindexEquiv K a b) (μV K _) (μV K _) :=
  measurePreserving_arrowCongr' (fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)) (fun _ => (RankinSelbergTheory.μR K).prod (RankinSelbergTheory.μF K)) (ρ a b).symm
    (MeasurableEquiv.refl _) fun _ => MeasurePreserving.id _
theorem cat_dot {R : Type} [CommRing R] (x x' : Fin a → R) (y y' : Fin b → R) : cat x y ⬝ᵥ cat x' y' = x ⬝ᵥ x' + y ⬝ᵥ y' := by
  unfold dotProduct
  rw [← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
  simp
abbrev RowColumnPhase {m : ℕ} (c : K) (p q : AdelicRowColumn K m) : AdeleRingProduct K := φK K c * (p ∘ .inl ⬝ᵥ q ∘ .inr + q ∘ .inl ⬝ᵥ p ∘ .inr)
theorem J_dot (c : K) (p q : AdelicRowVector K (BlockRowColumnIndex a b)) : RowColumnPhase c (BlockReindexEquiv K a b p) (BlockReindexEquiv K a b q) = RowColumnPhase c (p ∘ .inl) (q ∘ .inl) + RowColumnPhase c (p ∘ .inr) (q ∘ .inr) := by
  have e : ∀ x : AdelicRowVector K (BlockRowColumnIndex a b), BlockReindexEquiv K a b x = Sum.elim (cat (x ∘ Sum.inl ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)) (cat (x ∘ Sum.inl ∘ Sum.inr) (x ∘ Sum.inr ∘ Sum.inr)) := fun x => by
    rw [← Je_sumElim_eq_sumElim_cat]; congr 1
    funext i; rcases i with (i | i) | (i | i) <;> rfl
  rw [e p, e q, RowColumnPhase, Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, cat_dot, cat_dot, RowColumnPhase, RowColumnPhase, ← mul_add]
  congr 1
  show _ = ((p ∘ Sum.inl ∘ Sum.inl) ⬝ᵥ (q ∘ Sum.inl ∘ Sum.inr) + (q ∘ Sum.inl ∘ Sum.inl) ⬝ᵥ (p ∘ Sum.inl ∘ Sum.inr)) +
    ((p ∘ Sum.inr ∘ Sum.inl) ⬝ᵥ (q ∘ Sum.inr ∘ Sum.inr) + (q ∘ Sum.inr ∘ Sum.inl) ⬝ᵥ (p ∘ Sum.inr ∘ Sum.inr))
  ring
theorem sumPiEquivProdPi_symm_eq_sum_elim (z : AdelicRowVector K (Fin a ⊕ Fin a) × AdelicRowVector K (Fin b ⊕ Fin b)) :
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : BlockRowColumnIndex a b => AdeleRingProduct K)).symm z = Sum.elim z.1 z.2 := by
  funext i; rcases i with i | i <;> rfl
theorem FW_Je_eq_P2_P1_comp {c : K} {Ψ : AdelicRowColumn K (a + b) → ℂ} (hΨ : IsAdelicSchwartzBruhat Ψ) (p : AdelicRowVector K (BlockRowColumnIndex a b)) :
    RowColumnPairFourier c Ψ (BlockReindexEquiv K a b p) = P2 c (P1 c (Ψ ∘ BlockReindexEquiv K a b)) p := by
  have mS := (mpS (K := K) (Fin a ⊕ Fin a) (Fin b ⊕ Fin b)).symm
  let W : AdelicRowColumn K (a + b) → ℂ := fun q => Ψ q * χK K (RowColumnPhase c (BlockReindexEquiv K a b p) q)
  have hW : Integrable W (μV K _) := by
    refine PartialFourierSchwartz.int_mul (PartialFourierSchwartz.integrable_of_isAdelicSchwartzBruhat₂ hΨ) ?_ fun q => (LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_nrm _).le
    have hl : Continuous fun q : AdelicRowColumn K (a + b) => q ∘ Sum.inl := continuous_pi fun j => continuous_apply _
    have hr : Continuous fun q : AdelicRowColumn K (a + b) => q ∘ Sum.inr := continuous_pi fun j => continuous_apply _
    exact LocalHarmonicAnalysis.StrongMultiplicityOne₂.χK_cont.comp (continuous_const.mul ((continuous_const.dotProduct hr).add (hl.dotProduct continuous_const)))
  have h1 : RowColumnPairFourier c Ψ (BlockReindexEquiv K a b p) = ∫ q, W q ∂μV K _ := rfl
  rw [h1, ← measurePreserving_Je.integral_comp (BlockReindexEquiv K a b).measurableEmbedding, ← mS.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  have hi : Integrable (fun z => W (BlockReindexEquiv K a b ((MeasurableEquiv.sumPiEquivProdPi (fun _ : BlockRowColumnIndex a b => AdeleRingProduct K)).symm z)))
      ((μV K (Fin a ⊕ Fin a)).prod (μV K (Fin b ⊕ Fin b))) := by
    have := (measurePreserving_Je.integrable_comp_emb (BlockReindexEquiv K a b).measurableEmbedding).2 hW
    exact (mS.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 this
  rw [integral_prod_symm _ hi]
  show _ = ∫ y, (P1 c (Ψ ∘ BlockReindexEquiv K a b)) (Sum.elim (p ∘ .inl) y) * χK K (RowColumnPhase c (p ∘ .inr) y) ∂μV K _
  refine integral_congr_ae (.of_forall fun y => ?_)
  show _ = (∫ x, Ψ (BlockReindexEquiv K a b (Sum.elim x ((Sum.elim (p ∘ .inl) y) ∘ .inr))) * χK K (RowColumnPhase c ((Sum.elim (p ∘ .inl) y) ∘ .inl) x) ∂μV K _) * _
  rw [← integral_mul_const]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  show Ψ _ * _ = _
  rw [sumPiEquivProdPi_symm_eq_sum_elim, J_dot, AddChar.map_add_eq_mul]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
  ring
end pf
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section pf
variable {K : Type} [Field K] [NumberField K] {a b n : ℕ} {γ : SquareMatrix₅ K a} {δ : SquareMatrix₅ K b}
def TorusOrbitPoint {n : ℕ} {γ : SquareMatrix₅ K n} (v w : Fin n → K) (q : RationalCentraliser γ) (t : AdelicCentraliser γ) : AdelicRowColumn K n :=
  Sum.elim (rv (v ᵥ* q.1.val) ᵥ* adelicMatrixHom₂ t.1) (adelicMatrixHom₂ t.1⁻¹ *ᵥ rv w)
def hh (C : UnitaryIdeleCharacterPair K) (v₁ w₁ : Fin a → K) (v₂ w₂ : Fin b → K) (Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ) (q₁ : RationalCentraliser γ) (q₂ : RationalCentraliser δ) (y : AdelicCentraliser γ × AdelicCentraliser δ) : ℂ :=
  (rv1 C.χ₁ q₁.1.val.det * rv1 C.χ₁ q₂.1.val.det) * (Ξ (Sum.elim (TorusOrbitPoint v₁ w₁ q₁ y.1) (TorusOrbitPoint v₂ w₂ q₂ y.2)) * (C.mu y.1.1 * C.mu y.2.1))
theorem rv_cat_eq_cat_rv (u₁ : Fin a → K) (u₂ : Fin b → K) : rv (cat u₁ u₂) = cat (rv u₁) (rv u₂) := by
  funext i
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  rcases i with i | i <;> simp [rv]
theorem pt (h : IsCoprime γ.charpoly δ.charpoly) (v₁ w₁ : Fin a → K) (v₂ w₂ : Fin b → K) (x : RationalCentraliser γ × RationalCentraliser δ) (y : AdelicCentraliser γ × AdelicCentraliser δ) :
    Sum.elim (rv (cat v₁ v₂ ᵥ* (RationalCentraliserBlockEquiv h x).1.val) ᵥ* adelicMatrixHom₂ (CentraliserBlockEquiv h y).1) (adelicMatrixHom₂ (CentraliserBlockEquiv h y).1⁻¹ *ᵥ rv (cat w₁ w₂)) =
      BlockReindexEquiv K a b (Sum.elim (TorusOrbitPoint v₁ w₁ x.1 y.1) (TorusOrbitPoint v₂ w₂ x.2 y.2)) := by
  have e1 : (RationalCentraliserBlockEquiv h x).1.val = bk x.1.1.val x.2.1.val := rfl
  have e2 : adelicMatrixHom₂ (CentraliserBlockEquiv h y).1 = bk (adelicMatrixHom₂ y.1.1) (adelicMatrixHom₂ y.2.1) := matrix_leviEmbedding_eq_blockDiag _
  have e3 : adelicMatrixHom₂ (CentraliserBlockEquiv h y).1⁻¹ = bk (adelicMatrixHom₂ y.1.1⁻¹) (adelicMatrixHom₂ y.2.1⁻¹) := by
    have : (CentraliserBlockEquiv h y).1⁻¹ = dg (y.1.1⁻¹, y.2.1⁻¹) := by
      rw [Dz_val_eq_dg, ← map_inv]; rfl
    rw [this, matrix_leviEmbedding_eq_blockDiag]
  rw [e1, e2, e3, append_vecMul_blockDiag, rv_cat_eq_cat_rv, append_vecMul_blockDiag, rv_cat_eq_cat_rv, cat_mv, TorusOrbitPoint, TorusOrbitPoint, Je_sumElim_eq_sumElim_cat]
theorem rationalCharValue_mul (χ : IdeleGroup₃ K →* ℂˣ) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) : rv1 χ (x * y) = rv1 χ x * rv1 χ y := by
  have e : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy := Units.ext rfl
  rw [rv1, rv1, rv1, dif_neg (mul_ne_zero hx hy), dif_neg hx, dif_neg hy, e, map_mul, map_mul, Units.val_mul]
theorem det_val_generalLinear_ne_zero {m : ℕ} (g : GL (Fin m) K) : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det g.val).1 (Units.isUnit g)).ne_zero
theorem mu_leviEmbedding (C : UnitaryIdeleCharacterPair K) (p : G K a × G K b) : C.mu (dg p) = C.mu p.1 * C.mu p.2 := by
  unfold UnitaryIdeleCharacterPair.mu
  rw [det_leviEmbedding, map_mul, map_mul, Units.val_mul, Units.val_mul]
  have := Units.ne_zero (C.χ₂ (adelicDet p.1))
  have := Units.ne_zero (C.χ₂ (adelicDet p.2))
  field_simp
theorem torusSum_blockDiag_eq_tsum_integral (h : IsCoprime γ.charpoly δ.charpoly) (C : UnitaryIdeleCharacterPair K) (ν₁ : Measure (AdelicCentraliser γ)) (ν₂ : Measure (AdelicCentraliser δ)) (v₁ w₁ : Fin a → K) (v₂ w₂ : Fin b → K)
    (Ψ : AdelicRowColumn K (a + b) → ℂ) : TorusSum C (bk γ δ) ((ν₁.prod ν₂).map (CentraliserBlockEquiv h)) (cat v₁ v₂) (cat w₁ w₂) Ψ =
      ∑' x : RationalCentraliser γ × RationalCentraliser δ, ∫ y, hh C v₁ w₁ v₂ w₂ (Ψ ∘ BlockReindexEquiv K a b) x.1 x.2 y ∂ν₁.prod ν₂ := by
  have hemb : MeasurableEmbedding (CentraliserBlockEquiv h) := (CentraliserBlockEquiv h).toHomeomorph.measurableEmbedding
  unfold TorusSum
  rw [← (RationalCentraliserBlockEquiv h).tsum_eq]
  refine tsum_congr fun x => ?_
  rw [hemb.integral_map, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show rv1 C.χ₁ (RationalCentraliserBlockEquiv h x).1.val.det * (Ψ _ * C.mu (CentraliserBlockEquiv h y).1) = hh _ _ _ _ _ _ _ _ _
  have e0 : (RationalCentraliserBlockEquiv h x).1.val.det = x.1.1.val.det * x.2.1.val.det := det_blockDiag_pair _ _
  rw [pt h, e0, rationalCharValue_mul _ (det_val_generalLinear_ne_zero _) (det_val_generalLinear_ne_zero _), Dz_val_eq_dg, mu_leviEmbedding]
  rfl
theorem inner1 (C : UnitaryIdeleCharacterPair K) (ν₁ : Measure (AdelicCentraliser γ)) (v₁ w₁ : Fin a → K) (v₂ w₂ : Fin b → K) (Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ) (q₂ : RationalCentraliser δ) (t₂ : AdelicCentraliser δ) :
    ∑' p : RationalCentraliser γ, ∫ t₁, hh C v₁ w₁ v₂ w₂ Ξ p q₂ (t₁, t₂) ∂ν₁ =
      (rv1 C.χ₁ q₂.1.val.det * C.mu t₂.1) * TorusSum C γ ν₁ v₁ w₁ (fun x => Ξ (Sum.elim x (TorusOrbitPoint v₂ w₂ q₂ t₂))) := by
  unfold TorusSum
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have : ∀ t₁ : AdelicCentraliser γ, hh C v₁ w₁ v₂ w₂ Ξ p q₂ (t₁, t₂) = (rv1 C.χ₁ q₂.1.val.det * C.mu t₂.1 * rv1 C.χ₁ p.1.val.det) *
      (Ξ (Sum.elim (TorusOrbitPoint v₁ w₁ p t₁) (TorusOrbitPoint v₂ w₂ q₂ t₂)) * C.mu t₁.1) := fun t₁ => by
    simp only [hh]; ring
  simp only [this]
  rw [integral_const_mul, mul_assoc]
  rfl
theorem inner2 (C : UnitaryIdeleCharacterPair K) (ν₂ : Measure (AdelicCentraliser δ)) (v₁ w₁ : Fin a → K) (v₂ w₂ : Fin b → K) (Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ) (q₁ : RationalCentraliser γ) (t₁ : AdelicCentraliser γ) :
    ∑' p : RationalCentraliser δ, ∫ t₂, hh C v₁ w₁ v₂ w₂ Ξ q₁ p (t₁, t₂) ∂ν₂ =
      (rv1 C.χ₁ q₁.1.val.det * C.mu t₁.1) * TorusSum C δ ν₂ v₂ w₂ (fun y => Ξ (Sum.elim (TorusOrbitPoint v₁ w₁ q₁ t₁) y)) := by
  unfold TorusSum
  rw [← tsum_mul_left]
  refine tsum_congr fun p => ?_
  have : ∀ t₂ : AdelicCentraliser δ, hh C v₁ w₁ v₂ w₂ Ξ q₁ p (t₁, t₂) = (rv1 C.χ₁ q₁.1.val.det * C.mu t₁.1 * rv1 C.χ₁ p.1.val.det) *
      (Ξ (Sum.elim (TorusOrbitPoint v₁ w₁ q₁ t₁) (TorusOrbitPoint v₂ w₂ p t₂)) * C.mu t₂.1) := fun t₂ => by
    simp only [hh]; ring
  simp only [this]
  rw [integral_const_mul, mul_assoc]
  rfl
theorem mu_nrm (C : UnitaryIdeleCharacterPair K) (x : G K n) : ‖C.mu x‖ = 1 := by
  unfold UnitaryIdeleCharacterPair.mu; rw [norm_div, C.u₁, C.u₂, div_one]
theorem mu_cont (C : UnitaryIdeleCharacterPair K) : Continuous (C.mu : G K n → ℂ) := by
  unfold UnitaryIdeleCharacterPair.mu
  have c1 : Continuous fun x : G K n => ((C.χ₁ (adelicDet x) : ℂˣ) : ℂ) := Units.continuous_val.comp (C.c₁.comp continuous_adelicDet)
  have c2 : Continuous fun x : G K n => ((C.χ₂ (adelicDet x) : ℂˣ) : ℂ) := Units.continuous_val.comp (C.c₂.comp continuous_adelicDet)
  exact c1.div c2 fun x => Units.ne_zero _
theorem norm_rationalCharValue_det (C : UnitaryIdeleCharacterPair K) {m : ℕ} (g : GL (Fin m) K) : ‖rv1 C.χ₁ g.val.det‖ = 1 := by
  rw [rv1, dif_neg (det_val_generalLinear_ne_zero g), C.u₁]
theorem facts (st : TorusSumAbsolutelyConvergent) (h : IsCoprime γ.charpoly δ.charpoly) (hs : (bk γ δ).charpoly.Separable) (C : UnitaryIdeleCharacterPair K) (ν₁ : Measure (AdelicCentraliser γ)) (ν₂ : Measure (AdelicCentraliser δ))
    [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure] {v₁ w₁ : Fin a → K} {v₂ w₂ : Fin b → K} (hr : Reg (mk (bk γ δ) (cat v₁ v₂) (cat w₁ w₂)))
    {Ψ : AdelicRowColumn K (a + b) → ℂ} (hΨ : IsAdelicSchwartzBruhat Ψ) :
    (∀ p q, Integrable (hh C v₁ w₁ v₂ w₂ (Ψ ∘ BlockReindexEquiv K a b) p q) (ν₁.prod ν₂)) ∧
      Summable fun x : RationalCentraliser γ × RationalCentraliser δ => ∫ y, ‖hh C v₁ w₁ v₂ w₂ (Ψ ∘ BlockReindexEquiv K a b) x.1 x.2 y‖ ∂ν₁.prod ν₂ := by
  have hemb : MeasurableEmbedding (CentraliserBlockEquiv h) := (CentraliserBlockEquiv h).toHomeomorph.measurableEmbedding
  have s1' : SFinite ν₁ := inferInstance
  have s2' : SFinite ν₂ := inferInstance
  have m1' : MeasurableMul (AdelicCentraliser γ) := inferInstance
  have m2' : MeasurableMul (AdelicCentraliser δ) := inferInstance
  have hp : (ν₁.prod ν₂).IsHaarMeasure := inferInstance
  have hν : ((ν₁.prod ν₂).map (CentraliserBlockEquiv h)).IsHaarMeasure := (CentraliserBlockEquiv h).isHaarMeasure_map (ν₁.prod ν₂)
  obtain ⟨s1, s2⟩ := st K (a + b) (bk γ δ) (cat v₁ v₂) (cat w₁ w₂) ((ν₁.prod ν₂).map (CentraliserBlockEquiv h)) Ψ hs hr hν hΨ
  have hw : Continuous fun y : AdelicCentraliser γ × AdelicCentraliser δ => C.mu y.1.1 * C.mu y.2.1 :=
    ((mu_cont C).comp (continuous_subtype_val.comp continuous_fst)).mul ((mu_cont C).comp (continuous_subtype_val.comp continuous_snd))
  have nw : ∀ y : AdelicCentraliser γ × AdelicCentraliser δ, ‖C.mu y.1.1 * C.mu y.2.1‖ = 1 := fun y => by rw [norm_mul, mu_nrm, mu_nrm, one_mul]
  have hn : ∀ (x : RationalCentraliser γ × RationalCentraliser δ) (y : AdelicCentraliser γ × AdelicCentraliser δ), ‖hh C v₁ w₁ v₂ w₂ (Ψ ∘ BlockReindexEquiv K a b) x.1 x.2 y‖ =
      ‖Ψ (BlockReindexEquiv K a b (Sum.elim (TorusOrbitPoint v₁ w₁ x.1 y.1) (TorusOrbitPoint v₂ w₂ x.2 y.2)))‖ := fun x y => by
    simp only [hh, norm_mul, norm_rationalCharValue_det, mu_nrm, one_mul, mul_one, Function.comp]
  constructor
  · intro p q
    have i1 := (hemb.integrable_map_iff).1 (s1 (RationalCentraliserBlockEquiv h (p, q)))
    refine Integrable.const_mul (PartialFourierSchwartz.int_mul (w := fun y : AdelicCentraliser γ × AdelicCentraliser δ => C.mu y.1.1 * C.mu y.2.1) ?_ hw fun y => (nw y).le) _
    refine i1.congr (.of_forall fun y => ?_)
    show Ψ _ = Ψ _
    rw [pt h v₁ w₁ v₂ w₂ (p, q) y]
  · refine ((RationalCentraliserBlockEquiv h).summable_iff.2 s2).congr fun x => ?_
    simp only [hn]
    show ∫ t, ‖Ψ _‖ ∂((ν₁.prod ν₂).map (CentraliserBlockEquiv h)) = _
    rw [hemb.integral_map]
    refine integral_congr_ae (.of_forall fun y => ?_)
    show ‖Ψ _‖ = _
    rw [pt h v₁ w₁ v₂ w₂ x y]
end pf
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction

namespace VoronoiConjugation
section pf
variable {K : Type} [Field K] [NumberField K] {a b n : ℕ} {γ : SquareMatrix₅ K a} {δ : SquareMatrix₅ K b} {v : AdelicSymplecticBasics.Pl K}
theorem vG_jF_bd_left_eq_bk (t : GLv (Fin a) v) : adelicMatrixHom₂ (finitePlaceEmbeddingGL v (bd (t, 1) : GLv (Fin (a + b)) v)) = bk (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) 1 := by
  have o : ∀ {R S' : Type} [CommRing R] [CommRing S'] (f : R →+* S'), (1 : Matrix (Fin b) (Fin b) R).map f = 1 :=
    fun f => Matrix.map_one f (map_zero _) (map_one _)
  refine LocalHarmonicAnalysis.FlathNumberField.mat_ext' (fun w => ?_) (fun w => ?_) (fun w => ?_)
  · rw [map_eR_vG_jF, blockDiag_map_ringHom, map_eR_vG_jF, o, blockDiag_one_one₃]
  · rw [map_eC_vG_jF, blockDiag_map_ringHom, map_eC_vG_jF, o, blockDiag_one_one₃]
  · by_cases e : w = v
    · subst e
      rw [map_component_localInclusion_self, blockDiag_map_ringHom, map_component_localInclusion_self, o]; rfl
    · rw [map_component_localInclusion_of_ne e, blockDiag_map_ringHom, map_component_localInclusion_of_ne e, o, blockDiag_one_one₃]
theorem vG_jF_bd_right_eq_bk (t : GLv (Fin b) v) : adelicMatrixHom₂ (finitePlaceEmbeddingGL v (bd (1, t) : GLv (Fin (a + b)) v)) = bk 1 (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) := by
  have o : ∀ {R S' : Type} [CommRing R] [CommRing S'] (f : R →+* S'), (1 : Matrix (Fin a) (Fin a) R).map f = 1 :=
    fun f => Matrix.map_one f (map_zero _) (map_one _)
  refine LocalHarmonicAnalysis.FlathNumberField.mat_ext' (fun w => ?_) (fun w => ?_) (fun w => ?_)
  · rw [map_eR_vG_jF, blockDiag_map_ringHom, map_eR_vG_jF, o, blockDiag_one_one₃]
  · rw [map_eC_vG_jF, blockDiag_map_ringHom, map_eC_vG_jF, o, blockDiag_one_one₃]
  · by_cases e : w = v
    · subst e
      rw [map_component_localInclusion_self, blockDiag_map_ringHom, map_component_localInclusion_self, o]; rfl
    · rw [map_component_localInclusion_of_ne e, blockDiag_map_ringHom, map_component_localInclusion_of_ne e, o, blockDiag_one_one₃]
theorem localMatrix_blockDiag : gL v (bk γ δ) = bk (gL v γ) (gL v δ) := blockDiag_map_ringHom _ _ _
theorem root_mul {F : Type} [NormedField F] {p q : Polynomial F} (hp : p.Monic) (hq : q.Monic) (h : ∀ z ∈ p.roots, ‖z‖ = 1) (h' : ∀ z ∈ q.roots, ‖z‖ = 1) :
    ∀ z ∈ (p * q).roots, ‖z‖ = 1 := by
  intro z hz
  rw [Polynomial.roots_mul (hp.mul hq).ne_zero, Multiset.mem_add] at hz
  rcases hz with hz | hz
  exacts [h z hz, h' z hz]
theorem root_one {F : Type} [NormedField F] {m : ℕ} : ∀ z ∈ (1 : Matrix (Fin m) (Fin m) F).charpoly.roots, ‖z‖ = 1 := by
  intro z hz
  rw [Matrix.charpoly_one] at hz
  have := (Polynomial.mem_roots'.1 hz).2
  simp only [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one] at this
  have e0 : z - 1 = 0 := by
    exact eq_zero_of_pow_eq_zero this
  rw [sub_eq_zero.1 e0, norm_one]
theorem isTorusUnitEquivariant_left_of_blockDiag {η : (Fv K v)ˣ →* ℂˣ} {Ψ : AdelicRowColumn K (a + b) → ℂ} (hI : IsTorusUnitEquivariant v η (bk γ δ) Ψ) (y : AdelicRowColumn K b) :
    IsTorusUnitEquivariant v η γ (fun x => (Ψ ∘ BlockReindexEquiv K a b) (Sum.elim x y)) := by
  intro t hc hr x₁ x₂
  let T : GLv (Fin (a + b)) v := bd (t, 1)
  have hv : T.val = bk t.val 1 := rfl
  have hcT : Commute T.val (gL v (bk γ δ)) := by
    show T.val * _ = _ * T.val
    rw [hv, localMatrix_blockDiag, blockDiag_mul_blockDiag, blockDiag_mul_blockDiag, hc.eq, one_mul, mul_one]
  have hrT : ∀ z ∈ T.val.charpoly.roots, ‖z‖ = 1 := by
    rw [hv, charpoly_blockSum₂]
    exact root_mul (Matrix.charpoly_monic _) (Matrix.charpoly_monic _) hr root_one
  have hdT : GeneralLinearGroup.det T = GeneralLinearGroup.det t := Units.ext (by
    show T.val.det = t.val.det
    rw [hv, det_blockDiag_pair, Matrix.det_one, mul_one])
  have hh := hI T hcT hrT (cat x₁ (y ∘ .inl)) (cat x₂ (y ∘ .inr))
  have hy : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := Sum.elim_comp_inl_inr y
  rw [hdT, vG_jF_bd_left_eq_bk, append_vecMul_blockDiag, cat_mv, Matrix.vecMul_one, Matrix.one_mulVec] at hh
  constructor
  · show Ψ _ = _ * Ψ _
    rw [← hy, Je_sumElim_eq_sumElim_cat, Je_sumElim_eq_sumElim_cat]; exact hh.1
  · show Ψ _ = _ * Ψ _
    rw [← hy, Je_sumElim_eq_sumElim_cat, Je_sumElim_eq_sumElim_cat]; exact hh.2
theorem isoB {η : (Fv K v)ˣ →* ℂˣ} {Ψ : AdelicRowColumn K (a + b) → ℂ} (hI : IsTorusUnitEquivariant v η (bk γ δ) Ψ) (x : AdelicRowColumn K a) :
    IsTorusUnitEquivariant v η δ (fun y => (Ψ ∘ BlockReindexEquiv K a b) (Sum.elim x y)) := by
  intro t hc hr y₁ y₂
  let T : GLv (Fin (a + b)) v := bd (1, t)
  have hv : T.val = bk 1 t.val := rfl
  have hcT : Commute T.val (gL v (bk γ δ)) := by
    show T.val * _ = _ * T.val
    rw [hv, localMatrix_blockDiag, blockDiag_mul_blockDiag, blockDiag_mul_blockDiag, hc.eq, one_mul, mul_one]
  have hrT : ∀ z ∈ T.val.charpoly.roots, ‖z‖ = 1 := by
    rw [hv, charpoly_blockSum₂]
    exact root_mul (Matrix.charpoly_monic _) (Matrix.charpoly_monic _) root_one hr
  have hdT : GeneralLinearGroup.det T = GeneralLinearGroup.det t := Units.ext (by
    show T.val.det = t.val.det
    rw [hv, det_blockDiag_pair, Matrix.det_one, one_mul])
  have hh := hI T hcT hrT (cat (x ∘ .inl) y₁) (cat (x ∘ .inr) y₂)
  have hy : Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) = x := Sum.elim_comp_inl_inr x
  rw [hdT, vG_jF_bd_right_eq_bk, append_vecMul_blockDiag, cat_mv, Matrix.vecMul_one, Matrix.one_mulVec] at hh
  constructor
  · show Ψ _ = _ * Ψ _
    rw [← hy, Je_sumElim_eq_sumElim_cat, Je_sumElim_eq_sumElim_cat]; exact hh.1
  · show Ψ _ = _ * Ψ _
    rw [← hy, Je_sumElim_eq_sumElim_cat, Je_sumElim_eq_sumElim_cat]; exact hh.2
theorem isTorusUnitEquivariant_partialFourier {η : (Fv K v)ˣ →* ℂˣ} {Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ} (h : ∀ x, IsTorusUnitEquivariant v η δ (fun y => Ξ (Sum.elim x y))) (c : K) (x : AdelicRowColumn K a) :
    IsTorusUnitEquivariant v η δ (fun y => P1 c Ξ (Sum.elim x y)) := by
  intro t hc hr y₁ y₂
  constructor
  · show P1 c Ξ _ = _ * P1 c Ξ _
    simp only [P1, Sum.elim_comp_inl, Sum.elim_comp_inr, RowColumnPairFourier]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have : Ξ (Sum.elim q (Sum.elim (y₁ ᵥ* adelicMatrixHom₂ (finitePlaceEmbeddingGL v t)) y₂)) = _ * Ξ (Sum.elim q (Sum.elim y₁ y₂)) := (h q t hc hr y₁ y₂).1
    show Ξ _ * _ = _ * (Ξ _ * _)
    rw [this, mul_assoc]
  · show P1 c Ξ _ = _ * P1 c Ξ _
    simp only [P1, Sum.elim_comp_inl, Sum.elim_comp_inr, RowColumnPairFourier]
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun q => ?_)
    have : Ξ (Sum.elim q (Sum.elim y₁ (adelicMatrixHom₂ (finitePlaceEmbeddingGL v t) *ᵥ y₂))) = _ * Ξ (Sum.elim q (Sum.elim y₁ y₂)) := (h q t hc hr y₁ y₂).2
    show Ξ _ * _ = _ * (Ξ _ * _)
    rw [this, mul_assoc]
theorem schwartz_slice_left (sg : SchwartzClosure) {Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ} (h : IsAdelicSchwartzBruhat Ξ) (y : AdelicRowColumn K b) : IsAdelicSchwartzBruhat fun x => Ξ (Sum.elim x y) :=
  ((sg K _ _).2.2.1 Ξ h).1 y
theorem schwartz_slice_right (sg : SchwartzClosure) {Ξ : AdelicRowVector K (BlockRowColumnIndex a b) → ℂ} (h : IsAdelicSchwartzBruhat Ξ) (x : AdelicRowColumn K a) : IsAdelicSchwartzBruhat fun y => Ξ (Sum.elim x y) := by
  have h1 := (sg K (BlockRowColumnIndex a b) (BlockRowColumnIndex b a)).2.1 Ξ (Equiv.sumComm _ _) h
  have h2 := ((sg K (Fin b ⊕ Fin b) (Fin a ⊕ Fin a)).2.2.1 _ h1).1 x
  convert h2 using 1
  funext y
  show Ξ _ = Ξ _
  congr 1
  funext i; rcases i with i | i <;> rfl
theorem torusSum_smul_measure {n : ℕ} (C : UnitaryIdeleCharacterPair K) (γ : SquareMatrix₅ K n) (ν : Measure (AdelicCentraliser γ)) (κ : NNReal) (v w : Fin n → K) (Ψ : AdelicRowColumn K n → ℂ) :
    TorusSum C γ (κ • ν) v w Ψ = ((κ : ℝ) : ℂ) * TorusSum C γ ν v w Ψ := by
  unfold TorusSum
  rw [← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  ring
end pf
theorem vTp (sg : SchwartzClosure) (st : TorusSumAbsolutelyConvergent) : VTp := by
  intro K _ _ a b C S γ δ hs hsp Vγ Vδ η v₀ w₀ ν Ψ c hr hν hΨ hS hc
  have hco : IsCoprime γ.charpoly δ.charpoly := ((squarefree_mul_iff.1 hs.squarefree).1).isCoprime
  have hsb : (bk γ δ).charpoly.Separable := by rw [charpoly_blockSum₂]; exact hs
  have sp : ∀ u : Fin (a + b) → K, ∃ (u₁ : Fin a → K) (u₂ : Fin b → K), u = cat u₁ u₂ := fun u =>
    ⟨u ∘ finSumFinEquiv ∘ Sum.inl, u ∘ finSumFinEquiv ∘ Sum.inr, by
      funext i
      obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases i with i | i <;> simp⟩
  obtain ⟨v₁, v₂, rfl⟩ := sp v₀
  obtain ⟨w₁, w₂, rfl⟩ := sp w₀
  obtain ⟨r1, r2⟩ := reg_blk hr
  obtain ⟨ν₁, h₁⟩ : ∃ ν₁ : Measure (AdelicCentraliser γ), ν₁.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  obtain ⟨ν₂, h₂⟩ : ∃ ν₂ : Measure (AdelicCentraliser δ), ν₂.IsHaarMeasure := ⟨Measure.haar, inferInstance⟩
  have s1' : SFinite ν₁ := inferInstance
  have s2' : SFinite ν₂ := inferInstance
  have m1' : MeasurableMul (AdelicCentraliser γ) := inferInstance
  have m2' : MeasurableMul (AdelicCentraliser δ) := inferInstance
  have hp : (ν₁.prod ν₂).IsHaarMeasure := inferInstance
  have hν' : ((ν₁.prod ν₂).map (CentraliserBlockEquiv hco)).IsHaarMeasure := (CentraliserBlockEquiv hco).isHaarMeasure_map (ν₁.prod ν₂)
  have hκ := Measure.isMulLeftInvariant_eq_smul ν ((ν₁.prod ν₂).map (CentraliserBlockEquiv hco))
  show TorusSum C (bk γ δ) ν _ _ Ψ = TorusSum C (bk γ δ) ν _ _ (RowColumnPairFourier c Ψ)
  rw [hκ, torusSum_smul_measure, torusSum_smul_measure]
  congr 1
  rw [torusSum_blockDiag_eq_tsum_integral, torusSum_blockDiag_eq_tsum_integral]
  have sΞ₀ : IsAdelicSchwartzBruhat (Ψ ∘ BlockReindexEquiv K a b) := (sg K _ _).2.1 Ψ (ρ a b).symm hΨ
  have sΞ₁ := schwartz_P1 sg hc sΞ₀
  have hΞ₂ : RowColumnPairFourier c Ψ ∘ BlockReindexEquiv K a b = P2 c (P1 c (Ψ ∘ BlockReindexEquiv K a b)) := funext (FW_Je_eq_P2_P1_comp hΨ)
  have sΞ₂ := sch_P2_of_schwartzClosure sg hc sΞ₁
  have sΨ₁ : IsAdelicSchwartzBruhat (P1 c (Ψ ∘ BlockReindexEquiv K a b) ∘ (BlockReindexEquiv K a b).symm) := (sg K _ _).2.1 _ (ρ a b) sΞ₁
  have sΨ₂ : IsAdelicSchwartzBruhat (RowColumnPairFourier c Ψ) := by
    have := (sg K _ _).2.1 _ (ρ a b) sΞ₂
    rw [← hΞ₂] at this
    convert this using 1
    funext q
    show _ = RowColumnPairFourier c Ψ (BlockReindexEquiv K a b ((BlockReindexEquiv K a b).symm q))
    rw [MeasurableEquiv.apply_symm_apply]
  have hj : (P1 c (Ψ ∘ BlockReindexEquiv K a b) ∘ (BlockReindexEquiv K a b).symm) ∘ BlockReindexEquiv K a b = P1 c (Ψ ∘ BlockReindexEquiv K a b) := by
    funext p
    show P1 c _ ((BlockReindexEquiv K a b).symm (BlockReindexEquiv K a b p)) = _
    rw [MeasurableEquiv.symm_apply_apply]
  have F0 := facts st hco hsb C ν₁ ν₂ hr hΨ
  have F1 := facts st hco hsb C ν₁ ν₂ hr sΨ₁
  have F2 := facts st hco hsb C ν₁ ν₂ hr sΨ₂
  rw [hj] at F1
  have E1 := fubini_tsum_integral_prod_congr_left F0.1 F0.2 F1.1 F1.2 (fun q t₂ => by
    rw [inner1, inner1]
    congr 1
    exact Vγ η v₁ w₁ ν₁ _ c r1 inferInstance (schwartz_slice_left sg sΞ₀ _) (fun v hv => ⟨(hS v hv).1, isTorusUnitEquivariant_left_of_blockDiag (hS v hv).2 _⟩) hc)
  have E2 := fubini_tsum_integral_prod_congr_right F1.1 F1.2 F2.1 F2.2 (fun p t₁ => by
    rw [inner2, inner2, hΞ₂]
    congr 1
    exact Vδ η v₂ w₂ ν₂ _ c r2 inferInstance (schwartz_slice_right sg sΞ₁ _)
      (fun v hv => ⟨(hS v hv).1, isTorusUnitEquivariant_partialFourier (fun x => isoB (hS v hv).2 x) c _⟩) hc)
  exact E1.trans E2
end VoronoiConjugation
end CyclicBaseChange.E
end
end
section
namespace CyclicBaseChange.E
theorem vTc (sg : SchwartzClosure) : VTc := VoronoiConjugation.vTc sg
theorem vTp (sg : SchwartzClosure) (st : TorusSumAbsolutelyConvergent) : VTp := VoronoiConjugation.vTp sg st
theorem vTi (c : VTc) (p : VTp) : VTi := VoronoiConjugation.vTi c p
theorem wF : TorusSumEqVoronoiSum := VoronoiConjugation.wF
theorem vT1 (fe : FrEx) (wf : TorusSumEqVoronoiSum) (ne : NEx) (sw : SchwartzTwoVariableClosure) : IrreducibleTorusStatement := VoronoiConjugation.vT1 fe wf ne sw
theorem torus_voronoi_implication : TorusVoronoiImplication := VoronoiConjugation.torusVoronoiImplication_holds
end CyclicBaseChange.E
end
