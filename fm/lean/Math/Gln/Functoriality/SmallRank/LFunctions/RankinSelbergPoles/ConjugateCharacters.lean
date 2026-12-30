import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergPoles.SeparationOfVariables
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Main
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
open scoped Classical ComplexOrder ComplexConjugate Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂
open AutomorphicRepresentationsGL.Loc (cp eventually_localComponent_mem_integral₂)
open AutomorphicComparison (Rp GLv)
open SymplecticTransfer (UniT supA IntegralGLSubgroup)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb)
open LocalHarmonicAnalysis.FlathNumberField (jG AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (sA AdelicColumnRadical rG jH)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
theorem map_alternatingSignMatrix {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) : RootExchange₂.gm f (eG A m) = eG B m :=
  Units.ext (Matrix.ext fun i j => by
    rw [RootExchange₂.gm_ap, alternatingSignMatrix_val, alternatingSignMatrix_val, diagonal_apply, diagonal_apply]
    split_ifs <;> simp [dg])
variable (K m) in
def E : G K m := rationalToAdelicGL₄ K _ (eG K m)
theorem E_sq : E K m * E K m = 1 := by rw [E, ← map_mul, eG_mul_self_eq_one, map_one]
theorem jG_E_eq_eG : jG (E K m) = eG (AdeleRingProduct K) m := (LocalHarmonicAnalysis.FlathNumberField.adelicEmbedding_rational_eq_map _).trans (map_alternatingSignMatrix _)
theorem E_snd (u : CP K) : (E K m).1.2 u = eG ℂ m := by rw [RootExchange₂.r2, jG_E_eq_eG, map_alternatingSignMatrix]
theorem component_alternatingSignMatrix (v : AdelicSymplecticBasics.Pl K) : cp v (E K m).2 = eG (AdelicSymplecticBasics.Fv K v) m := by rw [RootExchange₂.cp_snd_eq_map_jG, jG_E_eq_eG, map_alternatingSignMatrix]
variable (K m) in
def eE : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m := rG (eG K m)
theorem eE_inv_eq_self : (eE K m)⁻¹ = eE K m := by rw [eE, ← map_inv, alternatingSignMatrix_inv]
theorem adelicMap_conj_alternatingSign (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : jH (eE K m * u * (eE K m)⁻¹) = eG (AdeleRingProduct K) m * jH u * eG (AdeleRingProduct K) m := by
  have e : jH (eE K m) = eG (AdeleRingProduct K) m := jG_E_eq_eG
  rw [eE_inv_eq_self, map_mul, map_mul, e]
theorem mem_iff_conj_alternatingSign_mem (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : u ∈ AdelicColumnRadical m K 1 ↔ eE K m * u * (eE K m)⁻¹ ∈ AdelicColumnRadical m K 1 := by
  rw [L2.mem_unipotent_iff_unitriangular₂, L2.mem_unipotent_iff_unitriangular₂, adelicMap_conj_alternatingSign]
  refine ⟨conj_uni, fun h => ?_⟩
  have := conj_uni h
  have e : eG (AdeleRingProduct K) m * (eG (AdeleRingProduct K) m * jH u * eG (AdeleRingProduct K) m) * eG (AdeleRingProduct K) m = jH u := by
    calc _ = (eG (AdeleRingProduct K) m * eG (AdeleRingProduct K) m) * jH u * (eG (AdeleRingProduct K) m * eG (AdeleRingProduct K) m) := by simp only [mul_assoc]
      _ = _ := by rw [eG_mul_self_eq_one]; simp
  rwa [e] at this
theorem sA_conj (u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m) : sA (eE K m * u * (eE K m)⁻¹) = -sA u := by
  rw [sA, adelicMap_conj_alternatingSign, superdiagonalSum_conj_alternatingSign]; rfl
theorem WK_inv_rt_E_eq_WK_conj {φ : G K m → ℂ} (hφ : Au φ) {χ : AddChar (AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (g : G K m) :
    PartialWhittakerCoefficient χ⁻¹ 1 (SymplecticTransfer.rt (E K m) φ) g = PartialWhittakerCoefficient χ 1 φ (E K m * g * E K m) := by
  let Φ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → ℂ := res1 (SymplecticTransfer.rt (E K m * g * E K m) φ)
  have hΦ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.Aut Φ := ⟨(hφ.cont.comp ((continuous_subtype_val).mul continuous_const)), fun γ x => by
    show φ (rationalToAdelicGL₄ K _ γ * x.1 * _) = φ (x.1 * _)
    rw [mul_assoc, hφ.inv]⟩
  let f : LocalHarmonicAnalysis.StrongMultiplicityOne₂.GG K m → ℂ := fun v => Φ (v * 1) * conj (χ (sA v))
  have h3 := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := m) 1).integral_conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV 1) (g := eE K m) mem_iff_conj_alternatingSign_mem
    (fun u _ => SymplecticTransfer.conj_mem_iff (AutomorphicRepresentationsGL.mem_Γ1.2 ⟨_, rfl⟩) u) (f := f) fun γ a d u hu => LocalHarmonicAnalysis.StrongMultiplicityOne₂.adelicWhittakerIntegrand_rational_mul hχ hΦ 1 γ a d u hu
  have h4 : PartialWhittakerCoefficient χ 1 φ (E K m * g * E K m) = ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain m K 1, f u.1 ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV m K 1 := WK_eq_Wk_res1_rt χ 1 φ _
  rw [h4, ← h3, PartialWhittakerCoefficient]
  refine integral_congr_ae (.of_forall fun u => ?_)
  show φ (u.1.1 * g * E K m) * conj (χ⁻¹ (sA u.1)) = Φ (eE K m * u.1 * (eE K m)⁻¹ * 1) * conj (χ (sA (eE K m * u.1 * (eE K m)⁻¹)))
  rw [sA_conj, AddChar.inv_apply, mul_one]
  congr 1
  show _ = φ ((eE K m * u.1 * (eE K m)⁻¹).1 * (E K m * g * E K m))
  rw [eE_inv_eq_self]
  show _ = φ (E K m * u.1.1 * E K m * (E K m * g * E K m))
  have e : E K m * u.1.1 * E K m * (E K m * g * E K m) = rationalToAdelicGL₄ K _ (eG K m) * (u.1.1 * g * E K m) := by
    calc _ = E K m * u.1.1 * (E K m * E K m) * g * E K m := by simp only [mul_assoc]
      _ = _ := by rw [E_sq, mul_one]; simp only [E, mul_assoc]
  rw [e, hφ.inv]
def W2 (W : ∀ p : AdelicSymplecticBasics.Pl K, GLv (Fin m) p → ℂ) (p : AdelicSymplecticBasics.Pl K) (g : GLv (Fin m) p) : ℂ :=
  W p (eG _ m * g * eG _ m)
theorem adm_flip {π : Cusp K (Fin m)} {W} (h : Adm false π W) : Adm true π (W2 W) := by
  refine ⟨fun v => ?_, ?_⟩
  · obtain ⟨Λ, hΛ, y, e⟩ := h.1 v
    let ε : GLv (Fin m) v := eG _ m
    have sq : ε * ε = 1 := eG_mul_self_eq_one
    refine ⟨Λ ∘ₗ (π.loc v).π ε, fun u hu z => ?_, (π.loc v).π ε y, ?_⟩
    · have := hΛ (ε * u * ε) (conj_uni hu) ((π.loc v).π ε z)
      have e2 : (π.loc v).π (ε * u * ε) ((π.loc v).π ε z) = (π.loc v).π ε ((π.loc v).π u z) := by
        rw [← Module.End.mul_apply, ← map_mul, mul_assoc, sq, mul_one, map_mul, Module.End.mul_apply]
      rw [e2, superdiagonalSum_conj_alternatingSign] at this
      simp only [LinearMap.comp_apply]
      rw [this]
      simp [ψb, AddChar.inv_apply]
    · funext g
      simp only [W2, e, LinearMap.comp_apply]
      rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  · filter_upwards [h.2, eventually_localComponent_mem_integral₂ (E K m).2] with v ⟨a, b⟩ c
    rw [component_alternatingSignMatrix] at c
    have sq : (eG (AdelicSymplecticBasics.Fv K v) m) * (eG (AdelicSymplecticBasics.Fv K v) m) = 1 := eG_mul_self_eq_one
    refine ⟨by rw [W2, mul_one, sq, a], fun k hk g => ?_⟩
    have : eG (AdelicSymplecticBasics.Fv K v) m * (g * k) * eG (AdelicSymplecticBasics.Fv K v) m =
        (eG (AdelicSymplecticBasics.Fv K v) m * g * eG (AdelicSymplecticBasics.Fv K v) m) * (eG (AdelicSymplecticBasics.Fv K v) m * k * eG (AdelicSymplecticBasics.Fv K v) m) := by
      calc _ = eG (AdelicSymplecticBasics.Fv K v) m * g * 1 * k * eG (AdelicSymplecticBasics.Fv K v) m := by simp only [mul_one, mul_assoc]
        _ = _ := by rw [← sq]; simp only [mul_assoc]
    rw [W2, W2, this, b _ (mul_mem (mul_mem c hk) c)]
theorem flip : Flip := fun K _ _ _ m π W H W' a => by
  obtain ⟨φ, hφ, e⟩ := H (W2 W') (adm_flip a)
  refine ⟨SymplecticTransfer.rt (E K m) φ, L2.smoothCuspidal_rightTranslate hφ _, funext fun g => ?_⟩
  have h1 := WK_inv_rt_E_eq_WK_conj hφ.toAu (L2.ps_χb true) g
  rw [← L2.χb_not] at h1
  refine h1.trans ?_
  rw [e, pW, pW]
  congr 1
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp only [Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, E_snd, eps_eq]
  · refine finprod_congr fun v => ?_
    simp only [Prod.snd_mul, map_mul, component_alternatingSignMatrix, W2]
    congr 1
    have sq : (eG (AdelicSymplecticBasics.Fv K v) m) * (eG (AdelicSymplecticBasics.Fv K v) m) = 1 := eG_mul_self_eq_one
    calc _ = (eG (AdelicSymplecticBasics.Fv K v) m * eG (AdelicSymplecticBasics.Fv K v) m) * cp v g.2 * (eG (AdelicSymplecticBasics.Fv K v) m * eG (AdelicSymplecticBasics.Fv K v) m) := by simp only [mul_assoc]
      _ = _ := by rw [sq]; simp
end RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
open scoped Classical ComplexOrder Matrix.Norms.Operator
open AutomorphicRepresentationsGL ArchimedeanUnfolding₂ A1
open SymplecticTransfer (UniT)
open LocalHarmonicAnalysis.MirabolicRankinSelberg (lR emb)
open Function (update)
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n : ℕ}
theorem embedding_complexPlaceInclusion_scalar (h : 1 ≤ n) (v : CP K) (t : ℂˣ) : em h (jC v (sc t) : G K 1) = jC v (aT h t) := by
  have e : (jC v (sc t) : G K 1) = ((((jC v (sc t) : G K 1).1), 1) : G K 1) := rfl
  rw [e, LocalIntegrandEulerProduct.em_arch]
  refine Prod.ext (Prod.ext (funext fun w => ?_) (funext fun w => ?_)) rfl
  · rw [LocalIntegrandEulerProduct.archimedeanEmbedding_fst]; simp [jC]
  · rw [LocalIntegrandEulerProduct.archimedeanEmbedding_snd]
    by_cases c : w = v
    · subst c; simp [jC, aT]
    · simp [jC, c]
theorem norm_le_norm_lastRow_complexPlace_scalar (v : CP K) (t : ℂˣ) : ‖t.val‖ ≤ ‖inf (lr (jC v (sc t) : G K 1))‖ := by
  have e : (jC v (sc t) : G K 1) = ((((jC v (sc t) : G K 1).1), 1) : G K 1) := rfl
  rw [e, inf_lr 0]
  refine le_trans ?_ (norm_le_pi_norm _ 0)
  refine le_trans ?_ (le_max_right _ _)
  refine le_trans ?_ (norm_le_pi_norm _ v)
  simp [ιinv, mI, jC, sc]
theorem dec : Dec := fun K _ _ _ n h π w W0 v F B hF C hC N => by
  obtain ⟨φ, hφ, e⟩ := B.phi hF
  obtain ⟨U, Uo, Uf⟩ := hφ.lev
  obtain ⟨L, L0, H⟩ := C2.fourierCoefficientMajorant_of_decay A2.decay K 1 n h true U one_pos Uo
  obtain ⟨k, c, hk⟩ := H N
  obtain ⟨B₀, hB⟩ := hφ.bd k
  obtain ⟨D, hD⟩ := hC.exists_bound_of_continuousOn (continuous_placeHeight (K := K) (n := n) v).continuousOn
  have b0 := RightDerivativesBounded.nn hB
  have f1 : ∀ y, F y = PartialWhittakerCoefficient (χb K true) 1 φ (jC v y) := fun y => by
    have := congrFun e (1 * jC v y)
    rw [ev_pt w F W0 (g := 1) rfl y, B.cst, one_mul, mul_one] at this
    exact this.symm
  refine ⟨|c| * (B₀ * (max 1 |D|) ^ k), fun t p hp => ?_⟩
  set ψ : G K n → ℂ := SymplecticTransfer.rt (jC v p) φ with hψ
  have sc' : IsSmoothBoundedCuspidal ψ := (L2.inv K n φ hφ).2.2.1 _
  have fx : Fix U ψ := fun u hu g => by
    show φ (g * (1, u) * jC v p) = φ (g * jC v p)
    rw [← Uf u hu (g * jC v p)]
    congr 1
    simp [mul_assoc, jC]
  have sm : RightDerivativesBounded₂ k (B₀ * (max 1 |D|) ^ k) ψ := sem_rt_mul_pow hφ.sm hB (jC v p) (le_max_left _ _) (by
    have d2 := hD p hp
    have d3 : 1 ≤ DD (K := K) v p := le_max_left _ _
    rw [Real.norm_of_nonneg (by linarith)] at d2
    exact ((le_max_right _ _).trans d2).trans ((le_abs_self _).trans (le_max_right _ _)))
  have m := (hk ψ _ sc' fx sm (jC v (sc t))).2.1
  have e2 : F (aT h.le t * p) = PartialWhittakerCoefficient (χb K true) 1 ψ (em h.le (jC v (sc t) : G K 1)) := by
    rw [f1, embedding_complexPlaceInclusion_scalar, map_mul]
    simp only [PartialWhittakerCoefficient, hψ, SymplecticTransfer.rt, mul_assoc]
  rw [e2]
  refine m.trans ?_
  set s := small2 (jC v (sc t) : G K 1)
  have s0 : 0 ≤ s := C2.small2_nonneg one_pos _
  have s1 : s ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have s2 : s ^ N ≤ 1 := pow_le_one₀ s0 s1
  have y0 : 0 < 1 + ‖t.val‖ := by positivity
  have y1 : (1 + ‖inf (lr (jC v (sc t) : G K 1))‖) ^ (-(N : ℝ)) ≤ (1 + ‖t.val‖) ^ (-(N : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos y0 (by linarith [norm_le_norm_lastRow_complexPlace_scalar v t]) (by simp)
  have y2 : 0 ≤ (1 + ‖inf (lr (jC v (sc t) : G K 1))‖) ^ (-(N : ℝ)) := by positivity
  have b1 : 0 ≤ B₀ * (max 1 |D|) ^ k := by positivity
  calc c * (B₀ * (max 1 |D|) ^ k) * s ^ N * (1 + ‖inf (lr (jC v (sc t) : G K 1))‖) ^ (-(N : ℝ))
      ≤ |c| * (B₀ * (max 1 |D|) ^ k) * 1 * (1 + ‖t.val‖) ^ (-(N : ℝ)) := by
        gcongr
        exact le_abs_self _
    _ = _ := by ring
end RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
end
end
section
noncomputable section
namespace RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
theorem t6 : T6 := ⟨cuspidalTorusAveraging₂, cuspidalMeasureAveraging₂, dec, epsP, flip⟩
end RankinSelbergTheory.PoleAnalysis.ConjugateAdditiveCharacters
end
end
