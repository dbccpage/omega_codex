import Gln.Functoriality.SmallRank.AutomorphicForms.SmoothCuspForms.CuspidalPairing
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.AdditiveEulerProduct
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergUnfolding.ModerateGrowthGL2
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem logAbsDet_eq_zero_of_absDet_eq_one {g : G K n} (hg : ad g = 1) : tG g = 0 := by
  have : abI (adelicDet g) = 1 := hg
  rw [tG, this]; simp
theorem rightTranslate_mem_cusp_of_absDet_eq_one {π : Cusp K (Fin n)} {s : ℂ} (hs : Cen π.1 s) {φ : G K n → ℂ} (hφ : φ ∈ π.1) {g : G K n} (hg : ad g = 1) :
    SymplecticTransfer.rt g φ ∈ π.1 := by
  obtain ⟨-, μ, D, -, -, h⟩ := π.2
  have g1 : g ∈ G1 K (Fin n) := mem_normOneSubgroup.2 hg
  obtain ⟨φ₂, h2, e⟩ := h.1.2.1 ⟨g, g1⟩ (res1 φ) ⟨φ, hφ, rfl⟩
  have : φ₂ = SymplecticTransfer.rt g φ := funext fun x => by
    have e1 : φ₂ (pj x).1 = φ ((pj x).1 * g) := congrFun e (pj x)
    have e2 : (pj (x * g)).1 = (pj x).1 * g := by
      show scA (aI (-tG (x * g))) * (x * g) = scA (aI (-tG x)) * x * g
      rw [logNormDet_mul, logAbsDet_eq_zero_of_absDet_eq_one hg, add_zero, mul_assoc]
    show φ₂ x = φ (x * g)
    rw [hs.eq h2 x, e1, hs.eq hφ (x * g), e2, logNormDet_mul, logAbsDet_eq_zero_of_absDet_eq_one hg, add_zero]
  rw [← this]; exact h2
theorem comp_inverseTranspose_mem_dual {π : Cusp K (Fin n)} {s : ℂ} (hs : Cen π.1 s) {φ : G K n → ℂ} (hφ : φ ∈ π.1) (ha : Au φ) : ti φ ∈ π.dual.1 := by
  rw [Cusp.dual_val]
  exact ⟨SymplecticTransfer.rt (L2.LongWeylElement₂ K n) φ, rightTranslate_mem_cusp_of_absDet_eq_one hs hφ (RankinSelbergTheory.ad_rat _), funext fun x => (L2.ti_eq_apply_starA_mul_Jg ha x).symm⟩
theorem dual_unit {π : Cusp K (Fin n)} (h : π.Unitary) : π.dual.Unitary := by
  obtain ⟨s, s0, hs⟩ := h
  exact ⟨-s, by simp [s0], π.cen_dual hs⟩
theorem comp_inverseTranspose_involutive (φ : G K n → ℂ) : ti (ti φ) = φ := funext fun g => by simp [ti, adelicInvTranspose_adelicInvTranspose]
theorem arch_cont {b : Bool} {φ : G K n → ℂ} (hφ : IsSmoothBoundedCuspidal φ) {w : ArchimedeanGL₃ K n → ℂ} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}
    (e : PartialWhittakerCoefficient (χb K b) 1 φ = pW w W) {a : GF K n} (ha : ∏ᶠ v, W v (cp v a) ≠ 0) :
    Continuous w ∧ ∀ u, IsArchimedeanUnitriangular u → ∀ x, w (u * x) = cb b u * w x := by
  have key : ∀ x, w x = PartialWhittakerCoefficient (χb K b) 1 φ (x, a) / ∏ᶠ v, W v (cp v a) := fun x => by
    rw [e, pW, mul_div_assoc, div_self ha, mul_one]
  refine ⟨?_, fun u hu x => ?_⟩
  · rw [funext key]
    exact ((C2.W_cont (L2.ps_χb b) hφ.cont 1).comp (continuous_id.prodMk continuous_const)).div_const _
  · rw [key, key, ← mul_div_assoc, ← LocalIntegrandEulerProduct.whittakerCoeff_archimedean_unipotent_mul b hφ hu (x, a)]
    congr 2
    exact Prod.ext rfl (one_mul a).symm
def eI (x : ArchimedeanGL₃ K n) : ArchimedeanRowVector K (Fin n) := inf (lr ((x, 1) : G K n))
theorem inf_lr (g : G K n) : inf (lr g) = eI g.1 := by
  funext i
  have hn : 0 < n := Fin.pos i
  show (lr g i).1 = (lr ((g.1, 1) : G K n) i).1
  rw [lr, act, C2.rationalVector_lastBasisVector, C2.eA_vecMul_eq_last_row hn, lr, act, C2.rationalVector_lastBasisVector, C2.eA_vecMul_eq_last_row hn]
  rfl
theorem WK_false_ti_eq_pW {φ : G K n → ℂ} (ha : Au φ) {w : ArchimedeanGL₃ K n → ℂ} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}
    (e : PartialWhittakerCoefficient (χb K true) 1 φ = pW w W) : PartialWhittakerCoefficient (χb K false) 1 (ti φ) = pW (fun x => w (LocalIntegrandEulerProduct.tI x)) (fun v => tilde (W v)) :=
  funext fun g => by
    have := L2.whittakerCoeff_inverseTranspose ha (L2.ps_χb true) g
    rw [← L2.χb_not, Bool.not_true] at this
    rw [this, e, LocalIntegrandEulerProduct.pW_Jg_mul_iT]; rfl
theorem WK_true_ti_eq_pW {φ : G K n → ℂ} (ha : Au φ) {w : ArchimedeanGL₃ K n → ℂ} {W : ∀ v : Pl K, GLv (Fin n) v → ℂ}
    (e : PartialWhittakerCoefficient (χb K false) 1 φ = pW w W) : PartialWhittakerCoefficient (χb K true) 1 (ti φ) = pW (fun x => w (LocalIntegrandEulerProduct.tI x)) (fun v => tilde (W v)) :=
  funext fun g => by
    have := L2.whittakerCoeff_inverseTranspose ha (L2.ps_χb false) g
    rw [← L2.χb_not, Bool.not_false] at this
    rw [this, e, LocalIntegrandEulerProduct.pW_Jg_mul_iT]; rfl
theorem rankinSelberg_eq_integral_partialWhittakerCoefficient {μ : Measure (G K n)} [μ.IsHaarMeasure] {DP DN : Set (G K n)} (hC : Chain) (hn : 0 < n) (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    (hN : IsRationalFundamentalDomain 0 μ DN) {U : Subgroup (GF K n)} {L k₀ : ℕ} {σ C : ℝ} (h : LocalIntegrandEqualRank μ DP U L σ k₀ C) {φ₁ φ₂ : G K n → ℂ}
    (s1 : IsSmoothBoundedCuspidal φ₁) (f1 : Fix U φ₁) {z₁ : ℂ} (z1 : z₁.re = 0) (c1 : ∀ (τ : ℝ) g, φ₁ (scA (aI τ) * g) = Complex.exp (z₁ * τ) * φ₁ g)
    (s2 : IsSmoothBoundedCuspidal φ₂) (f2 : Fix U φ₂) {z₂ : ℂ} (z2 : z₂.re = 0) (c2 : ∀ (τ : ℝ) g, φ₂ (scA (aI τ) * g) = Complex.exp (z₂ * τ) * φ₂ g)
    {Φ : AdelicRowVector K (Fin n) → ℂ} {A : ℝ} (hΦ : Bd L k₀ A Φ) (hΦc : Continuous Φ) (β : Bool) (s : ℂ) (hs : s.re = σ) :
    IntegrableOn (fun g => PartialWhittakerCoefficient (χb K β) 1 φ₁ g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * (Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s)) DN μ ∧
    EqualRankIntegral₂ μ DP φ₁ φ₂ Φ s = ∫ g in DN, PartialWhittakerCoefficient (χb K β) 1 φ₁ g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * (Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s) ∂μ := by
  subst hs
  let w : G K n → ℝ≥0∞ := fun g => ‖Φ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ s.re)
  have wm : Measurable w := ((hΦc.comp C2.lr_cont).enorm.measurable).mul
    ((RankinSelbergTheory.ad_cont.rpow_const fun g => .inl (RankinSelbergTheory.ad_pos g).ne').measurable.ennreal_ofReal)
  have wP' : IsMirabolicRationalInvariant w := fun γ hγ g => by simp only [w, C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
  have wN : IsAdelicUnipotentInvariant w := fun u hu g => by simp only [w, C2.lr_N hn u hu g, C2.ad_N u hu g]
  have ρc : Continuous fun g : G K n => Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s := (hΦc.comp C2.lr_cont).mul (ad_cpow_cont s)
  have ρP : IsMirabolicRationalInvariant fun g : G K n => Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s := fun γ hγ g => by simp only [C2.lr_P hn γ hγ g, C2.ad_P γ hγ g]
  have ρN : IsAdelicUnipotentInvariant fun g : G K n => Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s := fun u hu g => by simp only [C2.lr_N hn u hu g, C2.ad_N u hu g]
  have sq : ∀ g, ‖Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s‖ₑ ^ 2 ≤ w g * w g := fun g => by
    rw [_root_.sq, enorm_mul, ← ofReal_norm (((ad g : ℝ) : ℂ) ^ s), norm_cpow_ad]
  obtain ⟨B₁, hB₁⟩ := s1.bd k₀
  obtain ⟨B₂, hB₂⟩ := s2.bd k₀
  have i1 : ∫⁻ g in DP, ‖φ₁ g‖ₑ ^ 2 * w g ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => ?_)).trans (h.sq s1 f1 hB₁ z1 c1 hΦ))
    simp only [w, mul_assoc]
  have i2 : ∫⁻ g in DP, ‖φ₂ g‖ₑ ^ 2 * w g ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_of_eq (lintegral_congr fun g => ?_)).trans (h.sq s2 f2 hB₂ z2 c2 hΦ))
    simp only [w, mul_assoc]
  obtain ⟨-, hI, heq⟩ := hC K n (χb K β) μ DP DN φ₁ φ₂ w w _ hn (L2.ps_χb β) inferInstance hP hN s1.cont s2.cont
    (EqualRankIntegral.pInv_of_SC s1) (EqualRankIntegral.pInv_of_SC s2) (Or.inl (C2.mirabolicCuspidal_of_cusp (L2.ps_χb β) s1.toCu)) wm wm ρc.measurable wP' wP' ρP wN wN ρN sq i1 i2
  rw [L2.χb_not]
  exact ⟨hI, heq⟩
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem exists_sem_bound_comp_linear {T : ArchimedeanMatrixAlgebra₂ K n → ArchimedeanMatrixAlgebra₂ K n} (hT : ContDiffOn ℝ ∞ T (range rI)) (hm : MapsTo T (range rI) (range rI))
    (h1 : T 1 = 1) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ ψ : G K n → ℂ) (s : G K n → G K n),
      (∀ g, EqOn (lc ψ g) (lc φ (s g) ∘ T) (range rI)) → Sm φ → ∀ B, RightDerivativesBounded₂ k B φ → RightDerivativesBounded₂ k (C * B) ψ := by
  have Uo := L2.isOpen_range_archimedeanMatrix (K := K) (n := n)
  have o1 := L2.one_mem_U (K := K) (n := n)
  let D : ℝ := 1 + ∑ i ∈ Finset.range (k + 1), ‖iteratedFDeriv ℝ i T 1‖
  have D1 : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  refine ⟨k.factorial * D ^ k, by positivity, fun φ ψ s h hφ B hB i hi g => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) 1)
  rw [← iteratedFDerivWithin_of_isOpen i Uo o1, iteratedFDerivWithin_congr (h g) o1 i]
  have := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (N := ∞) (n := i) (C := B) (D := D) (x := 1) (hφ (s g)) hT
    (by exact_mod_cast le_top) Uo.uniqueDiffOn Uo.uniqueDiffOn hm o1 (fun j hj => by
      rw [h1, iteratedFDerivWithin_of_isOpen j Uo o1]; exact hB j (hj.trans hi) _) (fun j j1 hj => by
      rw [iteratedFDerivWithin_of_isOpen j Uo o1]
      have a : ‖iteratedFDeriv ℝ j T 1‖ ≤ D := by
        refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
        exact Finset.single_le_sum (f := fun i => ‖iteratedFDeriv ℝ i T 1‖) (fun _ _ => norm_nonneg _)
          (Finset.mem_range.2 (by omega))
      exact a.trans (le_self_pow₀ D1 (by omega)))
  refine this.trans ?_
  have f1 : (i.factorial : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_le hi
  have f2 : D ^ i ≤ D ^ k := pow_le_pow_right₀ D1 hi
  have : 0 ≤ D ^ i := by positivity
  calc (i.factorial : ℝ) * B * D ^ i ≤ k.factorial * B * D ^ k := by gcongr
    _ = _ := by ring
theorem exists_sem_bound_ti (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (φ : G K n → ℂ) B, Sm φ → RightDerivativesBounded₂ k B φ → RightDerivativesBounded₂ k (C * B) (ti φ) := by
  obtain ⟨C, C0, h⟩ := exists_sem_bound_comp_linear (K := K) (n := n) L2.tau_smooth (by rintro _ ⟨h, rfl⟩; exact ⟨_, (L2.inverseTranspose_archimedeanMatrix h).symm⟩)
    L2.tau_one k
  refine ⟨C, C0, fun φ B hφ hB => h φ (ti φ) iT (fun g => ?_) hφ B hB⟩
  rintro _ ⟨h, rfl⟩
  simp only [Function.comp, L2.inverseTranspose_archimedeanMatrix, L2.localChart_archimedeanMatrix, ti, adelicInvTranspose_mul]
  rw [← L2.iT_inl_eq_inl]
theorem int_ent' {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {H : Y → ℂ → ℂ} (hd : ∀ y, Differentiable ℂ (H y))
    (hm : ∀ s : ℂ, s.re < 0 → Measurable fun y => H y s)
    (hb : ∀ a b : ℝ, ∃ (g : Y → ℝ) (P : ℂ → ℝ), Integrable g ν ∧ (∀ y, 0 ≤ g y) ∧ Continuous P ∧ ∀ y (s : ℂ), a ≤ s.re → s.re ≤ b → ‖H y s‖ ≤ g y * P s) :
    Differentiable ℂ fun s => ∫ y, H y s ∂ν := by
  have m' : ∀ s, Measurable fun y => H y s := fun s => by
    have := meas_ent (H := fun y s => H y (-s)) (fun y => (hd y).comp differentiable_neg)
      (fun s hs => hm (-s) (by simp; linarith)) (-s)
    simpa using this
  exact int_ent hd (fun s _ => m' s) hb
theorem exists_open_subgroup_fix_inverseTranspose {U : Subgroup (GF K n)} (Uo : IsOpen (U : Set (GF K n))) :
    ∃ U' : Subgroup (GF K n), IsOpen (U' : Set (GF K n)) ∧ ∀ φ : G K n → ℂ, Fix U φ → Fix U' (ti φ) := by
  let p : GF K n →* GF K n :=
    { toFun := fun a => (iT ((1, a) : G K n)).2
      map_one' := congrArg Prod.snd (map_one L2.iTE)
      map_mul' := fun a b => by
        rw [← Prod.snd_mul, ← adelicInvTranspose_mul]
        congr 2
        exact Prod.ext (by simp) rfl }
  have pc : Continuous p := continuous_snd.comp (continuous_adelicInvTranspose.comp (continuous_const.prodMk continuous_id))
  refine ⟨U.comap p, Uo.preimage pc, fun φ hU u hu g => ?_⟩
  simp only [ti, adelicInvTranspose_mul]
  rw [L2.iT_inr_eq_inr]
  exact hU _ hu _
theorem tenB_of_dvd {b : (Fin n → FiniteAdeles₄ K) → ℂ} {L M} (h : IsBoundedLatticeSupported b L M) {L' : ℕ} (hd : L ∣ L') : IsBoundedLatticeSupported b L' M := by
  obtain ⟨k, rfl⟩ := hd
  rw [mul_comm]; exact tenB_mul_left h k
theorem bd_dvd {N L' : ℕ} {k C : ℝ} {Φ : AdelicRowVector K (Fin n) → ℂ} (h : Bd N k C Φ) (hd : N ∣ L') : Bd L' k C Φ := by
  obtain ⟨m, rfl⟩ := hd
  exact bd_lev h m
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem killDual (hn : 0 < n) {z : ℂ} {t : ℝ} (ez : z = -(t * Complex.I * nd K (Fin n))) (D₁ : Set (G1 K (Fin n)))
    (μ₁ : Measure (G1 K (Fin n))) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) :
    Kill D₁ μ₁ φ φ' Φ z (fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I))
      (fun s => (s - t * Complex.I) / nd K (Fin n)) (fun s => (s - 1 - t * Complex.I) / nd K (Fin n)) := by
  have : NeZero n := ⟨hn.ne'⟩
  have p := archimedeanDimension_pos (K := K) (ι := Fin n)
  intro s hs
  have e1 : (nd K (Fin n) : ℂ) * (s - 1) + z = nd K (Fin n) * (s - 1 - t * Complex.I) := by rw [ez]; ring
  have e2 : (nd K (Fin n) : ℂ) * s + z = nd K (Fin n) * (s - t * Complex.I) := by rw [ez]; ring
  have n1 : s - 1 - t * Complex.I ≠ 0 := fun c => by
    have := congrArg Complex.re c; simp at this; rcases hs with hs | hs <;> linarith
  have n2 : s - t * Complex.I ≠ 0 := fun c => by
    have := congrArg Complex.re c; simp at this; rcases hs with hs | hs <;> linarith
  have e3 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  simp only [PolarPart₂, e1, e2]
  field_simp
theorem archimedeanAbsDet_antidiagonal : adI ((L2.LongWeylElement₂ K n).1) = 1 := by
  have h := LocalIntegrandEulerProduct.ad_split (L2.LongWeylElement₂ K n)
  rw [L2.LongWeylElement₂, RankinSelbergTheory.ad_rat] at h
  have e : ∀ v, ‖(cp v (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K)).2).val.det‖ = 1 := fun v => by
    have := LocalIntegrandEulerProduct.component_globalAntidiagonal (K := K) (n := n) v
    rw [L2.LongWeylElement₂] at this
    rw [this]; exact SymplecticTransfer.norm_det_K SymplecticTransfer.Jn_mem_integralGL
  simp only [e, finprod_one, mul_one] at h
  exact h.symm
theorem ad_r0 : ad (((L2.LongWeylElement₂ K n).1⁻¹, 1) : G K n) = 1 := by
  have := LocalIntegrandEulerProduct.archimedeanAbsDet_mul ((L2.LongWeylElement₂ K n).1⁻¹) ((L2.LongWeylElement₂ K n).1)
  rw [inv_mul_cancel, LocalIntegrandEulerProduct.archimedeanAbsDet_one, archimedeanAbsDet_antidiagonal, mul_one] at this
  exact this.symm
theorem unitriangular_of_archimedean_unipotent {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) : SymplecticTransfer.UniT (jG ((u, 1) : G K n)) := fun a b l =>
  LocalHarmonicAnalysis.FlathNumberField.adeleRingProduct_ext (fun w => (hu.1 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eR w)]))
    (fun w => (hu.2 w a b l).trans (by simp [one_apply, apply_ite (LocalHarmonicAnalysis.FlathNumberField.eC w)]))
    ((SymplecticTransfer.UniT.one a b l).trans (by simp [one_apply, apply_ite Prod.snd]))
theorem archimedeanLastRow_unipotent_mul {u : ArchimedeanGL₃ K n} (hu : IsArchimedeanUnitriangular u) (x : ArchimedeanGL₃ K n) (hn : 0 < n) : eI (u * x) = eI x := by
  have : ((u * x, 1) : G K n) = (u, 1) * (x, 1) := by simp
  rw [eI, eI, this, C2.lr_N hn _ (unitriangular_of_archimedean_unipotent hu)]
theorem continuous_archimedeanLastRow : Continuous (eI : ArchimedeanGL₃ K n → ArchimedeanRowVector K (Fin n)) :=
  inf_cont.comp (C2.lr_cont.comp (continuous_id.prodMk continuous_const))
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one continuous_archimedeanAbsDet₂ norm_archimedeanCharacter archimedeanCharacter_true_mul_false cpow_cont archimedeanAbsDet_unipotent_mul tI archimedeanDualInvolution_one continuous_archimedeanDualInvolution tI_mul₂ star_archimedean_unipotent cb_false_starA_eq_cb_true)
theorem dualEq (hKE : KirillovKernelEqualRank) (hF : FacEx) (hD : Decay) (hC : Chain) (hE : Euler) : DualEq := by
  have hJE := D.je hD
  have hJL := D.jl hD
  intro K _ _ n π π' hn hu hu'
  have : NeZero n := ⟨hn.ne'⟩
  have p := archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨hl, hs, w, wc, w1, wN, wF⟩ := hF K n π true hn hu
  obtain ⟨hl', hs', w', wc', w1', wN', wF'⟩ := hF K n π' false hn hu'
  let μ : Measure (G K n) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨DP, hDP⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 (n - 1)
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K n μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K n).1
  obtain ⟨c, c0, hEc⟩ := LocalIntegrandEulerProduct.euler_ex hE hμ hDN hν
  obtain ⟨-, μ₁, D₁, hμ₁, hD₁, -⟩ := π.2
  set r₀ : ArchimedeanGL₃ K n := ((L2.LongWeylElement₂ K n).1)⁻¹ with hr₀
  let w₀ : ArchimedeanGL₃ K n → ℂ := fun x => w (x * r₀)
  let w₀' : ArchimedeanGL₃ K n → ℂ := fun x => w' (x * r₀)
  let wt : ArchimedeanGL₃ K n → ℂ := fun x => w₀ (tI x)
  let wt' : ArchimedeanGL₃ K n → ℂ := fun x => w₀' (tI x)
  have wt1 : wt 1 = 1 := by simp only [wt, w₀, archimedeanDualInvolution_one, hr₀, mul_inv_cancel, w1]
  have wt1' : wt' 1 = 1 := by simp only [wt', w₀', archimedeanDualInvolution_one, hr₀, mul_inv_cancel, w1']
  have w0c' : Continuous w₀' := wc'.comp (continuous_id.mul continuous_const)
  have wtc' : Continuous wt' := w0c'.comp continuous_archimedeanDualInvolution
  have w0N' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, w₀' (u * x) = cb false u * w₀' x := fun u hu x => by
    simp only [w₀', mul_assoc]; exact wN' u hu _
  have wtN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, wt' (u * x) = cb true u * wt' x := fun u hu x => by
    simp only [wt', tI_mul₂]; rw [w0N' _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
  have Uo : IsOpen {h : ArchimedeanGL₃ K n | 1 / 2 < (wt' h).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp wtc')).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1) ⟨by simp [wt1']; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, T, a, fc, f1, fN, fs, Tg, a0, ac, as, Tw, Tb⟩ := hKE K n false hn Ω (mem_interior_iff_mem_nhds.1 h1)
  have fN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖ := fun u hu x => by rw [fN u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have fw : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * wt' (u * x) = f x * wt' x := fun u hu x => by
    rw [fN u hu, wtN' u hu]; linear_combination (f x * wt' x) * archimedeanCharacter_true_mul_false u
  obtain ⟨𝓖, h𝓖⟩ := D.exists_continuous_rightInverse_FI (K := K) (ι := Fin n)
  have cS0 := D.cS_ne (K := K) n
  obtain ⟨dP, dPne⟩ := LocalIntegrandEulerProduct.dualPsi L1.sec hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc wtc' f1 fN' fw fs
    (β := 1) (Kc := (D.cS K n)⁻¹) one_ne_zero (inv_ne_zero cS0) (fun x hx => by simpa using (hΩU hx).1.le) 0
  let wy : ArchimedeanRowVector K (Fin n) → ArchimedeanGL₃ K n → ℂ := fun y x => T 0 y wt (tI x)
  let Ψ : ℂ → ℂ := fun s => c * ∫ y, (∫ x, wy y x * w₀' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s ∂ν) ∂μI K (Fin n)
  refine ⟨Ψ, fun s => c * ∫ x, f x * (D.cS K n)⁻¹ * wt' x * ((adI x : ℝ) : ℂ) ^ (s - 0) ∂ν, dP.const_mul _, fun z => ?_,
    fun π₁ π₁' u₁ u₁' i₁ i₁' => ?_⟩
  · obtain ⟨s, hs0⟩ := dPne
    have := congrFun z s
    simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at this
    exact this.elim c0.ne' hs0
  obtain ⟨z₁, z1, hz₁⟩ := id u₁
  obtain ⟨z₂, z2, hz₂⟩ := id u₁'
  set t : ℝ := -(z₁ + z₂).im / nd K (Fin n) with ht
  have ez : z₁ + z₂ = -(t * Complex.I * nd K (Fin n)) := by
    have e3 : (nd K (Fin n) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
    apply Complex.ext
    · simp [z1, z2]
    · simp only [ht, Complex.add_im, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_re]
      field_simp
      ring
  refine ⟨t, fun W W' Φ hW hW' hΦ => ?_⟩
  obtain ⟨hl₁, -⟩ := hF K n π₁ true hn u₁
  obtain ⟨hl₁', -⟩ := hF K n π₁' false hn u₁'
  obtain ⟨φ₁, m₁, s₁, e₁⟩ := wF π₁ u₁ i₁ W hW
  obtain ⟨φ₁', m₁', s₁', e₁'⟩ := wF' π₁' u₁' i₁' W' hW'
  have s₀ : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁) := (L2.inv K n φ₁ s₁).2.2.1 _
  have s₀' : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁') := (L2.inv K n φ₁' s₁').2.2.1 _
  have m₀ : SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁ ∈ π₁.1 := rightTranslate_mem_cusp_of_absDet_eq_one hz₁ m₁ ad_r0
  have m₀' : SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁' ∈ π₁'.1 := rightTranslate_mem_cusp_of_absDet_eq_one hz₂ m₁' ad_r0
  have e₀ : PartialWhittakerCoefficient (χb K true) 1 (SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁) = pW w₀ W := LocalIntegrandEulerProduct.partialWhittakerCoefficient_archimedean_translate e₁ r₀
  have e₀' : PartialWhittakerCoefficient (χb K false) 1 (SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁') = pW w₀' W' := LocalIntegrandEulerProduct.partialWhittakerCoefficient_archimedean_translate e₁' r₀
  set φ₀ := SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁ with hφ₀
  set φ₀' := SymplecticTransfer.rt ((r₀, 1) : G K n) φ₁' with hφ₀'
  have sψ : IsSmoothBoundedCuspidal (ti φ₀) := (L2.inv K n φ₀ s₀).1
  have mψ : ti φ₀ ∈ π₁.dual.1 := comp_inverseTranspose_mem_dual hz₁ m₀ s₀.toAu
  have eψ : PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) = pW wt (fun v => tilde (W v)) := WK_false_ti_eq_pW s₀.toAu e₀
  have sχ : IsSmoothBoundedCuspidal (ti φ₀') := (L2.inv K n φ₀' s₀').1
  have eχ : PartialWhittakerCoefficient (χb K true) 1 (ti φ₀') = pW wt' (fun v => tilde (W' v)) := WK_true_ti_eq_pW s₀'.toAu e₀'
  have mχ : ti φ₀' ∈ π₁'.dual.1 := comp_inverseTranspose_mem_dual hz₂ m₀' s₀'.toAu
  have cenχ : ∀ (τ : ℝ) g, ti φ₀' (scA (aI τ) * g) = Complex.exp (-z₂ * τ) * ti φ₀' g := π₁'.cen_dual hz₂ _ mχ
  have sD : ∀ y, IsSmoothBoundedCuspidal (lift (T 0 y) (ti φ₀)) := fun y => (Tg 0 y).sc _ sψ
  have mD : ∀ y, lift (T 0 y) (ti φ₀) ∈ π₁.dual.1 := fun y => (Tg 0 y).mem π₁.dual (dual_unit u₁) _ mψ sψ
  have eD : ∀ y, PartialWhittakerCoefficient (χb K false) 1 (lift (T 0 y) (ti φ₀)) = pW (T 0 y wt) (fun v => tilde (W v)) := fun y => by
    rw [(Tg 0 y).wk _ _ _ (L2.ps_χb false) sψ, eψ, LocalIntegrandEulerProduct.lift_pureTensor (Tg 0 y).hom]
  have sy : ∀ y, IsSmoothBoundedCuspidal (ti (lift (T 0 y) (ti φ₀))) := fun y => (L2.inv K n _ (sD y)).1
  have my : ∀ y, ti (lift (T 0 y) (ti φ₀)) ∈ π₁.1 := fun y => by
    have := comp_inverseTranspose_mem_dual (π₁.cen_dual hz₁) (mD y) (sD y).toAu
    rwa [Cusp.dual_dual] at this
  have ey : ∀ y, PartialWhittakerCoefficient (χb K true) 1 (ti (lift (T 0 y) (ti φ₀))) = pW (wy y) W := fun y => by
    rw [WK_true_ti_eq_pW (sD y).toAu (eD y)]; simp only [LocalIntegrandEulerProduct.tilde_tilde]; rfl
  have finiteSchwartzBruhat_prod₂ : D.FiniteSchwartzBruhat (PhF Φ) := (D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨Lb, Mb, Lb0, hb⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂
  obtain ⟨Lb', Mb', Lb0', hb'⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂.ft
  obtain ⟨Lt, Lt0, hten⟩ := D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  have hL : 0 < Lt * Lb * Lb' := by positivity
  have hbL : IsBoundedLatticeSupported (PhF Φ) (Lt * Lb * Lb') Mb := tenB_of_dvd hb ⟨Lt * Lb', by ring⟩
  have hbL' : IsBoundedLatticeSupported (Ff (PhF Φ)) (Lt * Lb * Lb') Mb' := tenB_of_dvd hb' ⟨Lt * Lb, by ring⟩
  obtain ⟨Uψ, Uoψ, Ufψ⟩ := sψ.lev
  obtain ⟨Uψ', Uoψ', hUψ'⟩ := exists_open_subgroup_fix_inverseTranspose Uoψ
  obtain ⟨U₀', Uo₀', Uf₀'⟩ := s₀'.lev
  obtain ⟨Uχ, Uoχ, Ufχ⟩ := sχ.lev
  have hUd : IsOpen ((Uψ' ⊓ U₀' : Subgroup (GF K n)) : Set (GF K n)) := by rw [Subgroup.coe_inf]; exact Uoψ'.inter Uo₀'
  have hUu : IsOpen ((Uψ ⊓ Uχ : Subgroup (GF K n)) : Set (GF K n)) := by rw [Subgroup.coe_inf]; exact Uoψ.inter Uoχ
  have fy : ∀ y, Fix (Uψ' ⊓ U₀') (ti (lift (T 0 y) (ti φ₀))) := fun y => fix_mono (hUψ' _ (LocalIntegrandEulerProduct.fix_lift Ufψ)) inf_le_left
  have f0' : Fix (Uψ' ⊓ U₀') φ₀' := fix_mono Uf₀' inf_le_right
  have fχ : Fix (Uψ ⊓ Uχ) (ti φ₀') := fix_mono Ufχ inf_le_right
  have kd : Ker (Uψ ⊓ Uχ) (fun y => lift (T 0 y) (ti φ₀)) (fun y x => a y x) (-z₁) :=
    ker_of Tg (fun t φ h => (Tw t φ h).1) Tb ac as (dual_unit u₁) sψ mψ (fix_mono Ufψ inf_le_left) (π₁.cen_dual hz₁)
      (by simp [z1]) 0
  have FTy : ∀ y, FT (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) = pureTensor₃ (a y) (Ff (PhF Φ)) := fun y => by rw [D.fourier_pure_tensor, h𝓖]
  have bdt : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a' : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) B, D.SchwartzSeminormsBounded m B a' →
      Bd (Lt * Lb * Lb') k (C * B) (pureTensor₃ a' (PhF Φ)) ∧ Bd (Lt * Lb * Lb') k (C * B) (FT (pureTensor₃ a' (PhF Φ))) := fun k => by
    obtain ⟨m, C, C0, h⟩ := hten k
    exact ⟨m, C, C0, fun a' B hB => ⟨bd_dvd (h a' B hB).1 ⟨Lb * Lb', by ring⟩, bd_dvd (h a' B hB).2 ⟨Lb * Lb', by ring⟩⟩⟩
  have cen₀' : ∀ (τ : ℝ) g, φ₀' (scA (aI τ) * g) = Complex.exp (z₂ * τ) * φ₀' g := hz₂ _ m₀'
  have cy : ∀ y (τ : ℝ) g, ti (lift (T 0 y) (ti φ₀)) (scA (aI τ) * g) =
      Complex.exp (z₁ * τ) * ti (lift (T 0 y) (ti φ₀)) g := fun y => hz₁ _ (my y)
  have dat : ∀ y, Dat (Uψ' ⊓ U₀') (Lt * Lb * Lb') (ti (lift (T 0 y) (ti φ₀))) φ₀' (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) (z₁ + z₂) :=
    fun y => ⟨sy y, fy y, s₀', D.sb_of_schwartzBruhat_tensor _ finiteSchwartzBruhat_prod₂, fun k => by
      obtain ⟨m, C, C0, h⟩ := bdt k
      obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m (𝓖 (a y))
      exact ⟨C * B, h _ _ hB⟩, by simp [z1, z2], fun τ g => by rw [cy, cen₀', add_mul, Complex.exp_add]; ring⟩
  have hc : ∀ x y, ∃ c k C, JEc μ DP μ₁ D₁ (Uψ' ⊓ U₀') (Lt * Lb * Lb') x y c k C := fun x y =>
    exists_entireFamily_constants hJE μ DP μ₁ D₁ _ _ x y hn hμ hDP hμ₁ hD₁ hUd hL
  have Hex := fun y => H_ex (Q := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I))
    (A₁ := fun s => (s - t * Complex.I) / nd K (Fin n)) (A₀ := fun s => (s - 1 - t * Complex.I) / nd K (Fin n))
    (by fun_prop) (by fun_prop) (by fun_prop) hc (dat y) (killDual hn ez _ _ _ _ _)
  choose H Hd H1 H2 Hb using Hex
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
  have yi : Integrable (fun y : ArchimedeanRowVector K (Fin n) => (1 + ‖y‖) ^ (-(r : ℝ))) (μI K (Fin n)) := y_int r (by omega)
  set Q : ℂ → ℂ := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I) with hQ
  have Pc : Continuous fun s => ‖Q s‖ + ‖(s - t * Complex.I) / nd K (Fin n)‖ + ‖(s - 1 - t * Complex.I) / nd K (Fin n)‖ := by
    fun_prop
  refine ⟨fun s => ∫ y, H y s ∂μI K (Fin n), 1, ?_, fun s hs1 => ⟨fun a' ha' => ?_, ?_⟩⟩
  · refine int_ent' Hd (fun s hs => ?_) fun a b => ?_
    · have e : (fun y => H y s) = fun y => Q s * EqualRankIntegral₂ μ DP (lift (T 0 y) (ti φ₀)) (ti φ₀') (pureTensor₃ (a y) (Ff (PhF Φ))) (1 - s) :=
        funext fun y => by rw [H2 y s hs, comp_inverseTranspose_involutive, FTy]
      rw [e]
      exact (measurable_parametric_setIntegral (kd.continuous_parametric_rankinSelberg_integrand hbL' sχ.cont (1 - s))).const_mul _
    · obtain ⟨c', k, C, hJ⟩ := hc a b
      obtain ⟨m, C₂, C₂0, h2⟩ := bdt k
      obtain ⟨m', C₄, C₄0, h4⟩ := D.schwartzSeminormsBounded_continuousLinearMap 𝓖 m
      obtain ⟨C₃, N₃, h3⟩ := exists_seminorm_polynomial_bound as m'
      obtain ⟨C₅, C₅0, h5⟩ := exists_sem_bound_ti (K := K) (n := n) k
      obtain ⟨k', N, C₁, h1⟩ := Tb k (N₃ + r)
      obtain ⟨B₀, hB₀⟩ := sψ.bd k'
      obtain ⟨B', hB'⟩ := s₀'.bd 0
      refine ⟨fun y => |C * (C₅ * (C₁ * B₀)) * B' * (C₂ * (C₄ * C₃))| * (1 + ‖y‖) ^ (-(r : ℝ)),
        fun s => ‖Q s‖ + ‖(s - t * Complex.I) / nd K (Fin n)‖ + ‖(s - 1 - t * Complex.I) / nd K (Fin n)‖,
        yi.const_mul _, fun y => by positivity, Pc, fun y s ha hb => ?_⟩
      have hsem := h5 _ _ (sD y).sm (h1 0 y (ti φ₀) B₀ sψ hB₀)
      have hbd := h2 _ _ (h4 _ _ (h3 y))
      have hH := Hb y a b c' k C hJ _ B' _ hsem hB' hbd.1 hbd.2 s ha hb
      refine hH.trans ?_
      have ey : (1 + ‖y‖) ^ (-((N₃ + r : ℕ) : ℝ)) * (1 + ‖y‖) ^ N₃ = (1 + ‖y‖) ^ (-(r : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
      have P0 : 0 ≤ ‖Q s‖ + ‖(s - t * Complex.I) / nd K (Fin n)‖ + ‖(s - 1 - t * Complex.I) / nd K (Fin n)‖ := by positivity
      have e : C * (C₅ * (C₁ * (1 + |(0 : ℝ)|) ^ N * (1 + ‖y‖) ^ (-((N₃ + r : ℕ) : ℝ)) * B₀)) * B' *
          (C₂ * (C₄ * (C₃ * (1 + ‖y‖) ^ N₃))) *
          (‖Q s‖ + ‖(s - t * Complex.I) / nd K (Fin n)‖ + ‖(s - 1 - t * Complex.I) / nd K (Fin n)‖) =
          (C * (C₅ * (C₁ * B₀)) * B' * (C₂ * (C₄ * C₃))) * (1 + ‖y‖) ^ (-(r : ℝ)) *
          (‖Q s‖ + ‖(s - t * Complex.I) / nd K (Fin n)‖ + ‖(s - 1 - t * Complex.I) / nd K (Fin n)‖) := by
        rw [← ey]; simp only [abs_zero, add_zero, one_pow, mul_one]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (rp y) _).le) P0
  · obtain ⟨k₀, C₀, hJLc⟩ := auxiliary_statement_holds₂ hJL (μ := μ) (DP := DP) (U := Uψ' ⊓ U₀') (L := Lt * Lb * Lb') hn hμ hDP hUd hL hs1
    obtain ⟨m, C₂, C₂0, h2⟩ := bdt k₀
    have Dl := le_adm hn hl₁ hl₁' hW hW' hΦ
    have perY : ∀ y, EqualRankIntegral₂ μ DP (ti (lift (T 0 y) (ti φ₀))) φ₀' (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) s =
        c * (∫ x, wy y x * w₀' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s ∂ν) * a' := fun y => by
      obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m (𝓖 (a y))
      have hΦc : Continuous (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) := ((𝓖 (a y)).continuous.comp inf_cont).mul (hb.cont.comp fin_cont)
      obtain ⟨hi, he⟩ := rankinSelberg_eq_integral_partialWhittakerCoefficient hC hn hDP hDN hJLc (sy y) (fy y) z1 (cy y) s₀' f0' z2 cen₀' (h2 _ _ hB).1 hΦc true s rfl
      have key : ∀ g, PartialWhittakerCoefficient (χb K true) 1 (ti (lift (T 0 y) (ti φ₀))) g * PartialWhittakerCoefficient (χb K !true) 1 φ₀' g *
          (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ) (lr g) * ((ad g : ℝ) : ℂ) ^ s) =
          pW (fun x => wy y x * w₀' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s) (LocalRankinSelbergIntegrand W W' Φ s) g := fun g => by
        rw [← Dl.global_integrand_eq_pureTensor_equalRank (wy y) w₀' (fun x => (𝓖 (a y)) (eI x)) s g, ey, Bool.not_true, e₀']
        simp only [pW, pureTensor₃, inf_lr]
      rw [he, setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key g]
      refine Dl.euler' hEc s (fun hv => ?_) (by simpa only [← funext key] using hi) a' ha'
      have hW0 : ∀ v, W v ≠ 0 := fun v z => hv v (by funext g; simp [LocalRankinSelbergIntegrand, z])
      obtain ⟨a₁, ha₁⟩ := LocalIntegrandEulerProduct.ex_pt hW.2 hW0
      obtain ⟨wc₁, wN₁⟩ := arch_cont (sy y) (ey y) ha₁
      refine ⟨((wc₁.mul w0c').mul ((𝓖 (a y)).continuous.comp continuous_archimedeanLastRow)).mul (cpow_cont _), fun u hu x => ?_⟩
      rw [wN₁ u hu, w0N' u hu, archimedeanLastRow_unipotent_mul hu x hn, archimedeanAbsDet_unipotent_mul hu]
      linear_combination (wy y x * w₀' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s) * archimedeanCharacter_true_mul_false u
    have E : ∀ y, H y s = ((s - 1 - t * Complex.I) * (s - t * Complex.I) * c * a') *
        (∫ x, wy y x * w₀' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s ∂ν) := fun y => by
      rw [H1 y s hs1, perY y]; ring
    show ∫ y, H y s ∂μI K (Fin n) = _
    rw [integral_congr_ae (.of_forall E), integral_const_mul]
    simp only [Ψ]
    ring
  · obtain ⟨k₀, C₀, hJLc⟩ := auxiliary_statement_holds₂ hJL (μ := μ) (DP := DP) (U := Uψ ⊓ Uχ) (L := Lt * Lb * Lb') hn hμ hDP hUu hL hs1
    obtain ⟨-, hI, heq⟩ := kd.kernel_unfolding_whittaker_integral hC hn hDP hDN hbL' hJLc sχ fχ (by simp [z2]) cenχ false s rfl
    have hatΦ := D.admΦ_hat hΦ
    have h1W : ∀ v, W v ∈ Wh (π₁.loc v) (psi v) := fun v => by simpa [ψb] using hW.1 v
    have h2W : ∀ v, W' v ∈ Wh (π₁'.loc v) (psi v)⁻¹ := fun v => by simpa [ψb] using hW'.1 v
    have Dl' : EulerProductLocalData (fun v => (psi v)⁻¹) (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) :=
      ⟨hn, fun v => LocalIntegrandEulerProduct.tilde_cont ((LocalIntegrandEulerProduct.GW_psi_of_generic_true (hl₁ v).1 (hl₁ v).2.2).cont (h1W v)),
        fun v => LocalIntegrandEulerProduct.tilde_cont ((LocalIntegrandEulerProduct.GW_psi_inv_of_generic_false (hl₁' v).1 (hl₁' v).2.2).cont (h2W v)),
        fun v => (hatΦ.1 v).1.continuous,
        fun v u hu g => LocalIntegrandEulerProduct.tilde_N (ψ := (psi v)⁻¹) (fun u hu g => by rw [inv_inv]; exact whittaker_unipotent_mul₅ (h1W v) hu g) u hu g,
        fun v u hu g => by rw [inv_inv]; exact LocalIntegrandEulerProduct.tilde_N (ψ := psi v) (fun u hu g => whittaker_unipotent_mul₅ (h2W v) hu g) u hu g,
        LocalIntegrandEulerProduct.aeS_tilde hW.2, LocalIntegrandEulerProduct.aeS_tilde hW'.2, hatΦ.2⟩
    have key : ∀ g, PartialWhittakerCoefficient (χb K false) 1 (AK' (fun y => lift (T 0 y) (ti φ₀)) fun y x => a y x) g * PartialWhittakerCoefficient (χb K !false) 1 (ti φ₀') g *
        ρE (Ff (PhF Φ)) s g = pW (fun x => f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
          (LocalRankinSelbergIntegrand (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) s) g := fun g => by
      rw [← Dl'.global_integrand_eq_pureTensor_equalRank f wt' (fun _ => (D.cS K n)⁻¹) s g]
      have e1 : PartialWhittakerCoefficient (χb K false) 1 (AK' (fun y => lift (T 0 y) (ti φ₀)) fun y x => a y x) g =
          f g.1 * ((adI g.1 : ℝ) : ℂ) ^ (-(((0 : ℝ) : ℂ) * Complex.I)) * PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) (1, g.2) := (Tw 0 (ti φ₀) sψ).2 g.1 g.2
      have ffe : Ff (PhF Φ) (fin (lr g)) = (D.cS K n)⁻¹ * PhF (fun v => hat (psi v) (Φ v)) (fin (lr g)) := by
        have := D.prod_localFourier_eq_finiteAdelicFourierTransform hΦ (fin (lr g))
        rw [show D.pf (fun v => hat (psi v) (Φ v)) = PhF (fun v => hat (psi v) (Φ v)) from rfl,
          show D.pf Φ = PhF Φ from rfl] at this
        rw [this, ← mul_assoc, inv_mul_cancel₀ cS0, one_mul]
      rw [e1, eψ, Bool.not_false, eχ]
      simp only [ρE, pW, ffe, wt1, one_mul, Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]
    have hI' : IntegrableOn (pW (fun x => f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
        (LocalRankinSelbergIntegrand (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) s)) DN μ := by
      simpa only [← funext key] using hI
    obtain ⟨a₀, ha₀, e₀⟩ := Dl'.euler hEc s (f := fun x => f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
      (fun _ => ⟨((fc.mul wtc').mul continuous_const).mul (cpow_cont _), fun u hu x => by
        simp only [archimedeanAbsDet_unipotent_mul hu]; linear_combination ((D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s) * fw u hu x⟩) hI'
      (fun z => by
        have := congrFun z 1
        simp [f1, wt1', archimedeanAbsDet_one, cS0] at this)
    refine ⟨a₀, ha₀, ?_⟩
    have E : ∀ y, H y (1 - s) = ((1 - s - 1 - t * Complex.I) * (1 - s - t * Complex.I)) *
        EqualRankIntegral₂ μ DP (lift (T 0 y) (ti φ₀)) (ti φ₀') (pureTensor₃ (a y) (Ff (PhF Φ))) s := fun y => by
      rw [H2 y (1 - s) (by simp; linarith), comp_inverseTranspose_involutive, FTy, sub_sub_cancel]
    show ∫ y, H y (1 - s) ∂μI K (Fin n) = _
    rw [integral_congr_ae (.of_forall E), integral_const_mul, heq,
      setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key g, e₀]
    have I2 : ∫ x, f x * wt' x * (D.cS K n)⁻¹ * ((adI x : ℝ) : ℂ) ^ s ∂ν =
        ∫ x, f x * (D.cS K n)⁻¹ * wt' x * ((adI x : ℝ) : ℂ) ^ (s - 0) ∂ν :=
      integral_congr_ae (.of_forall fun x => by simp only [sub_zero]; ring)
    rw [I2]
    ring
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
def EqualRankIntegralModerateGrowth : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁
  (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ) (r : ℕ), 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → μ₁.IsHaarMeasure →
  SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁ → IsOpen (U : Set (GF K n)) → 0 < L → ∃ (c : ℝ) (k : ℕ) (C : ℝ), 0 < c ∧
  ∀ φ φ' B B' Φ A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → Au φ' → HasModerateGrowth₃ r B' φ' → RapidDecayWithFourier Φ → Bd L k A Φ → Bd L k A (FT Φ) → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖E s‖ ≤ C * B * B' * A) ∧
      let R := c * ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁
      ‖R‖ ≤ C * B * B' ∧ ∀ s : ℂ,
      (1 < s.re → IntegrableOn (fun g => φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Φ s =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z))) ∧
      (s.re < 0 → EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s) =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)))
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
theorem max_inv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : max x⁻¹ y⁻¹ = (min x y)⁻¹ := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left ((inv_le_inv₀ hy hx).2 h)]
  · rw [min_eq_right h, max_eq_right ((inv_le_inv₀ hx hy).2 h)]
theorem norm_le_of_MG_of_ad_eq_one {φ' : G K n → ℂ} {r : ℕ} {B' : ℝ} (h : HasModerateGrowth₃ r B' φ') {g : G K n} (hg : ad g = 1) :
    ‖φ' g‖ ≤ B' * (min 1 (min (dd g) (dd' g)))⁻¹ ^ r := by
  have := h g
  rw [hg, inv_one, max_self, max_eq_left ((le_max_left 1 _))] at this
  refine this.trans (le_of_eq ?_)
  have d0 : 0 < dd g := normalizedMinimalVector_pos g
  have d0' : 0 < dd' g := dd'_pos g
  rw [max_inv d0 d0', ← inv_one, max_inv one_pos (lt_min d0 d0'), inv_one]
theorem small_mul_moderateGrowth {φ φ' : G K n → ℂ} {M B' r₁ : ℝ} {N r : ℕ} (h : ∀ g, ‖φ g‖ ≤ M * (min 1 (min (dd g) (dd' g))) ^ N)
    (h' : HasModerateGrowth₃ r B' φ') (r0 : 0 ≤ r₁) (rN : r₁ ≤ (N - r : ℕ)) (hr : r ≤ N) : IsSmallAgainstPowers (fun g => φ g * φ' g) r₁ (M * B') := fun g hg => by
  have m0 : 0 < min 1 (min (dd g) (dd' g)) := lt_min one_pos (lt_min (normalizedMinimalVector_pos g) (dd'_pos g))
  have M0 : 0 ≤ M := by
    have := (norm_nonneg _).trans (h g)
    exact nonneg_of_mul_nonneg_left this (pow_pos m0 N)
  have e : ‖φ g * φ' g‖ ≤ M * B' * (min 1 (min (dd g) (dd' g))) ^ (N - r) := by
    rw [norm_mul]
    have q := norm_le_of_MG_of_ad_eq_one h' hg
    have B0 : 0 ≤ B' := by
      have := (norm_nonneg _).trans q
      exact nonneg_of_mul_nonneg_left this (pow_pos (inv_pos.2 m0) r)
    calc ‖φ g‖ * ‖φ' g‖ ≤ (M * (min 1 (min (dd g) (dd' g))) ^ N) * (B' * (min 1 (min (dd g) (dd' g)))⁻¹ ^ r) :=
          mul_le_mul (h g) q (norm_nonneg _) (by positivity)
      _ = M * B' * ((min 1 (min (dd g) (dd' g))) ^ N * (min 1 (min (dd g) (dd' g)))⁻¹ ^ r) := by ring
      _ = _ := by
        congr 1
        rw [show N = (N - r) + r by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ m0.ne', one_pow, mul_one,
          Nat.add_sub_cancel]
  refine ⟨dec_mul (norm_nonneg _) m0 (min_le_left _ _) ((min_le_right _ _).trans ((min_le_left _ _).trans_eq ?_)) e r0 rN,
    dec_mul (norm_nonneg _) m0 (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_)) e r0 rN⟩
  · rw [dd, pj_eq_self_of_ad_eq_one hg]
  · rw [dd', dd, pj_eq_self_of_ad_eq_one (by rw [absDet_adelicInvTranspose, hg, inv_one])]
omit [NeZero n] in
set_option synthInstance.maxHeartbeats 200000 in
theorem equalRankIntegralModerateGrowth_of_decay (hd : Decay) : EqualRankIntegralModerateGrowth := by
  intro K _ _ n μ DP μ₁ D₁ U L x y rg hn hμ hP hμ₁ hD₁ hU hL
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨c, c0, hc⟩ := split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ hD₁
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ hμ₁ hD₁).1
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  obtain ⟨k0, hk0⟩ := exists_nat_ge (nd K (Fin n) * (|x| + |y| + 1) + 1)
  obtain ⟨kd, Cd, hCd⟩ := hd K n U (k0 + rg) hn hU
  have t0 := zero_le_cT (K := K) (ι := Fin n) k0
  refine ⟨c, max k0 kd, c * μ₁.real D₁ * (2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) * |Cd| + |Cd| + 1), by positivity,
    fun φ φ' B B' Φ A z hφ hf hB hφ' hB' hΦ b1 b2 hz ha => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_of_seminormBound hB 1)
  have B0' : 0 ≤ B' := by
    have q := (norm_nonneg _).trans (hB' 1)
    exact nonneg_of_mul_nonneg_left q (pow_pos (lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _))) rg)
  have A0 := b1.nonneg
  let F := fun g => φ g * φ' g
  have Fc : Continuous F := hφ.cont.mul hφ'.cont
  have Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g := fun γ g => by simp only [F, hφ.inv, hφ'.inv]
  have Fb : ∀ r ≥ (0 : ℝ), ∃ M, IsSmallAgainstPowers F r M := fun r r0 => by
    obtain ⟨k, C, h⟩ := hd K n U (⌈r⌉₊ + rg) hn hU
    obtain ⟨B, hB⟩ := hφ.bd k
    exact ⟨_, small_mul_moderateGrowth (h φ B hφ hf hB) hB' r0 (by rw [Nat.add_sub_cancel]; exact Nat.le_ceil r) (by omega)⟩
  let P := fun (s : ℂ) (g : G1 K (Fin n)) => F g.1 * (Ep Φ (nd K (Fin n) * s + z) g.1 +
    Ep (FT Φ) (nd K (Fin n) - (nd K (Fin n) * s + z)) (iT g.1))
  obtain ⟨N, hN, hb⟩ := hΦ.bd
  have loc : ∀ s : ℂ, Continuous (P s) ∧ ∃ b, ∀ s' ∈ Metric.ball s 1, ∀ g, ‖P s' g‖ ≤ b := fun s => by
    set r := nd K (Fin n) * (|s.re| + 2) + 1 with hr
    obtain ⟨C, e1, e2⟩ := hb r
    have a := abs_nonneg s.re; have a1 := le_abs_self s.re; have a2 := neg_abs_le s.re
    have r1 : nd K (Fin n) < r := by nlinarith
    obtain ⟨M, hM⟩ := Fb r (by linarith)
    refine ⟨(Fc.comp continuous_subtype_val).mul ((continuous_thetaMellinPositivePart (.const hΦ.1.1 e1 hN) r1 continuous_subtype_val continuous_const
      fun _ => ?_).add (continuous_thetaMellinPositivePart (.const hΦ.2.1 e2 hN) r1 (continuous_adelicInvTranspose.comp continuous_subtype_val) continuous_const fun _ => ?_)),
      _, fun s' hs g => gb hN r1 e1 e2 hM ?_ ?_ g⟩
    · simp [hz]; nlinarith
    · simp [hz]; nlinarith
    all_goals
      have := abs_lt.1 ((Complex.abs_re_le_norm (s' - s)).trans_lt (mem_ball_iff_norm.1 hs))
      simp [hz] at this ⊢; nlinarith
  have Pi : ∀ s, IntegrableOn (P s) D₁ μ₁ := fun s => let ⟨a, b, e⟩ := loc s
    Integrable.of_bound a.aestronglyMeasurable b (.of_forall (e s (Metric.mem_ball_self one_pos)))
  have Fn : ∀ g : G1 K (Fin n), ‖F g.1‖ ≤ Cd * B * B' := fun g => by
    have e := (small_mul_moderateGrowth (hCd φ B hφ hf (rightDerivativesBounded_mono hB (le_max_right _ _))) hB' le_rfl (by positivity) (by omega) g.1 (mem_normOneSubgroup.1 g.2)).1
    rw [neg_zero, Real.rpow_zero, mul_one] at e
    exact e
  have FI : IntegrableOn (fun g : G1 K (Fin n) => F g.1) D₁ μ₁ :=
    Integrable.of_bound (Fc.comp continuous_subtype_val).aestronglyMeasurable _ (.of_forall fun g => Fn g)
  have key : ∀ s : ℂ, (c : ℂ) * ∫ g in D₁, F g.1 * E0c Φ (nd K (Fin n) * s + z) g.1 ∂μ₁ = c * ∫ g in D₁, P s g ∂μ₁ +
      (c * ∫ g in D₁, F g.1 ∂μ₁) * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)) := fun s => by
    rw [mul_assoc, ← mul_add, ← integral_mul_const, ← integral_add (Pi s) (FI.mul_const _)]
    congr 1; refine integral_congr_ae (.of_forall fun g => ?_)
    simp only [E0c, P, tG_eq_zero_of_mem_G1, normOneProj_coe, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [show (nd K (Fin n) : ℂ) * s + z - nd K (Fin n) = nd K (Fin n) * (s - 1) + z by ring]; ring
  have nb : ∀ (f : G1 K (Fin n) → ℂ) (b : ℝ), (∀ g, ‖f g‖ ≤ b) → ‖(c : ℂ) * ∫ g in D₁, f g ∂μ₁‖ ≤ c * μ₁.real D₁ * b := fun f b h => by
    rw [norm_mul, mul_assoc, mul_comm _ b, Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (norm_setIntegral_le_of_norm_le_const fin fun g _ => h g) c.coe_nonneg
  have m0 : 0 ≤ (c : ℝ) * μ₁.real D₁ := by positivity
  refine ⟨fun s => c * ∫ g in D₁, P s g ∂μ₁, Differentiable.const_mul (differentiableOn_univ.1 (holo_int isOpen_univ
    (fun g => Differentiable.differentiableOn ?_) (fun s _ => (loc s).1.aestronglyMeasurable) fun s _ => ?_)) _,
    fun s h1 h2 => ?_, (nb _ _ fun g => Fn g).trans ?_, fun s => ⟨fun hs => ?_, fun hs => ?_⟩⟩
  · exact (((hΦ.1.differentiable_thetaMellinPositivePart _).comp (by fun_prop)).add ((hΦ.2.differentiable_thetaMellinPositivePart _).comp (by fun_prop))).const_mul _
  · obtain ⟨-, b, e⟩ := loc s
    exact ⟨_, integrable_const b, _, Metric.ball_mem_nhds s one_pos, .of_forall fun g s' hs => e s' hs g⟩
  · have a := abs_nonneg x; have a := abs_nonneg y; have a1 := le_abs_self y; have a2 := neg_abs_le x
    have k1 : (k0 : ℝ) ≤ (max k0 kd : ℕ) := Nat.cast_le.2 (le_max_left _ _)
    refine (nb _ _ (gb hL (by nlinarith) (b1.mono' k1) (b2.mono' k1) (small_mul_moderateGrowth (hCd φ B hφ hf (rightDerivativesBounded_mono hB (le_max_right _ _)))
      hB' k0.cast_nonneg (by rw [Nat.add_sub_cancel]) (by omega)) (by simp [hz]; nlinarith) (by simp [hz]; nlinarith))).trans ?_
    rw [show ∀ a b : ℝ, a * b * B * B' * A = a * (b * (B * B' * A)) by intros; ring]
    refine mul_le_mul_of_nonneg_left ?_ m0
    have t1 : 0 ≤ 2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) := by positivity
    have : 0 ≤ B * B' * A := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Cd) (mul_nonneg t1 this), mul_nonneg (abs_nonneg Cd) this, this]
  · have t1 : 0 ≤ 2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) * |Cd| := by positivity
    have : 0 ≤ B * B' := by positivity
    rw [show (c : ℝ) * μ₁.real D₁ * (Cd * B * B') = c * μ₁.real D₁ * (Cd * (B * B')) by ring,
      show (c : ℝ) * μ₁.real D₁ * (2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) * |Cd| + |Cd| + 1) * B * B' =
        c * μ₁.real D₁ * ((2 * cT K (Fin n) k0 * L ^ (k0 : ℝ) * |Cd| + |Cd| + 1) * (B * B')) by ring]
    refine mul_le_mul_of_nonneg_left ?_ m0
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self Cd) this]
  · have := main hD hc fin hP Fc Fi hz ha Fb hΦ hs
    exact ⟨this.1, this.2.trans (key s)⟩
  · have := (main hD hc fin hP (F := fun g => F (iT g)) (Fc.comp continuous_adelicInvTranspose) (fun γ g => by simp only [adelicInvTranspose_mul, iT_ratG, Fi])
      (z := -z) (s := 1 - s) (by simp [hz]) (fun τ g => by
        simp only [adelicInvTranspose_mul, iT_scA_eq_scA_inv, ← aI_neg_eq_inv]; rw [show F _ = _ from ha _ _]; simp [F])
      (fun r r0 => (Fb r r0).imp fun _ h => h.ti) hΦ.ft (by simp; linarith)).2
    refine this.trans (Eq.trans ?_ (key s))
    rw [← integral_comp_invTranspose μ₁ hD₁ (fun g => F g * E0c Φ (nd K (Fin n) * s + z) g) fun γ g => by simp only [Fi, thetaMellinContinuation_rationalGL_mul]]
    congr 1; refine integral_congr_ae (.of_forall fun g => ?_)
    beta_reduce
    rw [thetaMellinContinuation_functional_equation hΦ.inv, adelicInvTranspose_adelicInvTranspose, absDet_adelicInvTranspose, show ad g.1 = 1 from mem_normOneSubgroup.1 g.2]
    congr 1; simp only [inv_one, Complex.ofReal_one, one_mul]; congr 1; ring
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem hX_aI_smul (τ : ℝ) (x : AdelicRowVector K (Fin n)) : GlobalIntegralRelations.hX (ideleToAdele (aI τ : IdeleGroup₃ K) • x) = Real.exp τ * GlobalIntegralRelations.hX x := by
  rw [← smul_eq_mul (Real.exp τ), GlobalIntegralRelations.hX, GlobalIntegralRelations.hX, ← Real.sInf_smul_of_nonneg (Real.exp_pos _).le]
  congr 1; ext r
  have e : ∀ t : IdeleGroup₃ K, ideleToAdele t • ideleToAdele (aI τ : IdeleGroup₃ K) • x = ideleToAdele (aI τ : IdeleGroup₃ K) • (ideleToAdele t • x) := fun t => by
    rw [smul_smul, smul_smul, mul_comm]
  simp only [GlobalIntegralRelations.hS, e, lev_a, inf_a, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mem_smul_set, mem_setOf_eq]
  exact ⟨fun ⟨t, a, b, d⟩ => ⟨_, ⟨t, a, b, rfl⟩, d.symm⟩, fun ⟨_, ⟨t, a, b, rfl⟩, d⟩ => ⟨t, a, b, d.symm⟩⟩
theorem hh_scA_aI_mul (τ : ℝ) (g : G K 2) : GlobalIntegralRelations.hh (scA (aI τ) * g) = GlobalIntegralRelations.hh g := by
  simp only [GlobalIntegralRelations.hh, GlobalIntegralRelations.hH, lr, act_sc_mul, hX_aI_smul, logNormDet_mul, tG_scA_aI]
  rw [neg_add, Real.exp_add]
  have := Real.exp_pos τ
  rw [Real.exp_neg τ]; field_simp
theorem Tw_a (M : ℕ) (τ : ℝ) (g : G K 2) : GlobalIntegralRelations.Tw M (scA (aI τ) * g) = GlobalIntegralRelations.Tw M g := by simp only [GlobalIntegralRelations.Tw, hh_scA_aI_mul]
theorem unfoldL [NeZero n] {μ : Measure (G K n)} [μ.IsHaarMeasure] {μ₁ : Measure (G1 K (Fin n))} [μ₁.IsHaarMeasure] {D₁ DP}
    {c : NNReal} (hD : IsRationalFundamentalDomain n μ (pj ⁻¹' D₁)) (hc : μ.restrict (pj ⁻¹' D₁) = c • ((μ₁.restrict D₁).prod volume).map spl)
    (fin : μ₁ D₁ < ∞) (hP : IsRationalFundamentalDomain (n - 1) μ DP) {F : G K n → ℂ} (Fm : Measurable F) (Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) {s : ℂ}
    (Fa : ∀ (τ : ℝ) g, F (scA (aI τ) * g) = F g)
    {Φ : AdelicRowVector K (Fin n) → ℂ} {N k C} (Φm : Measurable Φ) (hN : 0 < N) (hC : Bd N k C Φ) (k1 : nd K (Fin n) < k)
    {h : ℝ → ℝ} (hi : Integrable h) (hh : ∀ (g : G1 K (Fin n)) (τ : ℝ), ‖F g.1‖ * Real.exp (nd K (Fin n) * s.re * τ) *
      ∑' ξ : {ξ : Fin n → K // ξ ≠ 0}, ‖Φ (act (rv ξ.1) (scA (aI τ) * g.1))‖ ≤ h τ) :
    ∫⁻ g in DP, ‖F g * (Φ (lr g) * (ad g : ℂ) ^ s)‖ₑ ∂μ ≤ ENNReal.ofReal (c * μ₁.real D₁ * ∫ τ, ‖h τ‖) := by
  have : IsFiniteMeasure (μ₁.restrict D₁) := ⟨by simpa using fin⟩
  set w := nd K (Fin n) * s with hw
  have wr : w.re = nd K (Fin n) * s.re := by simp [hw]
  rw [← wr] at hh
  have ev : ∀ (ξ : {ξ : Fin n → K // ξ ≠ 0}) (p : G1 K (Fin n) × ℝ), F (rep ξ * spl p) * (Φ (lr (rep ξ * spl p)) *
      (ad (rep ξ * spl p) : ℂ) ^ s) = F p.1.1 * Complex.exp (w * p.2) * Φ (act (rv ξ.1) (scA (aI p.2) * p.1.1)) := fun ξ p => by
    rw [lr_rep, rep, Fi, ad_mul, ad_rat, one_mul]
    show F (scA _ * _) * (Φ (act _ (scA _ * _)) * (ad (scA _ * _) : ℂ) ^ s) = _
    rw [Fa, ad_mul, show ad p.1.1 = 1 from mem_normOneSubgroup.1 p.1.2, mul_one, ad_a, Complex.ofReal_exp, Complex.cpow_def_of_ne_zero
      (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), hw]
    push_cast; rw [mul_right_comm _ (p.2 : ℂ) s]; ring
  have fm : Measurable fun g : G K n => F g * (Φ (lr g) * (ad g : ℂ) ^ s) :=
    Fm.mul ((Φm.comp (act_cont continuous_const continuous_id).measurable).mul ((continuous_abI_cpow s).comp continuous_adelicDet).measurable)
  have sm := fun g => (hC.th hN k1 g).1
  have hI := hi.comp_snd (μ₁.restrict D₁)
  have L : ∫⁻ z in pj ⁻¹' D₁, ∑' ξ, ‖F (rep ξ * z) * (Φ (lr (rep ξ * z)) * (ad (rep ξ * z) : ℂ) ^ s)‖ₑ ∂μ ≤
      ENNReal.ofReal (c * μ₁.real D₁ * ∫ τ, ‖h τ‖) := by
    rw [hc, lintegral_smul_measure, spl.measurableEmbedding.lintegral_map, mul_assoc, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul measureReal_nonneg, ofReal_measureReal fin.ne,
      ofReal_integral_norm_eq_lintegral_enorm hi]
    refine mul_le_mul_right (le_trans (lintegral_mono (g := fun p => ‖h p.2‖ₑ) fun p => ?_) (le_of_eq ?_)) _
    · simp only [ev, ← ofReal_norm, norm_mul]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ((sm _).mul_left _), tsum_mul_left, Complex.norm_exp]
      exact ENNReal.ofReal_le_ofReal (le_trans (by simpa using hh p.1 p.2) (le_abs_self _))
    · rw [lintegral_prod _ hI.1.enorm]; simp [mul_comm]
  have U := RankinSelbergTheory.D.integral_fundamentalDomain_eq_integral_tsum hD hP ΓR_le reps fm (by
    rintro _ ⟨γ, a, rfl⟩ g
    rw [Fi, lr_rat, lastBasisVector_vecMul_eq_iff_mem_mirabolic.2 a, ad_mul, ad_rat, one_mul]; rfl) (L.trans_lt ENNReal.ofReal_lt_top)
  exact U.1.trans_le L
theorem small_normSq_mul_weight [NeZero n] {φ : G K n → ℂ} {X : G K n → ℝ} {Mφ KX r : ℝ} {N M : ℕ}
    (h : ∀ g, ‖φ g‖ ≤ Mφ * (min 1 (min (dd g) (dd' g))) ^ N) (X0 : ∀ g, 0 ≤ X g)
    (hX : ∀ g, ad g = 1 → X g ≤ KX * (min 1 (min (dd g) (dd' g)))⁻¹ ^ M) (r0 : 0 ≤ r) (rN : r ≤ (2 * N - M : ℕ)) (hM : M ≤ 2 * N) :
    IsSmallAgainstPowers (fun g => ((‖φ g‖ ^ 2 * X g : ℝ) : ℂ)) r (Mφ ^ 2 * KX) := fun g hg => by
  have m0 : 0 < min 1 (min (dd g) (dd' g)) := lt_min one_pos (lt_min (normalizedMinimalVector_pos g) (dd'_pos g))
  set m := min 1 (min (dd g) (dd' g)) with hm
  have Mφ0 : 0 ≤ Mφ := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h g)) (pow_pos m0 N)
  have KX0 : 0 ≤ KX := nonneg_of_mul_nonneg_left ((X0 g).trans (hX g hg)) (pow_pos (inv_pos.2 m0) M)
  have e : ‖((‖φ g‖ ^ 2 * X g : ℝ) : ℂ)‖ ≤ Mφ ^ 2 * KX * m ^ (2 * N - M) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (X0 g))]
    have q1 : ‖φ g‖ ^ 2 ≤ (Mφ * m ^ N) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h g) 2
    have q2 := hX g hg
    calc ‖φ g‖ ^ 2 * X g ≤ (Mφ * m ^ N) ^ 2 * (KX * m⁻¹ ^ M) := mul_le_mul q1 q2 (X0 g) (by positivity)
      _ = Mφ ^ 2 * KX * (m ^ (2 * N) * m⁻¹ ^ M) := by ring
      _ = _ := by
        congr 1
        rw [show 2 * N = (2 * N - M) + M by omega, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ m0.ne', one_pow, mul_one,
          Nat.add_sub_cancel]
  refine ⟨dec_mul (norm_nonneg _) m0 (min_le_left _ _) ((min_le_right _ _).trans ((min_le_left _ _).trans_eq ?_)) e r0 rN,
    dec_mul (norm_nonneg _) m0 (min_le_left _ _) ((min_le_right _ _).trans ((min_le_right _ _).trans_eq ?_)) e r0 rN⟩
  · rw [dd, pj_eq_self_of_ad_eq_one hg]
  · rw [dd', dd, pj_eq_self_of_ad_eq_one (by rw [absDet_adelicInvTranspose, hg, inv_one])]
theorem jlW [NeZero n] (hd : Decay) {μ : Measure (G K n)} [μ.IsHaarMeasure] {DP : Set (G K n)} (hP : IsRationalFundamentalDomain (n - 1) μ DP)
    {U : Subgroup (GF K n)} (hU : IsOpen (U : Set (GF K n))) {L : ℕ} (hL : 0 < L) {p : ℝ} (hp : 1 < p) (M : ℕ) :
    ∃ (k : ℕ) (C : ℝ), ∀ (φ : G K n → ℂ) (B : ℝ) (X : G K n → ℝ) (KX : ℝ) (Ψ : AdelicRowVector K (Fin n) → ℂ) (A : ℝ) (z : ℂ),
      IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → z.re = 0 → (∀ (τ : ℝ) g, φ (scA (aI τ) * g) = Complex.exp (z * τ) * φ g) →
      Measurable X → (∀ g, 0 ≤ X g) → (∀ γ g, X (rationalToAdelicGL₄ K _ γ * g) = X g) → (∀ (τ : ℝ) g, X (scA (aI τ) * g) = X g) → 0 ≤ KX →
      (∀ g, ad g = 1 → X g ≤ KX * (min 1 (min (dd g) (dd' g)))⁻¹ ^ M) → Bd L k A Ψ →
      ∫⁻ g in DP, ‖φ g‖ₑ ^ 2 * ENNReal.ofReal (X g) * ‖Ψ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ p) ∂μ ≤
        ENNReal.ofReal (C * B ^ 2 * KX * A) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let μ₁ : Measure (G1 K (Fin n)) := Measure.haar
  obtain ⟨D₁, -, hD₁⟩ := L2.exists_fd (Γ1 K (Fin n))
  obtain ⟨c, c0, hc⟩ := split μ μ₁
  obtain ⟨hD, hc⟩ := hc D₁ (hD₁ μ₁)
  have fin := (LocalHarmonicAnalysis.reductionTheoryStatement_numberField K n μ₁ D₁ inferInstance (hD₁ μ₁)).1
  have n0 := archimedeanDimension_pos (K := K) (ι := Fin n)
  have pε : 0 < nd K (Fin n) * (p - 1) / 2 := by have := sub_pos.2 hp; positivity
  set ε := nd K (Fin n) * (p - 1) / 2 with hε
  obtain ⟨k0, hk0⟩ := exists_nat_ge (nd K (Fin n) * |p| + ε + (nd K (Fin n) + ε))
  obtain ⟨kd, Cd, hCd⟩ := hd K n U (k0 + M) hn hU
  set T := cT K (Fin n) (nd K (Fin n) + ε) * L ^ (nd K (Fin n) + ε) + cT K (Fin n) k0 * L ^ (k0 : ℝ) with hT
  refine ⟨max k0 kd, c * μ₁.real D₁ * (|T| * Cd ^ 2 * ∫ τ : ℝ, Real.exp (-ε * |τ|)),
    fun φ B X KX Ψ A z hφ hf hB hz ha Xm X0 Xi Xa KX0 hX b1 => ?_⟩
  have B0 : 0 ≤ B := (norm_nonneg _).trans (norm_le_of_seminormBound hB 1)
  have A0 := b1.nonneg
  have ap := abs_nonneg p; have ap1 := le_abs_self p
  have b1 := b1.mono' (Nat.cast_le.2 (le_max_left k0 kd))
  have b : Bd L k0 A fun x : AdelicRowVector K (Fin n) => ((A * wt L k0 x : ℝ) : ℂ) := RankinSelbergTheory.bd_of A0 fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg A0 (wt_nonneg _ _ _))]
  have dφ := hCd φ B hφ hf (rightDerivativesBounded_mono hB (le_max_right _ _))
  have sm := fun (r : ℝ) (r0 : 0 ≤ r) (rN : r ≤ ((2 * (k0 + M) - M : ℕ) : ℝ)) => small_normSq_mul_weight dφ X0 hX r0 rN (by omega)
  have k2 : ((2 * (k0 + M) - M : ℕ) : ℝ) = 2 * k0 + M := by
    rw [show 2 * (k0 + M) - M = 2 * k0 + M by omega]; push_cast; ring
  let F : G K n → ℂ := fun g => ((‖φ g‖ ^ 2 * X g : ℝ) : ℂ)
  have Fm : Measurable F := Complex.measurable_ofReal.comp ((hφ.cont.norm.measurable.pow_const 2).mul Xm)
  have Fi : ∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g := fun γ g => by simp only [F, hφ.inv, Xi]
  have Fa : ∀ (τ : ℝ) g, F (scA (aI τ) * g) = F g := fun τ g => by
    simp only [F, ha, Xa, norm_mul, Complex.norm_exp]
    congr 2
    simp [hz]
  have := unfoldL hD hc fin hP Fm Fi (s := p) Fa (Complex.measurable_ofReal.comp (measurable_const.mul
    (wt_cont L k0).measurable)) hL b (by nlinarith) ((exp_abs_int pε).const_mul _)
    (theta_sum_le_exp_decay hL b (lt_add_of_pos_right _ pε) pε (by simp; nlinarith) (by simp; nlinarith) (sm _ (by positivity) (by rw [k2]; nlinarith))
      (sm _ k0.cast_nonneg (by rw [k2]; nlinarith)))
  refine (lintegral_mono fun g => ?_).trans (this.trans (le_of_eq (congrArg _ ?_)))
  · show _ ≤ ‖F g * (((A * wt L k0 (lr g) : ℝ) : ℂ) * (ad g : ℂ) ^ (p : ℂ))‖ₑ
    rw [enorm_mul (F g), enorm_mul (_ : ℂ) (_ ^ _), ← mul_assoc, ← ofReal_norm ((ad g : ℂ) ^ _),
      Complex.norm_cpow_eq_rpow_re_of_pos (ad_pos g), Complex.ofReal_re, ← ofReal_norm (Ψ _), ← ofReal_norm ((_ : ℝ) : ℂ)]
    rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (X0 g)), ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h : ‖Ψ (lr g)‖ₑ ≤ ‖((A * wt L k0 (lr g) : ℝ) : ℂ)‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((b1.le _).trans (by rw [Complex.norm_real]; exact le_abs_self _))
    rw [ofReal_norm (φ g)]
    exact mul_le_mul_left (mul_le_mul_right h _) _
  · simp only [norm_mul, integral_const_mul, Real.norm_eq_abs, Real.abs_exp, abs_of_nonneg A0, abs_of_nonneg KX0,
      ← hT, mul_pow, abs_pow, sq_abs]
    ring
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RankinSelbergTheory
namespace EqualRankIntegral
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ModerateGrowthStripBound (μ : Measure (G K n)) (DP : Set (G K n)) (μ₁ : Measure (G1 K (Fin n))) (D₁ : Set (G1 K (Fin n))) (U : Subgroup (GF K n)) (L : ℕ) (x y c : ℝ) (k : ℕ) (C : ℝ) (r : ℕ) : Prop :=
  0 < c ∧ ∀ φ φ' B B' Φ A (z : ℂ), IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → Au φ' → HasModerateGrowth₃ r B' φ' → RapidDecayWithFourier Φ → Bd L k A Φ → Bd L k A (FT Φ) → z.re = 0 →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)) →
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ (∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖E s‖ ≤ C * B * B' * A) ∧
      let R := c * ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁
      ‖R‖ ≤ C * B * B' ∧ ∀ s : ℂ,
      (1 < s.re → IntegrableOn (fun g => φ g * φ' g * (Φ (lr g) * (ad g : ℂ) ^ s)) DP μ ∧ EqualRankIntegral₂ μ DP φ φ' Φ s =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z))) ∧
      (s.re < 0 → EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s) =
        E s + R * (FT Φ 0 / (nd K (Fin n) * (s - 1) + z) - Φ 0 / (nd K (Fin n) * s + z)))
theorem exists_moderateGrowthStripBound (h : EqualRankIntegralModerateGrowth) (μ : Measure (G K n)) DP (μ₁ : Measure (G1 K (Fin n))) D₁ (U : Subgroup (GF K n)) (L : ℕ) (x y : ℝ)
    (r : ℕ) (hn : 0 < n) (hμ : μ.IsHaarMeasure) (hP : IsRationalFundamentalDomain (n - 1) μ DP) (hμ₁ : μ₁.IsHaarMeasure) (hD : SymplecticTransfer.IsSubgroupFundamentalDomain (Γ1 K (Fin n)) D₁ μ₁)
    (hU : IsOpen (U : Set (GF K n))) (hL : 0 < L) : ∃ c k C, ModerateGrowthStripBound μ DP μ₁ D₁ U L x y c k C r :=
  (h K n μ DP μ₁ D₁ U L x y r hn hμ hP hμ₁ hD hU hL).imp fun c => Exists.imp fun k => Exists.imp fun C h => h
section one
variable {μ : Measure (G K n)} {DP} {μ₁ : Measure (G1 K (Fin n))} {D₁} {U : Subgroup (GF K n)} {L : ℕ}
  {φ φ' : G K n → ℂ} {Φ : AdelicRowVector K (Fin n) → ℂ} {z : ℂ} {Q A₁ A₀ : ℂ → ℂ}
structure ModerateGrowthDatum (U : Subgroup (GF K n)) (L : ℕ) (r : ℕ) (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (z : ℂ) : Prop where
  sc : IsSmoothBoundedCuspidal φ
  fix : Fix U φ
  au' : Au φ'
  mg : ∃ B', HasModerateGrowth₃ r B' φ'
  sb : RapidDecayWithFourier Φ
  bd : ∀ k : ℕ, ∃ A, Bd L k A Φ ∧ Bd L k A (FT Φ)
  z0 : z.re = 0
  cen : ∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = Complex.exp (z * τ) * (φ g * φ' g)
theorem exists_strip_bound_of_moderateGrowth (hq : Differentiable ℂ Q) (h1 : Differentiable ℂ A₁) (h0 : Differentiable ℂ A₀)
    {r : ℕ} (hc : ∀ x y, ∃ c k C, ModerateGrowthStripBound μ DP μ₁ D₁ U L x y c k C r) (d : ModerateGrowthDatum U L r φ φ' Φ z) (hk : Kill D₁ μ₁ φ φ' Φ z Q A₁ A₀) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ s : ℂ, 1 < s.re → H s = Q s * EqualRankIntegral₂ μ DP φ φ' Φ s) ∧
      (∀ s : ℂ, s.re < 0 → H s = Q s * EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s)) ∧
      ∀ x y c k C, ModerateGrowthStripBound μ DP μ₁ D₁ U L x y c k C r → ∀ B B' A, RightDerivativesBounded₂ k B φ → HasModerateGrowth₃ r B' φ' → Bd L k A Φ → Bd L k A (FT Φ) →
        ∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖H s‖ ≤ C * B * B' * A * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖) := by
  set pr : ℂ := ∫ g in D₁, φ g.1 * φ' g.1 ∂μ₁ with hpr
  have main : ∀ x y c k C, ModerateGrowthStripBound μ DP μ₁ D₁ U L x y c k C r → ∀ B B' A, RightDerivativesBounded₂ k B φ → HasModerateGrowth₃ r B' φ' → Bd L k A Φ → Bd L k A (FT Φ) →
      ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ s : ℂ, 1 < s.re → H s = Q s * EqualRankIntegral₂ μ DP φ φ' Φ s) ∧
      (∀ s : ℂ, s.re < 0 → H s = Q s * EqualRankIntegral₂ μ DP (ti φ) (ti φ') (FT Φ) (1 - s)) ∧
      ∀ s : ℂ, x ≤ s.re → s.re ≤ y → ‖H s‖ ≤ C * B * B' * A * (‖Q s‖ + ‖A₁ s‖ + ‖A₀ s‖) := by
    intro x y c k C h B B' A hB hB' hA hA'
    obtain ⟨E, Ed, Eb, Rb, Es⟩ := h.2 φ φ' B B' Φ A z d.sc d.fix hB d.au' hB' d.sb hA hA' d.z0 d.cen
    have e : ∀ s : ℂ, (1 < s.re ∨ s.re < 0) → Q s * (E s + (c * pr) * PolarPart₂ Φ z s) =
        Q s * E s + (c * pr) * (FT Φ 0 * A₁ s - Φ 0 * A₀ s) := fun s hs => by
      have := hk s hs
      rw [← hpr] at this
      rw [mul_add, mul_assoc (c : ℂ) pr, mul_left_comm (Q s), this, mul_assoc (c : ℂ) pr]
    refine ⟨fun s => Q s * E s + (c * pr) * (FT Φ 0 * A₁ s - Φ 0 * A₀ s), (hq.mul Ed).add
      (((h1.const_mul _).sub (h0.const_mul _)).const_mul _), fun s hs => ?_, fun s hs => ?_, fun s a b => ?_⟩
    · rw [(Es s).1 hs |>.2]; exact (e s (.inl hs)).symm
    · rw [(Es s).2 hs]; exact (e s (.inr hs)).symm
    · have hA0 : 0 ≤ A := (norm_nonneg _).trans (bd0 hA)
      have b1 := Eb s a b
      have b2 : ‖(c * pr : ℂ)‖ ≤ C * B * B' := Rb
      have b3 := bd0 hA
      have b4 := bd0 hA'
      have hCB : 0 ≤ C * B * B' := (norm_nonneg _).trans b2
      calc _ ≤ ‖Q s‖ * ‖E s‖ + ‖(c * pr : ℂ)‖ * (‖FT Φ 0‖ * ‖A₁ s‖ + ‖Φ 0‖ * ‖A₀ s‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul]
            gcongr
            refine (norm_sub_le _ _).trans ?_
            rw [norm_mul, norm_mul]
        _ ≤ ‖Q s‖ * (C * B * B' * A) + C * B * B' * (A * ‖A₁ s‖ + A * ‖A₀ s‖) := by gcongr
        _ = _ := by ring
  obtain ⟨c, k, C, hC⟩ := hc 0 1
  obtain ⟨B, hB⟩ := d.sc.bd k
  obtain ⟨B', hB'⟩ := d.mg
  obtain ⟨A, hA, hA'⟩ := d.bd k
  obtain ⟨H, Hd, H1, H2, -⟩ := main 0 1 c k C hC B B' A hB hB' hA hA'
  refine ⟨H, Hd, H1, H2, fun x y c k C h B B' A hB hB' hA hA' s a b => ?_⟩
  obtain ⟨H', Hd', H1', -, Hb⟩ := main x y c k C h B B' A hB hB' hA hA'
  have : H = H' := by
    refine (Hd.differentiableOn.analyticOnNhd isOpen_univ).eq_of_eventuallyEq (Hd'.differentiableOn.analyticOnNhd isOpen_univ) (z₀ := 2) ?_
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (show (2 : ℂ) ∈ {s : ℂ | 1 < s.re} by simp)] with s hs
    rw [H1 s hs, H1' s hs]
  rw [this]; exact Hb s a b
end one
def tw (φ' : G K n → ℂ) (ρ : ℝ) (g : G K n) : ℂ := φ' g * ((ad g : ℝ) : ℂ) ^ (-(ρ : ℂ))
theorem ad_cpow_mul (a b : G K n) (w : ℂ) : ((ad (a * b) : ℝ) : ℂ) ^ w = ((ad a : ℝ) : ℂ) ^ w * ((ad b : ℝ) : ℂ) ^ w := by
  rw [RankinSelbergTheory.ad_mul, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (RankinSelbergTheory.ad_pos a).le (RankinSelbergTheory.ad_pos b).le]
theorem isBoundedAutomorphic_twist {φ' : G K n → ℂ} (h : Au φ') (ρ : ℝ) : Au (tw φ' ρ) :=
  ⟨h.cont.mul ((Complex.continuous_ofReal.comp RankinSelbergTheory.ad_cont).cpow continuous_const fun g => Or.inl (by simpa using RankinSelbergTheory.ad_pos g)),
    fun γ g => by simp only [tw, h.inv, C2.ad_G]⟩
theorem tw_cen [NeZero n] {φ' : G K n → ℂ} {z : ℂ} (h : ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) (ρ : ℝ) :
    ∀ (τ : ℝ) g, tw φ' ρ (scA (aI τ) * g) = Complex.exp ((z - nd K (Fin n) * ρ) * τ) * tw φ' ρ g := fun τ g => by
  simp only [tw, h, ad_cpow_mul, ad_a, Complex.ofReal_exp]
  rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]),
    show (z - (nd K (Fin n) : ℂ) * ρ) * τ = z * τ + ((nd K (Fin n) * τ : ℝ) : ℂ) * (-(ρ : ℂ)) by push_cast; ring, Complex.exp_add]
  ring
theorem JJ_tw_add {μ : Measure (G K n)} {DP} (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (ρ : ℝ) (s : ℂ) :
    EqualRankIntegral₂ μ DP φ (tw φ' ρ) Φ (s + ρ) = EqualRankIntegral₂ μ DP φ φ' Φ s := by
  refine integral_congr_ae (.of_forall fun g => ?_)
  have p : ((ad g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (RankinSelbergTheory.ad_pos g).ne'
  simp only [tw]
  have e : ((ad g : ℝ) : ℂ) ^ (-(ρ : ℂ)) * ((ad g : ℝ) : ℂ) ^ (s + ρ) = ((ad g : ℝ) : ℂ) ^ s := by
    rw [← Complex.cpow_add _ _ p]; ring_nf
  linear_combination (φ g * φ' g * Φ (lr g)) * e
theorem JJ_ti_tw_sub {μ : Measure (G K n)} {DP} (φ φ' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (ρ : ℝ) (s : ℂ) :
    EqualRankIntegral₂ μ DP φ (ti (tw φ' ρ)) Φ (s - ρ) = EqualRankIntegral₂ μ DP φ (ti φ') Φ s := by
  refine integral_congr_ae (.of_forall fun g => ?_)
  have p : ((ad g : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (RankinSelbergTheory.ad_pos g).ne'
  simp only [tw, ti, RankinSelbergTheory.absDet_adelicInvTranspose, LocalIntegrandEulerProduct.cpow_inv' (RankinSelbergTheory.ad_pos g)]
  have e : ((ad g : ℝ) : ℂ) ^ (-(-(ρ : ℂ))) * ((ad g : ℝ) : ℂ) ^ (s - ρ) = ((ad g : ℝ) : ℂ) ^ s := by
    rw [← Complex.cpow_add _ _ p]; ring_nf
  linear_combination (φ g * φ' (iT g) * Φ (lr g)) * e
theorem hasModerateGrowth_twist {φ' : G K n → ℂ} {r : ℕ} {B : ℝ} (h : HasModerateGrowth₃ r B φ') (ρ : ℝ) : HasModerateGrowth₃ (r + ⌈|ρ|⌉₊) B (tw φ' ρ) := fun g => by
  have B0 : 0 ≤ B := by
    have q := (norm_nonneg _).trans (h 1)
    exact nonneg_of_mul_nonneg_left q (pow_pos (lt_of_lt_of_le one_pos ((le_max_left _ _).trans (le_max_left _ _))) r)
  set X := max (max 1 (max (dd g)⁻¹ (dd' g)⁻¹)) (max (ad g) (ad g)⁻¹) with hX
  have X1 : 1 ≤ X := (le_max_left _ _).trans (le_max_left _ _)
  have a0 := RankinSelbergTheory.ad_pos g
  have key : ad g ^ (-ρ) ≤ X ^ ⌈|ρ|⌉₊ := by
    have m : ad g ^ (-ρ) ≤ (max (ad g) (ad g)⁻¹) ^ |ρ| := by
      rcases le_total 0 ρ with hρ | hρ
      · rw [abs_of_nonneg hρ, Real.rpow_neg a0.le, ← Real.inv_rpow a0.le]
        exact Real.rpow_le_rpow (inv_pos.2 a0).le (le_max_right _ _) hρ
      · rw [abs_of_nonpos hρ]
        exact Real.rpow_le_rpow a0.le (le_max_left _ _) (by linarith)
    have m2 : (max (ad g) (ad g)⁻¹) ^ |ρ| ≤ X ^ |ρ| :=
      Real.rpow_le_rpow (a0.le.trans (le_max_left _ _)) (le_max_right _ _) (abs_nonneg _)
    have m3 : X ^ |ρ| ≤ X ^ (⌈|ρ|⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le X1 (Nat.le_ceil _)
    rw [Real.rpow_natCast] at m3
    exact m.trans (m2.trans m3)
  simp only [tw, norm_mul]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos a0, show (-(ρ : ℂ)).re = -ρ by simp, pow_add, ← mul_assoc]
  exact mul_le_mul (h g) key (by positivity) (by positivity)
end EqualRankIntegral
end RankinSelbergTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K]
theorem MM_ratG_mul {n : ℕ} (γ : GL (Fin n) K) (g : G K n) : C2.MM (rationalToAdelicGL₄ K _ γ * g) = C2.MM g := by
  simp only [C2.MM, dd_ratG_mul, dd'_rat, C2.ad_G]
theorem Tw_inv_le (M : ℕ) (g : G K 2) : (GlobalIntegralRelations.Tw M g)⁻¹ ≤ C2.MM g ^ M := GlobalIntegralRelations.Tw_inv M g
def Xs (M : ℕ) (g : G K 2) : ℝ := ⨆ γ : GL (Fin 2) K, (GlobalIntegralRelations.Tw M (rationalToAdelicGL₄ K _ γ * g))⁻¹
theorem bddAbove_range_inv_Tw_ratG_mul (M : ℕ) (g : G K 2) : BddAbove (range fun γ : GL (Fin 2) K => (GlobalIntegralRelations.Tw M (rationalToAdelicGL₄ K _ γ * g))⁻¹) :=
  ⟨C2.MM g ^ M, by rintro _ ⟨γ, rfl⟩; exact (Tw_inv_le M _).trans (by rw [MM_ratG_mul])⟩
theorem inv_le_rationalInvariantEnvelope (M : ℕ) (g : G K 2) : (GlobalIntegralRelations.Tw M g)⁻¹ ≤ Xs M g := by
  have := le_ciSup (bddAbove_range_inv_Tw_ratG_mul M g) 1
  simp only [map_one, one_mul] at this
  exact this
theorem Xs_le_MM_pow (M : ℕ) (g : G K 2) : Xs M g ≤ C2.MM g ^ M :=
  ciSup_le fun γ => (Tw_inv_le M _).trans (by rw [MM_ratG_mul])
theorem zero_le_Xs (M : ℕ) (g : G K 2) : 0 ≤ Xs M g := (inv_nonneg.2 (GlobalIntegralRelations.Tw_pos M g).le).trans (inv_le_rationalInvariantEnvelope M g)
theorem Xs_ratG_mul (M : ℕ) (δ : GL (Fin 2) K) (g : G K 2) : Xs M (rationalToAdelicGL₄ K _ δ * g) = Xs M g := by
  simp only [Xs, ← mul_assoc, ← map_mul]
  exact (Equiv.mulRight δ).iSup_comp (g := fun γ => (GlobalIntegralRelations.Tw M (rationalToAdelicGL₄ K _ γ * g))⁻¹)
theorem Xs_scA_aI_mul (M : ℕ) (τ : ℝ) (g : G K 2) : Xs M (scA (aI τ) * g) = Xs M g := by
  simp only [Xs]
  congr 1; funext γ
  rw [← mul_assoc, ← adelicScalar_comm, mul_assoc, Tw_a]
theorem measurable_Xs (M : ℕ) : Measurable (Xs (K := K) M) :=
  Measurable.iSup fun γ => ((GlobalIntegralRelations.Tw_meas M).comp (measurable_const_mul _)).inv
theorem Xs_le_of_ad_eq_one (M : ℕ) {g : G K 2} (hg : ad g = 1) : Xs M g ≤ 1 * (min 1 (min (dd g) (dd' g)))⁻¹ ^ M := by
  refine (Xs_le_MM_pow M g).trans (le_of_eq ?_)
  have d0 : 0 < dd g := normalizedMinimalVector_pos g
  have d0' : 0 < dd' g := dd'_pos g
  rw [C2.MM, hg, inv_one, max_self, max_eq_left (le_max_left 1 _), max_inv d0 d0', ← inv_one,
    max_inv one_pos (lt_min d0 d0'), inv_one, one_mul]
theorem wt_anti {n : ℕ} (L : ℕ) {a b : ℝ} (h : b ≤ a) (x : AdelicRowVector K (Fin n)) : wt L a x ≤ wt L b x := by
  unfold wt; split_ifs
  · exact Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith)
  · exact le_rfl
theorem bdΨ {n : ℕ} {L : ℕ} {Φ : AdelicRowVector K (Fin n) → ℂ} {k R : ℕ} {A : ℝ} (h : Bd L (k + R : ℕ) A Φ) :
    Bd L k (A ^ 2) fun x => ((wt L (-(R : ℝ)) x * ‖Φ x‖ ^ 2 : ℝ) : ℂ) := RankinSelbergTheory.bd_of (sq_nonneg _) fun x => by
  have q := h.le x
  have w0 := wt_nonneg L (-(R : ℝ)) x
  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg w0 (sq_nonneg _))]
  calc wt L (-(R : ℝ)) x * ‖Φ x‖ ^ 2 ≤ wt L (-(R : ℝ)) x * (A * wt L ((k + R : ℕ) : ℝ) x) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) q 2) w0
    _ = A ^ 2 * (wt L (-(R : ℝ)) x * wt L ((k + R : ℕ) : ℝ) x * wt L ((k + R : ℕ) : ℝ) x) := by ring
    _ = A ^ 2 * wt L ((k : ℝ) + (k + R : ℕ)) x := by
        rw [C2.wt_mul, C2.wt_mul]; congr 2; push_cast; ring
    _ ≤ A ^ 2 * wt L k x := mul_le_mul_of_nonneg_left (wt_anti L (by push_cast; have := (Nat.cast_nonneg k : (0:ℝ) ≤ k); have := (Nat.cast_nonneg R : (0:ℝ) ≤ R); linarith) x) (sq_nonneg _)
theorem rpow_mul_inv_min_one_pow_le (S : ℕ) {a p : ℝ} (ha : 0 < a) : a ^ p * (min 1 a ^ S)⁻¹ ≤ a ^ p + a ^ (p - S) := by
  rcases le_total 1 a with h | h
  · rw [min_eq_left h, one_pow, inv_one, mul_one]; exact le_add_of_nonneg_right (Real.rpow_nonneg ha.le _)
  · rw [min_eq_right h, Real.rpow_sub ha, Real.rpow_natCast, div_eq_mul_inv]
    exact le_add_of_nonneg_left (Real.rpow_nonneg ha.le _)
theorem unfolding_glTwo_moderateGrowth (hd : Decay) (hC : Chain) {μ : Measure (G K 2)} [μ.IsHaarMeasure] {D DP DN : Set (G K 2)} (hD : IsRationalFundamentalDomain 2 μ D)
    (hP : IsRationalFundamentalDomain 1 μ DP) (hN : IsRationalFundamentalDomain 0 μ DN) {U : Subgroup (GF K 2)} (hU : IsOpen (U : Set (GF K 2))) {L : ℕ} (hL : 0 < L) (r : ℕ) :
    ∃ σ₀ : ℝ, ∀ (s : ℂ), σ₀ < s.re → ∀ (φ₁ φ₂ : G K 2 → ℂ) (Φ : AdelicRowVector K (Fin 2) → ℂ) (z₁ : ℂ) (B₂ : ℝ), IsSmoothBoundedCuspidal φ₁ → Fix U φ₁ →
      z₁.re = 0 → (∀ (τ : ℝ) g, φ₁ (scA (aI τ) * g) = Complex.exp (z₁ * τ) * φ₁ g) → Au φ₂ → HasModerateGrowth₃ r B₂ φ₂ → Continuous Φ →
      (∀ k : ℕ, ∃ A, Bd L k A Φ) → ∀ β : Bool,
      IntegrableOn (fun g => PartialWhittakerCoefficient (χb K β) 1 φ₁ g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * (Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s)) DN μ ∧
      EqualRankIntegral₂ μ DP φ₁ φ₂ Φ s = ∫ g in DN, PartialWhittakerCoefficient (χb K β) 1 φ₁ g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * (Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s) ∂μ := by
  obtain ⟨M, S, R', h4⟩ := GlobalIntegralRelations.fin4 (F := K) r
  refine ⟨((S : ℝ) + 2) / 2, fun s hs φ₁ φ₂ Φ z₁ B₂ s1 f1 z1 c1 a2 g2 Φc Φb β => ?_⟩
  set σ := s.re with hσ
  have p1 : 1 < 2 * σ := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith
  have p2 : 1 < 2 * σ - S := by linarith
  obtain ⟨k₁, C₁, j₁⟩ := jlW hd hP hU hL p1 M
  obtain ⟨k₂, C₂, j₂⟩ := jlW hd hP hU hL p2 M
  obtain ⟨A₁, hA₁⟩ := Φb (k₁ + R')
  obtain ⟨A₂, hA₂⟩ := Φb (k₂ + R')
  obtain ⟨B₁, hB₁⟩ := s1.bd k₁
  obtain ⟨B₁', hB₁'⟩ := s1.bd k₂
  let Ψ : AdelicRowVector K (Fin 2) → ℂ := fun x => ((wt L (-(R' : ℝ)) x * ‖Φ x‖ ^ 2 : ℝ) : ℂ)
  have e1 := j₁ φ₁ B₁ (Xs M) 1 Ψ _ z₁ s1 f1 hB₁ z1 c1 (measurable_Xs M) (zero_le_Xs M) (Xs_ratG_mul M) (Xs_scA_aI_mul M) zero_le_one
    (fun g hg => Xs_le_of_ad_eq_one M hg) (bdΨ hA₁)
  have e2 := j₂ φ₁ B₁' (Xs M) 1 Ψ _ z₁ s1 f1 hB₁' z1 c1 (measurable_Xs M) (zero_le_Xs M) (Xs_ratG_mul M) (Xs_scA_aI_mul M) zero_le_one
    (fun g hg => Xs_le_of_ad_eq_one M hg) (bdΨ hA₂)
  have hn : 0 < 2 := by norm_num
  let w₂ : G K 2 → ℝ≥0∞ := fun g => ENNReal.ofReal (GlobalIntegralRelations.Tw M g * wt L R' (lr g) * min 1 (ad g) ^ S)
  let w₁ : G K 2 → ℝ≥0∞ := fun g => ENNReal.ofReal ((GlobalIntegralRelations.Tw M g)⁻¹ * (wt L (-(R' : ℝ)) (lr g) * ‖Φ (lr g)‖ ^ 2) *
    (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹))
  have adm : Measurable (ad : G K 2 → ℝ) := RankinSelbergTheory.ad_cont.measurable
  have m2 : Measurable w₂ := (((GlobalIntegralRelations.Tw_meas M).mul (C2.wt_meas L _)).mul
    ((measurable_const.min adm).pow_const S)).ennreal_ofReal
  have m1 : Measurable w₁ := ((((GlobalIntegralRelations.Tw_meas M).inv.mul ((C2.wt_meas L _).mul
    (((Φc.comp C2.lr_cont).norm).measurable.pow_const 2))).mul ((adm.pow_const _).mul
      ((measurable_const.min adm).pow_const S).inv))).ennreal_ofReal
  have ρc : Continuous fun g : G K 2 => Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s := (Φc.comp C2.lr_cont).mul (ad_cpow_cont s)
  have sq : ∀ g, ‖Φ (lr g) * ((ad g : ℝ) : ℂ) ^ s‖ₑ ^ 2 ≤ w₁ g * w₂ g := fun g => by
    have a0 := RankinSelbergTheory.ad_pos g
    have t0 := GlobalIntegralRelations.Tw_pos M g
    have s0 : 0 < min 1 (ad g) ^ S := pow_pos (lt_min one_pos a0) S
    have wa := wt_nonneg L (-(R' : ℝ)) (lr g)
    have wb := wt_nonneg L R' (lr g)
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
      norm_cpow_ad]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (GlobalIntegralRelations.Tw M g)⁻¹ * (wt L (-(R' : ℝ)) (lr g) * ‖Φ (lr g)‖ ^ 2) * (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹) *
        (GlobalIntegralRelations.Tw M g * wt L R' (lr g) * min 1 (ad g) ^ S) = wt L 0 (lr g) * ‖Φ (lr g)‖ ^ 2 * ad g ^ (2 * σ) := by
      have w0 : wt L (-(R' : ℝ)) (lr g) * wt L R' (lr g) = wt L 0 (lr g) := by rw [C2.wt_mul]; simp
      calc _ = ((GlobalIntegralRelations.Tw M g)⁻¹ * GlobalIntegralRelations.Tw M g) * (wt L (-(R' : ℝ)) (lr g) * wt L R' (lr g)) * ‖Φ (lr g)‖ ^ 2 *
            ad g ^ (2 * σ) * ((min 1 (ad g) ^ S)⁻¹ * min 1 (ad g) ^ S) := by ring
        _ = _ := by rw [inv_mul_cancel₀ t0.ne', w0, inv_mul_cancel₀ s0.ne']; ring
    rw [e, mul_pow, ← Real.rpow_natCast (ad g ^ σ), ← Real.rpow_mul a0.le]
    by_cases hl : Lev L (lr g)
    · simp only [wt, if_pos hl, neg_zero, Real.rpow_zero, one_mul]; norm_num; rw [mul_comm (2 : ℝ)]
    · have z : Φ (lr g) = 0 := by_contra fun c => hl ((hA₁ (lr g)).2 c)
      simp [z]
  have i2 : ∫⁻ g in DP, ‖φ₂ g‖ₑ ^ 2 * w₂ g ∂μ ≠ ∞ := h4 hD hP a2 g2 hL
  have i1 : ∫⁻ g in DP, ‖φ₁ g‖ₑ ^ 2 * w₁ g ∂μ ≠ ∞ := by
    have b : ∀ g, ‖φ₁ g‖ₑ ^ 2 * w₁ g ≤ ‖φ₁ g‖ₑ ^ 2 * ENNReal.ofReal (Xs M g) * ‖Ψ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ (2 * σ)) +
        ‖φ₁ g‖ₑ ^ 2 * ENNReal.ofReal (Xs M g) * ‖Ψ (lr g)‖ₑ * ENNReal.ofReal (ad g ^ (2 * σ - S)) := fun g => by
      have a0 := RankinSelbergTheory.ad_pos g
      have x0 := zero_le_Xs M g
      have Ψ0 : 0 ≤ wt L (-(R' : ℝ)) (lr g) * ‖Φ (lr g)‖ ^ 2 := mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)
      have eΨ : ‖Ψ (lr g)‖ₑ = ENNReal.ofReal (wt L (-(R' : ℝ)) (lr g) * ‖Φ (lr g)‖ ^ 2) := by
        simp only [Ψ]; exact enorm_ofReal_of_nonneg₃ _ Ψ0
      rw [eΨ, ← mul_add, mul_assoc (_ ^ 2), mul_assoc (_ ^ 2)]
      have hh : w₁ g ≤ ENNReal.ofReal (Xs M g) * ENNReal.ofReal (wt L (-(R' : ℝ)) (lr g) * ‖Φ (lr g)‖ ^ 2) *
          (ENNReal.ofReal (ad g ^ (2 * σ)) + ENNReal.ofReal (ad g ^ (2 * σ - S))) := by
        rw [← ENNReal.ofReal_add (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg a0.le _),
          ← ENNReal.ofReal_mul x0, ← ENNReal.ofReal_mul (mul_nonneg x0 Ψ0)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul (mul_le_mul_of_nonneg_right (inv_le_rationalInvariantEnvelope M g) Ψ0) (rpow_mul_inv_min_one_pow_le S a0) (by positivity) (by positivity))
      exact mul_le_mul_right hh _
    refine ne_top_of_le_ne_top ?_ (lintegral_mono b)
    rw [lintegral_add_left']
    · exact ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top e1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top e2⟩
    · exact ((((s1.cont.enorm.measurable.pow_const 2).mul (measurable_Xs M).ennreal_ofReal).mul
        (Complex.measurable_ofReal.comp ((C2.wt_meas L _).mul
          ((Φc.comp C2.lr_cont).norm.measurable.pow_const 2))).enorm).mul
        ((adm.pow_const _).ennreal_ofReal)).aemeasurable
  obtain ⟨-, hI, heq⟩ := hC K 2 (χb K β) μ DP DN φ₁ φ₂ w₁ w₂ _ hn (L2.ps_χb β) inferInstance hP hN s1.cont a2.cont
    (pInv_of_SC s1) (fun γ hγ g => by obtain ⟨δ, -, rfl⟩ := hγ; exact a2.inv δ g)
    (Or.inl (C2.mirabolicCuspidal_of_cusp (L2.ps_χb β) s1.toCu)) m1 m2 ρc.measurable
    (fun δ a g => by simp only [w₁, GlobalIntegralRelations.Tw_P M δ a, C2.lr_P hn δ a, C2.ad_P δ a])
    (fun δ a g => by simp only [w₂, GlobalIntegralRelations.Tw_P M δ a, C2.lr_P hn δ a, C2.ad_P δ a])
    (fun δ a g => by simp only [C2.lr_P hn δ a, C2.ad_P δ a])
    (fun δ a g => by simp only [w₁, GlobalIntegralRelations.Tw_N M δ a, C2.lr_N hn δ a, C2.ad_N δ a])
    (fun δ a g => by simp only [w₂, GlobalIntegralRelations.Tw_N M δ a, C2.lr_N hn δ a, C2.ad_N δ a])
    (fun δ a g => by simp only [C2.lr_N hn δ a, C2.ad_N δ a]) sq i1 i2
  rw [L2.χb_not]
  exact ⟨hI, heq⟩
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable {U : Subgroup (GF K n)} {φy : ArchimedeanRowVector K (Fin n) → G K n → ℂ} {a : ArchimedeanRowVector K (Fin n) → ArchimedeanRowVector K (Fin n) → ℂ} {z : ℂ}
  {μ : Measure (G K n)} {DP : Set (G K n)}
set_option synthInstance.maxHeartbeats 400000 in
theorem Ker.kernel_mirabolicCuspidal (k : Ker U φy a z) (hn : 0 < n) {χ : AddChar (AdeleRingProduct K) ℂ} (hχ : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) : IsMirabolicCuspidal χ (AK' φy a) := by
  intro b c hbc g
  obtain ⟨-, -, ν1, Kc, hKc, hEK⟩ := LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (n := n) (F := K) c
  have fin : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K c) (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K c) < ∞ := by rw [ν1]; exact ENNReal.one_lt_top
  have : IsFiniteMeasure ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K c).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K c)) := ⟨by simpa using fin⟩
  obtain ⟨α, N, hα⟩ := k.ab 0
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
  obtain ⟨β, hβ⟩ := k.sem 0 (N + r)
  have lrV : ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K c, lr (u.1.1 * g) = lr g := fun u => C2.apply_VV_mul_of_nInv (C2.lr_N hn) u g
  have key : ∀ u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K c, AK' φy a (u.1.1 * g) * conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ' χ b c 0 u.1) =
      ∫ y, φy y (u.1.1 * g) * conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ' χ b c 0 u.1) * a y (inf (lr g)) ∂μI K (Fin n) := fun u => by
    rw [AK', lrV, ← integral_mul_const]
    exact integral_congr_ae (.of_forall fun y => by ring)
  simp only [key]
  let F : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K c × ArchimedeanRowVector K (Fin n) → ℂ := fun p => φy p.2 (p.1.1.1 * g) * conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ' χ b c 0 p.1.1) * a p.2 (inf (lr g))
  have Fc : Continuous F := ((k.joint.comp (continuous_snd.prodMk ((continuous_subtype_val.comp (continuous_subtype_val.comp
    continuous_fst)).mul continuous_const))).mul (Complex.continuous_conj.comp ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ'_cont (b := b) (c := c) hχ 0).comp
      (continuous_subtype_val.comp continuous_fst)))).mul (k.ja.comp (continuous_snd.prodMk continuous_const))
  have Fi : Integrable F (((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K c).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K c)).prod (μI K (Fin n))) := by
    refine Integrable.mono' (g := fun p => β * α * (1 + ‖p.2‖) ^ (-(r : ℝ)))
      (((y_int r (by omega)).const_mul _) |>.comp_snd (μ := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K c).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K c)))
      Fc.aestronglyMeasurable (.of_forall fun p => ?_)
    have nψ : ‖conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ' χ b c 0 p.1.1)‖ = 1 := by
      rw [Complex.norm_conj, LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ', norm_mul, hχ.nrm, LocalHarmonicAnalysis.StrongMultiplicityOne₂.ch, hχ.nrm, one_mul]
    have e1 := norm_le_of_rightDerivativesBounded_zero (hβ p.2) (p.1.1.1 * g)
    have e2 := hα p.2 (inf (lr g))
    simp only [CharP.cast_eq_zero, Real.rpow_zero, mul_one] at e2
    simp only [F, norm_mul, nψ, mul_one]
    have ey : (1 + ‖p.2‖) ^ (-((N + r : ℕ) : ℝ)) * (1 + ‖p.2‖) ^ (N : ℝ) = (1 + ‖p.2‖) ^ (-(r : ℝ)) := by
      rw [← Real.rpow_add (rp p.2)]; congr 1; push_cast; ring
    have b0 : 0 ≤ β * (1 + ‖p.2‖) ^ (-((N + r : ℕ) : ℝ)) := (norm_nonneg _).trans e1
    calc _ ≤ β * (1 + ‖p.2‖) ^ (-((N + r : ℕ) : ℝ)) * (α * (1 + ‖p.2‖) ^ (N : ℝ)) := mul_le_mul e1 e2 (norm_nonneg _) b0
      _ = _ := by rw [← ey]; ring
  rw [integral_integral_swap (f := fun u y => F (u, y)) Fi]
  have z0 : ∀ y, ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K c, F (u, y) ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K c = 0 := fun y => by
    simp only [F]
    rw [integral_mul_const]
    have := C2.mirabolicCuspidal_of_cusp hχ (k.sc y).toCu b c hbc g
    rw [this, zero_mul]
  simp only [z0, integral_zero]
theorem Ker.A2g [SFinite μ] (k : Ker U φy a z) {w : G K n → ℝ≥0∞} (wm : Measurable w) (w1 : ∀ g, w g ≠ ∞)
    (hC' : ∃ C' : ℝ, ∀ y, ∫⁻ g in DP, ‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w g ∂μ ≤
      ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * ((2 * (Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1) : ℕ) : ℝ))))) :
    ∫⁻ g in DP, ‖AK' φy a g‖ₑ ^ 2 * w g ∂μ ≠ ∞ := by
  set r : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin n)) + 1 with hr
  obtain ⟨C', hC'⟩ := hC'
  let v : ArchimedeanRowVector K (Fin n) → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 + ‖y‖) ^ (r : ℝ))
  have vm : Measurable v := ((continuous_const.add continuous_norm).rpow_const fun y => .inl (rp y).ne').measurable.ennreal_ofReal
  have v0 : ∀ y, v y ≠ 0 := fun y => by simpa [v] using Real.rpow_pos_of_pos (rp y) (r : ℝ)
  have v1 : ∀ y, v y ≠ ∞ := fun y => ENNReal.ofReal_ne_top
  set c := ∫⁻ y, ((v y)⁻¹) ^ 2 ∂μI K (Fin n) with hc
  have c1 : c ≠ ∞ := by
    refine ne_top_of_le_ne_top ((y_int r (by omega)).lintegral_lt_top).ne (lintegral_mono fun y => ?_)
    have p : 1 ≤ (1 + ‖y‖) ^ (r : ℝ) := Real.one_le_rpow (by simp) (by positivity)
    have e : ((v y)⁻¹) ^ 2 = ENNReal.ofReal (((1 + ‖y‖) ^ (r : ℝ))⁻¹ ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [e, Real.rpow_neg (rp y).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have q : ((1 + ‖y‖) ^ (r : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ p
    have q0 : 0 ≤ ((1 + ‖y‖) ^ (r : ℝ))⁻¹ := by positivity
    nlinarith
  have pt : ∀ g, ‖AK' φy a g‖ₑ ^ 2 ≤ c * ∫⁻ y, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 ∂μI K (Fin n) := fun g => by
    have hm : Measurable fun y => ‖φy y g * a y (inf (lr g))‖ₑ :=
      ((k.cont_g.comp (continuous_id.prodMk continuous_const)).enorm).measurable
    calc _ ≤ (∫⁻ y, ‖φy y g * a y (inf (lr g))‖ₑ ∂μI K (Fin n)) ^ 2 := pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2
      _ ≤ _ := (cs_y hm vm v0 v1).trans_eq (mul_comm _ _)
  have lr' : Continuous fun p : G K n × ArchimedeanRowVector K (Fin n) => φy p.2 p.1 * a p.2 (inf (lr p.1)) := k.cont_g.comp continuous_swap
  have inner : ∀ y g, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 * w g =
      v y ^ 2 * (‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w g) := fun y g => by ring
  refine ne_top_of_le_ne_top ?_ (lintegral_mono fun g => mul_le_mul_left (pt g) _)
  have e1 : ∫⁻ g in DP, c * (∫⁻ y, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 ∂μI K (Fin n)) * w g ∂μ =
      c * ∫⁻ y, ∫⁻ g in DP, (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 * w g ∂μ ∂μI K (Fin n) := by
    simp only [mul_assoc]
    rw [lintegral_const_mul' _ _ c1]
    congr 1
    have hm : AEMeasurable (Function.uncurry fun g y => (‖φy y g * a y (inf (lr g))‖ₑ * v y) ^ 2 * w g)
        ((μ.restrict DP).prod (μI K (Fin n))) :=
      (((lr'.enorm.measurable.mul (vm.comp measurable_snd)).pow_const 2).mul (wm.comp measurable_fst)).aemeasurable
    rw [← lintegral_lintegral_swap hm]
    exact lintegral_congr fun g => (lintegral_mul_const' _ _ (w1 g)).symm
  rw [e1]
  refine ENNReal.mul_ne_top c1 (ne_top_of_le_ne_top (((y_int (2 * r) (by omega)).const_mul C').lintegral_lt_top).ne (lintegral_mono fun y => ?_))
  simp only [inner]
  rw [lintegral_const_mul' _ _ (by simp [v])]
  refine (mul_le_mul_right (hC' y) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have q : ((1 + ‖y‖) ^ (r : ℝ)) ^ 2 * (1 + ‖y‖) ^ (-(2 * ((2 * r : ℕ) : ℝ))) = (1 + ‖y‖) ^ (-((2 * r : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (rp y).le, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
  linear_combination C' * q
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL RankinSelbergTheory.D
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
variable {K : Type} [Field K] [NumberField K]
theorem bdΨy {L : ℕ} {a : ArchimedeanRowVector K (Fin 2) → ℂ} {b : (Fin 2 → FiniteAdeles₄ K) → ℂ} {M : ℝ} (hb : IsBoundedLatticeSupported b L M) {k R : ℕ} {α : ℝ}
    (ha : ∀ x, ‖a x‖ * (1 + ‖x‖) ^ ((k + R : ℕ) : ℝ) ≤ α) :
    Bd L k (α ^ 2 * M ^ 2) fun x => ((wt L (-(R : ℝ)) x * ‖a (inf x)‖ ^ 2 * ‖b (fin x)‖ ^ 2 : ℝ) : ℂ) :=
  RankinSelbergTheory.bd_of (by positivity) fun x => by
  have w0 := wt_nonneg L (-(R : ℝ)) x
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  unfold wt; split_ifs with hl
  · have p := rp (inf x)
    have q := ha (inf x)
    have P : 0 < (1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ) := Real.rpow_pos_of_pos p _
    have e1 : ‖a (inf x)‖ ≤ α * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ P]; exact q
    have e2 : ‖a (inf x)‖ ^ 2 ≤ (α * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
    have e3 : ‖b (fin x)‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb.bd _) 2
    have e4 : (1 + ‖inf x‖) ^ (-(-(R : ℝ))) * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹ ^ 2 ≤ (1 + ‖inf x‖) ^ (-(k : ℝ)) := by
      rw [inv_pow, ← Real.rpow_natCast ((1 + ‖inf x‖) ^ _), ← Real.rpow_mul p.le, ← Real.rpow_neg p.le, ← Real.rpow_add p]
      exact Real.rpow_le_rpow_of_exponent_le (by simp) (by push_cast; nlinarith [(Nat.cast_nonneg R : (0:ℝ) ≤ R), (Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    calc (1 + ‖inf x‖) ^ (-(-(R : ℝ))) * ‖a (inf x)‖ ^ 2 * ‖b (fin x)‖ ^ 2 ≤
          (1 + ‖inf x‖) ^ (-(-(R : ℝ))) * (α * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹) ^ 2 * M ^ 2 := by gcongr
      _ = α ^ 2 * M ^ 2 * ((1 + ‖inf x‖) ^ (-(-(R : ℝ))) * ((1 + ‖inf x‖) ^ ((k + R : ℕ) : ℝ))⁻¹ ^ 2) := by ring
      _ ≤ α ^ 2 * M ^ 2 * (1 + ‖inf x‖) ^ (-(k : ℝ)) := mul_le_mul_of_nonneg_left e4 (by positivity)
  · simp
theorem Ker.kernel_unfolding_glTwo_moderateGrowth (hd : Decay) (hC : Chain) {μ : Measure (G K 2)} [μ.IsHaarMeasure] {D DP DN : Set (G K 2)} (hD : IsRationalFundamentalDomain 2 μ D)
    (hP : IsRationalFundamentalDomain 1 μ DP) (hN : IsRationalFundamentalDomain 0 μ DN) {U : Subgroup (GF K 2)} (hU : IsOpen (U : Set (GF K 2))) {L : ℕ} (hL : 0 < L) (r : ℕ) :
    ∃ σ₀ : ℝ, ∀ (s : ℂ), σ₀ < s.re → ∀ (φy : ArchimedeanRowVector K (Fin 2) → G K 2 → ℂ) (a : ArchimedeanRowVector K (Fin 2) → ArchimedeanRowVector K (Fin 2) → ℂ) (z : ℂ)
      (b : (Fin 2 → FiniteAdeles₄ K) → ℂ) (Mb : ℝ) (φ₂ : G K 2 → ℂ) (B₂ : ℝ), Ker U φy a z → IsBoundedLatticeSupported b L Mb → Au φ₂ → HasModerateGrowth₃ r B₂ φ₂ →
      ∀ β : Bool, Integrable (fun y => EqualRankIntegral₂ μ DP (φy y) φ₂ (pureTensor₃ (a y) b) s) (μI K (Fin 2)) ∧
      IntegrableOn (fun g => PartialWhittakerCoefficient (χb K β) 1 (AK' φy a) g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * ρE b s g) DN μ ∧
      ∫ y, EqualRankIntegral₂ μ DP (φy y) φ₂ (pureTensor₃ (a y) b) s ∂μI K (Fin 2) =
        ∫ g in DN, PartialWhittakerCoefficient (χb K β) 1 (AK' φy a) g * PartialWhittakerCoefficient (χb K !β) 1 φ₂ g * ρE b s g ∂μ := by
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨M, S, R', h4⟩ := GlobalIntegralRelations.fin4 (F := K) r
  refine ⟨((S : ℝ) + 2) / 2, fun s hs φy a z b Mb φ₂ B₂ k hb a2 g2 β => ?_⟩
  set σ := s.re with hσ
  have p1 : 1 < 2 * σ := by have : (0 : ℝ) ≤ S := Nat.cast_nonneg S; linarith
  have p2 : 1 < 2 * σ - S := by linarith
  obtain ⟨k₁, C₁, j₁⟩ := jlW hd hP hU hL p1 M
  obtain ⟨k₂, C₂, j₂⟩ := jlW hd hP hU hL p2 M
  set rr : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin 2)) + 1 with hrr
  have hn : 0 < 2 := by norm_num
  have adm : Measurable (ad : G K 2 → ℝ) := RankinSelbergTheory.ad_cont.measurable
  let w₂ : G K 2 → ℝ≥0∞ := fun g => ENNReal.ofReal (GlobalIntegralRelations.Tw M g * wt L R' (lr g) * min 1 (ad g) ^ S)
  let w₁ : G K 2 → ℝ≥0∞ := fun g => ENNReal.ofReal ((GlobalIntegralRelations.Tw M g)⁻¹ * (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) *
    (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹))
  have m2 : Measurable w₂ := (((GlobalIntegralRelations.Tw_meas M).mul (C2.wt_meas L _)).mul
    ((measurable_const.min adm).pow_const S)).ennreal_ofReal
  have m1 : Measurable w₁ := ((((GlobalIntegralRelations.Tw_meas M).inv.mul ((C2.wt_meas L _).mul
    (((hb.cont.comp (fin_cont.comp C2.lr_cont)).norm).measurable.pow_const 2))).mul ((adm.pow_const _).mul
      ((measurable_const.min adm).pow_const S).inv))).ennreal_ofReal
  let Ψy : ArchimedeanRowVector K (Fin 2) → AdelicRowVector K (Fin 2) → ℂ := fun y x =>
    ((wt L (-(R' : ℝ)) x * ‖a y (inf x)‖ ^ 2 * ‖b (fin x)‖ ^ 2 : ℝ) : ℂ)
  have pw : ∀ y g, ‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g ≤
      ‖φy y g‖ₑ ^ 2 * ENNReal.ofReal (Xs M g) * ‖Ψy y (lr g)‖ₑ * ENNReal.ofReal (ad g ^ (2 * σ)) +
      ‖φy y g‖ₑ ^ 2 * ENNReal.ofReal (Xs M g) * ‖Ψy y (lr g)‖ₑ * ENNReal.ofReal (ad g ^ (2 * σ - S)) := fun y g => by
    have a0 := RankinSelbergTheory.ad_pos g
    have x0 := zero_le_Xs M g
    have W0 : 0 ≤ wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2 := mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)
    have Ψ0 : 0 ≤ wt L (-(R' : ℝ)) (lr g) * ‖a y (inf (lr g))‖ ^ 2 * ‖b (fin (lr g))‖ ^ 2 :=
      mul_nonneg (mul_nonneg (wt_nonneg _ _ _) (sq_nonneg _)) (sq_nonneg _)
    rw [show ‖Ψy y (lr g)‖ₑ = _ from enorm_ofReal_of_nonneg₃ _ Ψ0, enorm_mul, mul_pow, ← mul_add, mul_assoc (‖φy y g‖ₑ ^ 2), mul_assoc (‖φy y g‖ₑ ^ 2)]
    have hh : ‖a y (inf (lr g))‖ₑ ^ 2 * w₁ g ≤ ENNReal.ofReal (Xs M g) *
        ENNReal.ofReal (wt L (-(R' : ℝ)) (lr g) * ‖a y (inf (lr g))‖ ^ 2 * ‖b (fin (lr g))‖ ^ 2) *
          (ENNReal.ofReal (ad g ^ (2 * σ)) + ENNReal.ofReal (ad g ^ (2 * σ - S))) := by
      rw [← ENNReal.ofReal_add (Real.rpow_nonneg a0.le _) (Real.rpow_nonneg a0.le _),
        ← ENNReal.ofReal_mul x0, ← ENNReal.ofReal_mul (mul_nonneg x0 Ψ0), ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have q : (GlobalIntegralRelations.Tw M g)⁻¹ * (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) * (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹) ≤
          Xs M g * (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) * (ad g ^ (2 * σ) + ad g ^ (2 * σ - S)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (inv_le_rationalInvariantEnvelope M g) W0) (rpow_mul_inv_min_one_pow_le S a0) (by positivity) (by positivity)
      calc ‖a y (inf (lr g))‖ ^ 2 * ((GlobalIntegralRelations.Tw M g)⁻¹ * (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) *
            (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹)) ≤ ‖a y (inf (lr g))‖ ^ 2 * (Xs M g *
              (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) * (ad g ^ (2 * σ) + ad g ^ (2 * σ - S))) :=
            mul_le_mul_of_nonneg_left q (sq_nonneg _)
        _ = _ := by ring
    exact (mul_le_mul_right hh _).trans_eq (by ring)
  have hyb : ∃ C' : ℝ, ∀ y, ∫⁻ g in DP, ‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g ∂μ ≤
      ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * ((2 * (Module.finrank ℝ (ArchimedeanRowVector K (Fin 2)) + 1) : ℕ) : ℝ)))) := by
    obtain ⟨α₁, N₁, hα₁⟩ := k.ab (k₁ + R')
    obtain ⟨α₂, N₂, hα₂⟩ := k.ab (k₂ + R')
    obtain ⟨β₁, hβ₁⟩ := k.sem k₁ (N₁ + 2 * rr)
    obtain ⟨β₂, hβ₂⟩ := k.sem k₂ (N₂ + 2 * rr)
    refine ⟨|C₁| * β₁ ^ 2 * (α₁ ^ 2 * Mb ^ 2) + |C₂| * β₂ ^ 2 * (α₂ ^ 2 * Mb ^ 2), fun y => ?_⟩
    have e1 := j₁ (φy y) _ (Xs M) 1 (Ψy y) _ z (k.sc y) (k.fix y) (hβ₁ y) k.z0 (k.cen y) (measurable_Xs M) (zero_le_Xs M)
      (Xs_ratG_mul M) (Xs_scA_aI_mul M) zero_le_one (fun g hg => Xs_le_of_ad_eq_one M hg) (bdΨy hb (fun x => hα₁ y x))
    have e2 := j₂ (φy y) _ (Xs M) 1 (Ψy y) _ z (k.sc y) (k.fix y) (hβ₂ y) k.z0 (k.cen y) (measurable_Xs M) (zero_le_Xs M)
      (Xs_ratG_mul M) (Xs_scA_aI_mul M) zero_le_one (fun g hg => Xs_le_of_ad_eq_one M hg) (bdΨy hb (fun x => hα₂ y x))
    have Ψm : Measurable fun g : G K 2 => ‖Ψy y (lr g)‖ₑ :=
      (Complex.measurable_ofReal.comp (((C2.wt_meas L _).mul ((k.ja.comp (continuous_const.prodMk
        (inf_cont.comp C2.lr_cont))).norm.measurable.pow_const 2)).mul
          ((hb.cont.comp (fin_cont.comp C2.lr_cont)).norm.measurable.pow_const 2))).enorm
    refine (lintegral_mono (pw y)).trans ?_
    have hm : AEMeasurable (fun g => ‖φy y g‖ₑ ^ 2 * ENNReal.ofReal (Xs M g) * ‖Ψy y (lr g)‖ₑ *
        ENNReal.ofReal (ad g ^ (2 * σ))) (μ.restrict DP) :=
      ((((k.sc y).cont.enorm.measurable.pow_const 2).mul (measurable_Xs M).ennreal_ofReal).mul Ψm).mul
        (adm.pow_const _).ennreal_ofReal |>.aemeasurable
    rw [lintegral_add_left' hm]
    refine (add_le_add e1 e2).trans ?_
    have p := rp y
    have ey : ∀ N : ℕ, ((1 + ‖y‖) ^ (-((N + 2 * rr : ℕ) : ℝ))) ^ 2 * ((1 + ‖y‖) ^ (N : ℝ)) ^ 2 =
        (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) := fun N => by
      rw [← mul_pow, ← Real.rpow_add p, ← Real.rpow_natCast, ← Real.rpow_mul p.le]; congr 1; push_cast; ring
    have t1 : C₁ * (β₁ * (1 + ‖y‖) ^ (-((N₁ + 2 * rr : ℕ) : ℝ))) ^ 2 * 1 * ((α₁ * (1 + ‖y‖) ^ (N₁ : ℝ)) ^ 2 * Mb ^ 2) ≤
        |C₁| * β₁ ^ 2 * (α₁ ^ 2 * Mb ^ 2) * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) := by
      rw [← ey N₁]
      have : 0 ≤ (β₁ * (1 + ‖y‖) ^ (-((N₁ + 2 * rr : ℕ) : ℝ))) ^ 2 * ((α₁ * (1 + ‖y‖) ^ (N₁ : ℝ)) ^ 2 * Mb ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₁) this]
    have t2 : C₂ * (β₂ * (1 + ‖y‖) ^ (-((N₂ + 2 * rr : ℕ) : ℝ))) ^ 2 * 1 * ((α₂ * (1 + ‖y‖) ^ (N₂ : ℝ)) ^ 2 * Mb ^ 2) ≤
        |C₂| * β₂ ^ 2 * (α₂ ^ 2 * Mb ^ 2) * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) := by
      rw [← ey N₂]
      have : 0 ≤ (β₂ * (1 + ‖y‖) ^ (-((N₂ + 2 * rr : ℕ) : ℝ))) ^ 2 * ((α₂ * (1 + ‖y‖) ^ (N₂ : ℝ)) ^ 2 * Mb ^ 2) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right (le_abs_self C₂) this]
    refine (add_le_add (ENNReal.ofReal_le_ofReal t1) (ENNReal.ofReal_le_ofReal t2)).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    ring
  have A2 := k.A2g m1 (fun g => ENNReal.ofReal_ne_top) hyb
  have B2 : ∫⁻ g in DP, ‖φ₂ g‖ₑ ^ 2 * w₂ g ∂μ ≠ ∞ := h4 hD hP a2 g2 hL
  have sq : ∀ g, ‖ρE b s g‖ₑ ^ 2 ≤ w₁ g * w₂ g := fun g => by
    have a0 := RankinSelbergTheory.ad_pos g
    have t0 := GlobalIntegralRelations.Tw_pos M g
    have s0 : 0 < min 1 (ad g) ^ S := pow_pos (lt_min one_pos a0) S
    have wa := wt_nonneg L (-(R' : ℝ)) (lr g)
    have wb := wt_nonneg L R' (lr g)
    rw [← ENNReal.ofReal_mul (by positivity), ρE, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_mul,
      norm_cpow_ad]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : (GlobalIntegralRelations.Tw M g)⁻¹ * (wt L (-(R' : ℝ)) (lr g) * ‖b (fin (lr g))‖ ^ 2) * (ad g ^ (2 * σ) * (min 1 (ad g) ^ S)⁻¹) *
        (GlobalIntegralRelations.Tw M g * wt L R' (lr g) * min 1 (ad g) ^ S) = wt L 0 (lr g) * ‖b (fin (lr g))‖ ^ 2 * ad g ^ (2 * σ) := by
      have w0 : wt L (-(R' : ℝ)) (lr g) * wt L R' (lr g) = wt L 0 (lr g) := by rw [C2.wt_mul]; simp
      calc _ = ((GlobalIntegralRelations.Tw M g)⁻¹ * GlobalIntegralRelations.Tw M g) * (wt L (-(R' : ℝ)) (lr g) * wt L R' (lr g)) * ‖b (fin (lr g))‖ ^ 2 *
            ad g ^ (2 * σ) * ((min 1 (ad g) ^ S)⁻¹ * min 1 (ad g) ^ S) := by ring
        _ = _ := by rw [inv_mul_cancel₀ t0.ne', w0, inv_mul_cancel₀ s0.ne']; ring
    rw [e, mul_pow, ← Real.rpow_natCast (ad g ^ σ), ← Real.rpow_mul a0.le]
    by_cases hl : Lev L (lr g)
    · simp only [wt, if_pos hl, neg_zero, Real.rpow_zero, one_mul]; norm_num; rw [mul_comm (2 : ℝ)]
    · have z : b (fin (lr g)) = 0 := by_contra fun c => hl (hb.lev _ c)
      simp [z]
  let F : ArchimedeanRowVector K (Fin 2) × G K 2 → ℂ := fun p => φy p.1 p.2 * φ₂ p.2 * (pureTensor₃ (a p.1) b (lr p.2) * ((ad p.2 : ℝ) : ℂ) ^ s)
  have Fc : Continuous F := k.continuous_parametric_rankinSelberg_integrand hb a2.cont s
  let v : ArchimedeanRowVector K (Fin 2) → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 + ‖y‖) ^ (rr : ℝ))
  have v0 : ∀ y, v y ≠ 0 := fun y => by simpa [v] using Real.rpow_pos_of_pos (rp y) (rr : ℝ)
  have v1 : ∀ y, v y ≠ ∞ := fun y => ENNReal.ofReal_ne_top
  have ptF : ∀ y g, ‖F (y, g)‖ₑ ≤ v y ^ 2 * (‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g) + (v y)⁻¹ ^ 2 * (‖φ₂ g‖ₑ ^ 2 * w₂ g) :=
    fun y g => by
    set X := ‖φy y g * a y (inf (lr g))‖ₑ * v y
    set Y := ‖φ₂ g‖ₑ * (v y)⁻¹
    have eF : ‖F (y, g)‖ₑ = X * Y * ‖ρE b s g‖ₑ := by
      simp only [F, X, Y, pureTensor₃, ρE]
      rw [show φy y g * φ₂ g * (a y (inf (lr g)) * b (fin (lr g)) * ((ad g : ℝ) : ℂ) ^ s) =
        φy y g * a y (inf (lr g)) * φ₂ g * (b (fin (lr g)) * ((ad g : ℝ) : ℂ) ^ s) by ring, enorm_mul, enorm_mul]
      rw [show ‖φy y g * a y (inf (lr g))‖ₑ * v y * (‖φ₂ g‖ₑ * (v y)⁻¹) = ‖φy y g * a y (inf (lr g))‖ₑ * ‖φ₂ g‖ₑ * (v y * (v y)⁻¹) by ring,
        ENNReal.mul_inv_cancel (v0 y) (v1 y), mul_one]
    have e2 : X ^ 2 * w₁ g + Y ^ 2 * w₂ g = v y ^ 2 * (‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g) +
        (v y)⁻¹ ^ 2 * (‖φ₂ g‖ₑ ^ 2 * w₂ g) := by simp only [X, Y]; ring
    rw [eF, ← e2]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    calc (X * Y * ‖ρE b s g‖ₑ) ^ 2 = X ^ 2 * Y ^ 2 * ‖ρE b s g‖ₑ ^ 2 := by ring
      _ ≤ X ^ 2 * Y ^ 2 * (w₁ g * w₂ g) := mul_le_mul_right (sq g) _
      _ = (X ^ 2 * w₁ g) * (Y ^ 2 * w₂ g) := by ring
      _ ≤ _ := by rw [_root_.sq (_ + _)]; exact mul_le_mul' le_self_add le_add_self
  obtain ⟨C', hC'⟩ := hyb
  set BB := ∫⁻ g in DP, ‖φ₂ g‖ₑ ^ 2 * w₂ g ∂μ with hBB
  have c1 : ∫⁻ y, (v y)⁻¹ ^ 2 ∂μI K (Fin 2) ≠ ∞ := by
    refine ne_top_of_le_ne_top ((y_int rr (by omega)).lintegral_lt_top).ne (lintegral_mono fun y => ?_)
    have p : 1 ≤ (1 + ‖y‖) ^ (rr : ℝ) := Real.one_le_rpow (by simp) (by positivity)
    have e : ((v y)⁻¹) ^ 2 = ENNReal.ofReal (((1 + ‖y‖) ^ (rr : ℝ))⁻¹ ^ 2) := by
      rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by positivity)]
    rw [e, Real.rpow_neg (rp y).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have q : ((1 + ‖y‖) ^ (rr : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ p
    have q0 : 0 ≤ ((1 + ‖y‖) ^ (rr : ℝ))⁻¹ := by positivity
    nlinarith
  have c2 : ∫⁻ y, v y ^ 2 * ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ)))) ∂μI K (Fin 2) ≠ ∞ := by
    refine ne_top_of_le_ne_top (((y_int (2 * rr) (by omega)).const_mul C').lintegral_lt_top).ne (lintegral_mono fun y => ?_)
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have q : ((1 + ‖y‖) ^ (rr : ℝ)) ^ 2 * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ))) = (1 + ‖y‖) ^ (-((2 * rr : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (rp y).le, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
    linear_combination C' * q
  have Fi : Integrable F ((μI K (Fin 2)).prod (μ.restrict DP)) := by
    refine ⟨Fc.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ Fc.enorm.aemeasurable]
    have hy : ∀ y, ∫⁻ g in DP, ‖F (y, g)‖ₑ ∂μ ≤ v y ^ 2 * ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ)))) +
        (v y)⁻¹ ^ 2 * BB := fun y => by
      refine (lintegral_mono fun g => ptF y g).trans ?_
      have mg : Measurable fun g => v y ^ 2 * (‖φy y g * a y (inf (lr g))‖ₑ ^ 2 * w₁ g) :=
        measurable_const.mul (((k.cont_g.comp (continuous_const.prodMk continuous_id)).enorm.measurable.pow_const 2).mul m1)
      rw [lintegral_add_left mg,
        lintegral_const_mul' _ _ (by simp [v]), lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (v0 y)))]
      exact add_le_add (mul_le_mul_right (hC' y) _) le_rfl
    have vm : Measurable v := ((continuous_const.add continuous_norm).rpow_const fun y => .inl (rp y).ne').measurable.ennreal_ofReal
    refine lt_of_le_of_lt (lintegral_mono hy) ?_
    have my : Measurable fun y : ArchimedeanRowVector K (Fin 2) => v y ^ 2 * ENNReal.ofReal (C' * (1 + ‖y‖) ^ (-(2 * ((2 * rr : ℕ) : ℝ)))) :=
      (vm.pow_const 2).mul (((continuous_const.mul ((continuous_const.add continuous_norm).rpow_const
        fun y => .inl (rp y).ne')).measurable).ennreal_ofReal)
    rw [lintegral_add_left my, lintegral_mul_const' _ _ B2]
    exact ENNReal.add_lt_top.2 ⟨c2.lt_top, ENNReal.mul_lt_top c1.lt_top B2.lt_top⟩
  obtain ⟨-, hI, heq⟩ := hC K 2 (χb K β) μ DP DN (AK' φy a) φ₂ w₁ w₂ (ρE b s) hn (L2.ps_χb β) inferInstance hP hN
    k.A_cont a2.cont (k.A_P hn) (fun γ hγ g => by obtain ⟨δ, -, rfl⟩ := hγ; exact a2.inv δ g)
    (Or.inl (k.kernel_mirabolicCuspidal hn (L2.ps_χb β))) m1 m2 (ρE_cont hb s).measurable
    (fun δ a g => by simp only [w₁, GlobalIntegralRelations.Tw_P M δ a, C2.lr_P hn δ a, C2.ad_P δ a])
    (fun δ a g => by simp only [w₂, GlobalIntegralRelations.Tw_P M δ a, C2.lr_P hn δ a, C2.ad_P δ a]) (ρE_P hn s)
    (fun δ a g => by simp only [w₁, GlobalIntegralRelations.Tw_N M δ a, C2.lr_N hn δ a, C2.ad_N δ a])
    (fun δ a g => by simp only [w₂, GlobalIntegralRelations.Tw_N M δ a, C2.lr_N hn δ a, C2.ad_N δ a]) (ρE_N hn s) sq A2 B2
  rw [L2.χb_not]
  refine ⟨Fi.integral_prod_left, hI, ?_⟩
  have sw := integral_integral_swap (f := fun y g => F (y, g)) Fi
  refine sw.trans ((setIntegral_congr_fun₀ hP.nullMeasurableSet fun g _ => ?_).trans heq)
  have e : ∀ y, F (y, g) = (φy y g * a y (inf (lr g))) * (φ₂ g * ρE b s g) := fun y => by
    simp only [F, pureTensor₃, ρE]; ring
  simp only [e]
  rw [integral_mul_const, AK']; ring
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem isBoundedAutomorphic_inverseTranspose {φ : G K n → ℂ} (h : Au φ) : Au (ti φ) :=
  ⟨h.cont.comp continuous_adelicInvTranspose, fun γ g => by simp only [ti, adelicInvTranspose_mul, iT_ratG, h.inv]⟩
theorem hasModerateGrowth_inverseTranspose {φ : G K n → ℂ} {r : ℕ} {B : ℝ} (h : HasModerateGrowth₃ r B φ) : HasModerateGrowth₃ r B (ti φ) := fun g => by
  have := h (iT g)
  rw [ti]
  refine this.trans (le_of_eq ?_)
  have e1 : dd (iT g) = dd' g := rfl
  have e2 : dd' (iT g) = dd g := by rw [dd', adelicInvTranspose_adelicInvTranspose]
  rw [e1, e2, RankinSelbergTheory.absDet_adelicInvTranspose, inv_inv, max_comm (dd' g)⁻¹, max_comm (ad g)⁻¹]
theorem meas_left {Y : Type*} [MeasurableSpace Y] {H : Y → ℂ → ℂ} (hd : ∀ y, Differentiable ℂ (H y)) {x₁ : ℝ}
    (hm : ∀ s : ℂ, s.re < x₁ → Measurable fun y => H y s) (s : ℂ) : Measurable fun y => H y s := by
  have := meas_ent (H := fun y s => H y (x₁ - 2 - s)) (fun y => (hd y).comp (differentiable_const _ |>.sub differentiable_id))
    (fun s hs => hm _ (by simp; linarith)) (x₁ - 2 - s)
  simpa using this
end RankinSelbergTheory.EqualRankIntegral
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate ComplexOrder Matrix.Norms.Operator ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory.EqualRankIntegral
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (psi IsArchimedeanUnitriangular genericUnipotentCharacter)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open RankinSelbergTheory.LocalIntegrandEulerProduct (archimedeanAbsDet_one continuous_archimedeanAbsDet₂ norm_archimedeanCharacter archimedeanCharacter_true_mul_false cpow_cont archimedeanAbsDet_unipotent_mul tI archimedeanDualInvolution_one continuous_archimedeanDualInvolution tI_mul₂ star_archimedean_unipotent cb_false_starA_eq_cb_true)
theorem genDualE (hKE : KirillovKernelEqualRank) (hF : FacEx) (hD : Decay) (hC : Chain) (hE : Euler) : GenDualE := by
  have hJE := equalRankIntegralModerateGrowth_of_decay hD
  intro K _ _ π w' hu wc' wN' wJ
  have : NeZero 2 := ⟨by norm_num⟩
  have hn : 0 < 2 := by norm_num
  have p := archimedeanDimension_pos (K := K) (ι := Fin 2)
  obtain ⟨hl, hs, w, wc, w1, wN, wF⟩ := hF K 2 π true hn hu
  let μ : Measure (G K 2) := Measure.haar
  have hμ : μ.IsHaarMeasure := inferInstance
  have : SigmaFinite μ := @MeasureTheory.Measure.IsHaarMeasure.sigmaFinite _ _ _ _ μ _ gSig
  obtain ⟨D2, hD2⟩ := (L2.exists_fundamentalDomain_holds K 2 μ hμ).1 2
  obtain ⟨DP, hDP⟩ := (L2.exists_fundamentalDomain_holds K 2 μ hμ).1 1
  obtain ⟨DN, hDN⟩ := (L2.exists_fundamentalDomain_holds K 2 μ hμ).1 0
  obtain ⟨ν, hν⟩ := (L1.sec K 2).1
  obtain ⟨c, c0, hEc⟩ := LocalIntegrandEulerProduct.euler_ex hE hμ hDN hν
  obtain ⟨-, μ₁, D₁, hμ₁, hD₁, -⟩ := π.2
  set r₀ : ArchimedeanGL₃ K 2 := ((L2.LongWeylElement₂ K 2).1)⁻¹ with hr₀
  let w₀ : ArchimedeanGL₃ K 2 → ℂ := fun x => w (x * r₀)
  let wt : ArchimedeanGL₃ K 2 → ℂ := fun x => w₀ (tI x)
  let wt' : ArchimedeanGL₃ K 2 → ℂ := fun x => w' (tI x)
  have wt1 : wt 1 = 1 := by simp only [wt, w₀, archimedeanDualInvolution_one, hr₀, mul_inv_cancel, w1]
  have wt1' : wt' 1 ≠ 0 := by simp only [wt', archimedeanDualInvolution_one]; exact wJ
  have wtc' : Continuous wt' := wc'.comp continuous_archimedeanDualInvolution
  have wtN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, wt' (u * x) = cb true u * wt' x := fun u hu x => by
    simp only [wt', tI_mul₂]; rw [wN' _ (star_archimedean_unipotent hu), cb_false_starA_eq_cb_true hu]
  have Uo : IsOpen {h : ArchimedeanGL₃ K 2 | 1 / 2 < (wt' h / wt' 1).re ∧ 1 / 2 < adI h ∧ adI h < 2} :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp (wtc'.div_const _))).inter
      ((isOpen_lt continuous_const continuous_archimedeanAbsDet₂).inter (isOpen_lt continuous_archimedeanAbsDet₂ continuous_const))
  obtain ⟨Ω, hΩ, h1, hΩU⟩ := exists_compact_subset Uo (x := 1)
    ⟨by simp [div_self wt1']; norm_num, by simp [archimedeanAbsDet_one]; norm_num, by simp [archimedeanAbsDet_one]⟩
  obtain ⟨f, T, a, fc, f1, fN, fs, Tg, a0, ac, as, Tw, Tb⟩ := hKE K 2 false hn Ω (mem_interior_iff_mem_nhds.1 h1)
  have fN' : ∀ u, IsArchimedeanUnitriangular u → ∀ x, ‖f (u * x)‖ = ‖f x‖ := fun u hu x => by rw [fN u hu, norm_mul, norm_archimedeanCharacter, one_mul]
  have fw : ∀ u, IsArchimedeanUnitriangular u → ∀ x, f (u * x) * wt' (u * x) = f x * wt' x := fun u hu x => by
    rw [fN u hu, wtN' u hu]; linear_combination (f x * wt' x) * archimedeanCharacter_true_mul_false u
  obtain ⟨𝓖, h𝓖⟩ := D.exists_continuous_rightInverse_FI (K := K) (ι := Fin 2)
  have cS0 := D.cS_ne (K := K) 2
  obtain ⟨dP, dPne⟩ := LocalIntegrandEulerProduct.dualPsi L1.sec hν hΩ (fun h hh => ⟨(hΩU hh).2.1.le, (hΩU hh).2.2.le⟩) fc wtc' f1 fN' fw fs
    (β := wt' 1) (Kc := (D.cS K 2)⁻¹) wt1' (inv_ne_zero cS0) (fun x hx => (hΩU hx).1.le) 0
  let wy : ArchimedeanRowVector K (Fin 2) → ArchimedeanGL₃ K 2 → ℂ := fun y x => T 0 y wt (tI x)
  let Ψ : ℂ → ℂ := fun s => c * ∫ y, (∫ x, wy y x * w' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s ∂ν) ∂μI K (Fin 2)
  refine ⟨Ψ, fun s => c * ∫ x, f x * (D.cS K 2)⁻¹ * wt' x * ((adI x : ℝ) : ℂ) ^ (s - 0) ∂ν, dP.const_mul _, fun z => ?_,
    fun W φ' W' Φ z hW hA hz hΦ => ?_⟩
  · obtain ⟨s, hs0⟩ := dPne
    have := congrFun z s
    simp only [Pi.zero_apply, mul_eq_zero, Complex.ofReal_eq_zero] at this
    exact this.elim c0.ne' hs0
  obtain ⟨z₁, z1, hz₁⟩ := id hu
  obtain ⟨r, B', hg⟩ := hA.mg
  set ρ : ℝ := z.re / nd K (Fin 2) with hρ
  set Z : ℂ := z₁ + (z - (nd K (Fin 2) : ℂ) * ρ) with hZ
  have e3 : (nd K (Fin 2) : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have Z0 : Z.re = 0 := by
    simp only [hZ, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, z1, hρ]
    field_simp; ring
  set t : ℝ := -Z.im / nd K (Fin 2) with ht
  have ez : Z = -(t * Complex.I * nd K (Fin 2)) := by
    apply Complex.ext
    · simp [Z0]
    · simp only [ht, Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, Complex.mul_re]
      field_simp
      ring
  refine ⟨t * Complex.I - ρ, ?_⟩
  obtain ⟨φ₁, m₁, s₁, e₁⟩ := wF π hu hs W hW
  have s₀ : IsSmoothBoundedCuspidal (SymplecticTransfer.rt ((r₀, 1) : G K 2) φ₁) := (L2.inv K 2 φ₁ s₁).2.2.1 _
  have m₀ : SymplecticTransfer.rt ((r₀, 1) : G K 2) φ₁ ∈ π.1 := rightTranslate_mem_cusp_of_absDet_eq_one hz₁ m₁ ad_r0
  have e₀ : PartialWhittakerCoefficient (χb K true) 1 (SymplecticTransfer.rt ((r₀, 1) : G K 2) φ₁) = pW w₀ W := LocalIntegrandEulerProduct.partialWhittakerCoefficient_archimedean_translate e₁ r₀
  set φ₀ := SymplecticTransfer.rt ((r₀, 1) : G K 2) φ₁ with hφ₀
  have sψ : IsSmoothBoundedCuspidal (ti φ₀) := (L2.inv K 2 φ₀ s₀).1
  have mψ : ti φ₀ ∈ π.dual.1 := comp_inverseTranspose_mem_dual hz₁ m₀ s₀.toAu
  have eψ : PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) = pW wt (fun v => tilde (W v)) := WK_false_ti_eq_pW s₀.toAu e₀
  have sD : ∀ y, IsSmoothBoundedCuspidal (lift (T 0 y) (ti φ₀)) := fun y => (Tg 0 y).sc _ sψ
  have mD : ∀ y, lift (T 0 y) (ti φ₀) ∈ π.dual.1 := fun y => (Tg 0 y).mem π.dual (dual_unit hu) _ mψ sψ
  have eD : ∀ y, PartialWhittakerCoefficient (χb K false) 1 (lift (T 0 y) (ti φ₀)) = pW (T 0 y wt) (fun v => tilde (W v)) := fun y => by
    rw [(Tg 0 y).wk _ _ _ (L2.ps_χb false) sψ, eψ, LocalIntegrandEulerProduct.lift_pureTensor (Tg 0 y).hom]
  have sy : ∀ y, IsSmoothBoundedCuspidal (ti (lift (T 0 y) (ti φ₀))) := fun y => (L2.inv K 2 _ (sD y)).1
  have my : ∀ y, ti (lift (T 0 y) (ti φ₀)) ∈ π.1 := fun y => by
    have := comp_inverseTranspose_mem_dual (π.cen_dual hz₁) (mD y) (sD y).toAu
    rwa [Cusp.dual_dual] at this
  have ey : ∀ y, PartialWhittakerCoefficient (χb K true) 1 (ti (lift (T 0 y) (ti φ₀))) = pW (wy y) W := fun y => by
    rw [WK_true_ti_eq_pW (sD y).toAu (eD y)]; simp only [LocalIntegrandEulerProduct.tilde_tilde]; rfl
  have aφ : Au φ' := hA.au
  have eχ : PartialWhittakerCoefficient (χb K true) 1 (ti φ') = pW wt' (fun v => tilde (W' v)) := funext fun g => by
    rw [hA.wt g, hA.wk, show (rationalToAdelicGL₄ K (Fin 2)) (SymplecticTransfer.Jn 2 K) = L2.LongWeylElement₂ K 2 from rfl, LocalIntegrandEulerProduct.pW_Jg_mul_iT]; rfl
  have finiteSchwartzBruhat_prod₂ : D.FiniteSchwartzBruhat (PhF Φ) := (D.isLocalBruhatFamily_of_admissible hΦ).finiteSchwartzBruhat_prod₂
  obtain ⟨Lb, Mb, Lb0, hb⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂
  obtain ⟨Lb', Mb', Lb0', hb'⟩ := exists_tenB_of_finiteSchwartzBruhat finiteSchwartzBruhat_prod₂.ft
  obtain ⟨Lt, Lt0, hten⟩ := D.pureTensor_bound_of_seminorms finiteSchwartzBruhat_prod₂
  have hL : 0 < Lt * Lb * Lb' := by positivity
  have hbL : IsBoundedLatticeSupported (PhF Φ) (Lt * Lb * Lb') Mb := tenB_of_dvd hb ⟨Lt * Lb', by ring⟩
  have hbL' : IsBoundedLatticeSupported (Ff (PhF Φ)) (Lt * Lb * Lb') Mb' := tenB_of_dvd hb' ⟨Lt * Lb, by ring⟩
  obtain ⟨Uψ, Uoψ, Ufψ⟩ := sψ.lev
  obtain ⟨Uψ', Uoψ', hUψ'⟩ := exists_open_subgroup_fix_inverseTranspose Uoψ
  have fy : ∀ y, Fix Uψ' (ti (lift (T 0 y) (ti φ₀))) := fun y => hUψ' _ (LocalIntegrandEulerProduct.fix_lift Ufψ)
  have kd : Ker Uψ (fun y => lift (T 0 y) (ti φ₀)) (fun y x => a y x) (-z₁) :=
    ker_of Tg (fun t φ h => (Tw t φ h).1) Tb ac as (dual_unit hu) sψ mψ Ufψ (π.cen_dual hz₁) (by simp [z1]) 0
  have FTy : ∀ y, FT (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) = pureTensor₃ (a y) (Ff (PhF Φ)) := fun y => by rw [D.fourier_pure_tensor, h𝓖]
  have bdt : ∀ k : ℕ, ∃ (m : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (a' : SchwartzMap (ArchimedeanRowVector K (Fin 2)) ℂ) B, D.SchwartzSeminormsBounded m B a' →
      Bd (Lt * Lb * Lb') k (C * B) (pureTensor₃ a' (PhF Φ)) ∧ Bd (Lt * Lb * Lb') k (C * B) (FT (pureTensor₃ a' (PhF Φ))) := fun k => by
    obtain ⟨m, C, C0, h⟩ := hten k
    exact ⟨m, C, C0, fun a' B hB => ⟨bd_dvd (h a' B hB).1 ⟨Lb * Lb', by ring⟩, bd_dvd (h a' B hB).2 ⟨Lb * Lb', by ring⟩⟩⟩
  have cy : ∀ y (τ : ℝ) g, ti (lift (T 0 y) (ti φ₀)) (scA (aI τ) * g) =
      Complex.exp (z₁ * τ) * ti (lift (T 0 y) (ti φ₀)) g := fun y => hz₁ _ (my y)
  have cen'' := tw_cen hz ρ
  have dat : ∀ y, ModerateGrowthDatum Uψ' (Lt * Lb * Lb') (r + ⌈|ρ|⌉₊) (ti (lift (T 0 y) (ti φ₀))) (tw φ' ρ)
      (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) Z :=
    fun y => ⟨sy y, fy y, isBoundedAutomorphic_twist aφ ρ, ⟨B', hasModerateGrowth_twist hg ρ⟩, D.sb_of_schwartzBruhat_tensor _ finiteSchwartzBruhat_prod₂, fun k => by
      obtain ⟨m, C, C0, h⟩ := bdt k
      obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m (𝓖 (a y))
      exact ⟨C * B, h _ _ hB⟩, Z0, fun τ g => by rw [cy, cen'', hZ, add_mul, Complex.exp_add]; ring⟩
  have hc : ∀ x y, ∃ c k C, ModerateGrowthStripBound μ DP μ₁ D₁ Uψ' (Lt * Lb * Lb') x y c k C (r + ⌈|ρ|⌉₊) := fun x y =>
    exists_moderateGrowthStripBound hJE μ DP μ₁ D₁ _ _ x y _ hn hμ hDP hμ₁ hD₁ Uoψ' hL
  have Hex := fun y => exists_strip_bound_of_moderateGrowth (Q := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I))
    (A₁ := fun s => (s - t * Complex.I) / nd K (Fin 2)) (A₀ := fun s => (s - 1 - t * Complex.I) / nd K (Fin 2))
    (by fun_prop) (by fun_prop) (by fun_prop) hc (dat y) (killDual hn ez _ _ _ _ _)
  choose H Hd H1 H2 Hb using Hex
  obtain ⟨σ₁, hσ₁⟩ := unfolding_glTwo_moderateGrowth hD hC hD2 hDP hDN Uoψ' hL r
  obtain ⟨σ₂, hσ₂⟩ := Ker.kernel_unfolding_glTwo_moderateGrowth hD hC hD2 hDP hDN Uoψ hL r
  set rr : ℕ := Module.finrank ℝ (ArchimedeanRowVector K (Fin 2)) + 1 with hrr
  have yi : Integrable (fun y : ArchimedeanRowVector K (Fin 2) => (1 + ‖y‖) ^ (-(rr : ℝ))) (μI K (Fin 2)) := y_int rr (by omega)
  set Q : ℂ → ℂ := fun s => (s - 1 - t * Complex.I) * (s - t * Complex.I) with hQ
  have hmL : ∀ s' : ℂ, s'.re < 0 → Measurable fun y => H y s' := fun s' hs' => by
    have e : (fun y => H y s') = fun y => Q s' * EqualRankIntegral₂ μ DP (lift (T 0 y) (ti φ₀)) (ti (tw φ' ρ)) (pureTensor₃ (a y) (Ff (PhF Φ))) (1 - s') :=
      funext fun y => by rw [H2 y s' hs', comp_inverseTranspose_involutive, FTy]
    rw [e]
    exact (measurable_parametric_setIntegral (kd.continuous_parametric_rankinSelberg_integrand hbL' (isBoundedAutomorphic_inverseTranspose (isBoundedAutomorphic_twist aφ ρ)).cont (1 - s'))).const_mul _
  have hmA : ∀ s', Measurable fun y => H y s' := meas_left Hd hmL
  refine ⟨fun s => ∫ y, H y (s + ρ) ∂μI K (Fin 2), max (max σ₁ σ₂) (max (1 - ρ) (1 + ρ)), ?_,
    fun s hs1 => ⟨fun a' ha' => ?_, ?_⟩⟩
  · refine int_ent (H := fun y s => H y (s + ρ)) (fun y => (Hd y).comp (differentiable_id.add_const _))
      (fun s _ => hmA _) fun a b => ?_
    obtain ⟨c', k, C, hJ⟩ := hc (a + ρ) (b + ρ)
    obtain ⟨m, C₂, C₂0, h2⟩ := bdt k
    obtain ⟨m', C₄, C₄0, h4⟩ := D.schwartzSeminormsBounded_continuousLinearMap 𝓖 m
    obtain ⟨C₃, N₃, h3⟩ := exists_seminorm_polynomial_bound as m'
    obtain ⟨C₅, C₅0, h5⟩ := exists_sem_bound_ti (K := K) (n := 2) k
    obtain ⟨k', N, C₁, h1⟩ := Tb k (N₃ + rr)
    obtain ⟨B₀, hB₀⟩ := sψ.bd k'
    refine ⟨fun y => |C * (C₅ * (C₁ * B₀)) * B' * (C₂ * (C₄ * C₃))| * (1 + ‖y‖) ^ (-(rr : ℝ)),
      fun s => ‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin 2)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin 2)‖,
      yi.const_mul _, fun y => by positivity, by fun_prop, fun y s ha hb => ?_⟩
    have hsem := h5 _ _ (sD y).sm (h1 0 y (ti φ₀) B₀ sψ hB₀)
    have hbd := h2 _ _ (h4 _ _ (h3 y))
    have hH := Hb y (a + ρ) (b + ρ) c' k C hJ _ B' _ hsem (hasModerateGrowth_twist hg ρ) hbd.1 hbd.2 (s + ρ) (by simp; linarith) (by simp; linarith)
    refine hH.trans ?_
    have ey : (1 + ‖y‖) ^ (-((N₃ + rr : ℕ) : ℝ)) * (1 + ‖y‖) ^ N₃ = (1 + ‖y‖) ^ (-(rr : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (rp y)]; congr 1; push_cast; ring
    have P0 : 0 ≤ ‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin 2)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin 2)‖ := by
      positivity
    have e : C * (C₅ * (C₁ * (1 + |(0 : ℝ)|) ^ N * (1 + ‖y‖) ^ (-((N₃ + rr : ℕ) : ℝ)) * B₀)) * B' *
        (C₂ * (C₄ * (C₃ * (1 + ‖y‖) ^ N₃))) *
        (‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin 2)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin 2)‖) =
        (C * (C₅ * (C₁ * B₀)) * B' * (C₂ * (C₄ * C₃))) * (1 + ‖y‖) ^ (-(rr : ℝ)) *
        (‖Q (s + ρ)‖ + ‖(s + ρ - t * Complex.I) / nd K (Fin 2)‖ + ‖(s + ρ - 1 - t * Complex.I) / nd K (Fin 2)‖) := by
      rw [← ey]; simp only [abs_zero, add_zero, one_pow, mul_one]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_pos_of_pos (rp y) _).le) P0
  all_goals have q1 : σ₁ < s.re := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hs1)
  all_goals have q2 : σ₂ < s.re := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hs1)
  all_goals have q3 : 1 - ρ < s.re := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hs1)
  all_goals have q4 : 1 + ρ < s.re := (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hs1)
  all_goals have h1W : ∀ v, W v ∈ Wh (π.loc v) (psi v) := fun v => by simpa [ψb] using hW.1 v
  all_goals have gw := fun v => LocalIntegrandEulerProduct.GW_psi_of_generic_true (hl v).1 (hl v).2.2
  · have Dl : EulerProductLocalData psi W W' Φ := ⟨hn, fun v => (gw v).cont (h1W v), hA.cont, fun v => (hΦ.1 v).1.continuous,
      fun v u hu g => RankinSelbergTheory.whittaker_unipotent_mul₅ (h1W v) hu g, hA.eqv, hW.2, hA.ae, hΦ.2⟩
    have perY : ∀ y, EqualRankIntegral₂ μ DP (ti (lift (T 0 y) (ti φ₀))) φ' (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) s =
        c * (∫ x, wy y x * w' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s ∂ν) * a' := fun y => by
      have hΦc : Continuous (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) := ((𝓖 (a y)).continuous.comp inf_cont).mul (hb.cont.comp fin_cont)
      have hΦb : ∀ k : ℕ, ∃ A, Bd (Lt * Lb * Lb') k A (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ)) := fun k => by
        obtain ⟨m, C, C0, h⟩ := bdt k
        obtain ⟨B, hB⟩ := D.exists_schwartzSeminormsBounded m (𝓖 (a y))
        exact ⟨C * B, (h _ _ hB).1⟩
      obtain ⟨hi, he⟩ := hσ₁ s q1 _ φ' _ z₁ B' (sy y) (fy y) z1 (cy y) aφ hg hΦc hΦb true
      have key : ∀ g, PartialWhittakerCoefficient (χb K true) 1 (ti (lift (T 0 y) (ti φ₀))) g * PartialWhittakerCoefficient (χb K !true) 1 φ' g *
          (pureTensor₃ (⇑(𝓖 (a y))) (PhF Φ) (lr g) * ((ad g : ℝ) : ℂ) ^ s) =
          pW (fun x => wy y x * w' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s) (LocalRankinSelbergIntegrand W W' Φ s) g := fun g => by
        rw [← Dl.global_integrand_eq_pureTensor_equalRank (wy y) w' (fun x => (𝓖 (a y)) (eI x)) s g, ey, Bool.not_true, hA.wk]
        simp only [pW, pureTensor₃, inf_lr]
      rw [he, setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key g]
      refine Dl.euler' hEc s (fun hv => ?_) (by simpa only [← funext key] using hi) a' ha'
      have hW0 : ∀ v, W v ≠ 0 := fun v z => hv v (by funext g; simp [LocalRankinSelbergIntegrand, z])
      obtain ⟨a₁, ha₁⟩ := LocalIntegrandEulerProduct.ex_pt hW.2 hW0
      obtain ⟨wc₁, wN₁⟩ := arch_cont (sy y) (ey y) ha₁
      refine ⟨((wc₁.mul wc').mul ((𝓖 (a y)).continuous.comp continuous_archimedeanLastRow)).mul (cpow_cont _), fun u hu x => ?_⟩
      rw [wN₁ u hu, wN' u hu, archimedeanLastRow_unipotent_mul hu x hn, archimedeanAbsDet_unipotent_mul hu]
      linear_combination (wy y x * w' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s) * archimedeanCharacter_true_mul_false u
    have E : ∀ y, H y (s + ρ) = (Q (s + ρ) * c * a') *
        (∫ x, wy y x * w' x * (𝓖 (a y)) (eI x) * ((adI x : ℝ) : ℂ) ^ s ∂ν) := fun y => by
      rw [H1 y (s + ρ) (by simp; linarith), JJ_tw_add, perY y]; ring
    show ∫ y, H y (s + ρ) ∂μI K (Fin 2) = _
    rw [integral_congr_ae (.of_forall E), integral_const_mul]
    simp only [Ψ, hQ]
    ring
  · obtain ⟨-, hI, heq⟩ := hσ₂ s q2 (fun y => lift (T 0 y) (ti φ₀)) (fun y x => a y x) (-z₁) (Ff (PhF Φ)) Mb' (ti φ') B'
      kd hbL' (isBoundedAutomorphic_inverseTranspose aφ) (hasModerateGrowth_inverseTranspose hg) false
    have hatΦ := D.admΦ_hat hΦ
    have Dl' : EulerProductLocalData (fun v => (psi v)⁻¹) (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) :=
      ⟨hn, fun v => LocalIntegrandEulerProduct.tilde_cont ((gw v).cont (h1W v)), fun v => LocalIntegrandEulerProduct.tilde_cont (hA.cont v),
        fun v => (hatΦ.1 v).1.continuous,
        fun v u hu g => LocalIntegrandEulerProduct.tilde_N (ψ := (psi v)⁻¹) (fun u hu g => by rw [inv_inv]; exact RankinSelbergTheory.whittaker_unipotent_mul₅ (h1W v) hu g) u hu g,
        fun v u hu g => by rw [inv_inv]; exact LocalIntegrandEulerProduct.tilde_N (ψ := psi v) (fun u hu g => hA.eqv v u hu g) u hu g,
        LocalIntegrandEulerProduct.aeS_tilde hW.2, LocalIntegrandEulerProduct.aeS_tilde hA.ae, hatΦ.2⟩
    have key : ∀ g, PartialWhittakerCoefficient (χb K false) 1 (AK' (fun y => lift (T 0 y) (ti φ₀)) fun y x => a y x) g * PartialWhittakerCoefficient (χb K !false) 1 (ti φ') g *
        ρE (Ff (PhF Φ)) s g = pW (fun x => f x * wt' x * (D.cS K 2)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
          (LocalRankinSelbergIntegrand (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) s) g := fun g => by
      rw [← Dl'.global_integrand_eq_pureTensor_equalRank f wt' (fun _ => (D.cS K 2)⁻¹) s g]
      have e1 : PartialWhittakerCoefficient (χb K false) 1 (AK' (fun y => lift (T 0 y) (ti φ₀)) fun y x => a y x) g =
          f g.1 * ((adI g.1 : ℝ) : ℂ) ^ (-(((0 : ℝ) : ℂ) * Complex.I)) * PartialWhittakerCoefficient (χb K false) 1 (ti φ₀) (1, g.2) := (Tw 0 (ti φ₀) sψ).2 g.1 g.2
      have ffe : Ff (PhF Φ) (fin (lr g)) = (D.cS K 2)⁻¹ * PhF (fun v => hat (psi v) (Φ v)) (fin (lr g)) := by
        have := D.prod_localFourier_eq_finiteAdelicFourierTransform hΦ (fin (lr g))
        rw [show D.pf (fun v => hat (psi v) (Φ v)) = PhF (fun v => hat (psi v) (Φ v)) from rfl,
          show D.pf Φ = PhF Φ from rfl] at this
        rw [this, ← mul_assoc, inv_mul_cancel₀ cS0, one_mul]
      rw [e1, eψ, Bool.not_false, eχ]
      simp only [ρE, pW, ffe, wt1, one_mul, Complex.ofReal_zero, zero_mul, neg_zero, Complex.cpow_zero, mul_one]
    have hI' : IntegrableOn (pW (fun x => f x * wt' x * (D.cS K 2)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
        (LocalRankinSelbergIntegrand (fun v => tilde (W v)) (fun v => tilde (W' v)) (fun v => hat (psi v) (Φ v)) s)) DN μ := by
      simpa only [← funext key] using hI
    obtain ⟨a₀, ha₀, e₀⟩ := Dl'.euler hEc s (f := fun x => f x * wt' x * (D.cS K 2)⁻¹ * ((adI x : ℝ) : ℂ) ^ s)
      (fun _ => ⟨((fc.mul wtc').mul continuous_const).mul (cpow_cont _), fun u hu x => by
        simp only [archimedeanAbsDet_unipotent_mul hu]; linear_combination ((D.cS K 2)⁻¹ * ((adI x : ℝ) : ℂ) ^ s) * fw u hu x⟩) hI'
      (fun z => by
        have := congrFun z 1
        simp [f1, wt1', archimedeanAbsDet_one, cS0] at this)
    refine ⟨a₀, ha₀, ?_⟩
    have E : ∀ y, H y (1 - s + ρ) = Q (1 - s + ρ) *
        EqualRankIntegral₂ μ DP (lift (T 0 y) (ti φ₀)) (ti φ') (pureTensor₃ (a y) (Ff (PhF Φ))) s := fun y => by
      rw [H2 y (1 - s + ρ) (by simp; linarith), comp_inverseTranspose_involutive, FTy, show 1 - (1 - s + ρ) = s - ρ by ring, JJ_ti_tw_sub]
    show ∫ y, H y (1 - s + ρ) ∂μI K (Fin 2) = _
    rw [integral_congr_ae (.of_forall E), integral_const_mul, heq,
      setIntegral_congr_fun₀ hDN.nullMeasurableSet fun g _ => key g, e₀]
    have I2 : ∫ x, f x * wt' x * (D.cS K 2)⁻¹ * ((adI x : ℝ) : ℂ) ^ s ∂ν =
        ∫ x, f x * (D.cS K 2)⁻¹ * wt' x * ((adI x : ℝ) : ℂ) ^ (s - 0) ∂ν :=
      integral_congr_ae (.of_forall fun x => by simp only [sub_zero]; ring)
    rw [I2]
    simp only [hQ]
    ring
end RankinSelbergTheory.EqualRankIntegral
end
end
