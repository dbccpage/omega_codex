import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.GoodModelTransport
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.CasimirEigenvalue
import Gln.Functoriality.SmallRank.AutomorphicForms.ModerateGrowthGL2.BoundedAndSmooth
import Gln.Functoriality.SmallRank.Assembly.CuspForms.FunctionsAndRepresentations
import Gln.Functoriality.SmallRank.RealGroups.Capelli.SmoothFamilies
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Determinant
import Gln.Functoriality.SmallRank.RealGroups.Capelli.DifferentialOperators
import Gln.Functoriality.SmallRank.RealGroups.Capelli.Eigenfunctional
import Gln.Functoriality.SmallRank.RealGroups.Capelli.KFiniteVectors
import Gln.Functoriality.SmallRank.TraceFormula.JacquetLanglandsSpectral.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalSpectrum.QuotientComparison
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.StatementComparison
section
open Matrix Complex NumberField Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.KFiniteVectors₂
open AutomorphicRepresentationsGL (Cusp jR lieDerivativeAlong matrixExpGL IsRightTranslationFinite StandardMaximalCompactAdelic IsGKModuleMap SmoothG RP GA)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero)
open SymplecticTransfer (rt)
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin 2)}
abbrev Wm : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
theorem rot_e (θ : ℝ) : QuaternionJacquetLanglands.rot θ = matrixExpGL Wm θ := Units.ext (AutomorphicRepresentationsGL.CM.exp_W θ).symm
section fin
variable {H : Type} [Group H] {S : Set H} {a b : H → ℂ}
theorem finU_add (ha : IsRightTranslationFinite S a) (hb : IsRightTranslationFinite S b) : IsRightTranslationFinite S (a + b) := by
  unfold IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k a) '' S) ⊔
    Submodule.span ℂ ((fun k => rt k b) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, hk, rfl⟩) (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem finU_smul (c : ℂ) (ha : IsRightTranslationFinite S a) : IsRightTranslationFinite S (c • a) := by
  unfold IsRightTranslationFinite at *
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((fun k => rt k a) '' S)) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, hk, rfl⟩)
theorem finU_zero : IsRightTranslationFinite S (0 : H → ℂ) := by
  unfold IsRightTranslationFinite
  refine Submodule.finiteDimensional_of_le (S₂ := ⊥) (Submodule.span_le.2 ?_)
  rintro _ ⟨k, hk, rfl⟩
  exact (Submodule.mem_bot ℂ).2 rfl
end fin
variable (π) in
def KFiniteSubspace : Submodule ℂ (GA F (Fin 2) → ℂ) where
  carrier := π.fin
  add_mem' ha hb := ⟨π.1.add_mem ha.1 hb.1, finU_add ha.2 hb.2⟩
  zero_mem' := ⟨π.1.zero_mem, finU_zero⟩
  smul_mem' c _ ha := ⟨π.1.smul_mem c ha.1, finU_smul c ha.2⟩
theorem mem_kFiniteSubspace {ψ} : ψ ∈ KFiniteSubspace π ↔ ψ ∈ π.fin := Iff.rfl
theorem gen (w : RP F) (X : Matrix (Fin 2) (Fin 2) ℝ) {ψ} (h : ψ ∈ π.fin) :
    ∃ ψ' ∈ KFiniteSubspace π, ∀ g, HasDerivAt (fun t : ℝ => ψ (g * jR w (matrixExpGL X t))) (ψ' g) 0 := by
  obtain ⟨M, irr, sub⟩ := (LocalHarmonicAnalysis.flathAll F 2 π).re w
  have key : ∀ ψ ∈ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T},
      ∃ ψ' ∈ KFiniteSubspace π, ∀ g, HasDerivAt (fun t : ℝ => ψ (g * jR w (matrixExpGL X t))) (ψ' g) 0 := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨T, hT, hf, f, hf0, rfl⟩ := hφ
      exact ⟨T (lieDerivativeAlong (.id _) X f), hf _ ((irr.1 f hf0).2.2.2 X), (hT f hf0).2.2 X⟩
    | zero => exact ⟨0, (KFiniteSubspace π).zero_mem, fun g => hasDerivAt_const _ _⟩
    | add a b _ _ ha hb =>
      obtain ⟨a', ma, da⟩ := ha
      obtain ⟨b', mb, db⟩ := hb
      exact ⟨a' + b', (KFiniteSubspace π).add_mem ma mb, fun g => (da g).add (db g)⟩
    | smul c a _ ha =>
      obtain ⟨a', ma, da⟩ := ha
      exact ⟨c • a', (KFiniteSubspace π).smul_mem c ma, fun g => (da g).const_mul c⟩
  exact key _ (sub h)
theorem rightTranslate_mem_kFiniteSubspace (w : RP F) {k} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin 2)) {ψ} (h : ψ ∈ π.fin) : rt (jR w k) ψ ∈ KFiniteSubspace π := by
  obtain ⟨M, irr, sub⟩ := (LocalHarmonicAnalysis.flathAll F 2 π).re w
  have key : ∀ ψ ∈ Submodule.span ℂ {φ | ∃ T, IsGKModuleMap (jR w) M π.1 T ∧ (∀ f ∈ M, T f ∈ π.fin) ∧ φ ∈ M.map T},
      rt (jR w k) ψ ∈ KFiniteSubspace π := fun ψ hψ => by
    induction hψ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨T, hT, hf, f, hf0, rfl⟩ := hφ
      rw [← (hT f hf0).2.1 k hk]
      exact hf _ ((irr.1 f hf0).2.2.1 k hk)
    | zero => exact (KFiniteSubspace π).zero_mem
    | add a b _ _ ha hb => exact (KFiniteSubspace π).add_mem ha hb
    | smul c a _ ha => exact (KFiniteSubspace π).smul_mem c ha
  exact key _ (sub h)
theorem lie_has (w X) {ψ} (h : ψ ∈ π.fin) (g) :
    HasDerivAt (fun t : ℝ => ψ (g * jR w (matrixExpGL X t))) (lieDerivativeAlong (jR w) X ψ g) 0 := by
  obtain ⟨ψ', -, d⟩ := gen w X h
  exact (d g).differentiableAt.hasDerivAt
theorem lie_mem (w X) {ψ} (h : ψ ∈ π.fin) : lieDerivativeAlong (jR w) X ψ ∈ KFiniteSubspace π := by
  obtain ⟨ψ', m, d⟩ := gen w X h
  rwa [show lieDerivativeAlong (jR w) X ψ = ψ' from funext fun g => (d g).deriv]
theorem lie_add (w X) {a b} (ha : a ∈ π.fin) (hb : b ∈ π.fin) :
    lieDerivativeAlong (jR w) X (a + b) = lieDerivativeAlong (jR w) X a + lieDerivativeAlong (jR w) X b :=
  funext fun g => ((lie_has w X ha g).add (lie_has w X hb g)).deriv
theorem lie_smul (w X) (c : ℂ) {a} (ha : a ∈ π.fin) : lieDerivativeAlong (jR w) X (c • a) = c • lieDerivativeAlong (jR w) X a :=
  funext fun g => ((lie_has w X ha g).const_mul c).deriv
theorem dS_eq_lieD (w : RP F) (ε : ℂ) (ψ) : dS (jR w) ε ψ =
    (1 / 2 : ℂ) • (lieDerivativeAlong (jR w) !![1, 0; 0, -1] ψ + (ε * I) • lieDerivativeAlong (jR w) !![0, 1; 1, 0] ψ) :=
  funext fun g => by simp [dS]; ring
theorem lieDerivative_mem_kFiniteSubspace (w ε) {ψ} (h : ψ ∈ π.fin) : dS (jR w) ε ψ ∈ KFiniteSubspace π := by
  rw [dS_eq_lieD]
  exact (KFiniteSubspace π).smul_mem _ ((KFiniteSubspace π).add_mem (lie_mem w _ h) ((KFiniteSubspace π).smul_mem _ (lie_mem w _ h)))
theorem jR_comm_of_ne {w w' : RP F} (h : w ≠ w') (a b : RealGL2) :
    jR (ι := Fin 2) w a * jR w' b = jR w' b * jR w a := by
  refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
  · by_cases e1 : u = w
    · subst e1; simp [jR, Pi.mulSingle_eq_of_ne h]
    · simp [jR, Pi.mulSingle_eq_of_ne e1]
  · simp [jR]
  · simp [jR]
theorem weight_rightTranslate_of_ne {w w' : RP F} (hne : w ≠ w') {m u} (hu : Wt (jR w) m u) (x : RealGL2) : Wt (jR w) m (rt (jR w' x) u) := fun g θ => by
  simp only [rt]
  rw [mul_assoc, jR_comm_of_ne hne, ← mul_assoc, hu]
theorem wt_lie {w w' : RP F} (hne : w ≠ w') {m u} (hu : Wt (jR w) m u) (X) : Wt (jR w) m (lieDerivativeAlong (jR w') X u) := fun g θ => by
  simp only [lieDerivativeAlong]
  rw [← deriv_const_mul_field]
  congr 1
  funext t
  rw [mul_assoc, jR_comm_of_ne hne, ← mul_assoc, hu]
theorem weight_dS_of_ne {w w' : RP F} (hne : w ≠ w') {m u} (hu : Wt (jR w) m u) (ε) : Wt (jR w) m (dS (jR w') ε u) := fun g θ => by
  simp only [dS]
  rw [wt_lie hne hu _ g θ, wt_lie hne hu _ g θ]
  ring
theorem wt_add {H : Type} [Group H] {j : RealGL2 →* H} {m} {a b : H → ℂ} (ha : Wt j m a) (hb : Wt j m b) : Wt j m (a + b) := fun g θ => by
  simp only [Pi.add_apply, ha g θ, hb g θ]; ring
theorem wt_smul {H : Type} [Group H] {j : RealGL2 →* H} {m} {a : H → ℂ} (c : ℂ) (ha : Wt j m a) : Wt j m (c • a) := fun g θ => by
  simp only [Pi.smul_apply, smul_eq_mul, ha g θ]; ring
theorem wt_zero {H : Type} [Group H] {j : RealGL2 →* H} {m} : Wt j m (0 : H → ℂ) := fun g θ => by simp
theorem wt_of_eig (w : RP F) (Wm) {u} (h : u ∈ π.fin) {c : ℂ} (e : ∀ g, lieDerivativeAlong (jR w) Wm u g = c * u g) (g) (θ : ℝ) :
    u (g * jR w (matrixExpGL Wm θ)) = cexp (c * θ) * u g := by
  let f : ℝ → ℂ := fun θ => u (g * jR w (matrixExpGL Wm θ))
  have d : ∀ θ, HasDerivAt f (c * f θ) θ := fun θ => by
    have a := lie_has w Wm h (g * jR w (matrixExpGL Wm θ))
    rw [e] at a
    have b : HasDerivAt (fun t : ℝ => u (g * jR w (matrixExpGL Wm θ) * jR w (matrixExpGL Wm t))) (c * f θ) (θ - θ) := by simpa [f] using a
    have := b.comp_sub_const θ θ
    refine this.congr_of_eventuallyEq (.of_forall fun x => ?_)
    simp only [f, mul_assoc, ← map_mul, ← expG_add, add_sub_cancel]
  let k : ℝ → ℂ := fun θ => cexp (-(c * θ)) * f θ
  have dk : ∀ θ, HasDerivAt k 0 θ := fun θ => by
    have a : HasDerivAt (fun t : ℝ => cexp (-(c * t))) (cexp (-(c * θ)) * (-(c * 1))) θ :=
      ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul c).neg.cexp
    have b := a.mul (d θ)
    rw [show cexp (-(c * θ)) * (-(c * 1)) * f θ + cexp (-(c * θ)) * (c * f θ) = 0 by ring] at b
    exact b
  have := is_const_of_deriv_eq_zero (fun θ => (dk θ).differentiableAt) (fun θ => (dk θ).deriv) θ 0
  simp only [k, f, expG_zero, map_one, mul_one, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at this
  rw [← this, ← mul_assoc, ← Complex.exp_add]
  simp
end QuaternionJacquetLanglands.KFiniteVectors₂
end
end
section
open Matrix Complex NumberField Filter Topology
open scoped Classical
open NumberField.InfinitePlace.Completion
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.KFiniteVectors₂
open AutomorphicRepresentationsGL (Cusp jR lieDerivativeAlong matrixExpGL IsRightTranslationFinite StandardMaximalCompactAdelic IsGKModuleMap SmoothG RP GA)
open AutomorphicRepresentationsGL.Loc (expG_add expG_zero)
open AutomorphicRepresentationsGL.CM (LieDerivativeGL G2R smoothG_LD lieDerivativeGL_add lieDerivativeGL_smul₂ LD_add_left)
open SymplecticTransfer (rt)
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin 2)}
theorem rotation_mem_integralUnitaryLevel (θ : ℝ) : matrixExpGL Wm θ ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin 2) := by
  rw [← rot_e]
  refine Subgroup.subset_closure ?_
  show (QuaternionJacquetLanglands.rot θ).valᴴ * (QuaternionJacquetLanglands.rot θ).val = 1
  have e : (QuaternionJacquetLanglands.rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
  have c := Real.sin_sq_add_cos_sq θ
  rw [e]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose] <;> nlinarith
theorem eta_mem_integralUnitaryLevel : eta ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin 2) := by
  refine Subgroup.subset_closure ?_
  show eta.valᴴ * eta.val = 1
  have e : eta.val = !![1, 0; 0, -1] := rfl
  rw [e]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose]
theorem jR_mem_KA (w : RP F) {k} (hk : k ∈ AutomorphicRepresentationsGL.UnitaryMaximalCompact ℝ (Fin 2)) : jR w k ∈ StandardMaximalCompactAdelic F 2 := by
  refine AutomorphicRepresentationsGL.Loc.mem_adelicMaximalCompact.2 ⟨fun u => ?_, fun u => ?_, ?_⟩
  · by_cases e : u = w
    · subst e; simpa [jR] using hk
    · simp [jR, Pi.mulSingle_eq_of_ne e]
  · simp [jR]
  · simp [jR]
theorem eig (w : RP F) {B : Submodule ℂ (GA F (Fin 2) → ℂ)} (hB : B ≤ KFiniteSubspace π)
    (hr : ∀ θ, ∀ ψ ∈ B, rt (jR w (matrixExpGL Wm θ)) ψ ∈ B) {φ} (hφ : φ ∈ B) (h0 : φ ≠ 0) :
    ∃ u ∈ B, u ≠ 0 ∧ ∃ m : ℤ, Wt (jR w) m u := by
  let V : Submodule ℂ (GA F (Fin 2) → ℂ) := Submodule.span ℂ (Set.range fun θ : ℝ => rt (jR w (matrixExpGL Wm θ)) φ)
  have VB : V ≤ B := Submodule.span_le.2 (by rintro _ ⟨θ, rfl⟩; exact hr θ φ hφ)
  have hfin : FiniteDimensional ℂ V := by
    have := (hB hφ).2
    unfold IsRightTranslationFinite at this
    refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_) (S₂ := Submodule.span ℂ ((fun k => rt k φ) '' (StandardMaximalCompactAdelic F 2)))
    rintro _ ⟨θ, rfl⟩
    exact Submodule.subset_span ⟨_, jR_mem_KA w (rotation_mem_integralUnitaryLevel θ), rfl⟩
  have hV : ∀ θ, ∀ u ∈ V, rt (jR w (matrixExpGL Wm θ)) u ∈ V := fun θ u hu => by
    induction hu using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨θ', rfl⟩ := h
      refine Submodule.subset_span ⟨θ + θ', ?_⟩
      funext g
      simp only [rt]
      rw [expG_add, map_mul, mul_assoc]
    | zero => exact V.zero_mem
    | add a b _ _ ha hb => exact V.add_mem ha hb
    | smul c a _ ha => exact V.smul_mem c ha
  have hcl : IsClosed (V : Set (GA F (Fin 2) → ℂ)) := Submodule.closed_of_finiteDimensional V
  have hL : ∀ u ∈ V, lieDerivativeAlong (jR w) Wm u ∈ V := fun u hu => by
    have lim : Tendsto (fun n : ℕ => ((n : ℂ) + 1) • (rt (jR w (matrixExpGL Wm (1 / ((n : ℝ) + 1)))) u - u)) atTop
        (𝓝 (lieDerivativeAlong (jR w) Wm u)) := by
      refine tendsto_pi_nhds.2 fun g => ?_
      have a := hasDerivAt_iff_tendsto_slope.1 (lie_has w Wm (hB (VB hu)) g)
      have b : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, .of_forall fun n => by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          exact this.ne'⟩
      refine (a.comp b).congr fun n => ?_
      simp [slope, rt, expG_zero]
    exact hcl.mem_of_tendsto lim (.of_forall fun n => V.smul_mem _ (V.sub_mem (hV _ u hu) hu))
  let A : V →ₗ[ℂ] V :=
    { toFun := fun v => ⟨_, hL v.1 v.2⟩
      map_add' := fun a b => Subtype.ext (lie_add w _ (hB (VB a.2)) (hB (VB b.2)))
      map_smul' := fun c a => Subtype.ext (lie_smul w _ c (hB (VB a.2))) }
  have mφ : φ ∈ V := Submodule.subset_span ⟨0, by funext g; simp [rt, expG_zero]⟩
  have : Nontrivial V := ⟨⟨⟨φ, mφ⟩, 0, fun e => h0 (congrArg Subtype.val e)⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue A
  obtain ⟨u, hu⟩ := hc.exists_hasEigenvector
  have e : ∀ g, lieDerivativeAlong (jR w) Wm u.1 g = c * u.1 g := fun g => congrFun (congrArg Subtype.val hu.apply_eq_smul) g
  have hu0 : u.1 ≠ 0 := fun z => hu.2 (Subtype.ext z)
  have mu := hB (VB u.2)
  obtain ⟨g, hg⟩ := Function.ne_iff.1 hu0
  have h2 := wt_of_eig w Wm mu e g (2 * Real.pi)
  rw [show matrixExpGL Wm (2 * Real.pi) = 1 from TotallyRealModularity.Lo.rot_two, map_one, mul_one] at h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 (mul_right_cancel₀ hg ((one_mul _).trans h2)).symm
  have pi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have cn : c = n * I := by
    apply mul_right_cancel₀ pi
    push_cast at hn
    linear_combination hn
  refine ⟨u.1, VB u.2, hu0, n, fun g θ => ?_⟩
  rw [rot_e, wt_of_eig w Wm mu e g θ, cn]
  congr 2
  ring
theorem fin_inf (π : Cusp F (Fin 2)) : ∀ ψ ∈ π.fin, ∀ τ, RamanujanSelberg.HasInfCharProductModel τ ψ (π.inf τ) :=
  RamanujanSelberg.kFiniteVectorInfChar RamanujanSelberg.capAlg RamanujanSelberg.capCalc RamanujanSelberg.capelliOnPrincipalSeries_holds RamanujanSelberg.stdS RamanujanSelberg.smT F 2 π
theorem inf_wt (hW : IsWeightTwo π) (τ : F →+* ℂ) (h : (InfinitePlace.mk τ).IsReal) : π.inf τ = {1 / 2, -1 / 2} := by
  rw [AutomorphicRepresentationsGL.Cusp.inf, dif_pos h, hW.2 ⟨_, h⟩]
  simp [AutomorphicRepresentationsGL.pz, AutomorphicRepresentationsGL.restrictRealParameterToComplex]
theorem infAt (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (w : RP F) : RamanujanSelberg.InfAt (jR w) ψ {1 / 2, -1 / 2} := by
  obtain ⟨w, hw⟩ := w
  obtain ⟨τ, rfl⟩ : ∃ τ, w = InfinitePlace.mk τ := ⟨w.embedding, (InfinitePlace.mk_embedding w).symm⟩
  have := fin_inf π ψ hψ τ
  rw [inf_wt hW τ hw, RamanujanSelberg.HasInfCharProductModel, dif_pos hw] at this
  exact this
theorem sm (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (w : RP F) (g) : SmoothG fun h => ψ (g * jR w h) := by
  obtain ⟨Φ, a, b⟩ := (infAt hW hψ w).2.1 g
  exact ⟨Φ, a, b⟩
theorem sel [IsTotallyReal F] (hM : GT.Main) (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (h0 : ψ ≠ 0) (w : RP F) {m : ℤ}
    (hw : Wt (jR w) m ψ) : 2 ≤ |m| ∧ Even m := by
  obtain ⟨e, hE⟩ := GT.isoA F
  have hE' : RamanujanSelberg.IsAdelicModelComparison (n := 2) e := hE
  have cu : GT.IsCusp fun g => ψ (e g) := GT.isoD GT.isoB GT.sanDom F e ψ hE (GT.bdd F π hW.1 ψ hψ h0)
  obtain ⟨w, hw'⟩ := w
  have hj := (GT.isoB F e hE).2.2.1 ⟨w, hw'⟩
  obtain ⟨τ, rfl⟩ : ∃ τ, w = InfinitePlace.mk τ := ⟨w.embedding, (InfinitePlace.mk_embedding w).symm⟩
  have hI := (RamanujanSelberg.infE RamanujanSelberg.isoB F 2 e ψ τ _ hE').2 (fin_inf π ψ hψ τ)
  rw [inf_wt hW τ hw'] at hI
  have h1 := hI.1 (ringEquivRealOfIsReal hw')
  rcases (hM F (.inl inferInstance)).2.2.1 _ _ hw' m 0 cu h1.2.1 (fun θ g => by
      show ψ (e (g * _)) = _
      rw [map_mul, hj]
      have := hw (e g) θ
      rw [rot_e] at this
      exact this)
    (fun g => (TotallyRealModularity.Up.casimir_eq_zero_of_infinitesimalCharacter _ h1 g).trans (by simp)) with ⟨x, p, q⟩ | ⟨k, p, q, r, s⟩
  · have : x = 0 := by exact_mod_cast q.symm
    linarith
  · have k2 : k = 2 := by
      have : k * (2 - k) = 0 := by
        have : ((k * (2 - k) : ℤ) : ℂ) = 0 := by push_cast; linear_combination -4 * s
        exact_mod_cast this
      rcases mul_eq_zero.1 this with h | h <;> omega
    subst k2
    exact ⟨q, by simpa [Int.even_sub] using r⟩
theorem lower (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (w : RP F) {m : ℤ} (hw : Wt (jR w) m ψ) :
    Wt (jR w) (m - 2) (dS (jR w) (-1) ψ) ∧ (m ≠ 0 → m ≠ 2 → dS (jR w) (-1) ψ = 0 → ψ = 0) := by
  let f : RP F → GA F (Fin 2) → TotallyRealModularity.Lo.S := fun w g => ⟨fun x => ψ (g * jR w x), sm hW hψ w g⟩
  have Wf : ∀ g, TotallyRealModularity.Lo.RightDerivationRotation (f w g) = ((m : ℂ) * I) • f w g := fun g => TotallyRealModularity.Lo.W_of fun θ x => by
    show ψ (g * jR w (x * TotallyRealModularity.Lo.rot θ)) = _ * ψ (g * jR w x)
    rw [map_mul, ← mul_assoc]
    have := hw (g * jR w x) θ
    rwa [rot_e] at this
  have Lf : ∀ g x, (TotallyRealModularity.Lo.Lw (f w g)).1 x = 2 * dS (jR w) (-1) ψ (g * jR w x) := fun g x => by
    have a := TotallyRealModularity.Lo.lie_mul_eq_lD (j := jR w) (φ := ψ) !![1, 0; 0, -1] g x
    have b := TotallyRealModularity.Lo.lie_mul_eq_lD (j := jR w) (φ := ψ) !![0, 1; 1, 0] g x
    have c : dS (jR w) (-1) ψ (g * jR w x) = (GT.lie (jR w) !![1, 0; 0, -1] ψ (g * jR w x) +
      -1 * I * GT.lie (jR w) !![0, 1; 1, 0] ψ (g * jR w x)) / 2 := rfl
    rw [c, a, b]
    show AutomorphicRepresentationsGL.Loc.lD _ (fun x => ψ (g * jR w x)) x - I * AutomorphicRepresentationsGL.Loc.lD _ (fun x => ψ (g * jR w x)) x = _
    ring
  have e : ∀ g, lieDerivativeAlong (jR w) Wm (dS (jR w) (-1) ψ) g = (((m : ℂ) - 2) * I) * dS (jR w) (-1) ψ g := fun g => by
    let f' : TotallyRealModularity.Lo.S := (1 / 2 : ℂ) • TotallyRealModularity.Lo.Lw (f w g)
    have fe : f'.1 = fun x => dS (jR w) (-1) ψ (g * jR w x) := funext fun x => by
      show (1 / 2 : ℂ) * (TotallyRealModularity.Lo.Lw (f w g)).1 x = _
      rw [Lf]; ring
    have W' : TotallyRealModularity.Lo.RightDerivationRotation f' = (((m : ℂ) - 2) * I) • f' := by
      simp only [f']
      rw [map_smul, TotallyRealModularity.Lo.W_L (Wf g), smul_comm]
    have a := congrFun (congrArg Subtype.val W') 1
    have b : lieDerivativeAlong (jR w) Wm (dS (jR w) (-1) ψ) g = (TotallyRealModularity.Lo.RightDerivationRotation f').1 1 :=
      (TotallyRealModularity.Lo.lie_one (j := jR w) (φ := dS (jR w) (-1) ψ) Wm g).trans (by rw [← fe]; rfl)
    rw [b, a]
    show (((m : ℂ) - 2) * I) * f'.1 1 = _
    rw [fe]
    simp
  refine ⟨fun g θ => ?_, fun h0 h2 z => funext fun g => ?_⟩
  · rw [rot_e, wt_of_eig w Wm (lieDerivative_mem_kFiniteSubspace w _ hψ) e g θ]
    congr 2
    push_cast
    ring
  · have L0 : TotallyRealModularity.Lo.Lw (f w g) = 0 := Subtype.ext (funext fun x => by
      rw [Lf, z]; simp)
    have R := TotallyRealModularity.Lo.raising_lowering_eq_smul (Wf g) fun x =>
      (TotallyRealModularity.Lo.casimir_mul_eq_casimir_id g x).symm.trans (TotallyRealModularity.Up.casimir_eq_zero_of_infinitesimalCharacter _ (infAt hW hψ w) _)
    rw [L0, map_zero] at R
    have a := congrFun (congrArg Subtype.val R) 1
    have b : (-((m : ℂ) * ((m : ℂ) - 2))) * ψ g = 0 := by
      have c : ψ g = (f w g).1 1 := by simp [f]
      rw [c]
      exact a.symm
    have m0 : (m : ℂ) ≠ 0 := by exact_mod_cast h0
    have m2 : (m : ℂ) - 2 ≠ 0 := fun q => h2 (by
      have : (m : ℂ) = 2 := by linear_combination q
      exact_mod_cast this)
    exact (mul_eq_zero.1 b).resolve_left (neg_ne_zero.2 (mul_ne_zero m0 m2))
theorem tr_zero {f : G2R → ℂ} (hf : SmoothG f)
    (h : ∀ u x, RamanujanSelberg.capelli (.id _) u f x = (u + 1 / 2) * (u - 1 / 2) * f x) : LieDerivativeGL 1 f = 0 := by
  set P : (G2R → ℂ) → G2R → ℂ := LieDerivativeGL (single 0 0 (1 : ℝ)) with hP
  set Q : (G2R → ℂ) → G2R → ℂ := LieDerivativeGL (single 1 1 (1 : ℝ)) with hQ
  have sQ : SmoothG (Q f) := smoothG_LD hf _
  have sc : ∀ c : ℂ, SmoothG (c • f) := fun c => (AutomorphicRepresentationsGL.CM.SmoothFunctionsGL (Fin 2)).smul_mem c hf
  have ex : ∀ u x, P (Q f + (u - 1 / 2) • f) x + (u + 1 / 2) * (Q f x + (u - 1 / 2) * f x) -
      LieDerivativeGL (single 1 0 (1 : ℝ)) (LieDerivativeGL (single 0 1 (1 : ℝ)) f) x = (u + 1 / 2) * (u - 1 / 2) * f x := fun u x => by
    rw [← h u x, TotallyRealModularity.Up.capelli_two]
    rfl
  have ex2 : ∀ u x, P (Q f) x + (u - 1 / 2) * P f x + (u + 1 / 2) * Q f x -
      LieDerivativeGL (single 1 0 (1 : ℝ)) (LieDerivativeGL (single 0 1 (1 : ℝ)) f) x = 0 := fun u x => by
    have := ex u x
    rw [hP, lieDerivativeGL_add sQ (sc _), lieDerivativeGL_smul₂ hf, ← hP] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linear_combination this
  have e : (1 : Matrix (Fin 2) (Fin 2) ℝ) = single 0 0 1 + single 1 1 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp
  rw [e, LD_add_left hf]
  ext x
  have a := ex2 (1 / 2) x
  have b := ex2 (-1 / 2) x
  simp only [Pi.add_apply, Pi.zero_apply]
  linear_combination a - b
theorem lieD_one_eq_zero_of_isWeightTwo (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (w : RP F) (g) : lieDerivativeAlong (jR w) 1 ψ g = 0 := by
  have h := infAt hW hψ w
  set f : G2R → ℂ := fun x => ψ (g * jR w x) with hfd
  have hc : ∀ u x, RamanujanSelberg.capelli (.id _) u f x = (u + 1 / 2) * (u - 1 / 2) * f x := fun u x => by
    rw [hfd, ← TotallyRealModularity.Up.capelli_pull]
    show RamanujanSelberg.capelli (jR w) u ψ (g * jR w x) = _ * ψ (g * jR w x)
    rw [h.2.2]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton]
    ring
  have z := congrFun (tr_zero (sm hW hψ w g) hc) 1
  have p := congrFun (TotallyRealModularity.Up.lie_pull (jR w) 1 ψ g) 1
  simp only [map_one, mul_one] at p
  exact p.trans z
theorem dg_eq_expG_one_half (s : ℝ) : dg s 0 = matrixExpGL 1 (s / 2) := Units.ext (by
  rw [AutomorphicRepresentationsGL.CM.expG_val, ← diagonal_one, ← diagonal_smul, Matrix.exp_diagonal]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [dg, Pi.coe_exp, Real.exp_eq_exp_ℝ])
theorem cen_w (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (w : RP F) (s : ℝ) (g) : ψ (g * jR w (dg s 0)) = ψ g := by
  rw [dg_eq_expG_one_half, wt_of_eig w 1 hψ (c := 0) (fun g => by rw [lieD_one_eq_zero_of_isWeightTwo hW hψ, zero_mul])]
  simp
def centralElementOnPlaces (s : RP F → ℝ) (S : Finset (RP F)) : AdelicGL2₂ F := ((fun w => if w ∈ S then dg (s w) 0 else 1, 1), 1)
theorem cen_S (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (s : RP F → ℝ) (S : Finset (RP F)) (g) : ψ (g * centralElementOnPlaces s S) = ψ g := by
  induction S using Finset.induction_on generalizing g with
  | empty =>
    have : centralElementOnPlaces s ∅ = 1 := Prod.ext (Prod.ext (funext fun u => by simp [centralElementOnPlaces]) rfl) rfl
    rw [this, mul_one]
  | insert w S hw ih =>
    have : centralElementOnPlaces s (insert w S) = centralElementOnPlaces s S * jR w (dg (s w) 0) := by
      refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
      · by_cases e : u = w
        · subst e; simp [centralElementOnPlaces, jR, hw]
        · simp [centralElementOnPlaces, jR, e]
      · simp [centralElementOnPlaces, jR]
      · simp [centralElementOnPlaces, jR]
    rw [this, ← mul_assoc, cen_w hW hψ, ih]
theorem scalar_dg_mul_comm (s : ℝ) (x : RealGL2) : dg s 0 * x = x * dg s 0 := Units.ext (by
  have e : (dg s 0).val = Real.exp (s / 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
  simp only [Units.val_mul, e, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one])
theorem cen_z (hW : IsWeightTwo π) {ψ} (hψ : ψ ∈ π.fin) (s : RP F → ℝ) (g) : ψ (zI s * g) = ψ g := by
  have e : zI s = centralElementOnPlaces s Finset.univ := by simp [zI, centralElementOnPlaces]
  have c : zI s * g = g * zI s := by
    refine Prod.ext (Prod.ext (funext fun u => ?_) ?_) ?_
    · exact scalar_dg_mul_comm _ _
    · simp [zI]
    · simp [zI]
  rw [c, e, cen_S hW hψ]
end QuaternionJacquetLanglands.KFiniteVectors₂
end
end
section
open Matrix Complex NumberField
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace QuaternionJacquetLanglands.KFiniteVectors₂
open AutomorphicRepresentationsGL (Cusp jR GA RP)
open SymplecticTransfer (rt)
variable {F : Type} [Field F] [NumberField F] {π : Cusp F (Fin 2)}
variable (π) in
def B (S : Finset (RP F)) : Submodule ℂ (GA F (Fin 2) → ℂ) where
  carrier := {ψ | ψ ∈ π.fin ∧ ∀ w ∈ S, Wt (jR w) 2 ψ}
  add_mem' ha hb := ⟨(KFiniteSubspace π).add_mem ha.1 hb.1, fun w h => wt_add (ha.2 w h) (hb.2 w h)⟩
  zero_mem' := ⟨(KFiniteSubspace π).zero_mem, fun w h => wt_zero⟩
  smul_mem' c _ ha := ⟨(KFiniteSubspace π).smul_mem c ha.1, fun w h => wt_smul c (ha.2 w h)⟩
theorem wt_eta (w : RP F) {m : ℤ} {u : GA F (Fin 2) → ℂ} (hu : Wt (jR w) m u) : Wt (jR w) (-m) (rt (jR w eta) u) := fun g θ => by
  have e : rot θ * eta = eta * rot (-θ) := Units.ext (by
    have a : (rot θ).val = !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := rfl
    have b : (rot (-θ)).val = !![Real.cos (-θ), Real.sin (-θ); -Real.sin (-θ), Real.cos (-θ)] := rfl
    have c : eta.val = !![1, 0; 0, -1] := rfl
    simp only [Units.val_mul, a, b, c]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  show u (g * jR w (rot θ) * jR w eta) = _ * u (g * jR w eta)
  rw [mul_assoc, ← map_mul, e, map_mul, ← mul_assoc, hu]
  congr 2
  push_cast
  ring
theorem desc (hW : IsWeightTwo π) {S : Finset (RP F)} {w : RP F} (hw : w ∉ S) (k : ℕ) : ∀ u ∈ B π S, u ≠ 0 →
    Wt (jR w) (2 + 2 * (k : ℤ)) u → ∃ u' ∈ B π S, u' ≠ 0 ∧ Wt (jR w) 2 u' := by
  induction k with
  | zero => exact fun u hu h0 h => ⟨u, hu, h0, by simpa using h⟩
  | succ k ih =>
    intro u hu h0 h
    obtain ⟨a, b⟩ := lower hW hu.1 w h
    refine ih _ ⟨lieDerivative_mem_kFiniteSubspace w _ hu.1, fun w' h' => weight_dS_of_ne (ne_of_mem_of_not_mem h' hw) (hu.2 w' h') _⟩
      (fun z => h0 (b (by omega) (by omega) z)) ?_
    convert a using 1
    push_cast
    ring
theorem step [IsTotallyReal F] (hM : GT.Main) (hW : IsWeightTwo π) {S : Finset (RP F)} {w : RP F} (hw : w ∉ S) {φ} (hφ : φ ∈ B π S)
    (h0 : φ ≠ 0) : ∃ u ∈ B π (insert w S), u ≠ 0 := by
  obtain ⟨u, hu, u0, m, hm⟩ := eig w (B := B π S) (fun ψ h => h.1) (fun θ ψ h => ⟨rightTranslate_mem_kFiniteSubspace w (rotation_mem_integralUnitaryLevel θ) h.1, fun w' h' =>
    weight_rightTranslate_of_ne (ne_of_mem_of_not_mem h' hw) (h.2 w' h') _⟩) hφ h0
  have key : ∃ u₁ ∈ B π S, u₁ ≠ 0 ∧ ∃ k : ℕ, Wt (jR w) (2 + 2 * (k : ℤ)) u₁ := by
    obtain ⟨m2, n, hn⟩ := sel hM hW hu.1 u0 w hm
    rcases le_total 0 m with p | p
    · rw [abs_of_nonneg p] at m2
      refine ⟨u, hu, u0, (n - 1).toNat, ?_⟩
      convert hm using 1
      omega
    · rw [abs_of_nonpos p] at m2
      refine ⟨rt (jR w eta) u, ⟨rightTranslate_mem_kFiniteSubspace w eta_mem_integralUnitaryLevel hu.1, fun w' h' => weight_rightTranslate_of_ne (ne_of_mem_of_not_mem h' hw) (hu.2 w' h') _⟩,
        fun z => u0 (funext fun g => ?_), (-n - 1).toNat, ?_⟩
      · have := congrFun z (g * jR w eta⁻¹)
        simpa [rt] using this
      · convert wt_eta w hm using 1
        omega
  obtain ⟨u₁, h₁, n₁, k, hk⟩ := key
  obtain ⟨u', h', n', wt⟩ := desc hW hw k u₁ h₁ n₁ hk
  exact ⟨u', ⟨h'.1, fun w' h => (Finset.mem_insert.1 h).elim (· ▸ wt) (h'.2 w')⟩, n'⟩
theorem all [IsTotallyReal F] (hM : GT.Main) (hW : IsWeightTwo π) : ∃ φ ∈ π.fin, φ ≠ 0 ∧ ∀ w, Wt (jR w) 2 φ := by
  have : ∀ S : Finset (RP F), ∃ φ ∈ B π S, φ ≠ 0 := fun S => by
    induction S using Finset.induction_on with
    | empty =>
      obtain ⟨φ, h, h0⟩ := (LocalHarmonicAnalysis.flathAll F 2 π).ne
      exact ⟨φ, ⟨h, by simp⟩, h0⟩
    | insert w S hw ih =>
      obtain ⟨φ, h, h0⟩ := ih
      exact step hM hW hw h h0
  obtain ⟨φ, h, h0⟩ := this Finset.univ
  exact ⟨φ, h.1, h0, fun w => h.2 w (Finset.mem_univ _)⟩
theorem holomorphicOfWeightTwo_of_adelicGroupProperties (hM : GT.Main) (hS : SimpleTraceFormula.AdelicGroupProperties) : HolomorphicOfWeightTwo := fun F _ _ _ π hW h => by
  obtain ⟨φ, hφ, h0, wt⟩ := all hM hW
  have cb := GT.bdd F π hW.1 φ hφ h0
  obtain ⟨s, -, hs⟩ := hW.1
  obtain ⟨D⟩ := LocalHarmonicAnalysis.NumberFieldFlath.dat π
  obtain ⟨U, hU, hf⟩ := GT.Bd.lev D LocalHarmonicAnalysis.NumberFieldFlath.tp (φ := ⟨φ, hφ.1⟩) hφ
  have := (hS F 2).lgA
  have := (hS F 2).cnt (Real.log 2)
  have hol : Hol φ :=
    { cont := cb.cont
      inv := cb.inv
      cen := cen_z hW hφ
      bdd := cb.bdd
      cusp := (SimpleTraceFormula.CuspidalSpectrum.cusp_iff (hS F 2) (Real.log_pos one_lt_two) (s := s) (hs φ hφ.1)).2 cb.cusp
      wt := wt
      sm := fun w g => sm hW hφ w g
      hol := fun w => by
        by_contra z
        have := (sel hM hW (lieDerivative_mem_kFiniteSubspace w _ hφ) z w (m := 0) (by simpa using (lower hW hφ w (wt w)).1)).1
        simp at this }
  have m : φ ∈ SHa F := Submodule.mem_iSup_of_mem U (Submodule.mem_iSup_of_mem hU
    (Submodule.subset_span ⟨hol, fun k hk g => hf k hk g⟩))
  exact h0 ((Submodule.mem_bot ℂ).1 (h ▸ (⟨hφ.1, m⟩ : φ ∈ π.1 ⊓ SHa F)))
end QuaternionJacquetLanglands.KFiniteVectors₂
end
end
