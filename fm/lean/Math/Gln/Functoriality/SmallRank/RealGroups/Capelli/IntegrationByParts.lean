import Gln.Functoriality.SmallRank.Statements.CuspForms.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.RamanujanSelbergGL2.IntegrationByParts
section
open MeasureTheory Filter Topology Set Function ComplexConjugate Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg.GLIntegrationByParts
open GT.FlowIntegrationByParts (Flow ibp integ)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem sc {f : GLFin n 𝕜 → ℂ} (h : SmoothG f) : Continuous f :=
  smoothG_continuous_comp h (γ := id) fun a b => Units.continuous_val.matrix_elem a b
theorem hasCompactSupport_lieDeriv {α : GLFin n 𝕜 → ℂ} (ca : HasCompactSupport α) (X : SquareMatrix₇ n 𝕜) : HasCompactSupport (lD X α) := by
  refine ca.mono' fun g hg => ?_
  by_contra hn
  refine hg ?_
  have c : ContinuousAt (fun t : ℝ => g * matrixExpGL X t) 0 := (continuous_const.mul (continuous_expG X)).continuousAt
  have e : (fun t : ℝ => α (g * matrixExpGL X t)) =ᶠ[𝓝 0] fun _ => 0 := by
    have : ∀ᶠ t in 𝓝 (0 : ℝ), g * matrixExpGL X t ∈ (tsupport α)ᶜ :=
      c.eventually_mem ((isClosed_tsupport α).isOpen_compl.mem_nhds (by simpa [expG_zero] using hn))
    exact this.mono fun t ht => image_eq_zero_of_notMem_tsupport ht
  show deriv (fun t : ℝ => α (g * (MonoidHom.id _) (matrixExpGL X t))) 0 = 0
  have e' : deriv (fun t : ℝ => α (g * matrixExpGL X t)) 0 = 0 := by rw [e.deriv_eq]; simp
  exact e'
variable [MeasurableSpace (GLFin n 𝕜)] [BorelSpace (GLFin n 𝕜)] (ν : Measure (GLFin n 𝕜)) [ν.IsHaarMeasure]
theorem flow_mul_exp_of_rightInvariant [ν.IsMulRightInvariant] (Z : SquareMatrix₇ n 𝕜) : Flow ν fun t g => g * matrixExpGL Z t where
  cont := continuous_snd.mul ((continuous_expG Z).comp continuous_fst)
  zero g := by simp [expG_zero]
  add s t g := by
    show g * matrixExpGL Z (s + t) = g * matrixExpGL Z t * matrixExpGL Z s
    rw [mul_assoc, ← expG_add, add_comm]
  pres t := (measurePreserving_mul_right ν _).map_eq
variable {ν}
theorem integral_lieDeriv_mul_eq_neg [ν.IsMulRightInvariant] {α u : GLFin n 𝕜 → ℂ} (hα : SmoothG α) (ca : HasCompactSupport α) (hu : SmoothG u)
    (X : SquareMatrix₇ n 𝕜) : ∫ h, lD X α h * u h ∂ν = -∫ h, α h * lD X u h ∂ν :=
  ibp (flow_mul_exp_of_rightInvariant ν X) (sc hα) (sc (smoothG_lieDerivative hα X)) (sc hu) (sc (smoothG_lieDerivative hu X)) ca (hasCompactSupport_lieDeriv ca X)
    (hasDerivAt_lD_of_smoothG hα X) (hasDerivAt_lD_of_smoothG hu X)
theorem elementaryLieDerivative_id_eq (a b : Fin n) (f : GLFin n 𝕜 → ℂ) : elementaryLieDerivative (MonoidHom.id (GLFin n 𝕜)) a b f = fun g =>
    ((Module.finrank ℝ 𝕜 : ℂ))⁻¹ * (lD (single a b 1) f g - Complex.I * lD (single a b RCLike.I) f g) :=
  funext fun g => by unfold elementaryLieDerivative; rw [div_eq_inv_mul]; rfl
theorem hasCompactSupport_elementaryLieDerivative {α : GLFin n 𝕜 → ℂ} (ca : HasCompactSupport α) (a b : Fin n) :
    HasCompactSupport (elementaryLieDerivative (MonoidHom.id (GLFin n 𝕜)) a b α) := by
  rw [elementaryLieDerivative_id_eq]
  exact ((hasCompactSupport_lieDeriv ca _).sub (hasCompactSupport_lieDeriv ca _).mul_left).mul_left
theorem integral_elemDeriv_mul_eq_neg [ν.IsMulRightInvariant] {α u : GLFin n 𝕜 → ℂ} (hα : SmoothG α) (ca : HasCompactSupport α) (hu : SmoothG u)
    (a b : Fin n) : ∫ h, elementaryLieDerivative (MonoidHom.id (GLFin n 𝕜)) a b α h * u h ∂ν = -∫ h, α h * elementaryLieDerivative (MonoidHom.id (GLFin n 𝕜)) a b u h ∂ν := by
  set r := ((Module.finrank ℝ 𝕜 : ℂ))⁻¹
  set X : SquareMatrix₇ n 𝕜 := single a b 1
  set Y : SquareMatrix₇ n 𝕜 := single a b RCLike.I
  have i1 := integ (ν := ν) (sc (smoothG_lieDerivative hα X)) (hasCompactSupport_lieDeriv ca X) (sc hu)
  have i2 := integ (ν := ν) (sc (smoothG_lieDerivative hα Y)) (hasCompactSupport_lieDeriv ca Y) (sc hu)
  have i3 := integ (ν := ν) (sc hα) ca (sc (smoothG_lieDerivative hu X))
  have i4 := integ (ν := ν) (sc hα) ca (sc (smoothG_lieDerivative hu Y))
  have e1 : (fun h => elementaryLieDerivative (MonoidHom.id (GLFin n 𝕜)) a b α h * u h) =
      fun h => r * (lD X α h * u h) - (r * Complex.I) * (lD Y α h * u h) := funext fun h => by
    rw [elementaryLieDerivative_id_eq]; ring
  have e2 : (fun h => α h * elementaryLieDerivative (MonoidHom.id (GLFin n 𝕜)) a b u h) =
      fun h => r * (α h * lD X u h) - (r * Complex.I) * (α h * lD Y u h) := funext fun h => by
    rw [elementaryLieDerivative_id_eq]; ring
  rw [e1, e2, integral_sub (i1.const_mul _) (i2.const_mul _), integral_sub (i3.const_mul _) (i4.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_lieDeriv_mul_eq_neg hα ca hu, integral_lieDeriv_mul_eq_neg hα ca hu]
  ring
theorem vanish {F : GLFin n 𝕜 → ℂ} (hF : Continuous F)
    (h : ∀ α : GLFin n 𝕜 → ℂ, SmoothG α → HasCompactSupport α → ∫ g, α g * F g ∂ν = 0) (p : GLFin n 𝕜) : F p = 0 := by
  by_contra h1
  set z := conj (F p) with hz
  set V : Set (GLFin n 𝕜) := {g | 0 < (z * F g).re} with hV
  have Vo : IsOpen V := isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hF))
  have m1 : (0 : ℝ) < (z * F p).re := by
    rw [hz, mul_comm, Complex.mul_conj]
    simpa using Complex.normSq_pos.2 h1
  have eo := LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG (𝕜 := 𝕜) (n := n)
  obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (eo.isOpenMap V Vo) (LocalHarmonicAnalysis.Lr.A.eG p) ⟨p, m1, rfl⟩
  let b : ContDiffBump (LocalHarmonicAnalysis.Lr.A.eG (p : GLFin n 𝕜)) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have sub : Metric.closedBall (LocalHarmonicAnalysis.Lr.A.eG (p : GLFin n 𝕜)) (r / 2) ⊆ LocalHarmonicAnalysis.Lr.A.eG '' V :=
    (Metric.closedBall_subset_ball (by linarith)).trans hr
  have cK : IsCompact (LocalHarmonicAnalysis.Lr.A.eG (𝕜 := 𝕜) (n := n) ⁻¹' Metric.closedBall (LocalHarmonicAnalysis.Lr.A.eG p) (r / 2)) :=
    (eo.isInducing.isCompact_preimage_iff (sub.trans (image_subset_range _ _))).2 (isCompact_closedBall _ _)
  have out : ∀ g, LocalHarmonicAnalysis.Lr.A.eG g ∉ Metric.closedBall (LocalHarmonicAnalysis.Lr.A.eG (p : GLFin n 𝕜)) (r / 2) → b (LocalHarmonicAnalysis.Lr.A.eG g) = 0 := fun g hg =>
    b.zero_of_le_dist (by simpa using (not_le.1 fun e => hg e).le)
  have cb : Continuous fun g : GLFin n 𝕜 => b (LocalHarmonicAnalysis.Lr.A.eG g) := b.continuous.comp eo.continuous
  have sα : HasCompactSupport fun g : GLFin n 𝕜 => b (LocalHarmonicAnalysis.Lr.A.eG g) :=
    HasCompactSupport.of_support_subset_isCompact cK fun g hg => by_contra fun e => hg (out g e)
  have tα : HasCompactSupport fun g : GLFin n 𝕜 => ((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) :=
    sα.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have e0 := h (fun g => ((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ)) ⟨fun x => ((b x : ℝ) : ℂ),
    (Complex.ofRealCLM.contDiff.comp b.contDiff).contDiffOn, fun g => rfl⟩ tα
  have i0 : Integrable (fun g => z * (((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) * F g)) ν :=
    (integ (Complex.continuous_ofReal.comp cb) tα hF).const_mul z
  have e1 : ∫ g, (z * (((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) * F g)).re ∂ν = 0 := by
    have := Complex.reCLM.integral_comp_comm i0
    rw [integral_const_mul, e0] at this
    simpa using this
  have e2 : ∀ g, (z * (((b (LocalHarmonicAnalysis.Lr.A.eG g) : ℝ) : ℂ) * F g)).re = b (LocalHarmonicAnalysis.Lr.A.eG g) * (z * F g).re := fun g => by
    rw [mul_left_comm, Complex.re_ofReal_mul]
  simp only [e2] at e1
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := ν) (x := p)
    (f := fun g => b (LocalHarmonicAnalysis.Lr.A.eG g) * (z * F g).re) (cb.mul (Complex.continuous_re.comp (continuous_const.mul hF)))
    sα.mul_right (fun g => ?_) ?_).ne' e1
  · by_cases hg : g ∈ V
    · exact mul_nonneg (b.nonneg' _) hg.le
    · have : b (LocalHarmonicAnalysis.Lr.A.eG g) = 0 := out g fun e => by
        obtain ⟨g', m, e'⟩ := sub e
        exact hg (eo.injective e' ▸ m)
      simp [this]
  · exact mul_ne_zero (b.pos_of_mem_ball (Metric.mem_ball_self b.rOut_pos)).ne' m1.ne'
end RamanujanSelberg.GLIntegrationByParts
end
end
section
open MeasureTheory Filter Topology Set Function Matrix
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Loc
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace RamanujanSelberg
namespace GLIntegrationByParts
open GT.FlowIntegrationByParts (integ)
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ} [MeasurableSpace (GLFin n 𝕜)] [BorelSpace (GLFin n 𝕜)]
def HasIntegralPairingTranspose (W : Submodule ℂ (GLFin n 𝕜 → ℂ)) (ν : Measure (GLFin n 𝕜)) (D : Module.End ℂ W) : Prop :=
  ∃ Dt : Module.End ℂ W, (∀ α : W, HasCompactSupport α.1 → HasCompactSupport (Dt α).1) ∧
    ∀ α u : W, HasCompactSupport α.1 → ∫ h, (Dt α).1 h * u.1 h ∂ν = ∫ h, α.1 h * (D u).1 h ∂ν
def TA' (W : Submodule ℂ (GLFin n 𝕜 → ℂ)) (sW : ∀ f : W, SmoothG f.1) (ν : Measure (GLFin n 𝕜)) [ν.IsHaarMeasure] :
    Subalgebra ℂ (Module.End ℂ W) where
  carrier := {D | HasIntegralPairingTranspose W ν D}
  mul_mem' := by
    rintro D₁ D₂ ⟨A, a1, a2⟩ ⟨B, b1, b2⟩
    refine ⟨B * A, fun α h => b1 _ (a1 _ h), fun α u h => ?_⟩
    show ∫ x, (B (A α)).1 x * u.1 x ∂ν = ∫ x, α.1 x * (D₁ (D₂ u)).1 x ∂ν
    rw [b2 _ _ (a1 _ h), a2 _ _ h]
  add_mem' := by
    rintro D₁ D₂ ⟨A, a1, a2⟩ ⟨B, b1, b2⟩
    refine ⟨A + B, fun α h => (a1 _ h).add (b1 _ h), fun α u h => ?_⟩
    have e1 : (fun x => ((A + B) α).1 x * u.1 x) = fun x => (A α).1 x * u.1 x + (B α).1 x * u.1 x :=
      funext fun x => by simp [add_mul]
    have e2 : (fun x => α.1 x * ((D₁ + D₂) u).1 x) = fun x => α.1 x * (D₁ u).1 x + α.1 x * (D₂ u).1 x :=
      funext fun x => by simp [mul_add]
    rw [e1, e2, integral_add (integ (sc (sW _)) (a1 _ h) (sc (sW _))) (integ (sc (sW _)) (b1 _ h) (sc (sW _))),
      integral_add (integ (sc (sW _)) h (sc (sW _))) (integ (sc (sW _)) h (sc (sW _))), a2 _ _ h, b2 _ _ h]
  algebraMap_mem' c := by
    refine ⟨algebraMap ℂ _ c, fun α h => ?_, fun α u h => ?_⟩
    · have : ((algebraMap ℂ (Module.End ℂ W) c) α).1 = fun x => c * α.1 x := by
        funext x; simp [Module.algebraMap_end_apply]
      rw [this]; exact h.mul_left
    · have e1 : (fun x => ((algebraMap ℂ (Module.End ℂ W) c) α).1 x * u.1 x) = fun x => α.1 x * ((algebraMap ℂ (Module.End ℂ W) c) u).1 x :=
        funext fun x => by simp [Module.algebraMap_end_apply]; ring
      exact congrArg (fun f => ∫ x, f x ∂ν) e1
end GLIntegrationByParts
open GLIntegrationByParts GT.FlowIntegrationByParts
open scoped LocalHarmonicAnalysis.Lr in
theorem weak : Weak := by
  intro hc 𝕜 _ n U m u c hU hm hW g
  obtain ⟨W, E, θ, mem, hE, -, hcap, -, -⟩ := hc 𝕜 n
  let ν : Measure (GLFin n 𝕜) := LocalHarmonicAnalysis.Lr.A.νG Measure.addHaar
  have eo := LocalHarmonicAnalysis.Lr.A.isOpenEmbedding_eG (𝕜 := 𝕜) (n := n)
  have : SecondCountableTopology (GLFin n 𝕜) := eo.isInducing.secondCountableTopology
  have : LocallyCompactSpace (GLFin n 𝕜) := eo.locallyCompactSpace
  have sW : ∀ f : W, SmoothG f.1 := fun f => (mem _).1 f.2
  have hEt : ∀ a b, E a b ∈ TA' W sW ν := fun a b => by
    refine ⟨-E a b, fun α h => ?_, fun α v h => ?_⟩
    · have : ((-E a b) α).1 = -elementaryLieDerivative (MonoidHom.id _) a b α.1 := by simp [hE]
      rw [this]; exact (hasCompactSupport_elementaryLieDerivative h a b).neg
    · have e1 : (fun x => ((-E a b) α).1 x * v.1 x) = fun x => -(elementaryLieDerivative (MonoidHom.id _) a b α.1 x * v.1 x) :=
        funext fun x => by simp [hE]
      have e2 : (fun x => α.1 x * (E a b v).1 x) = fun x => α.1 x * elementaryLieDerivative (MonoidHom.id _) a b v.1 x :=
        funext fun x => by simp [hE]
      rw [e1, e2, integral_neg, integral_elemDeriv_mul_eq_neg (sW α) h (sW v), neg_neg]
  have T : capelliColumnDet E u ∈ TA' W sW ν := by
    refine sum_mem fun σ _ => ?_
    have hP : ((List.finRange n).map fun b => E (σ b) b + if σ b = b then
        algebraMap ℂ (Module.End ℂ W) (u + ((n : ℂ) - 1) / 2 - b.val) else 0).prod ∈ TA' W sW ν :=
      list_prod_mem fun x hx => by
        obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
        refine add_mem (hEt _ _) ?_
        split_ifs
        · exact Subalgebra.algebraMap_mem _ _
        · exact zero_mem _
    have h2 := Subalgebra.smul_mem _ hP (((σ.sign : ℤ) : ℂ))
    convert h2 using 1
    ext1 f
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  obtain ⟨Dt, t1, t2⟩ := T
  let mW : W := ⟨m, (mem _).2 hm⟩
  have cm := sc hm
  have cD : Continuous (capelliColumnDet E u mW).1 := sc (sW _)
  have key := vanish (ν := ν) (F := fun h => (capelliColumnDet E u mW).1 h - c * m h)
    (cD.sub (continuous_const.mul cm)) (fun α hα ca => ?_) g
  · rw [← hcap u mW]; exact sub_eq_zero.1 key
  let αW : W := ⟨α, (mem _).2 hα⟩
  have hαc : HasCompactSupport αW.1 := ca
  have cα := sc hα
  have cDt : Continuous (Dt αW).1 := sc (sW _)
  set α' : GLFin n 𝕜 → ℂ := fun h => (Dt αW).1 h - c * α h with hα'
  have c1 : Continuous α' := cDt.sub (continuous_const.mul cα)
  have c2 : HasCompactSupport α' := (t1 _ hαc).sub ca.mul_left
  have pair : ∀ v : W, ∫ h, α' h * v.1 h ∂ν = ∫ h, α h * ((capelliColumnDet E u v).1 h - c * v.1 h) ∂ν := fun v => by
    have cv := sc (sW v)
    have e1 : (fun h => α' h * v.1 h) = fun h => (Dt αW).1 h * v.1 h - c * (α h * v.1 h) :=
      funext fun h => by simp only [hα']; ring
    have e2 : (fun h => α h * ((capelliColumnDet E u v).1 h - c * v.1 h)) = fun h => α h * (capelliColumnDet E u v).1 h - c * (α h * v.1 h) :=
      funext fun h => by ring
    rw [e1, e2, integral_sub (integ cDt (t1 _ hαc) cv) ((integ cα ca cv).const_mul _),
      integral_sub (integ cα ca (sc (sW _))) ((integ cα ca cv).const_mul _), t2 _ _ hαc]
  have o1 : ∀ f ∈ U, ∫ h, α' h * f h ∂ν = 0 := fun f hf => by
    obtain ⟨sf, eig⟩ := hU f hf
    have := pair ⟨f, (mem _).2 sf⟩
    simp only [hcap] at this
    simp only [eig, sub_self, mul_zero, integral_zero] at this
    exact this
  have o2 := hW ν α' (c1.integrable_of_hasCompactSupport c2) o1
  rw [← o2]
  exact (pair mW).symm
end RamanujanSelberg
end
end
