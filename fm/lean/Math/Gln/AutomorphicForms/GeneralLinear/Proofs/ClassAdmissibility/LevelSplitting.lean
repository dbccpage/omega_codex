import Gln.AutomorphicForms.GeneralLinear.Proofs.TwistsAndSmoothing.NormCharacter
import Gln.AutomorphicForms.GeneralLinear.Proofs.ClassAdmissibility.ClosureUnderAction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

namespace GeneralLinearForms.Proofs₂.ClassEigenvector
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ClassAdmissibility GeneralLinearForms.AdelicAnalysis GeneralLinearForms.MirabolicExpansion GeneralLinearForms.ReductionTheory GeneralLinearForms.Proofs₂.AdjointIdempotent GeneralLinearForms.Proofs₂.ClassAdmissibilityAction GeneralLinearForms.Proofs₂.RecurrencesAndSeparation_Lib_co GeneralLinearForms.Proofs₂.ClassClosureUnderAction GeneralLinearForms.Proofs₂.RecurrenceExistence

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

noncomputable def tI (u : ℝ) (F : G k n → ℂ) : G k n → ℂ := fun g => F g * exp (u * lnd g * I)
noncomputable def auxiliary_property (u : ℝ) : G k 1 → ℂ := fun h => exp (u * lnd h * I)

theorem tw_eq (φ : G k n → ℂ) (u : ℝ) : GeneralLinearForms.Proofs₂.TwistsOfForms.tw φ (auxiliary_property u) = tI u φ := by
  funext g
  simp only [GeneralLinearForms.Proofs₂.TwistsOfForms.tw, auxiliary_property, tI, GeneralLinearForms.Proofs₂.DetTwistProof.logNormDet_detGLOne]

theorem sat_psu_of_ideleProperties (hq1 : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k 1) (hl : IdeleLogNormProperties k) (ho : OmApi k 1) (v : Pl k) (u : ℝ) : Sat v (auxiliary_property (k := k) u) {qs v (u * I)} := by
  have hK : ∀ κ ∈ KO v 1, ∀ g, auxiliary_property (k := k) u (g * finitePlaceEmbedding v κ) = auxiliary_property u g := fun κ hκ g => by
    simp only [auxiliary_property]
    rw [ho.lnd.2.1, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_zero hC hl v κ (GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.norm_det_integralGL₂ hb v κ hκ), add_zero]
  refine ⟨rfl, hK, fun ϖ hϖ i hi g => ?_⟩
  have hq : 0 < q v := by linarith [(hq1 k).1 v]
  interval_cases i
  · rw [((hp k 1 v).2.2.2.2.2 (auxiliary_property u) ϖ hK g).2]
    simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [((hp k 1 v).2.2.2.2.2 (auxiliary_property u) ϖ hK g).1]
    simp only [auxiliary_property]
    rw [ho.lnd.2.1, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_jFin_eq_log_norm_det hC hl v (blockScalarDiagonal 1 ϖ), GeneralLinearForms.Proofs₂.TwistsOfForms.det_partialScalar₄ le_rfl, pow_one]
    have hn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
    rw [hn, _root_.zpow_neg, zpow_one, Real.log_inv]
    have e : exp (u * ((lnd g + -Real.log (q v) : ℝ) : ℂ) * I) = qs v (u * I) * exp (u * lnd g * I) := by
      unfold qs
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hq.ne'), ← Complex.ofReal_log hq.le, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [e]
    simp [Multiset.esymm, Multiset.powersetCard_one]

theorem satake_unitaryTwist (hq1 : NumberFieldPlaces.St_q1) (hp : TwistsAndConjugates.UniformiserAndDetCompatibility) (hb : AdeleComponentProperties k) (hC : AdelicGLComponentProperties k 1) (hl : IdeleLogNormProperties k) (ho : OmApi k 1) (v : Pl k) (u : ℝ) {φ : G k n → ℂ} {a : Multiset ℂ} (ha : Sat v φ a) :
    Sat v (tI u φ) (a.map (· * qs v (u * I))) := by
  rw [← tw_eq]
  exact GeneralLinearForms.Proofs₂.TwistsOfForms.tw_sat hp v ha (sat_psu_of_ideleProperties hq1 hp hb hC hl ho v u)

theorem cu_tI_of_cu [AdeleTopologyProperties k] (hl : IdeleLogNormProperties k) (ho : OmApi k n) (φ : G k n → ℂ) (u : ℝ) (hc : IsCuspidalFunction₂ φ) : IsCuspidalFunction₂ (tI u φ) := by
  refine ⟨fun γ g hγ => ?_, fun i hi hin g => ?_⟩
  · simp only [tI]
    rw [hc.1 γ g hγ, GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_rat_mul₂ ho]
  · have e : (fun y : Blk n i → Ad k => tI u φ (uni y * g)) = fun y => φ (uni y * g) * exp (u * lnd g * I) :=
      funext fun y => by simp only [tI]; rw [GeneralLinearForms.Proofs₂.LogNormDetLemmas.lnd_uni_mul₂ hl ho]
    have h2 := hc.2 i hi hin g
    unfold RankinSelbergDefinitions.avg at h2 ⊢
    rw [e, integral_mul_const, h2, zero_mul]

theorem level_unitaryTwist (hb : AdeleComponentProperties k) (hl : IdeleLogNormProperties k) (ho : OmApi k n) {S : Set (Pl k)} {M : (Ad k)ˣ} {φ : G k n → ℂ} (u : ℝ) (h : Lev S M φ) : Lev S M (tI u φ) := fun y g hy => by
  simp only [tI]
  rw [h y g hy, ho.lnd.2.1, GeneralLinearForms.Proofs₂.DetTwistProof.lnd_eq_zero_of_near hb hl y (M := M) ⟨hy.1, fun v hv => absurd (Set.mem_univ v) hv, hy.2.2⟩, add_zero]

theorem unitaryTwist_neg_unitaryTwist (u : ℝ) (F : G k n → ℂ) : tI (-u) (tI u F) = F := by
  funext g
  simp only [tI]
  rw [mul_assoc, ← Complex.exp_add]
  simp

theorem norm_unitaryTwist (u : ℝ) (F : G k n → ℂ) (g : G k n) : ‖tI u F g‖ = ‖F g‖ := by
  simp only [tI]
  rw [norm_mul, show (u : ℂ) * lnd g * I = ((u * lnd g : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]

noncomputable def nuT (u : ℝ) (ν : G k n →₀ ℂ) : G k n →₀ ℂ := ∑ h ∈ ν.support, Finsupp.single h (ν h * exp (-(u * lnd h * I)))

theorem mem_support_of_mem_support_twist (u : ℝ) (ν : G k n →₀ ℂ) {y : G k n} (hy : y ∈ (nuT u ν).support) : y ∈ ν.support := by
  unfold nuT at hy
  obtain ⟨h, hh, h2⟩ := Finset.mem_biUnion.1 (Finsupp.support_finset_sum hy)
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h2)]; exact hh

theorem tI_act_eq_act_nuT (ho : OmApi k n) (u : ℝ) (ν : G k n →₀ ℂ) (F : G k n → ℂ) : tI u (act ν F) = act (nuT u ν) (tI u F) := by
  funext g
  unfold nuT
  rw [act_finset_sum_left, Finset.sum_apply]
  simp only [GeneralLinearForms.Proofs₂.RecurrenceEigenvector.act_single, tI]
  unfold act Finsupp.sum
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ho.lnd.2.1]
  have : exp (u * ((lnd g + lnd h : ℝ) : ℂ) * I) = exp (u * lnd g * I) * exp (u * lnd h * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, Complex.exp_neg]
  have e0 : exp (u * lnd h * I) ≠ 0 := Complex.exp_ne_zero _
  field_simp

theorem in_act [AdeleTopologyProperties k] (C : AdelicGLComponentProperties k n) (havg : AdelicAnalysis.St_avg) (cos : SymmetricFunctions.St_cos) {η : (Ad k)ˣ →* ℂ} {S' : Set (Pl k)} {S : Finset (Pl k)} (hS : ∀ v ∉ S', v ∉ S) {a : Sys k} {w : AdelicBoundedContinuous k n} (hw : In η S' a w)
    {μ : G k n →₀ ℂ} (hμ : ∀ y ∈ μ.support, IsTrivialOffPlaces S y) : In η S' a (GroupAlgebraOperator₂ μ w) := by
  rw [coe_Tb_eq_act]
  refine ⟨⟨fun γ g hγ => ?_, fun i hi hn g => ?_⟩, fun z g => ?_, fun v hv' => ?_⟩
  · unfold act
    exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, hw.1.1 γ _ hγ]
  · have A := havg k (Blk n i)
    have ic : ∀ y, IntegrableOn (fun x : Blk n i → Ad k => μ y * w (uni x * g * y)) (Set.univ.pi fun _ => D0 k) (muP k (Blk n i)) := fun y =>
      A.int _ (continuous_const.mul (w.continuous.comp (((uni_cont i).mul continuous_const).mul continuous_const)))
    unfold RankinSelbergDefinitions.avg act Finsupp.sum
    rw [integral_finset_sum _ fun y _ => ic y]
    refine Finset.sum_eq_zero fun y _ => ?_
    rw [integral_const_mul]
    have := hw.1.2 i hi hn (g * y)
    unfold RankinSelbergDefinitions.avg at this
    simp only [← mul_assoc] at this
    rw [this, mul_zero]
  · unfold act
    rw [Finsupp.mul_sum]
    exact Finsupp.sum_congr fun y _ => by rw [mul_assoc, hw.2.1]; ring
  · have hv := hS v hv'
    have ha := hw.2.2 v hv'
    refine ⟨ha.1, fun κ hκ g => ?_, fun ϖ hϖ i hi g => ?_⟩
    · unfold act
      exact Finsupp.sum_congr fun y hy => by rw [mul_assoc, ← comm_off C (hμ y hy) hv, ← mul_assoc, ha.2.1 κ hκ]
    · have fin := orbit_fin cos v i ϖ hϖ hi
      have e : ∀ F : G k n → ℂ, ∀ g, hecke v (blockScalarDiagonal i ϖ) F g = ∑ h ∈ fin.toFinset, F (g * finitePlaceEmbedding v h.out) := fun F g => finsum_mem_eq_finite_toFinset_sum _ fin
      rw [e]
      unfold act Finsupp.sum
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      have := ha.2.2 ϖ hϖ i hi (g * y)
      rw [e] at this
      rw [← Finset.mul_sum, Finset.sum_congr rfl fun h _ => by rw [mul_assoc, ← comm_off C (hμ y hy) hv, ← mul_assoc], this]
      ring

theorem lev_split (C : AdelicGLComponentProperties k n) {S : Finset (Pl k)} {M : (Ad k)ˣ} {e : G k n → ℂ} (he : Lev Set.univ M e) {ν : G k n →₀ ℂ} (hν : ∀ y ∈ ν.support, IsTrivialOffPlaces S y) (h : Lev S M (act ν e)) : Lev Set.univ M (act ν e) := fun κ g hκ => by
  obtain ⟨κ₁, a1, a2⟩ := C.ex 1 (fun v => if v ∈ S then gv v κ else 1) (.of_forall fun v => by
    split_ifs; exacts [(hκ.2.2 v).1, one_mem _])
  have n1 : Near S 0 M κ₁ := ⟨by rw [a1]; simp, fun v hv => by rw [a2, if_neg (fun e => hv (Finset.mem_coe.2 e))], fun v => by
    rw [a2]; split_ifs
    · exact hκ.2.2 v
    · exact ⟨one_mem _, fun a b => by simp⟩⟩
  have n2 : Near Set.univ 0 M (κ₁⁻¹ * κ) := ⟨by rw [map_mul, map_inv, a1, infinitePart_eq_one_of_near_zero hκ]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => by
    rw [map_mul, map_inv, a2]; split_ifs
    · rw [inv_mul_cancel]; exact ⟨one_mem _, fun a b => by simp⟩
    · rw [inv_one, one_mul]; exact hκ.2.2 v⟩
  have cm0 : ∀ z : G k n, (∀ v ∈ S, gv v z = 1) → ∀ y, IsTrivialOffPlaces S y → z * y = y * z := fun z hz y hy => by
    refine C.ext _ _ (by rw [map_mul, map_mul, hy.1, one_mul, mul_one]) fun v => ?_
    rw [map_mul, map_mul]
    by_cases hv : v ∈ S
    · rw [hz v hv, one_mul, mul_one]
    · rw [hy.2 v (fun e => hv (Finset.mem_coe.1 e)), one_mul, mul_one]
  have cm := cm0 (κ₁⁻¹ * κ) fun v hv => by rw [map_mul, map_inv, a2, if_pos hv, inv_mul_cancel]
  have e1 : act ν e (g * κ) = act ν e (g * κ₁) := by
    unfold act
    refine Finsupp.sum_congr fun y hy => ?_
    have : g * κ * y = g * κ₁ * y * (κ₁⁻¹ * κ) := by
      rw [mul_assoc (g * κ₁), ← cm y (hν y hy)]; group
    rw [this, he _ _ n2]
  rw [e1, h κ₁ g n1]

end GeneralLinearForms.Proofs₂.ClassEigenvector
