import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.Support
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SteinbergConverse.BaseFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Topology
open scoped Classical ComplexConjugate Pointwise ENNReal NNReal ContDiff

noncomputable section
namespace GeneralLinearForms.Steinberg
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions
open GeneralLinearForms.WhittakerRays (act IsUnramifiedCharacterOff)
open GeneralLinearForms.ConverseTheoremPreliminaries (HasAddCharConductorMaximalIdeal Eqv InJ chi IsTrivialOffPlaces Cong)
open GeneralLinearForms.Main.Top Base
open scoped Matrix.Norms.Operator
open Same BaseFn
namespace WhittakerIntegrand
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {n m : ℕ}
lemma re_nonneg {Y : Type} [MeasurableSpace Y] (ν : Measure Y) {F : Y → ℂ} (h : ∀ x, 0 ≤ (F x).re) : 0 ≤ (∫ x, F x ∂ν).re := by
  by_cases i : Integrable F ν
  · exact (integral_nonneg h).trans_eq (integral_re i)
  · simp [integral_undef i]
lemma re_pos {κ f : G k m → ℂ} (c : Continuous κ) (i : Integrable κ .haar) (b : Arcs.Bc f) (h : ∀ x, 0 ≤ (κ x * f x).re) (h1 : 0 < (κ 1 * f 1).re) :
    0 < (∫ x, κ x * f x ∂.haar).re := by
  obtain ⟨c', C, hC⟩ := b
  have i' : Integrable (fun x => κ x * f x) .haar := i.mul_bdd c'.aestronglyMeasurable (.of_forall hC)
  exact (integral_pos_of_integrable_nonneg_nonzero (continuous_re.comp (c.mul c')) i'.re h h1.ne').trans_eq (integral_re i')
lemma boundedContinuous_comp_continuous {f : G k m → ℂ} (b : Arcs.Bc f) {j : G k m → G k m} (c : Continuous j) : Arcs.Bc fun x => f (j x) :=
  ⟨b.1.comp c, b.2.imp fun _ h _ => h _⟩
lemma re_mul {a z : ℂ} (h : a = ‖a‖) : (a * z).re = ‖a‖ * z.re := by rw [← re_ofReal_mul, ← h]
variable {v : Pl k} {p : AdicGeneralLinear v m → ℂ} {f : G k m → ℂ}
lemma fac_act {μ : G k m →₀ ℂ} (h : ∀ y ∈ μ.support, gv v y = 1) (hf : Fac v p f) : Fac v p (act μ f) := fun g x hg => by
  simp only [act, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [mul_assoc, ← (comm_jFin (h y hy) x).eq, ← mul_assoc, hf _ _ (by simp [hg, h y hy])]; ring
lemma factors_convolution_of_mem_integralGL {κ : G k m → ℂ} {j : G k m → G k m} (h : ∀ y, κ y ≠ 0 → gv v (j y) ∈ KO v m) (hp : Fix v (.id _) (KO v m) p) (h1 : p 1 = 1) (hf : Fac v p f) :
    Fac v p (cv .haar κ j f) := fun g x hg => by
  simp only [cv, ← integral_const_mul]
  refine congrArg _ (funext fun y => ?_)
  by_cases e : κ y = 0
  · simp [e]
  have J := ((adelicAnalysis_aux_three_holds k m).jF v (gv v (j y))).2.1
  have a : gv v (j y * (finitePlaceEmbedding v (gv v (j y)))⁻¹) = 1 := by simp [J]
  have t (x) : f (g * finitePlaceEmbedding v x * j y) = p x * f (g * (j y * (finitePlaceEmbedding v (gv v (j y)))⁻¹)) := by
    rw [← hp _ (h y e) x, ← hf _ _ (by rw [map_mul, hg, a, one_mul]), MonoidHom.id_apply, map_mul, ← mul_assoc, mul_assoc g _ (finitePlaceEmbedding v x), (comm_jFin a x).eq]
    simp [mul_assoc]
  have := t 1
  rw [map_one, mul_one, h1, one_mul] at this
  rw [t, this]; ring
variable {D : Data k n} {h : n + 1 < m} {ε : ℝ} (X : ConverseChoices D h ε)
lemma fac_f (hv : v ∉ D.S) (hu : D.Unr (X.f 1)) : Fac v (unit v (KO v m)) (X.f 1) := fun g x hg => by
  unfold unit
  split_ifs with e
  · obtain ⟨a, b⟩ := e.choose_spec
    obtain ⟨c, d⟩ := GeneralLinearForms.Proofs₂.LocalZetaIntegral.unipotent_localEmbedding₂ (adelic_analysis_basis_statement k) v a
    rw [← d, ← whA_baseFunction X one_ne_zero norm_one.le _ _ c, ← (comm_jFin hg _).eq, ← hu v hv _ b (g * finitePlaceEmbedding v e.choose), mul_assoc, ← map_mul, mul_inv_cancel_left]
  · rw [zero_mul]
    by_contra c
    obtain ⟨-, y, hy, nr⟩ := X.seed.2.2.2.2.2.1 _ (right_ne_zero_of_mul c)
    refine e ⟨(gv v y)⁻¹, uni_inv (uni_map _ hy), ?_⟩
    simpa [localComponent_off, hv, hg, ((adelicAnalysis_aux_three_holds k m).jF v x).2.1] using (nr.2.2 v).1
lemma inner {w : (Ad k)ˣ} (hw : |lnd (blockScalarDiagonal m w : G k m)| ≤ m * ε) {b : G k m} (hb : X.β b ≠ 0) (y) :
    0 ≤ (X.κ y * X.f₀ (blockScalarDiagonal m w * off D.S b * (off D.S y)⁻¹)).re := by
  by_cases hy : X.κ y = 0
  · simp [hy]
  by_cases hf : X.f₀ (blockScalarDiagonal m w * off D.S b * (off D.S y)⁻¹) = 0
  · simp [hf]
  have := abs_le.1 (deg X hb hy hf); have := abs_le.1 hw; have := X.small
  obtain ⟨nr, e⟩ := (X.kern.supp y hy).2.2.2 (abs_le.2 ⟨by linarith, by linarith⟩)
  rw [re_mul e]
  exact mul_nonneg (norm_nonneg _) (X.seed.2.2.2.2.2.2 _ _ _ (near_off _ ((X.beta.2.2.2.2.2 b).2 hb).1) (near_off _ nr))
lemma outer {w : (Ad k)ˣ} (hw : |lnd (blockScalarDiagonal m w : G k m)| ≤ m * ε) (b) : 0 ≤ (X.β b * opS D.S X.κ X.f₀ (blockScalarDiagonal m w * off D.S b)).re := by
  by_cases hb : X.β b = 0
  · simp [hb]
  rw [re_mul (X.beta.2.2.2.2.2 b).1]
  exact mul_nonneg (norm_nonneg _) (re_nonneg _ (inner X hw hb))
lemma diagonalElement_one₂ {R : Type} [CommRing R] : (blockScalarDiagonal m 1 : GL (Fin m) R) = 1 := Units.ext (by simp [scalarMatrix_val₃])
lemma diagonalElement_mem_integralGL {z : (Ad k)ˣ} (hz : ‖pv v z.val‖ = 1) : gv v (blockScalarDiagonal m z : G k m) ∈ KO v m := by
  have e : ‖pv v z.val‖ * ‖pv v (z⁻¹).val‖ = 1 := by rw [← norm_mul, ← map_mul, Units.mul_inv, map_one, norm_one]
  rw [hz, one_mul] at e
  have t (z : (Ad k)ˣ) (hz : ‖pv v z.val‖ = 1) (a b) : ‖(gv v (blockScalarDiagonal m z : G k m)).val a b‖ ≤ 1 := by
    rw [localComponent_scalarMatrix, Matrix.smul_apply, one_apply]; split_ifs <;> simp [hz]
  exact ((adelicAnalysis_aux_three_holds k m).ko v _).2 fun a b => ⟨t z hz a b, t _ e a b⟩
end WhittakerIntegrand
open WhittakerIntegrand

theorem steinbergWhittaker_of_cv_ser (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (H : ConvolutionProperties k) (H' : St_ser k) : SteinbergWhittaker k := by
  intro n m h D ε X
  obtain ⟨Ω, bs⟩ := s_base k n m h D ε X
  obtain ⟨dp, bd, -, -, un, -⟩ := bs 1 one_ne_zero norm_one.le
  obtain ⟨cκ, iκ, -, κ1, kc⟩ := X.kern.good
  obtain ⟨cβ, sβ, -, β1, -, bβ⟩ := X.beta
  have iβ : Integrable X.β .haar := cβ.integrable_of_hasCompactSupport sβ
  have co := cont_off (n := m) D.S
  have bc : Arcs.Bc (X.f 1) := ⟨dp.1, 1, bd⟩
  have e' : X.E = _ := converseOperator_placeProduct X _ _ (X.loc.fn 1 one_ne_zero norm_one.le).2.2.1
  refine ⟨?_, fun t => ?_, fun v hv => ⟨?_, ?_⟩, ?_, fun z hz => ?_⟩
  · obtain ⟨C, hC⟩ := H'.bound m Ω
    obtain ⟨a1, a2, -⟩ := H.one m _ .haar X.κ _ _ iκ co.inv.measurable bc
    obtain ⟨C', hC'⟩ := H.act m X.μ
    obtain ⟨b1, b2, -⟩ := hC' _ a1
    obtain ⟨c1, c2, -⟩ := H.one m _ .haar X.β _ _ iβ co.measurable b1
    have := c2 0 _ (b2 0 _ (a2 0 _ (hC 0 _ 1 dp bd).1))
    rw [← ENNReal.coe_toNNReal (ENNReal.mul_ne_top iβ.2.ne (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top iκ.2.ne ENNReal.ofReal_ne_top)))] at this
    exact ⟨c1, whA_cv _ _ _ (adelicWhittaker_act (whA_cv _ _ _ (whA_baseFunction X one_ne_zero norm_one.le))), _, this⟩
  · obtain ⟨K, cK, hK⟩ := kc (t + 2 * ε)
    refine ⟨Ω * (off D.S '' K) * (X.μ.support : Set _)⁻¹ * (off D.S '' tsupport X.β)⁻¹,
      ((dp.2.2.1.mul (cK.image co)).mul X.μ.support.finite_toSet.isCompact.inv).mul (sβ.isCompact.image co).inv, fun g hg ht => ?_⟩
    obtain ⟨c, C, kir⟩ := X.loc.kirillovEstimate
    have l0 : act (X.Λ 0) (X.F 1) = X.F 1 := by
      rw [← (X.loc.lay 0 1 _ (X.loc.fn 1 one_ne_zero norm_one.le).2.2.2.2.1).1]
      exact List.foldr_fixed' (fun _ => rfl) _
    have l1 := (((kir 0).2 1 one_ne_zero norm_one.le).2 g (by rw [l0]; rw [e'] at hg; exact left_ne_zero_of_mul hg)).2.1
    obtain ⟨b, hb, e⟩ := exists_ne_zero_of_convolution_ne_zero₄ hg
    obtain ⟨x, hx, e⟩ := act_ne e
    obtain ⟨y, hy, e⟩ := exists_ne_zero_of_convolution_ne_zero₄ e
    obtain ⟨γ, hγ, r⟩ := dp.2.2.2.2 _ e
    have e2 := right_ne_zero_of_mul e
    simp only [map_mul, map_inv, off_off, off_on D.S D.sets.1 (X.loc.on.1 x hx), mul_one] at e2
    have := abs_le.1 (deg X hb hy e2); have := abs_le.1 ht
    exact ⟨γ, hγ, _, Set.mul_mem_mul (Set.mul_mem_mul r ⟨y, hK y hy (by linarith), rfl⟩) (Set.inv_mem_inv.2 hx), _,
      Set.inv_mem_inv.2 ⟨b, subset_tsupport _ hb, rfl⟩, by simp [mul_assoc]⟩
  · refine Multiset.prod_induction (‖·‖ = 1) _ (fun a b ha hb => by simp [ha, hb]) norm_one fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 ha
    simp [D.norm, hv]
  · obtain ⟨p, sp, fc⟩ := X.kern.fac v hv
    exact ⟨p, sp, factors_convolution_of_mem_integralGL (fun b hb => ((near_off _ ((bβ b).2 hb).1).2.2 v).1) sp.1 sp.2.1
      (fac_act (fun y hy => (X.loc.on.1 y hy).2 v fun c => hv (D.sets.1 c)) (fc _ bc (fac_f X hv un)))⟩
  · have b0 : Arcs.Bc X.f₀ := ⟨X.seed.1, 1, X.seed.2.1⟩
    have w1 : |lnd (blockScalarDiagonal m 1 : G k m)| ≤ m * ε := by rw [diagonalElement_one₂, logNormDet_one, abs_zero]; exact mul_nonneg m.cast_nonneg X.small.1.le
    have c1 := X.loc.cen 1
    have o := outer X w1
    have i := inner X w1 β1
    rw [diagonalElement_one₂] at c1 o i
    rw [e', tp, c1, if_pos (by simp), one_mul, map_one]
    refine re_pos cβ iβ (boundedContinuous_comp_continuous (H.one m _ .haar X.κ _ _ iκ co.inv.measurable b0).1 (continuous_const.mul co)) o ?_
    rw [re_mul (bβ 1).1]
    refine mul_pos (norm_pos_iff.2 β1) (re_pos cκ iκ (boundedContinuous_comp_continuous b0 (continuous_const.mul co.inv)) i ?_)
    rw [re_mul ((X.kern.supp 1 κ1).2.2.2 (by simp [logNormDet_one])).2]
    exact mul_pos (norm_pos_iff.2 κ1) (by simpa using X.seed.2.2.2.2.1)
  · rw [e', tp, X.loc.cen]
    split_ifs with e
    · obtain ⟨w, hw⟩ := exists_off_dia_eq_dia (n := m) D.S z
      have := logNormDet_off_of_mem_maximalCompact (m := m) fun v hv => diagonalElement_mem_integralGL (e v hv)
      rw [hw] at this
      rw [one_mul, hw]
      refine re_nonneg _ (outer X ?_)
      rw [this, logNormDet_scalarMatrix_eq_mul, abs_mul, Nat.abs_cast]; gcongr
    · simp

end GeneralLinearForms.Steinberg
