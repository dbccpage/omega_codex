import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.LatticeMapPullback
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.PeriodMapHomomorphism

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem r1_beta_mem_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β a ∈ z.G.FF :=
  sum_mem fun j _ => mul_mem (sz_theta_mem z.G j) (gaussField_io_mem z.G _)

theorem r1_beta_zero_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) : z.β 0 = 0 := by
  simp [PtAtEveryPrime.β, form]

theorem r1_beta_smul_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (t : ℤ_[p]) (b : M.B) :
    z.β (t • b) = z.G.zp t * z.β b := by
  simp only [PtAtEveryPrime.β, form, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, Finset.mul_sum, GF.zp,
    RingHom.comp_apply]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

theorem r1_beta_sum_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {ι : Type} (s : Finset ι) (b : ι → M.B) :
    z.β (∑ i ∈ s, b i) = ∑ i ∈ s, z.β (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [r1_beta_zero_atEveryPrime]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, sz_beta_add_atEveryPrime, ih]

theorem r1_beta_pull_lin_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] M.B)
    (a : Fin h' → ℤ_[p]) : z.β (π a) = ∑ i, z.G.zp (a i) * z.β (π (Pi.single i 1)) := by
  have ha : a = ∑ i, a i • (Pi.single i 1 : Fin h' → ℤ_[p]) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [ha]
  rw [map_sum, r1_beta_sum_atEveryPrime]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, r1_beta_smul_atEveryPrime]

theorem beta_pullback_mem_FF₂_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] M.B)
    (a : Fin h' → ℤ_[p]) : z.β (π a) ∈ z.G.FF := r1_beta_mem_atEveryPrime z _

theorem coeff_onS_pullback_mem_FF₃_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) {h' : ℕ} (π : (Fin h' → ℤ_[p]) →ₗ[ℤ_[p]] M.B)
    (f : padicComplexPowerSeries p h') (n : ℕ) : PowerSeries.coeff n (onS z.G.io (fun a => z.β (π a)) f) ∈ z.G.FF :=
  In_onS z.G.FF z.G.io (fun a => z.β (π a)) (fun i => r1_beta_mem_atEveryPrime z _) f (fun I => gaussField_io_mem z.G _) _

theorem r1_beta_neg_atEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) (a : M.B) : z.β (-a) = - z.β a := by
  simp only [PtAtEveryPrime.β, form, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib, mul_neg]

theorem r1_pull_q_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (a : M.B) :
    ∃ a', z.β (π a') = z.β (((p ^ k' : ℕ) : ℤ_[p]) • a) := by
  obtain ⟨-, -, -, hon, -⟩ := M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1
  obtain ⟨w, hw, hwa⟩ := hon (((p ^ k' : ℕ) : ℤ_[p]) • a)
  have hw' : w ∈ M'.V := (hV w).2 ⟨hw, fun i => by
    rw [hwa, Pi.smul_apply, smul_eq_mul, Nat.cast_pow]
    exact dvd_mul_right _ _⟩
  exact ⟨M'.ab w, by rw [← hπ w hw', hwa]⟩

theorem r1_ab_mul_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    M.ab (a * b) = M.ab a + M.ab b := by
  have hP := M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1
  funext i
  have h1 := (hP.2.2.1 i).2 _ ha _ hb
  try simp only at h1
  rw [Pi.add_apply, h1]

theorem r1_ab_one_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : M.ab 1 = 0 := by
  have h := r1_ab_mul_atEveryPrime M (one_mem M.V) (one_mem M.V)
  rw [mul_one] at h
  exact (add_eq_left.1 h.symm)

theorem r1_ab_inv_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a : X.F} (ha : a ∈ M.V) : M.ab a⁻¹ = - M.ab a := by
  have h := r1_ab_mul_atEveryPrime M ha (inv_mem ha)
  rw [mul_inv_cancel, r1_ab_one_atEveryPrime] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem r1_ab_pow_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a : X.F} (ha : a ∈ M.V) (n : ℕ) :
    M.ab (a ^ n) = (n : ℤ_[p]) • M.ab a := by
  induction n with
  | zero => rw [pow_zero, r1_ab_one_atEveryPrime, Nat.cast_zero, zero_smul]
  | succ n ih => rw [pow_succ, r1_ab_mul_atEveryPrime M (pow_mem ha n) ha, ih, Nat.cast_succ, add_smul, one_smul]

theorem r1_ab_comm_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {a b : X.F} (ha : a ∈ M.V) (hb : b ∈ M.V) :
    M.ab (a * b * a⁻¹ * b⁻¹) = 0 := by
  rw [r1_ab_mul_atEveryPrime M (mul_mem (mul_mem ha hb) (inv_mem ha)) (inv_mem hb),
    r1_ab_mul_atEveryPrime M (mul_mem ha hb) (inv_mem ha), r1_ab_mul_atEveryPrime M ha hb, r1_ab_inv_atEveryPrime M ha, r1_ab_inv_atEveryPrime M hb]
  abel

theorem restrict_mem_weight_one_atEveryPrime {X : CtxAtEveryPrime p} {V W : Subgroup X.F} (hle : W ≤ V) (f : X.F → ℂ_[p])
    (hf : (fun v : V => f v) ∈ HomsOfWeight₂ p X.ρ V 1) : (fun w : W => f w) ∈ HomsOfWeight₂ p X.ρ W 1 := by
  obtain ⟨H, hH, hH0, ⟨hc, hadd⟩, he⟩ := hf
  refine ⟨H, hH, hH0, ⟨?_, fun u v => hadd ⟨u, hle u.2⟩ ⟨v, hle v.2⟩⟩, fun σ hσ u h => he σ hσ ⟨u, hle u.2⟩ (hle h)⟩
  exact hc.comp (continuous_subtype_val.subtype_mk (fun x : W => hle x.2))

theorem weight_one_pullbackFormCoords_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (π : M'.B →ₗ[ℤ_[p]] M.B) (hle : M'.V ≤ M.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (c : Fin M.h → ℂ_[p]) (hc : M.MarkedFormHasWeight₂ 1 c) : M'.MarkedFormHasWeight₂ 1 (pullbackFormCoords π c) := by
  have h1 := restrict_mem_weight_one_atEveryPrime hle (fun y => form c (M.ab y)) hc
  have h2 : (fun v : M'.V => form (pullbackFormCoords π c) (M'.ab v)) = fun w : M'.V => form c (M.ab w) := by
    funext w
    rw [form_pullbackFormCoords, hπ w w.2]
  show (fun v : M'.V => form (pullbackFormCoords π c) (M'.ab v)) ∈ HomsOfWeight₂ p X.ρ M'.V 1
  rw [h2]
  exact h1

theorem r1_onto_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (a : M.B) : ∃ w ∈ M.V, M.ab w = a :=
  M.ex.2.2.choose_spec.choose_spec.choose_spec.choose_spec.1.2.2.2.1 a

theorem two_le_prime_periodMapRank_atEveryPrime (X : CtxAtEveryPrime p) : 2 ≤ p := by
  have h2 : 2 ≤ p := X.hyp.1.1
  have h3 := (Fact.out : p.Prime).two_le
  omega

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
