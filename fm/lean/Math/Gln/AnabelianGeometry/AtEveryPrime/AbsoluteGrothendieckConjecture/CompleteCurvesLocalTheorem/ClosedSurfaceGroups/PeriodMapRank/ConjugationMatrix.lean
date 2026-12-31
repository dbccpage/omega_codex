import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.ConjugationMatrix
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PeriodMapRank.CoverFormBasis
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.FreeCover.DualityAndTransport.TransportMatrix

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussFields.LogDerivativeLimits AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights
  AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.ClosedSurfaceClasses.Up.L0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne
  AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.S0 AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Up.TransportRankOne.Tra AbsoluteGrothendieck.TransportRankOne.ConvergesOnOpenPolydisc₂ AbsoluteGrothendieck.TransportRankOne.FormDescentKernel AbsoluteGrothendieck.TransportRankOne.Fl AbsoluteGrothendieck.TransportRankOne.EigensectionSubspace AbsoluteGrothendieck.TransportRankOne.Pair AbsoluteGrothendieck.SenSplittingMarkedGroup.SenConjugationTransport
  AbsoluteGrothendieck.SenSplittingMarkedGroup.O AbsoluteGrothendieck.GaussPointSenTheory.SenOperator AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def r1_Phi_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) (g : X.F) : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h) :=
  Matrix.of fun r1 r => M.D (g * (M.b r : X.F) * g⁻¹) r1

theorem r1_Phi_eq_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act c up U} (hD : DataAtEveryPrime p M act c up U) (y : SymAtEveryPrime M M) {g : X.F}
    (hy : y.Conj g) (Φ : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h))
    (h : ∀ v ∈ M.V, M.D (y.φ v) = Φ.mulVec fun r => psh p (latticeMapMatrix₂ p y.q) (M.D v r)) : Φ = r1_Phi_atEveryPrime M g := by
  refine Matrix.ext fun i r => ?_
  have h1 := congrFun (h _ (M.b r).2) i
  rw [foxDerivative_basis_atEveryPrime M act c up U hD r, psh_single, Matrix.mulVec_single_one, hy.2 _ (M.b r).2] at h1
  exact h1.symm

theorem r1_Phi_in_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) {act c up U} (hD : DataAtEveryPrime p M act c up U) {g : X.F} (hg : g ∈ M.V) :
    r1_Phi_atEveryPrime M g = th p (M.ab g) • (1 : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)) -
      Matrix.vecMulVec (M.D g) fun r => th p (delAtEveryPrime p M r) - 1 := by
  have hF : ∀ v ∈ M.V, ∀ y ∈ M.V, M.D (v * y) = M.D v + th p (M.ab v) • M.D y := hD.2.1.1
  have h1 : M.D 1 = 0 := by
    have := hF 1 (one_mem _) 1 (one_mem _)
    rw [mul_one, r1_ab_one_atEveryPrime, show th p (0 : M.B) = 1 from AbsoluteGrothendieck.TransportRankOne.Pair.th_zero_eq_one, one_smul] at this
    exact add_eq_left.1 this.symm
  have h2 := hF g hg _ (inv_mem hg)
  rw [mul_inv_cancel, h1] at h2
  refine Matrix.ext fun i r => ?_
  have h3 := hF g hg _ (mul_mem (M.b r).2 (inv_mem hg))
  rw [hF _ (M.b r).2 _ (inv_mem hg), foxDerivative_basis_atEveryPrime M act c up U hD r, ← mul_assoc] at h3
  have h4 := congrFun h3 i
  have h5 := congrFun h2 i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply] at h4 h5
  simp only [r1_Phi_atEveryPrime, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, delAtEveryPrime]
  rw [h4]
  linear_combination (-(th p (M.ab (M.b r : X.F)))) * h5

theorem r1_del_ne_atEveryPrime (hC : ClassesOfPointAtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (J : padicIntMvPowerSeries p M'.h →+* PowerSeries z.G.CC)
    (s : M'.B → z.G.CC) (hJ : ∀ a, J (th p a) = PowerSeries.C (s a) * es (z.β (π a)))
    (hd : ∀ v ∈ M'.V, dZ p (delAtEveryPrime p M') (M'.D v) = th p (M'.ab v) - 1) :
    ∃ i0, J (th p (delAtEveryPrime p M' i0) - 1) ≠ 0 := by
  by_contra hn
  push Not at hn
  let i : Fin M.h := ⟨0, by show 0 < M.d + 1 + M.e; omega⟩
  obtain ⟨a', ha'⟩ := r1_pull_q_atEveryPrime z k' π hV hπ (Pi.single i 1)
  obtain ⟨v, hv, rfl⟩ := r1_onto_atEveryPrime M' a'
  have h1 := congrArg J (hd v hv)
  simp only [dZ, map_sum, map_mul, hn, mul_zero, Finset.sum_const_zero] at h1
  rw [map_sub, map_one, hJ, ha', eq_comm, sub_eq_zero] at h1
  have h2 := congrArg (PowerSeries.coeff 0) h1
  have h3 := congrArg (PowerSeries.coeff 1) h1
  simp only [PowerSeries.coeff_C_mul, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
    PowerSeries.coeff_one] at h2 h3
  simp only [pow_zero, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one, if_true,
    pow_one, one_ne_zero, if_false] at h2 h3
  rw [h2, one_mul, ← r1_beta_zero_atEveryPrime z] at h3
  have h4 := congrFun (sz_beta_inj_atEveryPrime hC z h3) i
  rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, Pi.zero_apply] at h4
  exact pow_ne_zero k' (Fact.out : p.Prime).ne_zero (by exact_mod_cast h4)

theorem r1_conj_mem_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k' : ℕ} (hV : M.IsModPowerKernel k' M'.V) {g : X.F} (hg : g ∈ M.V) (w : X.F) :
    w ∈ M'.V ↔ g * w * g⁻¹ ∈ M'.V := by
  have key : ∀ g ∈ M.V, ∀ w ∈ M'.V, g * w * g⁻¹ ∈ M'.V := fun g hg w hw => by
    obtain ⟨h1, h2⟩ := (hV w).1 hw
    refine (hV _).2 ⟨mul_mem (mul_mem hg h1) (inv_mem hg), ?_⟩
    rw [r1_ab_mul_atEveryPrime M (mul_mem hg h1) (inv_mem hg), r1_ab_mul_atEveryPrime M hg h1, r1_ab_inv_atEveryPrime M hg, add_neg_cancel_comm]
    exact h2
  refine ⟨key g hg w, fun h => ?_⟩
  have := key g⁻¹ (inv_mem hg) _ h
  rwa [show g⁻¹ * (g * w * g⁻¹) * g⁻¹⁻¹ = w by group] at this

theorem r1_q_inv_atEveryPrime {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} {k' : ℕ} (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k' M'.V)
    (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) (ψ : AddChar M'.B ℂ_[p])
    (hinv : ∀ g ∈ M.V, ∀ w ∈ M'.V, ψ (M'.ab (g * w * g⁻¹)) = ψ (M'.ab w)) (y : SymAtEveryPrime M' M') {g : X.F}
    (hg : g ∈ M.V) (hy : y.Conj g) (a : M'.B) : π (y.q a) = π a ∧ ψ (y.q a) = ψ a := by
  obtain ⟨w, hw, rfl⟩ := r1_onto_atEveryPrime M' a
  have h1 := ((hV w).1 hw).1
  rw [← y.hq w hw, hy.2 w hw, hinv g hg w hw, ← hπ _ ((r1_conj_mem_atEveryPrime hV hg w).1 hw), ← hπ w hw,
    r1_ab_mul_atEveryPrime M (mul_mem hg h1) (inv_mem hg), r1_ab_mul_atEveryPrime M hg h1, r1_ab_inv_atEveryPrime M hg, add_neg_cancel_comm]
  exact ⟨rfl, rfl⟩

theorem onZ_pullback_th_eq_exp_atEveryPrime (hFun : FunAuxiliaryStatement p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (π : M'.B →ₗ[ℤ_[p]] M.B) (a : M'.B) :
    onZ z.G.io (fun a => z.β (π a)) (th p a) = es (z.β (π a)) :=
  (hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => r1_beta_pull_lin_atEveryPrime z π a)).2.2.2.2.2.2.2.2.1 a

theorem r1_hol_atEveryPrime (hFun : FunAuxiliaryStatement p) (hS : TorsionTranslationRingHom p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M)
    (π : M'.B →ₗ[ℤ_[p]] M.B) {ζ : Fin M'.h → ℂ_[p]} (hζ : IsPrimePowerTorsionPoint p ζ) (f : padicIntMvPowerSeries p M'.h) :
    Hol (fun a => z.β (π a)) (translateRestrictionHom hS z.G.io (fun a => z.β (π a)) ζ hζ f) :=
  ((hFun z.G.CC z.G.io M'.h (fun a => z.β (π a)) z.G.io_norm
    (fun a => r1_beta_pull_lin_atEveryPrime z π a)).2.2.2.2.2.2.2.2.2 _
      (((hS _).2.2.2.2.2 ζ hζ).1 _ ((hS _).1 f)).1).1

theorem r1_data_atEveryPrime (hEx : MarkedGroupDataExist₂AtEveryPrime p) {X : CtxAtEveryPrime p} {M M' : ModAtEveryPrime X} (z : PtAtEveryPrime M) (k' : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B)
    (hV : M.IsModPowerKernel k' M'.V) (hπ : ∀ w ∈ M'.V, M.ab w = π (M'.ab w)) :
    ∃ (z' : PtAtEveryPrime M') (ι : Fin (M.d + 1) ↪ Fin (M'.d + 1)) (act : _) (c : _) (up : _) (U : _),
      DataAtEveryPrime p M' act c up U ∧ (∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a)) ∧
      (∀ l a, c l (toV p a) = form (z'.c l) a) ∧
      beta p z.G.io (Function.extend ι z.G.θ 0) c = fun a => z.β (π a) := by
  obtain ⟨c', ι, hwt, hind, hcι⟩ := r1_pt_forms_atEveryPrime hEx z k' π hV hπ
  let z' : PtAtEveryPrime M' := ⟨c', hwt, hind, (hEx.2.1 (M'.d + 1)).some⟩
  obtain ⟨act, c, up, U, h1, h2, h3, hc, -⟩ := (((hEx.2.2.2 X).2.2 M').2.2.2.2 z').2
  have hι : ∀ j a, form (z'.c (ι j)) a = form (z.c j) (π a) := fun j a => by
    show form (c' (ι j)) a = _
    rw [hcι, form_pullbackFormCoords]
  refine ⟨z', ι, act, c, up, U, ⟨h1, h2, h3⟩, hι, hc, funext fun a => ?_⟩
  rw [beta, sum_extend_mul₂]
  exact Finset.sum_congr rfl fun j _ => by rw [hc, hι]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.R1
