import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.ZetaIntegralCell
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.UnitScalars

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel.Zeta
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground (Sys eulerFactorPolynomial ten Par qs)
open GeneralLinearForms.Arcs (FarRight)
open GeneralLinearForms.ArchimedeanConverse (IsSphericalWhittakerOff DD GluingInvariances ub Ety)
open GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.ZetaIntegralClassDecomposition (UnipotentCompactSetOff unipotentIntegral_mul_right_iff)
open GeneralLinearForms.Proofs₂.ZetaIntegralFiniteParts (localComponent_longWeyl_mul_transposeInv infComponent_longWeyl_mul_transposeInv localComponent_transposeInv infComponent_transposeInv localComponent_longWeyl infComponent_longWeyl t1 map_longWeyl_mul_transposeInv)
open GeneralLinearForms.Proofs₂.SphericalHeckeTranslates (transposeInv_mul₆ transposeInv_transposeInv₇ longestElement_mem_maximalCompact)
open GeneralLinearForms.Proofs₂.OpenFinitePart (arch_embedding_comm_of_infinite_part_eq_one)
open GeneralLinearForms.Proofs₂.GluingScaling (map_scalarMatrix₃)
open GeneralLinearForms.Proofs₂.FourierCoefficientOneStep (scalarMatrix_mul_comm₁₁)

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem scalarGL_inv₃ {R : Type} [CommRing R] (z : Rˣ) : (blockScalarDiagonal r z⁻¹ : GL (Fin r) R) = (blockScalarDiagonal r z)⁻¹ := Units.ext rfl
theorem ww {R : Type} [CommRing R] : (wl r : GL (Fin r) R) * wl r = 1 := (hW R r).2.2.1
theorem tw {R : Type} [CommRing R] : transposeInverse₃ (wl r : GL (Fin r) R) = wl r := (hW R r).2.1
theorem wl_mul_tinv_involutive {R : Type} [CommRing R] (g : GL (Fin r) R) : wl r * transposeInverse₃ (wl r * transposeInverse₃ g) = g := by
  rw [transposeInv_mul₆, tw, transposeInv_transposeInv₇, ← mul_assoc, ww, one_mul]

theorem idele (c : ℕ) (hc : 0 < c) : ∃ z : (Ad k)ˣ, pinf z.val = 1 ∧ (∀ v, pv v z.val = c) ∧ ln z = -(Module.finrank ℚ k * Real.log c) := by
  have L := hb.ln k
  have c0 : (c : k) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have d0 : (Module.finrank ℚ k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  have cR : (0 : ℝ) < c := Nat.cast_pos.2 hc
  obtain ⟨h1, h2, h3⟩ := L.zr (-(Module.finrank ℚ k * Real.log c))
  have e : (Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (c : k) c0)).val = (c : Ad k) := map_natCast (algebraMap k (Ad k)) c
  refine ⟨Units.map (algebraMap k (Ad k)).toMonoidHom (Units.mk0 (c : k) c0) * zr k (-(Module.finrank ℚ k * Real.log c)), ?_, fun v => ?_, ?_⟩
  · rw [Units.val_mul, map_mul, h2, e, map_natCast, neg_div, mul_div_cancel_left₀ _ d0, Real.exp_neg, Real.exp_log cR,
      ← map_natCast (algebraMap ℝ (EE k)) c, ← map_mul, mul_inv_cancel₀ cR.ne', map_one]
  · rw [Units.val_mul, map_mul, h3, e, map_natCast, mul_one]
  · rw [L.mul, L.rat, h1, zero_add]

def sig (z : (Ad k)ˣ) (h : G k r) : G k r := wl r * transposeInverse₃ h * blockScalarDiagonal r z⁻¹
def pt (r : ℕ) (z : (Ad k)ˣ) : G k r := (jE (wl r))⁻¹ * wl r * blockScalarDiagonal r z⁻¹

theorem sig_sig (z : (Ad k)ˣ) (h : G k r) : sig z (sig z h) = h := by
  unfold sig
  rw [transposeInv_mul₆, ← mul_assoc, wl_mul_tinv_involutive, GeneralLinearForms.Proofs₂.HeckePolynomialOperator.transposeInv_partialScalar₂, inv_inv, scalarGL_inv₃, mul_inv_cancel_right]

theorem ginf_jE_wl_inv_mul_wl : glInfiniteComponent ((jE (wl r))⁻¹ * wl r : G k r) = 1 := by
  rw [map_mul, map_inv, infComponent_longWeyl hW, ((hb.cmp k r).jE _).1, inv_mul_cancel]

theorem sig_cell (z : (Ad k)ˣ) (y : G k r) (g) (κ : G k r) :
    sig z (y * jE g * 1 * κ) = (wl r * transposeInverse₃ y * wl r) * jE (wl r * transposeInverse₃ g) * pt r z * transposeInverse₃ κ := by
  have e : jE (wl r * transposeInverse₃ g) * ((jE (wl r))⁻¹ * wl r) = (wl r : G k r) * transposeInverse₃ (jE g) := by
    rw [map_mul, mul_assoc, arch_embedding_comm_of_infinite_part_eq_one (hb.cmp k r) _ _ ginf_jE_wl_inv_mul_wl, GeneralLinearForms.Proofs₂.KernelInverseTranspose.jE_inverseTranspose hb.cmp, ← mul_assoc, mul_inv_cancel_left]
  unfold sig pt
  rw [mul_one, transposeInv_mul₆, transposeInv_mul₆]
  calc _ = wl r * transposeInverse₃ y * (wl r * wl r) * transposeInverse₃ (jE g) * (transposeInverse₃ κ * blockScalarDiagonal r z⁻¹) := by rw [ww]; simp only [mul_assoc, one_mul]
    _ = wl r * transposeInverse₃ y * wl r * (jE (wl r * transposeInverse₃ g) * ((jE (wl r))⁻¹ * wl r)) * (blockScalarDiagonal r z⁻¹ * transposeInverse₃ κ) := by rw [e, scalarMatrix_mul_comm₁₁]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem sig_pt (z : (Ad k)ˣ) (g) (κ : G k r) : sig z (jE g * pt r z * transposeInverse₃ κ) = jE (wl r * transposeInverse₃ g) * 1 * κ := by
  have := sig_cell z 1 (wl r * transposeInverse₃ g) κ
  rw [t1, mul_one (wl r), ww, one_mul, one_mul, wl_mul_tinv_involutive] at this
  rw [← this, sig_sig]

theorem scalarGL_inv_component_mem_maximalCompact {z : (Ad k)ˣ} {u : Pl k} (h : ‖pv u z.val‖ = 1) : gv u (blockScalarDiagonal r z⁻¹ : G k r) ∈ KO u r := by
  rw [scalarGL_inv₃, map_inv]
  refine inv_mem ?_
  unfold gv
  rw [map_scalarMatrix₃]
  exact GeneralLinearForms.Proofs₂.TorusLaurentExpansion.diagonal_mem_integralGroup_of_norm_one hb.cmp hb.mat u r h

theorem unipotentCompact_sig {z : (Ad k)ˣ} {u : Pl k} (h : ‖pv u z.val‖ = 1) {g : G k r} (hg : NK u g) : NK u (sig z g) := by
  unfold sig
  rw [unipotentIntegral_mul_right_iff u _ _ (scalarGL_inv_component_mem_maximalCompact h)]
  obtain ⟨y, hy, hk⟩ := hg
  refine ⟨_, ((hW _ r).2.2.2.1 y hy).1, ?_⟩
  rw [localComponent_longWeyl_mul_transposeInv hW, ← mul_assoc, mul_assoc _ (wl r) (wl r), ww, mul_one, mul_assoc, ← transposeInv_mul₆]
  exact mul_mem (longestElement_mem_maximalCompact (hb.cmp k r)) (GeneralLinearForms.Proofs₂.GindikinKarpelevichZonalFunction.transposeInverse_mem_integralGL₂ hb.cmp _ hk)

theorem ginf_pt_eq_one {z : (Ad k)ˣ} (h : pinf z.val = 1) : glInfiniteComponent (pt r z) = 1 := by
  have : Units.map (pinf (k := k)).toMonoidHom z = 1 := Units.ext h
  unfold pt
  rw [map_mul, ginf_jE_wl_inv_mul_wl, one_mul, scalarGL_inv₃, map_inv, inv_eq_one]
  unfold glInfiniteComponent
  rw [map_scalarMatrix₃, this]
  exact Units.ext (by simp [blockScalarDiagonal])

theorem pt_component_mem_maximalCompact {z : (Ad k)ˣ} {u : Pl k} (h : ‖pv u z.val‖ = 1) : gv u (pt r z) ∈ KO u r := by
  unfold pt
  rw [map_mul, map_mul, map_inv, ((hb.cmp k r).jE _).2, inv_one, one_mul, localComponent_longWeyl hW]
  exact mul_mem (longestElement_mem_maximalCompact (hb.cmp k r)) (scalarGL_inv_component_mem_maximalCompact h)

theorem logDet_pt (z : (Ad k)ˣ) : lnd (pt r z) = -(r * ln z) := by
  have M := (hb.om k r).lnd.2.1
  have h1 : lnd (1 : G k r) = 0 := by have := M 1 1; rw [one_mul] at this; linarith
  have h2 := M (wl r) (wl r)
  have h3 := M (jE (wl r))⁻¹ (jE (wl r))⁻¹
  have h4 := M (blockScalarDiagonal r z)⁻¹ (blockScalarDiagonal r z)
  rw [ww] at h2
  rw [← _root_.mul_inv_rev, ← map_mul, ww, map_one, inv_one] at h3
  rw [inv_mul_cancel, GeneralLinearForms.Proofs₂.TestFunctionDecay.logNormDet_scalar₃ (hb.ln k) (hb.mat _ r)] at h4
  unfold pt
  rw [M, M, scalarGL_inv₃]
  linarith

variable [IsTotallyComplex k] [AdeleTopologyProperties k] {E : Setting k} {D : Data E r} {X : Subgroup (G k r)} {ξ a a' : G k r → ℂ}

theorem supp (hX : E.Level X ξ) (ha : D.Weights a a') (h : G k r) (h0 : a h ≠ 0) (hS : h ∈ UnipotentCompactSetOff D.S) : ∃ y g, ∃ κ ∈ X, Uni y ∧ h = y * jE g * 1 * κ := by
  have C := hb.cmp k r
  obtain ⟨y₀, hy₀, hu, hv⟩ := ha.supp h h0
  have loc : ∀ v, ∃ y : GL (Fin r) (v.adicCompletion k), Uni y ∧ (v ∈ D.S → y = gv v y₀) ∧ (v ∉ D.S → y * gv v h ∈ KO v r) := fun v => by
    by_cases e : v ∈ D.S
    · exact ⟨gv v y₀, GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.unipotent_local_component v y₀ hy₀, fun _ => rfl, fun e' => absurd e e'⟩
    · obtain ⟨y, h1, h2⟩ := hS v e
      exact ⟨y, h1, fun e' => absurd e' e, fun _ => h2⟩
  choose f f1 f2 f3 using loc
  obtain ⟨y, y1, y2⟩ := C.ex 1 f (by
    filter_upwards [C.ae h, D.S.eventually_cofinite_notMem] with v h1 h2
    exact (Subgroup.mul_mem_cancel_right _ h1).1 (f3 v h2))
  have hy : Uni y := GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting.uni_of (hb.bas k) y y1 fun v => y2 v ▸ f1 v
  have e : ∀ v, gv v ((jE (glInfiniteComponent h))⁻¹ * (y * h)) = f v * gv v h := fun v => by rw [map_mul, map_inv, (C.jE _).2, inv_one, one_mul, map_mul, y2]
  refine ⟨y⁻¹, glInfiniteComponent h, (jE (glInfiniteComponent h))⁻¹ * (y * h), (hX.mem _).2 ⟨?_, ?_, fun v hne => ?_⟩,
    GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity.uni_inv (hb.mat _ r) _ hy, by group⟩
  · rw [map_mul, map_inv, (C.jE _).1, map_mul, y1, one_mul, inv_mul_cancel]
  · rw [e, f2 _ D.mem, ← map_mul]; exact hu
  · rw [e]
    by_cases h1 : v ∈ D.S
    · rw [f2 v h1, ← map_mul]; exact hv v h1 hne
    · exact f3 v h1

theorem value (hX : E.Level X ξ) (ha : D.Weights a a') {h : 0 < r} {v τ κ₀ W'} (hv : Factored E h v τ κ₀ W') (g) (κ) (hκ : κ ∈ X) :
    a (jE g * 1 * κ) * co ((-1 : ℤ) : k) 0 v (jE g * 1 * κ) = κ₀ 1 * ∏ i, W' i (E.A.gI i g) := by
  obtain ⟨hc, ht, hF, -⟩ := hv
  obtain ⟨C0, hC0⟩ := hc.bdd
  have e1 : a (jE g) = 1 := (ha.wt.1.dep _ 1 fun u _ => by rw [((hb.cmp k r).jE g).2, map_one]).trans ha.one
  have e2 : (fun x => v (x * κ)) = conj (ξ κ) • v := funext fun x => by
    have := congrArg conj ((hX.typed _).1 ht.2.1 κ hκ x)
    simpa using this
  have e3 := hF.2 1 g (map_one _)
  have e4 : ξ κ * conj (ξ κ) = 1 := by rw [mul_conj', (hX.mul κ hκ).1]; simp
  rw [one_mul] at e3
  rw [mul_one, (hX.typed _).1 ha.typed.1 κ hκ, e1, ← (hb.co1 k r _).rt, e2,
    GeneralLinearForms.Proofs₂.WhittakerGrowthAlongRay.co_smul (hb.co1 k r _) v hc.cont C0 hC0, Pi.smul_apply, e3, smul_eq_mul]
  linear_combination (κ₀ 1 * ∏ i, W' i (E.A.gI i g)) * e4

theorem a'_eq (ha : D.Weights a a') {z : (Ad k)ˣ} (hz : ∀ v, pv v z.val = D.c) (h : G k r) : a' h = a (sig z h) := by
  obtain ⟨z', h1, h2⟩ := ha.eq
  rw [h2]
  refine ha.wt.1.dep _ _ fun v hv => ?_
  have : Units.map (pv v).toMonoidHom z' = Units.map (pv v).toMonoidHom z := Units.ext ((h1 v hv).trans (hz v).symm)
  unfold sig
  rw [map_mul _ _ (blockScalarDiagonal r _), map_mul _ _ (blockScalarDiagonal r _), scalarGL_inv₃, scalarGL_inv₃, map_inv, map_inv]
  unfold gv
  rw [map_scalarMatrix₃, map_scalarMatrix₃, this]

theorem co_eq {h : 0 < r} {v τ κ₀ W'} (hv : Factored E h v τ κ₀ W') {z : (Ad k)ˣ} (h1 : pinf z.val = 1) (hz : ∀ v, pv v z.val = D.c) (g : G k r) :
    co (1 : k) 0 (v ∘ transposeInverse₃) g = co ((-1 : ℤ) : k) 0 v (sig z g) := by
  obtain ⟨hc, ht, -⟩ := hv
  have e := (hb.co1 k r ((-1 : ℤ) : k)).cen 0 v z 1 (fun x => by
    rw [one_mul]
    exact s_scalar E ⟨r, h, v, hc⟩ τ z D.c 1 D.two ht (by rw [h1, map_one]) (fun u => by rw [hz, Rat.cast_natCast]) x) (sig z g)
  rw [one_mul] at e
  rw [← e, (s_GammaMultiplicativity_whittakerOfDualFunction k r 1 v hc.cont (fun γ x _ => hc.inv γ x) g).1, scalarMatrix_mul_comm₁₁]
  unfold sig
  rw [scalarGL_inv₃, inv_mul_cancel_right, Int.cast_neg, Int.cast_one]

end GeneralLinearForms.OneLevel.Zeta
