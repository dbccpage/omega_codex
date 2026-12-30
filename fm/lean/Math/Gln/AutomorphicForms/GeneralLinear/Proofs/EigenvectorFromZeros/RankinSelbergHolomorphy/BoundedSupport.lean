import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.RankinSelbergHolomorphy.Integrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.LocalEigenvector.DoubleCoset

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LogDetFactorBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.Proofs₂.BandIdentitySeriesBounds GeneralLinearForms.Proofs₂.RankinSelbergEulerProduct₃

variable {k : Type} [Field k] [NumberField k] {J : ℕ}

theorem zp_jE_of_zp (p : GL (Fin (J + 1 + 1)) (EE k)) (hp : HasLastRowZeroOffDiagonal p) : HasLastRowZeroOffDiagonal (jE p : G k (J + 1 + 1)) := by
  intro b hb
  show (1 + (p.val - 1).map infiniteInclusion : Matrix _ _ (Ad k)) (Fin.last _) b = 0
  have hne : Fin.last (J + 1) ≠ b := fun e => by rw [← e] at hb; simp at hb
  rw [Matrix.add_apply, one_apply_ne hne, Matrix.map_apply, Matrix.sub_apply, one_apply_ne hne, hp b hb]
  simp

theorem factor [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {S : Finset (Pl k)} {a : Sys k} {l : ℝ} {F Θ : G k (J + 1 + 1) → ℂ}
    {aw : G k (J + 1) → ℂ} (ws : WeightedWhittakerHypotheses c S a l F Θ aw) (P : G k (J + 1 + 1)) (hP : HasLastRowZeroOffDiagonal P) (hS : ∀ u ∉ S, gv u P = 1) :
    ∃ a₀ : G k (J + 1), OnI S a₀ ∧ ∀ h₁ Y, OnI S h₁ → Ofs S Y → glInfiniteComponent Y = 1 → co c 0 F (uh h₁ * P * Y) ≠ 0 → aw (h₁ * a₀) ≠ 0 := by
  obtain ⟨z, y, a₀, hz, hy, e⟩ := exists_scalar_mul_mul_blockEmbed K.mat P hP
  obtain ⟨w, hw⟩ := ws.cen z
  have A := K.mat (Ad k) (J + 1 + 1)
  have A' := K.mat (Ad k) (J + 1)
  have ha : OnI S a₀ := by
    intro u hu
    have h1 : pv u z.val = 1 := by
      rw [hz]
      have : (gv u P).val (Fin.last (J + 1)) (Fin.last (J + 1)) = 1 := by rw [hS u hu]; simp
      exact this
    have h2 := hS u hu
    rw [e, map_mul, map_mul, localComponent_scalar_eq_one u _ z h1, one_mul, localComponent_adelicBlockEmbed₂] at h2
    have h3 : up (J + 1).le_succ (gv u a₀) = (gv u y)⁻¹ := eq_inv_of_mul_eq_one_right h2
    refine eq_one_of_blockEmbed K.mat _ ?_
    rw [h3]
    exact ((K.mat _ _).zs _).2.2 _ (((A.map _ (pv u)).2.2.2 y).2.2.2 _ hy)
  refine ⟨a₀, ha, fun h₁ Y hh hY hY' hne h0 => hne ?_⟩
  have e' : uh h₁ * P * Y = blockScalarDiagonal (J + 1 + 1) z * (((uh h₁)⁻¹)⁻¹ * y * (uh h₁)⁻¹ * (uh (h₁ * a₀) * Y)) := by
    have hd := scalarMatrix_commute_left z (uh h₁)
    rw [e, show uh h₁ * (blockScalarDiagonal (J + 1 + 1) z * y * up (J + 1).le_succ a₀) = (uh h₁ * blockScalarDiagonal (J + 1 + 1) z) * y * uh a₀ by
      simp only [mul_assoc], ← hd, map_mul]
    group
  have hq : IsUnipotentFromRow (J + 1) (uh h₁)⁻¹ := (A.qs _).2.2 _ (((A.up (J + 1) (J + 1).le_succ h₁).2.1 (J + 1) le_rfl).2 (A'.z0 h₁).2.2.2.2.1)
  have hy' := (A.nor (J + 1) (J + 1) _ y le_rfl hq hy).1
  have hy1 : IsUnipotentTrivialColumns₂ (0 + 1) (((uh h₁)⁻¹)⁻¹ * y * (uh h₁)⁻¹) := ((A.z0 _).2.2.1).1 hy'.1
  rw [e', (K.co1 k _ c).cen 0 F z w hw, ((hC k _ c F _ ws.cont ws.inv 0 (Nat.zero_le _)).2.2.1) _ _ hy1,
    ws.w _ _ (fun u hu => by rw [map_mul, hh u hu, ha u hu, one_mul]) hY hY', h0]
  simp

theorem exists_abs_logNormDet_bound [AdeleTopologyProperties k] (K : AdelicBasicFacts) (hC : EisensteinSums.MirabolicCoefficientProperties) {c : k} {S : Finset (Pl k)} {a : Sys k} {l : ℝ} {F Θ : G k (J + 1 + 1) → ℂ}
    {aw : G k (J + 1) → ℂ} (ws : WeightedWhittakerHypotheses c S a l F Θ aw) (g : G k (J + 1 + 1)) (hg : g ∈ Y1 S) :
    ∃ B : ℝ, ∀ h, (∀ u ∉ S, NK u h) → RestrictedWhittakerTranslate c F g h ≠ 0 → |lnd h| ≤ B := by
  have C := K.cmp k (J + 1 + 1)
  have C' := K.cmp k (J + 1)
  obtain ⟨a₀, ha₀, hfac⟩ := factor K hC ws (jE (glInfiniteComponent g)) (zp_jE_of_zp _ hg.1) (fun u _ => (C.jE _).2 u)
  obtain ⟨C₀, hC₀, hcpt⟩ := ws.cpt
  obtain ⟨L, hL⟩ := hC₀.exists_bound_of_continuousOn (continuous_logDet₃ (k := k) (m := J + 1) K.ln).continuousOn
  refine ⟨L + |lnd a₀|, fun h hD hA => ?_⟩
  obtain ⟨h₁, i1, f1⟩ := C'.ex (glInfiniteComponent h) (fun u => if u ∈ S then gv u h else 1) (by
    filter_upwards [C'.ae h] with u hu
    split_ifs
    · exact hu
    · exact one_mem _)
  obtain ⟨h₂, i2, f2⟩ := C'.ex 1 (fun u => if u ∈ S then 1 else gv u h) (by
    filter_upwards [C'.ae h] with u hu
    split_ifs
    · exact one_mem _
    · exact hu)
  obtain ⟨r, i3, f3⟩ := C.ex 1 (fun u => gv u g) (C.ae g)
  have eh : h = h₁ * h₂ := by
    refine C'.ext _ _ (by rw [map_mul, i1, i2, mul_one]) fun u => ?_
    rw [map_mul, f1, f2]; split_ifs <;> simp
  have eX : uh h * g = uh h₁ * jE (glInfiniteComponent g) * (uh h₂ * r) := by
    refine C.ext _ _ ?_ fun u => ?_
    · simp only [map_mul, archComponent_adelicBlockEmbed, i1, i2, i3, (C.jE _).1, map_one, mul_one]
    · simp only [map_mul, localComponent_adelicBlockEmbed₂, (C.jE _).2 u, f3, mul_one]
      rw [← mul_assoc, ← map_mul, ← map_mul, ← eh]
  have hne := hfac h₁ (uh h₂ * r) (fun u hu => by rw [f1, if_neg hu])
    (fun u hu => by rw [map_mul, localComponent_adelicBlockEmbed₂, f2, if_pos hu, f3, hg.2 u hu, map_one, one_mul])
    (by rw [map_mul, archComponent_adelicBlockEmbed, i2, i3, map_one, one_mul]) (by rw [← eX]; exact hA)
  obtain ⟨n, x, hx, hn, e⟩ := hcpt _ (fun u hu => by rw [map_mul, f1, if_neg hu, ha₀ u hu, one_mul]) hne
  have l2 : lnd h₂ = 0 := by
    unfold lnd
    rw [(K.ln k).fin _ ∅ (by rw [map_det]; show (glInfiniteComponent h₂).val.det = 1; rw [i2]; simp) (fun v _ => ?_)]
    · simp
    rw [map_det]
    show ‖(gv v h₂).val.det‖ = 1
    rw [f2]
    split_ifs with hv
    · simp
    · obtain ⟨y, hy, hk⟩ := hD v hv
      have h1 := GeneralLinearForms.Proofs₂.LocalHeckeEigenvalue₂.norm_det_of_mem_maximalCompact₈ hk
      have h2 : y.val.det = 1 := congrArg Units.val (((K.mat _ (J + 1)).z0 y).2.2.2.2.2.2 hy)
      rwa [Units.val_mul, Matrix.det_mul, h2, one_mul] at h1
  have l1 := logDet_mul₄ K.ln h₁ a₀
  rw [e, logDet_mul₄ K.ln, logDet_eq_zero_of_unipotent K n hn] at l1
  have l3 := (Real.norm_eq_abs _).symm.trans_le (hL x hx)
  rw [eh, logDet_mul₄ K.ln, l2, add_zero, show lnd h₁ = lnd x - lnd a₀ by linarith]
  exact (abs_sub _ _).trans (by gcongr)

end GeneralLinearForms.Proofs₂.LogDetFactorBound
