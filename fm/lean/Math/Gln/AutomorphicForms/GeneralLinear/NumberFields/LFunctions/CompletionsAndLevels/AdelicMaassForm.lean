import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CompletionsAndLevels.AdelicLevelFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical ComplexConjugate MatrixGroups Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.MainTheorems₃.MaassForms₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms GeneralLinearForms.ClassicalHecke GeneralLinearForms.Main.Top
open GeneralLinearForms.Proofs₂.RotationFixedEigenforms GeneralLinearForms.Proofs₂.RationalCentre₂

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {M : (Ad ℚ)ˣ} {Φ : G ℚ 2 → ℂ} {v : Pl ℚ} {φ : GL (Fin 2) ℝ → ℂ} {τ : ℚ →+* ℂ} {p : ℕ} {ϖ : (v.adicCompletion ℚ)ˣ}

def IsTranslateSumEigenfunction (y : Fin p → G ℚ 2) (c : ℂ) (Ψ : G ℚ 2 → ℂ) : Prop := ∀ g, ∑ b, Ψ (g * y b) = c * Ψ g

def kept (M : (Ad ℚ)ˣ) (Φ : G ℚ 2 → ℂ) : Submodule ℂ (G ℚ 2 → ℂ) where
  carrier := {Ψ | ∀ p (y : Fin p → G ℚ 2) c, (∀ b w x, ‖pv w M.val‖ = 1 → y b * finitePlaceEmbedding w x = finitePlaceEmbedding w x * y b) → IsTranslateSumEigenfunction y c Φ → IsTranslateSumEigenfunction y c Ψ}
  add_mem' ha hb p y c h r g := by simp only [Pi.add_apply, Finset.sum_add_distrib, ha p y c h r g, hb p y c h r g, mul_add]
  zero_mem' p y c h r g := by simp
  smul_mem' a Ψ ha p y c h r g := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha p y c h r g, mul_left_comm]

theorem IsTranslateSumEigenfunction.tr {y : Fin p → G ℚ 2} {c : ℂ} (h : IsTranslateSumEigenfunction y c Φ) {z : G ℚ 2} (k : ∀ b, y b * z = z * y b) : IsTranslateSumEigenfunction y c fun g => Φ (g * z) := fun g =>
  (Finset.sum_congr rfl fun b _ => congrArg Φ (by rw [mul_assoc, k, mul_assoc])).trans (h (g * z))

theorem stb_kept : IsStableUnderCentreAndUnramified M (kept M Φ) := fun _ h =>
  ⟨fun z p y c k r => (h p y c k r).tr fun _ => (scalar_mul_comm₂ z _).symm, fun w x hw p y c k r => (h p y c k r).tr fun b => k b w x hw⟩

theorem span [AdeleTopologyProperties ℚ] (e : CompletionRealEquiv τ) {l} (hM : IsModulus₂ Set.univ M) (hN : ∀ v, pv v M.val = N) (hl : l.sum = 0) (hA : IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ) (hΦ : HasNebentypusLevel (n := 1) χ Φ) :
    ∃ (s : Set (AdelicBoundedContinuous ℚ 2)) (Φ' : AdelicBoundedContinuous ℚ 2), ⇑Φ' = Φ ∧ Φ' ∈ Submodule.span ℂ s ∧ ∀ ψ ∈ s, IsCuspForm (⇑ψ : G ℚ 2 → ℂ) ∧ Lev Set.univ M ψ ∧ HasNebentypusLevel (n := 1) χ ψ ∧ ⇑ψ ∈ kept M Φ ∧
      InfAt (infinitePlaceEmbedding _ e) ψ l ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑ψ : G ℚ 2 → ℂ) a := by
  have q0 := s_ClassicalMaassForms_St_q0 2 τ e
  have q2 := s_ClassicalMaassForms_St_q2 2 τ e
  obtain ⟨P0, hP0, hP0t⟩ := s_ClassicalMaassForms_St_infL 2 (G ℚ 2) (infinitePlaceEmbedding _ e) l hA.inf.1
  obtain ⟨P1, hP1, hP1s⟩ := classical_hecke_aux_one 1 N χ
  have tr : ∀ Ψ ∈ P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e), ∀ y : G ℚ 2, (∀ x, Commute y (infinitePlaceEmbedding _ e x)) → (fun g => Ψ (g * y)) ∈ P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e) := fun Ψ hΨ y hy =>
    ⟨(hP0t Ψ hΨ.1 y).2 hy, rot_tr hΨ.2 y hy⟩
  have st : IsStableUnderCentreAndUnramified M ((P0 ⊓ RotationFixedSubmodule (infinitePlaceEmbedding _ e)) ⊓ (P1 ⊓ kept M Φ)) := fun Ψ h =>
    ⟨fun z => ⟨tr Ψ h.1 _ fun x => scalar_mul_comm₂ z _, (hP1s M hN Ψ h.2.1).1 z, (stb_kept Ψ h.2.2).1 z⟩, fun v y hv =>
      ⟨tr Ψ h.1 _ fun x => q0.2.2.2.2.1 _ x ((q0.2.2.2.1 _).2 ((adelicAnalysis_aux_three_holds ℚ 2).jF v y).1), (hP1s M hN Ψ h.2.1).2 v y hv, (stb_kept Ψ h.2.2).2 v y hv⟩⟩
  obtain ⟨C, hC⟩ := bd_l l
  obtain ⟨U, hU, hUn⟩ := s_GodementJacquet_St_near ℚ 2 M C two_pos
  obtain ⟨B, hB⟩ := hA.bdd
  exact ⟨_, .ofNormedAddCommGroup Φ hA.cont B hB, rfl, classical_hecke_aux_two ℚ 2 M _ _ two_pos hM st U hU
    (fun φ hv hp y hy => hUn φ (fun _ => l) ⟨φ.continuous, ⟨‖φ‖, fun g => φ.norm_coe_le_norm g⟩, hv.1.1, hv.2.1⟩ hv.2.2
      ((q2 φ).2 hp.1.2) (fun τ' => ⟨(q2 φ).1 l ((hP0 _).1 hp.1.1) τ', hl, hC⟩) y hy)
    ⟨hA.cu, hA.zi, hA.lev⟩ ⟨⟨(hP0 _).2 hA.inf, hA.rot⟩, (hP1 _).2 hΦ, fun _ _ _ _ r => r⟩,
    fun ψ h => ⟨h.2.2.1, h.1.2.2, (hP1 _).1 h.2.1.2.1, h.2.1.2.2, (hP0 _).1 h.2.1.1.1, h.2.2.2⟩⟩

theorem localComponent_rat (w : Pl ℚ) (γ : GL (Fin 2) ℚ) : gv w (rat γ) = GeneralLinearGroup.map (algebraMap ℚ _) γ :=
  Units.ext (Matrix.ext fun i j => by
    rw [gv, rat, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, GeneralLinearGroup.map_apply, ← RingHom.comp_apply]
    exact RingHom.congr_fun (RingHom.ext_rat _ _) _)

theorem unit_inv (h : IsLevelFunctionWithCharacter (n := 1) χ M Φ) {u : (Ad ℚ)ˣ} (h1 : pinf u.val = 1) (h2 : ∀ v, ‖pv v u.val‖ = 1) (g) : Φ (g * blockScalarDiagonal 1 u) = Φ g :=
  onK1 h (by rw [glInfiniteComponent, map_blockScalar _ _ _ _ 1 h1, dia_one_eq_tri, tri_one]) (fun w => by
    rw [gv, map_blockScalar _ _ _ _ (Units.map (pv w).toMonoidHom u) rfl, dia_one_eq_tri]; exact row_tri (h2 w) (by simp)) g

theorem rel (sa : St_sa) (e : CompletionRealEquiv τ) (h : IsLevelFunctionWithCharacter (n := 1) χ M Φ) (hc : Continuous Φ) {y : Fin p → G ℚ 2} {c : ℂ}
    (h1 : ∀ x : GL (Fin 2) ℝ, 0 < x.val.det → ∑ b, Φ (infinitePlaceEmbedding _ e x * y b) = c * Φ (infinitePlaceEmbedding _ e x))
    (h2 : ∀ u : (Ad ℚ)ˣ, pinf u.val = 1 → (∀ v, ‖pv v u.val‖ = 1) → ∀ g, ∑ b, Φ (g * blockScalarDiagonal 1 u * y b) = ∑ b, Φ (g * y b)) : IsTranslateSumEigenfunction y c Φ := fun g =>
  have i : ∀ γ g, Φ (rat γ * g) = Φ g := fun γ g => h.2.2.1 γ g fun a b h => absurd a.2 (by omega)
  sub_eq_zero.1 (congrFun (sa τ e (fun g => ∑ b, Φ (g * y b) - c * Φ g) (by fun_prop) (fun γ g => by simp only [mul_assoc, i]) (fun x hx => sub_eq_zero.2 (h1 x hx))
    fun u a b g => by simp only [h2 u a b, unit_inv h a b]) g)

theorem period (h : IsLevelFunctionWithCharacter (n := 1) χ M Φ) (hϖ : ϖ.val = p) (g) (x y : v.adicCompletion ℚ) (hy : ‖y‖ ≤ 1) : Φ (g * finitePlaceEmbedding v (tri ϖ (p * y + x))) = Φ (g * finitePlaceEmbedding v (tri ϖ x)) := by
  rw [← atV h (row_tri (t := 1) (by simp) hy) (g * finitePlaceEmbedding v (tri ϖ x)), mul_assoc, ← map_mul, tri_mul, mul_one, hϖ]

section
variable (sa : St_sa) (e : CompletionRealEquiv τ) (h : IsLevelFunctionWithCharacter (n := 1) χ M Φ) (hc : Continuous Φ) (hΦ : ∀ x : GL (Fin 2) ℝ, 0 < x.val.det → Φ (infinitePlaceEmbedding _ e x) = φ x)
  (sc : ∀ (g o : GL (Fin 2) ℝ) (t : ℝ), 0 < t → o.val = t • 1 → φ (g * o) = φ g) (hp : p.Prime) (hq : q v = p) (hϖ : ϖ.val = p)
include sa h hc hΦ sc hp hq hϖ

theorem centre (hN : ¬ p ∣ N) : IsTranslateSumEigenfunction (fun _ : Fin 1 => finitePlaceEmbedding v (blockScalarDiagonal 2 ϖ)) (χ p) Φ := by
  obtain ⟨-, o, n, -⟩ := s_ClassicalHecke_St_q3 v p hp hq
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  refine rel sa e h hc (fun x hx => ?_) fun u a b g => by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Proofs₂.ScalarLocalEmbedding.localEmbedding_scalar adelicAnalysis_aux_three_holds, mul_assoc, ← scalar_mul_comm₂, ← mul_assoc, unit_inv h a b]
  let t : ℝˣ := .mk0 p p0.ne'
  have m := move (v := v) h (c := p) (Nat.isCoprime_iff_coprime.2 (hp.coprime_iff_not_dvd.2 hN)) e (blockScalarDiagonal 2 (.mk0 p (by exact_mod_cast hp.ne_zero)))
    (row_unit (by simpa using (n N).2.2 (mt Int.natCast_dvd_natCast.1 hN)) p) (fun w hw => by
      have := o w hw
      rw [localComponent_rat, map_blockScalar _ _ _ _ (.mk0 (p : w.adicCompletion ℚ) (norm_ne_zero_iff.1 (this ▸ one_ne_zero))) (by simp)]
      refine ⟨((adelicAnalysis_aux_three_holds ℚ 2).ko w _).2 fun a c => ?_, fun c => ?_⟩
      · fin_cases a <;> fin_cases c <;> simp [blockScalarDiagonal, this]
      · fin_cases c <;> simp [blockScalarDiagonal]) (x * blockScalarDiagonal 2 t⁻¹)
  have d : (blockScalarDiagonal 2 t⁻¹ : GL (Fin 2) ℝ).val = (p : ℝ)⁻¹ • 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blockScalarDiagonal, t]
  rw [localComponent_rat, map_blockScalar _ _ _ _ ϖ (by simp [hϖ]), map_blockScalar _ _ _ _ t (by simp [t]), scalar_mul_comm₂, show (blockScalarDiagonal 2 t⁻¹ : GL (Fin 2) ℝ) = (blockScalarDiagonal 2 t)⁻¹ from Units.ext rfl, inv_mul_cancel_right,
    hΦ (x * _) (by rw [Units.val_mul, det_mul]; exact mul_pos hx (by rw [show ((blockScalarDiagonal 2 t)⁻¹ : GL (Fin 2) ℝ).val = _ from d]; simp [p0])), sc _ (blockScalarDiagonal 2 t)⁻¹ _ (inv_pos.2 p0) d] at m
  simpa [hΦ x hx] using m

theorem level (hN : p ∣ N) {c : ℂ} (hU : ∀ g, Tm (n := 1) χ p φ g = c * φ g) : IsTranslateSumEigenfunction (fun b : Fin p => finitePlaceEmbedding v (tri ϖ b)) (√(q v) * c) Φ := by
  obtain ⟨-, o, -⟩ := s_ClassicalHecke_St_q3 v p hp hq
  have p0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have C := adelicAnalysis_aux_three_holds ℚ 2
  refine rel sa e h hc (fun x hx => ?_) fun u a b g => ?_
  · have z : χ p = 0 := χ.map_nonunit fun k => hp.coprime_iff_not_dvd.1 ((ZMod.isUnit_iff_coprime p N).1 k) hN
    have s : ((√p : ℝ) : ℂ) ≠ 0 := by simpa using (Real.sqrt_pos.2 p0).ne'
    let t : ℝˣ := .mk0 p p0.ne'
    rw [hΦ x hx, mul_assoc, ← hU, Tm, her hp z fun C => φ (realGLOfMatrix C * x), hq, pow_one, mul_inv_cancel_left₀ s,
      ← sum_unit hp hq (u := -1) (by simp) (fun b => Φ (infinitePlaceEmbedding _ e x * finitePlaceEmbedding v (tri ϖ b))) (period h hϖ _)]
    refine Finset.sum_congr rfl fun b _ => ?_
    have m := move (v := v) h isCoprime_one_left e (tri (.mk0 p (by exact_mod_cast hp.ne_zero)) (-1 * b)) row_one (fun w hw => by
      have := o w hw
      rw [localComponent_rat, tri_map _ (t' := .mk0 (p : w.adicCompletion ℚ) (norm_ne_zero_iff.1 (this ▸ one_ne_zero))) (by simp)]
      exact row_tri this (by simpa using int_le w b)) ((tri t (-b))⁻¹ * x)
    have d : (blockScalarDiagonal 2 t : GL (Fin 2) ℝ).val = (p : ℝ) • 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [blockScalarDiagonal, t]
    have g : tri t (-b) * realGLOfMatrix ![![1, b], ![0, p]] = blockScalarDiagonal 2 t := by
      rw [realGLOfMatrix, dite_eq_left ((isUnit_iff_isUnit_det _).2 (by simp [det_fin_two, hp.ne_zero]))]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [d, tri_val, Matrix.mul_apply, t, mul_comm]
    rw [localComponent_rat, tri_map _ (t' := ϖ) (by simp [hϖ]), tri_map _ (t' := t) (by simp [t]), hΦ (_ * x) (by
      rw [Units.val_mul, det_mul, Matrix.coe_units_inv, det_nonsing_inv, tri_val]; exact mul_pos (by simp [det_fin_two, t, p0]) hx),
      ← sc _ _ _ p0 d, mul_assoc, ← scalar_mul_comm₂, ← g] at m
    simpa [mul_assoc] using m
  · rw [← sum_unit hp hq (b v) (fun b => Φ (g * finitePlaceEmbedding v (tri ϖ b))) (period h hϖ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← unit_inv h a b (g * finitePlaceEmbedding v _), mul_assoc, mul_assoc]
    refine congrArg (fun x => Φ (g * x)) (C.ext _ _ (by simp [(C.jF v _).1]) fun w => ?_)
    rcases eq_or_ne w v with rfl | n
    · rw [map_mul, map_mul, (C.jF w _).2.1, (C.jF w _).2.1, gv, map_blockScalar _ _ _ _ (Units.map (pv w).toMonoidHom u) rfl, dia_one_eq_tri, tri_mul, tri_mul, mul_comm]
      simp
    · simp [(C.jF v _).2.2 w n]
end

theorem swap {a : Multiset ℂ} (h : a.card = 2) (u : ∀ z ∈ a, ‖z‖ = 1) : (a.map fun z => a.prod * conj z) = a := by
  obtain ⟨x, y, rfl⟩ := Multiset.card_eq_two.1 h
  have k : ∀ z : ℂ, ‖z‖ = 1 → z * conj z = 1 := fun z h => by simp [mul_conj', h]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons, Multiset.prod_singleton, Multiset.map_singleton]
  rw [mul_right_comm, k x (u x (by simp)), mul_assoc, k y (u y (by simp)), one_mul, mul_one]
  exact Multiset.pair_comm _ _

theorem adelisationOfMaassForms_holds : AdelisationOfMaassForms := fun sa N χ l φ hM => by
  have := s_Ra_adelesLocallyCompact ℚ
  have C := adelicAnalysis_aux_three_holds ℚ 2
  obtain ⟨e, -⟩ := s_GodementJacquet_St_glR ℚ (algebraMap ℚ ℂ)
  obtain ⟨-, hN, hC, hI⟩ := hM.2.1
  obtain ⟨-, -, -, sc, hx⟩ := classical_cusp_function_properties 2 N φ hC
  obtain ⟨M, Φ, hMd, hMN, hA, hPc, hΦ⟩ := s_ClassicalHecke_St_ad1 1 N χ l φ _ e hM
  have LΦ : IsLevelFunctionWithCharacter (n := 1) χ M Φ := ⟨hN, hMN, hA.cu.1, hA.lev, hPc⟩
  obtain ⟨s, Φ', hΦ', hsp, hs⟩ := span e hMd hMN (s_ClassicalMaassForms_St_tr0 2 φ l hI hC.ne sc) hA hPc
  have ur := fun ψ hψ => (GeneralLinearForms.main.1.2 ℚ).1 ⟨2, two_pos, _, (hs ψ hψ).1⟩
  have L : ∀ ψ ∈ s, IsLevelFunctionWithCharacter (n := 1) χ M ψ := fun ψ hψ => ⟨hN, hMN, fun γ g _ => (hs ψ hψ).1.inv γ g, (hs ψ hψ).2.1, (hs ψ hψ).2.2.1⟩
  obtain ⟨ψ, hψ, a, b, ha, hb, hc⟩ := s_ClassicalHecke_St_jn1 1 N χ _ e M s Φ' φ (fun ψ hψ => ⟨L ψ hψ, fun u hu => ((hs ψ hψ).2.2.2.2.2 u hu).imp fun a ha =>
    ⟨ha, fun z => by simpa using ur ψ hψ u a ha 0 z⟩⟩) hsp (fun x hx => by rw [hΦ']; exact hΦ x hx) hx
  obtain ⟨cu, -, -, kp, inf, -⟩ := hs ψ hψ
  have pr : ∀ (p : ℕ) (v : Pl ℚ), q v = p → p.Prime := fun p v h => by
    obtain ⟨p', hp, e⟩ := s_ClassicalHecke_St_q3a.2.1 v
    rwa [← Nat.cast_injective (R := ℝ) (e.symm.trans h)]
  have fx : ∀ v, LocalLevelBound.IsFixedByLastRowCongruence (m := 1) v (N : v.adicCompletion ℚ) (finitePlaceEmbedding v) ψ := fun v κ hκ r => atV (L ψ hψ) ⟨hκ, fun c => by
    simpa [Matrix.one_apply, eq_comm] using r c⟩
  refine ⟨ψ, a, cu, (s_ClassicalMaassForms_St_q2 2 _ e ψ).1 l inf, fun p v hq hp => ?_, fx, fun p v c hq hp hU => ?_⟩
  all_goals obtain ⟨⟨ϖ, hϖ, un⟩, -, n, -⟩ := s_ClassicalHecke_St_q3 v p (pr p v hq) hq
  · obtain ⟨w, hw, hq', ser⟩ := (s_ClassicalHecke_St_jn2 ⟨2, two_pos, ψ, cu⟩ N χ a b hN (fun v hv => ha v (by rwa [hMN])) hb).2 p (pr p v hq) hp
    obtain rfl := Proofs₂.EigenvaluesFromEigenform.uniq s_ClassicalHecke_St_q3 p (pr p v hq) v w hq hq'
    have S := ha w (by rwa [hMN])
    obtain ⟨η, -, h1, h2⟩ := (adelic_analysis_character_statement ℚ).1 ⟨2, two_pos, ψ, cu⟩
    obtain ⟨g, hg⟩ := Function.ne_iff.1 cu.ne
    have r := kp _ _ _ (fun _ _ _ _ => by rw [Proofs₂.ScalarLocalEmbedding.localEmbedding_scalar adelicAnalysis_aux_three_holds, scalar_mul_comm₂]) (centre sa e LΦ hA.cont hΦ sc (pr p w hq) hq hϖ hp) g
    rw [Fin.sum_univ_one, Proofs₂.ScalarLocalEmbedding.localEmbedding_scalar adelicAnalysis_aux_three_holds, ← scalar_mul_comm₂] at r
    have d := mul_right_cancel₀ hg ((h1 _ g).symm.trans r)
    rw [(h2 w _ S).1 ϖ 1 un, zpow_one] at d
    rw [← d, swap S.1 (ur ψ hψ w _ S)] at ser
    exact ⟨⟨S, d⟩, _, ser, fun j x => hc _ x⟩
  · obtain ⟨fi, r1, -, r2, -⟩ := s_IwahoriForms_St_res ℚ v
    have r := kp _ _ _ (fun _ w _ hw => Proofs₂.LocalZetaIntegral.comm_v C ((C.jF v _).2.2 w (by
      rintro rfl
      exact (n N).2.1 (by simpa [hMN] using hw) (Int.natCast_dvd_natCast.2 hp))) _) (level sa e LΦ hA.cont hΦ sc (pr p v hq) hq hϖ hp hU)
    refine ⟨Proofs₂.HeckeOpenStabiliser.stab_open (adelic_analysis_basis_statement ℚ) C v N (by rw [← hMN]; exact (M.isUnit.map (pv v)).ne_zero) _ fun κ k => atV (L ψ hψ) ⟨k.1, fun c => by simpa using k.2 _ c⟩,
      fun x => atV (L ψ hψ) ?_, ϖ, un, fun g => ?_⟩
    · rw [← mul_one (uni _), ← tri_one, ← dia_one_eq_tri, tri_uni]
      exact row_tri (by simp) (((adelic_analysis_basis_statement ℚ).nrm v _).1.2 (x _).2)
    · have := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
      simp only [tri_uni]
      rw [← r g, finsum_eq_sum_of_fintype]
      refine sum_res (pr p v hq) hq ?_ _ (fun _ => r1 _) (fun i j k => funext fun x => Subsingleton.elim default x ▸ r2 _ _ k) (fun b => ψ (g * finitePlaceEmbedding v (tri ϖ b))) (period (L ψ hψ) hϖ g)
      rw [Fintype.card_fun, Fintype.card_unique (α := Blk 2 1), pow_one, ← Nat.card_eq_fintype_card]
      exact Nat.cast_injective (R := ℝ) hq

theorem s_even : St_even := fun N χ l φ h => by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h.2.1.2.2.1.ne
  have e := h.2.2 (-1 : SL(2, ℤ)) (by simp) g
  have z : integralToRealGL (-1 : SL(2, ℤ)) * g = g * -1 := by
    ext i j
    fin_cases i <;> simp [Matrix.mul_apply]
  rw [z, h.2.1.2.2.1.hn g (-1) 1 (by simp)] at e
  simpa using (mul_right_cancel₀ hg ((one_mul _).trans e)).symm

end GeneralLinearForms.MainTheorems₃.MaassForms₂
