import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DiscClasses.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.GaussPointLeaf
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.CoordinateIdeal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.LeafRestriction

namespace AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.DiscClassDeformation AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm
noncomputable section
variable {p : ℕ} [Fact p.Prime] (M : Dat p) {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC]
  [CompleteSpace CC] [CharZero CC] {io : ℂ_[p] →+* CC} {m : ℕ} {β : Fin (m + 1) → (Fin M.h → ℤ_[p]) → CC}
  {w : Fin (m + 1) → ℤ} {r : Fin (m + 1) → ℝ}

theorem additiveBoundedGenericRadii_of_tangent_of_generic (hT : M.Tan io β w) (hG : Gen β r) : Rg β r := by
  refine ⟨?_, tangentForm_add M hT, ⟨∑ i, ∑ l, ‖β i (Pi.single l 1)‖, fun i a => ?_⟩, hG⟩
  · rw [W71.Fn.fn_padic io hT.1 p, padicNorm.padicNorm_p_of_prime]
    simp
  · refine (W71.Fn.fn_beta_le hT.1 (hT.2.2 i).2.1 a (e := 1) fun l => PadicInt.norm_le_one _).trans ?_
    rw [one_mul]
    exact Finset.single_le_sum (f := fun i => ∑ l, ‖β i (Pi.single l 1)‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)

def st_u (j : Fin M.R) (k : Fin M.f) : Fin M.R → padicIntMvPowerSeries p M.h := Classical.choose (M.ρ_uni j k)

theorem st_u_spec (j : Fin M.R) (k l : Fin M.f) :
    ∑ i, onL io β (zA p (st_u M j k i)) * (M.lf io β w).ρ l i = if l = k then (M.lf io β w).d j else 0 := by
  have := congrArg (fun g => onL io β (zA p g)) (Classical.choose_spec (M.ρ_uni j k) l)
  simp only [map_sum, map_mul, onL_sum, onL_mul] at this
  refine this.trans ?_
  split_ifs
  · rfl
  · rw [map_zero, onL_zero]

theorem st_mk (hT : M.Tan io β w) (hG : Gen β r) (hh : Fin M.R → PS m CC) (h1 : ∀ i, hh i ∈ HolomorphicFunctions β r)
    (h2 : ∑ i, hh i * (M.lf io β w).d i = MvPowerSeries.X 0) :
    StD (M.lf io β w) r hh fun k i => ∑ j, hh j * onL io β (zA p (st_u M j k i)) := by
  have ok := leafCompatibility_leafModule M hT
  have hr : ∀ i, 0 < r i := fun i => (hG i).1
  have lin := fun i => (hT.2.2 i).2.1
  let O := holomorphicSubringOfExpAdd β r (fun i => (hr i).le) expSeries_mul_expSeries (tangentForm_add M hT)
  refine ⟨additiveBoundedGenericRadii_of_tangent_of_generic M hT hG, hT.2.1, fun i j => onL_mem hT.1 lin hr _ fun ρ hρ => M.T_hol ρ hρ i j,
    fun i => leafRestriction_zA_mem_Hl hT.1 lin hr _, fun k i => leafRestriction_zA_mem_Hl hT.1 lin hr _, h1, fun k i => ?_, fun i => ?_,
    fun k => ?_, fun k => ?_, h2, fun k l => ?_⟩
  · exact (mem_holomorphic_ring_iff_mem_Hl _ _ _ _).1 (O.sum_mem fun j _ => O.mul_mem ((mem_holomorphic_ring_iff_mem_Hl _ _ _ _).2 (h1 j))
      ((mem_holomorphic_ring_iff_mem_Hl _ _ _ _).2 (leafRestriction_zA_mem_Hl hT.1 lin hr _)))
  · rw [← ok.d_th]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · rw [← ok.d_ρ k]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  · obtain ⟨y, hy⟩ := ok.ρ_th k
    exact ⟨_, hy⟩
  · simp only [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, st_u_spec]
    split_ifs
    · exact h2
    · simp

theorem st_dual (hT : M.Tan io β w) (hw : ∀ j : Fin m, w j.succ ≠ 1) :
    ∃ c : Fin M.R → CC, ∀ i, ∑ k, c k * β i (M.δ k) = if i = 0 then 1 else 0 := by
  classical
  let A : Module.End CC (Fin M.h → CC) := Matrix.toLin' (M.N.map io)
  let e : Fin (m + 1) → Fin M.h → CC := fun i l => β i (Pi.single l 1)
  have he : ∀ i, e i ∈ A.eigenspace (w i : CC) := fun i => Module.End.mem_eigenspace_iff.2 (by
    funext l
    simpa [A, e, Matrix.mulVec, dotProduct] using (hT.2.2 i).2.2 l)
  have h0 : e 0 ≠ 0 := fun h => (hT.2.2 0).1 (funext fun a => by
    rw [(hT.2.2 0).2.1 a]
    exact Finset.sum_eq_zero fun l _ => by rw [show β 0 (Pi.single l 1) = 0 from congrFun h l, mul_zero])
  have h1 : e 0 ∉ ⨆ μ ≠ (1 : CC), A.eigenspace μ := fun h => h0 (Submodule.disjoint_def.1
    (A.eigenspaces_iSupIndep 1) _ (by simpa [hT.2.1] using he 0) h)
  obtain ⟨φ, a1, a2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have h2 : ∀ j : Fin m, φ (e j.succ) = 0 := fun j => by
    have : φ (e j.succ) ∈ Submodule.map φ (⨆ μ ≠ (1 : CC), A.eigenspace μ) := Submodule.mem_map_of_mem
      ((le_iSup₂ (f := fun μ (_ : μ ≠ (1 : CC)) => A.eigenspace μ) (w j.succ : CC)
        (by exact_mod_cast hw j)) (he j.succ))
    rwa [a2, Submodule.mem_bot] at this
  choose t ht using fun l => M.δ_span (Pi.single l 1)
  refine ⟨fun k => (φ (e 0))⁻¹ * ∑ l, φ (Pi.single l 1) * io (GaussFieldAbelConverse.zc p (t l k)), fun i => ?_⟩
  have h3 : ∑ k, (∑ l, φ (Pi.single l 1) * io (GaussFieldAbelConverse.zc p (t l k))) * β i (M.δ k) = φ (e i) := by
    rw [LinearMap.pi_apply_eq_sum_univ φ (e i)]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    have h4 : e i l = ∑ k, io (GaussFieldAbelConverse.zc p (t l k)) * β i (M.δ k) := by
      show β i (Pi.single l 1) = _
      rw [ht l, tan_sum M hT]
      exact Finset.sum_congr rfl fun k _ => tan_smul M hT _ _ _
    have h5 : (fun j => if l = j then (1 : CC) else 0) = Pi.single l 1 := by
      funext j; simp [Pi.single_apply, eq_comm]
    rw [h4, h5, smul_eq_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun k _ => mul_assoc _ _ _, ← Finset.mul_sum, h3]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [inv_mul_cancel₀ a1]
  · simp [h2, Fin.succ_ne_zero]

theorem relation_vector_properties (p : ℕ) [Fact p.Prime] : BSt p := by
  intro _ _ M CC _ _ _ _ _ io m β w r hT hw hG
  have hr : ∀ i, 0 < r i := fun i => (hG i).1
  obtain ⟨Ξ, S⟩ := Set_exists hT.1 (fun i => (hT.2.2 i).2.1) hr
  obtain ⟨c, hc⟩ := st_dual M hT hw
  choose v hv hve using fun k => exists_linearForm_eq_mul_expSeries_sub_one S (M.δ k)
  refine ⟨fun k => MvPowerSeries.C (c k) * v k, _, st_mk M hT hG _
    (fun k => (hv k).elim fun K hK => ⟨_, HLe_C_mul (fun i => (hr i).le) _ hK⟩) ?_⟩
  simp only [leafModule_d_eq_exp_sub_one M hT, mul_assoc, ← hve, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hc]
  simp [apply_ite]

end
end AbsoluteGrothendieck.DiscClassDeformation.ExistsDiscData
