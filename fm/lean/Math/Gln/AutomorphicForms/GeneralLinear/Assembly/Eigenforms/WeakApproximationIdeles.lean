import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical Matrix.Norms.Operator

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.TwistCentralCharacter
open GeneralLinearForms.Proofs₂.AdelicWeakApproximation

theorem den_fin (K : Subgroup (G ℚ 1)) (T : Finset (Pl ℚ)) :
    (∀ v ∈ T, ∀ y, finitePlaceEmbedding v y ∈ K) → ∀ b : G ℚ 1, glInfiniteComponent b = 1 → (∀ v ∉ T, gv v b = 1) → b ∈ K := by
  have hc := adelicAnalysis_aux_three_holds ℚ 1
  induction T using Finset.induction_on with
  | empty =>
    intro _ b h1 h2
    have : b = 1 := hc.ext b 1 (by rw [h1, map_one]) (fun v => by rw [h2 v (by simp), map_one])
    exact this ▸ one_mem K
  | insert v T hv ih =>
    intro hT b h1 h2
    have hb : b = finitePlaceEmbedding v (gv v b) * ((finitePlaceEmbedding v (gv v b))⁻¹ * b) := by group
    rw [hb]
    refine mul_mem (hT v (by simp) _) (ih (fun w hw => hT w (by simp [hw])) _ ?_ fun w hw => ?_)
    · rw [map_mul, map_inv, (hc.jF v _).1, h1]; simp
    · by_cases e : w = v
      · subst e; rw [map_mul, map_inv, (hc.jF w _).2.1]; simp
      · rw [map_mul, map_inv, (hc.jF v _).2.2 w e, h2 w (by simp [e, hw])]; simp

theorem s_den : St_den := by
  intro S H hH hQ hS
  have hb := adelic_analysis_basis_statement ℚ
  have hc := adelicAnalysis_aux_three_holds ℚ 1
  refine (Subgroup.eq_top_iff' H).2 fun a => by_contra fun ha => ?_
  have hcont : Continuous fun y : G ℚ 1 => (GeneralLinearGroup.det y)⁻¹ * a := GeneralLinearGroup.continuous_det.inv.mul continuous_const
  have hU : (fun y : G ℚ 1 => (GeneralLinearGroup.det y)⁻¹ * a) ⁻¹' (H : Set (Ad ℚ)ˣ)ᶜ ∈ 𝓝 (1 : G ℚ 1) :=
    hcont.continuousAt.preimage_mem_nhds (hH.isOpen_compl.mem_nhds (by simpa using ha))
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd' _ hU
  obtain ⟨ξ, h1, h2⟩ := approx hb adelic_analysis_strong_approximation S a M ε hε
  set a' := a * Units.map (algebraMap ℚ (Ad ℚ)).toMonoidHom ξ with ha'
  have hfin : ∀ᶠ v in cofinite, ‖pv v a'.val‖ = 1 ∧ ‖pv v a'.val - 1‖ ≤ ‖pv v M.val‖ := by
    filter_upwards [unit_ae hb a', unit_ae hb M] with v h3 h4
    refine ⟨h3, ?_⟩
    rw [h4, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [h3, norm_neg, norm_one, max_self]
  have hfin' : {v | ¬(‖pv v a'.val‖ = 1 ∧ ‖pv v a'.val - 1‖ ≤ ‖pv v M.val‖)}.Finite := hfin
  set T := hfin'.toFinset with hT
  have hTm : ∀ v, v ∉ T → ‖pv v a'.val‖ = 1 ∧ ‖pv v a'.val - 1‖ ≤ ‖pv v M.val‖ := fun v hv => by
    by_contra hn; exact hv (by rw [hT, Set.Finite.mem_toFinset]; exact hn)
  have hST : ∀ v ∈ T, v ∉ S := fun v hv hvS => by
    rw [hT, Set.Finite.mem_toFinset] at hv
    refine hv ⟨?_, (h2 v hvS).le⟩
    have hlt : ‖pv v a'.val - 1‖ < 1 := (h2 v hvS).trans_le (hM.2.1 v)
    have : pv v a'.val = 1 + (pv v a'.val - 1) := by ring
    rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact hlt.ne'), norm_one,
      max_eq_left hlt.le]
  have hKO : ∀ v, (if v ∈ T then 1 else gv v (blockScalarDiagonal 1 a' : G ℚ 1)) ∈ KO v 1 := fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact ko1 hc v _ (by rw [localPart_diagOne_apply]; exact (hTm v hv).1)
  obtain ⟨h', hi, hv'⟩ := hc.ex (glInfiniteComponent (blockScalarDiagonal 1 a' : G ℚ 1)) (fun v => if v ∈ T then 1 else gv v (blockScalarDiagonal 1 a' : G ℚ 1))
    (Eventually.of_forall hKO)
  have hnear : Near Set.univ ε M h' := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨by rw [hv']; exact hKO v, fun i j => ?_⟩⟩
    · rw [hi, norm_matrix_fin_one, Matrix.sub_apply, infinitePart_diagOne_apply, Matrix.one_apply_eq]; exact h1
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hv']
      split_ifs with hv
      · simp
      · rw [Matrix.sub_apply, localPart_diagOne_apply, Matrix.one_apply_eq]; exact (hTm v hv).2
  have hb1 : h'⁻¹ * blockScalarDiagonal 1 a' ∈ H.comap GeneralLinearGroup.det := by
    refine den_fin _ T (fun v hv y => ?_) _ ?_ fun v hv => ?_
    · have := hS v (hST v hv) (GeneralLinearGroup.det y)
      rwa [dia_one_det_eq_self] at this
    · rw [map_mul, map_inv, hi]; simp
    · rw [map_mul, map_inv, hv', if_neg hv]; simp
  rw [Subgroup.mem_comap, map_mul, map_inv, det_dia_one₃, ha', ← mul_assoc] at hb1
  exact hN h' hnear ((H.mul_mem_cancel_right (hQ ξ)).1 hb1)

end GeneralLinearForms.LanglandsGroupStatements
