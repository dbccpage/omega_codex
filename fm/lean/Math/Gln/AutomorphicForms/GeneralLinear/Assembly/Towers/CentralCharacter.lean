import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.GaussianFieldTowers
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical Matrix.Norms.Operator

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.TwistCentralCharacter
variable {K : Type} [Field K] [NumberField K]

section
open GeneralLinearForms.Proofs₂.AdelicWeakApproximation

theorem mem_subgroup_of_supported_on_finset (U : Subgroup (G K 1)) (T : Finset (Pl K)) :
    (∀ v ∈ T, ∀ y, finitePlaceEmbedding v y ∈ U) → ∀ b : G K 1, glInfiniteComponent b = 1 → (∀ v ∉ T, gv v b = 1) → b ∈ U := by
  have hc := adelicAnalysis_aux_three_holds K 1
  induction T using Finset.induction_on with
  | empty =>
    intro _ b h1 h2
    have : b = 1 := hc.ext b 1 (by rw [h1, map_one]) (fun v => by rw [h2 v (by simp), map_one])
    exact this ▸ one_mem U
  | insert v T hv ih =>
    intro hT b h1 h2
    have hb : b = finitePlaceEmbedding v (gv v b) * ((finitePlaceEmbedding v (gv v b))⁻¹ * b) := by group
    rw [hb]
    refine mul_mem (hT v (by simp) _) (ih (fun w hw => hT w (by simp [hw])) _ ?_ fun w hw => ?_)
    · rw [map_mul, map_inv, (hc.jF v _).1, h1]; simp
    · by_cases e : w = v
      · subst e; rw [map_mul, map_inv, (hc.jF w _).2.1]; simp
      · rw [map_mul, map_inv, (hc.jF v _).2.2 w e, h2 w (by simp [e, hw])]; simp

theorem closed_idele_subgroup_eq_top (S : Finset (Pl K)) (H : Subgroup (Ad K)ˣ) (hH : IsClosed (H : Set (Ad K)ˣ)) (hQ : ∀ x : Kˣ, Units.map (algebraMap K (Ad K)).toMonoidHom x ∈ H)
    (hS : ∀ v ∉ S, ∀ t : (v.adicCompletion K)ˣ, GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G K 1) ∈ H) : H = ⊤ := by
  have hb := adelic_analysis_basis_statement K
  have hc := adelicAnalysis_aux_three_holds K 1
  refine (Subgroup.eq_top_iff' H).2 fun a => by_contra fun ha => ?_
  have hcont : Continuous fun y : G K 1 => (GeneralLinearGroup.det y)⁻¹ * a := GeneralLinearGroup.continuous_det.inv.mul continuous_const
  have hU : (fun y : G K 1 => (GeneralLinearGroup.det y)⁻¹ * a) ⁻¹' (H : Set (Ad K)ˣ)ᶜ ∈ 𝓝 (1 : G K 1) :=
    hcont.continuousAt.preimage_mem_nhds (hH.isOpen_compl.mem_nhds (by simpa using ha))
  obtain ⟨ε, M, hε, hM, hN⟩ := hc.nhd' _ hU
  obtain ⟨ξ, h1, h2⟩ := approx hb adelic_analysis_strong_approximation S a M ε hε
  set a' := a * Units.map (algebraMap K (Ad K)).toMonoidHom ξ with ha'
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
  have hKO : ∀ v, (if v ∈ T then 1 else gv v (blockScalarDiagonal 1 a' : G K 1)) ∈ KO v 1 := fun v => by
    split_ifs with hv
    · exact one_mem _
    · exact ko1 hc v _ (by rw [localPart_diagOne_apply]; exact (hTm v hv).1)
  obtain ⟨h', hi, hv'⟩ := hc.ex (glInfiniteComponent (blockScalarDiagonal 1 a' : G K 1)) (fun v => if v ∈ T then 1 else gv v (blockScalarDiagonal 1 a' : G K 1))
    (Eventually.of_forall hKO)
  have hnear : Near Set.univ ε M h' := by
    refine ⟨?_, fun v hv => absurd (Set.mem_univ v) hv, fun v => ⟨by rw [hv']; exact hKO v, fun i j => ?_⟩⟩
    · rw [hi, norm_matrix_fin_one, Matrix.sub_apply, infinitePart_diagOne_apply, Matrix.one_apply_eq]; exact h1
    · rw [Subsingleton.elim i 0, Subsingleton.elim j 0, hv']
      split_ifs with hv
      · simp
      · rw [Matrix.sub_apply, localPart_diagOne_apply, Matrix.one_apply_eq]; exact (hTm v hv).2
  have hb1 : h'⁻¹ * blockScalarDiagonal 1 a' ∈ H.comap GeneralLinearGroup.det := by
    refine mem_subgroup_of_supported_on_finset _ T (fun v hv y => ?_) _ ?_ fun v hv => ?_
    · have := hS v (hST v hv) (GeneralLinearGroup.det y)
      rwa [dia_one_det_eq_self] at this
    · rw [map_mul, map_inv, hi]; simp
    · rw [map_mul, map_inv, hv', if_neg hv]; simp
  rw [Subgroup.mem_comap, map_mul, map_inv, det_dia_one₃, ha', ← mul_assoc] at hb1
  exact hN h' hnear ((H.mul_mem_cancel_right (hQ ξ)).1 hb1)

end

section
open GeneralLinearForms.Proofs₂.IdeleCharacters

def scalarGroupK {n : ℕ} (φ : G K n → ℂ) (h0 : φ ≠ 0) : Subgroup (Ad K)ˣ where
  carrier := {z | ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g}
  one_mem' := ⟨1, fun g => by rw [dia_one_eq_one, one_mul, one_mul]⟩
  mul_mem' := by
    rintro z w ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun g => by rw [partialScalar_mul₆, mul_assoc, hc, hd, mul_assoc]⟩
  inv_mem' := by
    rintro z ⟨c, hc⟩
    have key : ∀ g, φ g = c * φ (blockScalarDiagonal n z⁻¹ * g) := fun g => by
      rw [← hc, ← mul_assoc, ← partialScalar_mul₆, mul_inv_cancel, dia_one_eq_one, one_mul]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h0 (funext fun g => by rw [key g, zero_mul]; rfl)
    exact ⟨c⁻¹, fun g => by rw [key g, inv_mul_cancel_left₀ hc0]⟩

theorem scalarGroupK_closed {n : ℕ} (φ : G K n → ℂ) (h0 : φ ≠ 0) (hφ : Continuous φ) :
    IsClosed (scalarGroupK φ h0 : Set (Ad K)ˣ) := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have hg' : φ g₀ ≠ 0 := hg
  have e : (scalarGroupK φ h0 : Set (Ad K)ˣ) = ⋂ g, {z | φ (blockScalarDiagonal n z * g) = φ (blockScalarDiagonal n z * g₀) / φ g₀ * φ g} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    refine ⟨fun ⟨c, hc⟩ g => ?_, fun h => ⟨_, h⟩⟩
    rw [hc, hc, mul_div_cancel_right₀ _ hg']
  have hd : ∀ g, Continuous fun z : (Ad K)ˣ => φ (blockScalarDiagonal n z * g) := fun g => hφ.comp ((continuous_scalarBlock n n).mul continuous_const)
  rw [e]
  exact isClosed_iInter fun g => isClosed_eq (hd g) (((hd g₀).div_const _).mul continuous_const)

theorem eigenform_centre_acts_by_scalar (n : ℕ) (hn : n ≥ 1) (E : EigenformK n K) (z : (Ad K)ˣ) : ∃ c : ℂ, ∀ g, E.φ (blockScalarDiagonal n z * g) = c * E.φ g := by
  have top := closed_idele_subgroup_eq_top E.S (scalarGroupK E.φ E.cusp.ne) (scalarGroupK_closed _ _ E.cusp.cont) (fun x => ⟨1, fun g => ?_⟩) fun v hv t => ?_
  · have : z ∈ scalarGroupK E.φ E.cusp.ne := top ▸ Subgroup.mem_top z
    exact this
  · have e := partialScalar_map (algebraMap K (Ad K)) (n := n) n x
    erw [e, E.cusp.inv, one_mul]
  · obtain ⟨⟨ϖ, hϖ⟩, -, h3, -, h5, h6⟩ := s_Ve_uniformiserAndDetCompatibility K n v
    have hs := E.sat v hv
    let e : (v.adicCompletion K)ˣ →* (Ad K)ˣ :=
      { toFun := fun t => GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G K 1)
        map_one' := by rw [dia_one_eq_one, map_one, map_one]
        map_mul' := fun s t => by rw [partialScalar_mul₆, map_mul, map_mul] }
    have descentField1 : ∀ t g, E.φ (blockScalarDiagonal n (e t) * g) = E.φ (g * finitePlaceEmbedding v (blockScalarDiagonal n t)) := fun t g => by
      rw [h3, scalarMatrix_comm₃]; rfl
    have hpi : e ϖ ∈ scalarGroupK E.φ E.cusp.ne :=
      ⟨_, fun g => by rw [descentField1, ← (h6 E.φ ϖ hs.unr g).1, hs.eig ϖ hϖ n hn le_rfl g]⟩
    have h0 : Valued.v t.val ≠ 0 := by rw [Valuation.ne_zero_iff]; exact t.ne_zero
    obtain ⟨j, hj⟩ : ∃ j : ℤ, Valued.v t.val = WithZero.exp j := ⟨_, (WithZero.exp_log h0).symm⟩
    have hu : Valued.v ((t * ϖ ^ j : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hj]
      unfold Unif at hϖ
      rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have h := h5 _ (scalarBlock_unit_mem_integralGL v _ hu)
    rw [det_dia_one₃] at h
    have hm : e (t * ϖ ^ j) ∈ scalarGroupK E.φ E.cusp.ne := ⟨1, fun g => by rw [descentField1, hs.unr _ h, one_mul]⟩
    rw [map_mul, map_zpow] at hm
    exact (Subgroup.mul_mem_cancel_right _ (zpow_mem hpi j)).1 hm

end

end GeneralLinearForms.LanglandsGroupStatements
