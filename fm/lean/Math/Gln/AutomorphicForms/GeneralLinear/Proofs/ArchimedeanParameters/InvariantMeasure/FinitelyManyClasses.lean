import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.InvariantMeasure.FinitePartDecomposition

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem norm_one_mixedSpace_le_one : ‖(1 : EE k)‖ ≤ 1 := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp
  · exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => by simp

theorem nb (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (o : G k m) : {g : G k m | Near Set.univ (1 / 2) M (o⁻¹ * g)} ∈ 𝓝 o := by
  have hU := hc.opn (1 / 2) M (by norm_num)
  have hcnt : Continuous fun g : G k m => o⁻¹ * g := continuous_const.mul continuous_id
  have h2 : (fun g : G k m => o⁻¹ * g) ⁻¹' {y | Near Set.univ (1 / 2) M y} ∈ 𝓝 o :=
    hcnt.continuousAt.preimage_mem_nhds (by show _ ∈ 𝓝 (o⁻¹ * o); rw [inv_mul_cancel]; exact hU)
  exact h2

theorem mem_Om_one_of_near (hc : AdelicGLComponentProperties k m) (κ : G k m) (h : Near Set.univ 0 1 κ) : κ ∈ (BoundedEntriesSet₂ 1 : Set (G k m)) := by
  have h0 := infinite_component_eq_one_of_near_zero h
  have e1 : ∀ a b, pinf (κ.val a b) = (1 : Matrix (Fin m) (Fin m) (EE k)) a b := fun a b => by
    have : pinf (κ.val a b) = (glInfiniteComponent κ).val a b := rfl
    rw [this, h0]; rfl
  have e2 : ∀ a b, pinf (κ.inv a b) = (1 : Matrix (Fin m) (Fin m) (EE k)) a b := fun a b => by
    have : pinf (κ.inv a b) = (glInfiniteComponent κ)⁻¹.val a b := by rw [← map_inv]; rfl
    rw [this, h0]; simp
  have n1 : ∀ a b, ‖(1 : Matrix (Fin m) (Fin m) (EE k)) a b‖ ≤ 1 := fun a b => by
    rw [Matrix.one_apply]; split_ifs
    · exact norm_one_mixedSpace_le_one
    · simp
  refine fun a b => ⟨⟨by rw [e1]; exact n1 a b, fun v => ?_⟩, ⟨by rw [e2]; exact n1 a b, fun v => ?_⟩⟩
  · exact ((hc.ko v _).1 (h.2.2 v).1 a b).1
  · exact ((hc.ko v _).1 (h.2.2 v).1 a b).2

theorem same (hc : AdelicGLComponentProperties k m) {ε : ℝ} {M : (Ad k)ˣ} {u u' : G k m} (h : Near Set.univ ε M u) (h' : Near Set.univ ε M u')
    (e : glInfiniteComponent (u⁻¹ * u') = 1) : Near Set.univ 0 M (u⁻¹ * u') := by
  have : u⁻¹ * u' = (fin u)⁻¹ * fin u' := by
    have h1 := fin_mul hc u⁻¹ u'
    rw [fin_id hc _ e] at h1
    have h2 : fin u⁻¹ = (fin u)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← fin_mul hc, inv_mul_cancel]; exact fin_id hc 1 (map_one _))
    rw [h1, h2]
  rw [this]
  exact near_mul hc (near_inv hc (near_fin hc h)) (near_fin hc h')

theorem exists_finset_cover_near (ho : OmApi k m) (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) : ∃ t : Finset (G k m), ∀ κ, Near Set.univ 0 1 κ →
    ∃ o ∈ t, Near Set.univ (1 / 2) M (o⁻¹ * κ) := by
  obtain ⟨t, -, ht⟩ := (ho.cpt 1).elim_nhds_subcover (fun o => {g | Near Set.univ (1 / 2) M (o⁻¹ * g)}) fun o _ => nb hc M o
  refine ⟨t, fun κ hκ => ?_⟩
  obtain ⟨o, ho', h⟩ := Set.mem_iUnion₂.1 (ht (mem_Om_one_of_near hc κ hκ))
  exact ⟨o, ho', h⟩

def FinitePartPreimage (B : Set (G k m)) : Set (G k m) := {g | fin g ∈ B}

theorem isOpen_Ct (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (B : Set (G k m)) (hB : ∀ z σ, Near Set.univ 0 M σ → (z * σ ∈ B ↔ z ∈ B)) : IsOpen (FinitePartPreimage B) := by
  rw [isOpen_iff_mem_nhds]
  intro g hg
  refine mem_of_superset (nb hc M g) fun g' hg' => ?_
  have : fin g' = fin g * fin (g⁻¹ * g') := by rw [← fin_mul hc, mul_inv_cancel_left]
  show fin g' ∈ B
  rw [this]
  exact (hB _ _ (near_fin hc hg')).2 hg

theorem classes (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : St_mat) (ho : OmApi k m) (M : (Ad k)ˣ) (Ω : Set (G k m))
    (h1 : ∀ z ∈ Ω, glInfiniteComponent z = 1 ∧ ∀ v, NK v z) (h2 : ∀ y z : G k m, Uni y → glInfiniteComponent y = 1 → (y * z ∈ Ω ↔ z ∈ Ω))
    (h4 : (1 : G k m) ∈ Ω) : ∃ Q : Finset (Set (G k m)), Q.Nonempty ∧ (∀ B ∈ Q, ∃ κ ∈ Ω, Near Set.univ 0 1 κ ∧ B = D M κ) ∧
      ∀ z ∈ Ω, ∃ B ∈ Q, z ∈ B := by
  obtain ⟨t, ht⟩ := exists_finset_cover_near ho hc M
  set κf : G k m → G k m := fun o => if h : ∃ κ ∈ Ω, Near Set.univ 0 1 κ ∧ Near Set.univ (1 / 2) M (o⁻¹ * κ) then h.choose else 1 with hκf
  have p1 : ∀ o, κf o ∈ Ω ∧ Near Set.univ 0 1 (κf o) := fun o => by
    rw [hκf]; beta_reduce
    split_ifs with h
    · exact ⟨h.choose_spec.1, h.choose_spec.2.1⟩
    · exact ⟨h4, near_one _ _⟩
  have cov : ∀ z ∈ Ω, ∃ B ∈ t.image (fun o => D M (κf o)), z ∈ B := by
    intro z hz
    obtain ⟨y, κ, hy, hy1, hκ, e⟩ := exists_unipotent_mul_near_of_NK hb hc hm z (h1 z hz).1 (h1 z hz).2
    have hκΩ : κ ∈ Ω := (h2 y κ hy hy1).1 (e ▸ hz)
    obtain ⟨o, hot, hn⟩ := ht κ hκ
    have hex : ∃ κ ∈ Ω, Near Set.univ 0 1 κ ∧ Near Set.univ (1 / 2) M (o⁻¹ * κ) := ⟨κ, hκΩ, hκ, hn⟩
    have hn' : Near Set.univ (1 / 2) M (o⁻¹ * κf o) := by
      rw [hκf]; beta_reduce; rw [dif_pos hex]; exact hex.choose_spec.2.2
    refine ⟨_, Finset.mem_image_of_mem _ hot, y, (κf o)⁻¹ * κ, hy, hy1, ?_, by rw [e]; group⟩
    have e3 : (κf o)⁻¹ * κ = (o⁻¹ * κf o)⁻¹ * (o⁻¹ * κ) := by group
    rw [e3]
    exact same hc hn' hn (by rw [← e3, map_mul, map_inv, infinite_component_eq_one_of_near_zero (p1 o).2, infinite_component_eq_one_of_near_zero hκ]; simp)
  refine ⟨t.image fun o => D M (κf o), ?_, fun B hB => ?_, cov⟩
  · obtain ⟨B, hB, -⟩ := cov 1 h4
    exact ⟨B, hB⟩
  · obtain ⟨o, -, rfl⟩ := Finset.mem_image.1 hB
    exact ⟨κf o, (p1 o).1, (p1 o).2, rfl⟩

end GeneralLinearForms.Proofs₂.OpenFinitePart
