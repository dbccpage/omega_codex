import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.EulerProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergUnfolding.LogDeterminantNearIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.SmoothVectors.CongruenceNeighbourhoods

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.OpenFinitePart
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.EulerFactorisationIwasawaSplitting GeneralLinearForms.Proofs₂.LogDeterminantNearIdentity GeneralLinearForms.Proofs₂.NearIdentityTestVectors

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def fin (g : G k m) : G k m := (jE (glInfiniteComponent g))⁻¹ * g

theorem ginf_fin_eq_one (hc : AdelicGLComponentProperties k m) (g : G k m) : glInfiniteComponent (fin g) = 1 := by
  unfold fin; rw [map_mul, map_inv, (hc.jE _).1, inv_mul_cancel]
theorem gv_fin_eq (hc : AdelicGLComponentProperties k m) (v : Pl k) (g : G k m) : gv v (fin g) = gv v g := by
  unfold fin; rw [map_mul, map_inv, (hc.jE _).2 v, inv_one, one_mul]
theorem fin_mul (hc : AdelicGLComponentProperties k m) (g h : G k m) : fin (g * h) = fin g * fin h :=
  hc.ext _ _ (by rw [map_mul, ginf_fin_eq_one hc, ginf_fin_eq_one hc, ginf_fin_eq_one hc, one_mul]) fun v => by
    rw [map_mul, gv_fin_eq hc, gv_fin_eq hc, gv_fin_eq hc, map_mul]
theorem fin_id (hc : AdelicGLComponentProperties k m) (z : G k m) (h : glInfiniteComponent z = 1) : fin z = z := by unfold fin; rw [h, map_one, inv_one, one_mul]
theorem finite_part_arch_embedding (hc : AdelicGLComponentProperties k m) (x : GL (Fin m) (EE k)) : fin (jE x : G k m) = 1 := by unfold fin; rw [(hc.jE x).1, inv_mul_cancel]
theorem eq_fin (g : G k m) : g = jE (glInfiniteComponent g) * fin g := by unfold fin; rw [mul_inv_cancel_left]
theorem arch_embedding_comm_of_infinite_part_eq_one (hc : AdelicGLComponentProperties k m) (x : GL (Fin m) (EE k)) (z : G k m) (h : glInfiniteComponent z = 1) : jE x * z = z * jE x :=
  hc.ext _ _ (by rw [map_mul, map_mul, h, one_mul, mul_one]) fun v => by rw [map_mul, map_mul, (hc.jE x).2 v, one_mul, mul_one]
theorem uni_fin (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (y : G k m) (h : Uni y) : Uni (fin y) :=
  uni_of hb _ (ginf_fin_eq_one hc y) fun v => by rw [gv_fin_eq hc]; exact unipotent_local_component v y h

theorem near_fin (hc : AdelicGLComponentProperties k m) {ε : ℝ} {M : (Ad k)ˣ} {u : G k m} (h : Near Set.univ ε M u) : Near Set.univ 0 M (fin u) :=
  ⟨by rw [ginf_fin_eq_one hc]; simp, fun v hv => absurd trivial hv, fun v => by rw [gv_fin_eq hc]; exact h.2.2 v⟩

theorem normal (hc : AdelicGLComponentProperties k m) {M : (Ad k)ˣ} {κ σ : G k m} (hκ : Near Set.univ 0 1 κ) (hσ : Near Set.univ 0 M σ) :
    Near Set.univ 0 M (κ * σ * κ⁻¹) :=
  ⟨by rw [map_mul, map_mul, map_inv, infinite_component_eq_one_of_near_zero hκ, infinite_component_eq_one_of_near_zero hσ]; simp, fun v hv => absurd trivial hv, fun v => by
    rw [map_mul, map_mul, map_inv]
    refine ⟨mul_mem (mul_mem (hκ.2.2 v).1 (hσ.2.2 v).1) (inv_mem (hκ.2.2 v).1), ?_⟩
    rw [show (gv v κ * gv v σ * (gv v κ)⁻¹).val - 1 = (gv v κ).val * ((gv v σ).val - 1) * ((gv v κ)⁻¹).val by
      rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]]
    have h1 : mb (gv v κ).val 1 := fun a b => ((hc.ko v _).1 (hκ.2.2 v).1 a b).1
    have h2 : mb ((gv v κ)⁻¹).val 1 := fun a b => ((hc.ko v _).1 (hκ.2.2 v).1 a b).2
    have := (h1.mul (hσ.2.2 v).2).mul h2
    rwa [one_mul, mul_one] at this⟩

def D (M : (Ad k)ˣ) (κ : G k m) : Set (G k m) := {z | ∃ y σ, Uni y ∧ glInfiniteComponent y = 1 ∧ Near Set.univ 0 M σ ∧ z = y * κ * σ}

theorem D_sub (hm : St_mat) (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) {κ κ' z : G k m} (h : z ∈ D M κ) (h' : z ∈ D M κ') : D M κ ⊆ D M κ' := by
  obtain ⟨y, σ, hy, hy1, hσ, e⟩ := h
  obtain ⟨y', σ', hy', hy1', hσ', e'⟩ := h'
  rintro _ ⟨y₁, σ₁, h1, h11, hσ₁, rfl⟩
  refine ⟨y₁ * y⁻¹ * y', σ' * σ⁻¹ * σ₁, uni_mul (hm _ m) _ _ (uni_mul (hm _ m) _ _ h1 (uni_inv (hm _ m) _ hy)) hy', by
    rw [map_mul, map_mul, map_inv, h11, hy1, hy1']; simp, near_mul hc (near_mul hc hσ' (near_inv hc hσ)) hσ₁, ?_⟩
  have : κ = y⁻¹ * (y' * κ' * σ') * σ⁻¹ := by rw [← e', e]; group
  rw [this]; group

theorem D_eq (hm : St_mat) (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) {κ κ' z : G k m} (h : z ∈ D M κ) (h' : z ∈ D M κ') : D M κ = D M κ' :=
  (D_sub hm hc M h h').antisymm (D_sub hm hc M h' h)

theorem D_right (hc : AdelicGLComponentProperties k m) (M : (Ad k)ˣ) (κ z σ : G k m) (hσ : Near Set.univ 0 M σ) : z * σ ∈ D M κ ↔ z ∈ D M κ := by
  constructor
  · rintro ⟨y, s, hy, hy1, hs, e⟩
    exact ⟨y, s * σ⁻¹, hy, hy1, near_mul hc hs (near_inv hc hσ), by rw [← mul_assoc, ← e]; group⟩
  · rintro ⟨y, s, hy, hy1, hs, rfl⟩
    exact ⟨y, s * σ, hy, hy1, near_mul hc hs hσ, by group⟩

theorem D_left (hm : St_mat) (M : (Ad k)ˣ) (κ z u : G k m) (hu : Uni u) (hu1 : glInfiniteComponent u = 1) : u * z ∈ D M κ ↔ z ∈ D M κ := by
  constructor
  · rintro ⟨y, s, hy, hy1, hs, e⟩
    exact ⟨u⁻¹ * y, s, uni_mul (hm _ m) _ _ (uni_inv (hm _ m) _ hu) hy, by rw [map_mul, map_inv, hu1, hy1]; simp, hs, by
      rw [mul_assoc, mul_assoc, ← mul_assoc y, ← e]; group⟩
  · rintro ⟨y, s, hy, hy1, hs, rfl⟩
    exact ⟨u * y, s, uni_mul (hm _ m) _ _ hu hy, by rw [map_mul, hu1, hy1, one_mul], hs, by group⟩

theorem exists_unipotent_mul_near_of_NK (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k m) (hm : St_mat) (z : G k m) (h1 : glInfiniteComponent z = 1) (h2 : ∀ v, NK v z) :
    ∃ y κ, Uni y ∧ glInfiniteComponent y = 1 ∧ Near Set.univ 0 1 κ ∧ z = y * κ := by
  obtain ⟨y, x, σ, hy, hσ, e⟩ := dec hb hc hm ∅ 1 ⟨by simp, fun v => by simp, fun v _ => by simp⟩ z (fun v _ => h2 v)
    (fun u hu => absurd hu (Finset.notMem_empty u))
  refine ⟨fin y, σ, uni_fin hb hc y hy, ginf_fin_eq_one hc y, hσ, ?_⟩
  have := congrArg fin e
  rwa [fin_id hc z h1, fin_mul hc, fin_mul hc, finite_part_arch_embedding hc, mul_one, fin_id hc σ (infinite_component_eq_one_of_near_zero hσ)] at this

end GeneralLinearForms.Proofs₂.OpenFinitePart
