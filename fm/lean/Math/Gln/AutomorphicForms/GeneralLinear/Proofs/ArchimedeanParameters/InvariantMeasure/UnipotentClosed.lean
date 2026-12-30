import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.QuotientMeasure

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
open GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ArchimedeanWhittaker

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

section loc
variable {v : Pl k}
def mb (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)) (r : ℝ) : Prop := ∀ a b, ‖A a b‖ ≤ r
theorem mb.add {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) (h' : mb B r) : mb (A + B) r := fun a b =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b) (h' a b))
theorem mb.mul {A B : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r s} (h : mb A r) (h' : mb B s) : mb (A * B) (r * s) := fun a b =>
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg ((norm_nonneg _).trans (h a b)) ((norm_nonneg _).trans (h' a b)))
    fun c _ => norm_mul_le_of_le (h a c) (h' c b)
theorem mb.neg {A : Matrix (Fin n) (Fin n) (v.adicCompletion k)} {r} (h : mb A r) : mb (-A) r := fun a b => (norm_neg _).trans_le (h a b)
end loc

theorem infinite_part_eq_one_of_near_zero {S : Set (Pl k)} {M} {y : G k n} (h : Near S 0 M y) : glInfiniteComponent y = 1 := Units.ext (sub_eq_zero.1 (norm_le_zero_iff.1 h.1))
theorem near_mul (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M ε} {x y : G k n} (h : Near S 0 M x) (h' : Near S ε M y) : Near S ε M (x * y) :=
  ⟨by simpa [infinite_part_eq_one_of_near_zero h] using h'.1, fun v e => by simp [h.2.1 v e, h'.2.1 v e], fun v => by
    rw [map_mul, Units.val_mul, show (gv v x).val * (gv v y).val - 1 = ((gv v x).val - 1) * (gv v y).val + ((gv v y).val - 1) by
      noncomm_ring]
    exact ⟨mul_mem (h.2.2 v).1 (h'.2.2 v).1, mb.add (mul_one ‖pv v M.val‖ ▸ mb.mul (h.2.2 v).2
      fun a b => ((C.ko v _).1 (h'.2.2 v).1 a b).1) (h'.2.2 v).2⟩⟩
theorem near_inv (C : AdelicGLComponentProperties k n) {S : Set (Pl k)} {M} {x : G k n} (h : Near S 0 M x) : Near S 0 M x⁻¹ :=
  ⟨by simp [infinite_part_eq_one_of_near_zero h], fun v e => by simp [h.2.1 v e], fun v => by
    rw [map_inv, show ((gv v x)⁻¹).val - 1 = -(((gv v x).val - 1) * ((gv v x)⁻¹).val) by rw [sub_mul, Units.mul_inv, one_mul, neg_sub]]
    exact ⟨inv_mem (h.2.2 v).1, mb.neg (mul_one ‖pv v M.val‖ ▸ mb.mul (h.2.2 v).2 fun a b => ((C.ko v _).1 (h.2.2 v).1 a b).2)⟩⟩

def fn (y : G k n) : G k n := (jE (glInfiniteComponent y))⁻¹ * y
def LevelNeighbourhood (M : (Ad k)ˣ) : Set (G k n) := {y | Near Set.univ 0 M (fn y)}

theorem ginf_fn_eq_one (C : AdelicGLComponentProperties k n) (y : G k n) : glInfiniteComponent (fn y) = 1 := by
  rw [fn, map_mul, map_inv, (C.jE _).1, inv_mul_cancel]
theorem gv_fn_eq (C : AdelicGLComponentProperties k n) (y : G k n) (v : Pl k) : gv v (fn y) = gv v y := by
  rw [fn, map_mul, map_inv, (C.jE _).2 v, inv_one, one_mul]
theorem jE_ginf_mul_fn (y : G k n) : jE (glInfiniteComponent y) * fn y = y := by rw [fn, mul_inv_cancel_left]
theorem arch_embedding_mul_comm (C : AdelicGLComponentProperties k n) {z : G k n} (hz : glInfiniteComponent z = 1) (x : GL (Fin n) (EE k)) : jE x * z = z * jE x := by
  refine C.ext _ _ ?_ fun v => ?_
  · rw [map_mul, map_mul, hz, mul_one, one_mul]
  · rw [map_mul, map_mul, (C.jE x).2 v, mul_one, one_mul]

theorem fn_near (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (y σ : G k n) (h : Near Set.univ 0 M σ) : fn (y * σ) = fn y * σ := by
  rw [fn, fn, map_mul, infinite_part_eq_one_of_near_zero h, mul_one, mul_assoc]
theorem finite_part_arch_embedding_mul (C : AdelicGLComponentProperties k n) (z : GL (Fin n) (EE k)) (y : G k n) : fn (jE z * y) = fn y := by
  rw [fn, fn, map_mul, (C.jE z).1, map_mul, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel_left]
theorem finite_part_mul_arch_embedding (C : AdelicGLComponentProperties k n) (x : GL (Fin n) (EE k)) (y : G k n) : fn (y * jE x) = fn y := by
  have h := arch_embedding_mul_comm C (ginf_fn_eq_one C y) x
  have : fn (y * jE x) = (jE x)⁻¹ * (fn y * jE x) := by
    rw [fn, fn, map_mul, (C.jE x).1, map_mul, _root_.mul_inv_rev]; group
  rw [this, ← h, inv_mul_cancel_left]

theorem mem_near (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (y σ : G k n) (h : Near Set.univ 0 M σ) : y * σ ∈ LevelNeighbourhood M ↔ y ∈ LevelNeighbourhood M := by
  show Near _ _ _ _ ↔ Near _ _ _ _
  rw [fn_near C y σ h]
  refine ⟨fun h1 => ?_, fun h1 => near_mul C h1 h⟩
  have := near_mul C h1 (near_inv C h)
  rwa [mul_inv_cancel_right] at this
theorem arch_embedding_mul_mem_iff (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (z : GL (Fin n) (EE k)) (y : G k n) : jE z * y ∈ LevelNeighbourhood M ↔ y ∈ LevelNeighbourhood M := by
  show Near _ _ _ _ ↔ Near _ _ _ _
  rw [finite_part_arch_embedding_mul C]
theorem mul_arch_embedding_mem_iff (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (x : GL (Fin n) (EE k)) (y : G k n) : y * jE x ∈ LevelNeighbourhood M ↔ y ∈ LevelNeighbourhood M := by
  show Near _ _ _ _ ↔ Near _ _ _ _
  rw [finite_part_mul_arch_embedding C]
theorem mem_mul (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (y u : G k n) (hu : u ∈ LevelNeighbourhood M) : y * u ∈ LevelNeighbourhood M ↔ y ∈ LevelNeighbourhood M := by
  rw [← jE_ginf_mul_fn u, ← mul_assoc, mem_near C _ _ hu, mul_arch_embedding_mem_iff C]
theorem arch_embedding_mul_mem_of_near (C : AdelicGLComponentProperties k n) {M : (Ad k)ˣ} (x : GL (Fin n) (EE k)) (σ : G k n) (h : Near Set.univ 0 M σ) : jE x * σ ∈ LevelNeighbourhood M := by
  rw [mem_near C _ _ h]
  show Near _ _ _ _
  have : fn (jE x : G k n) = 1 := by rw [fn, (C.jE x).1, inv_mul_cancel]
  rw [this]
  exact ⟨by simp, fun v _ => map_one _, fun v => by simp [one_mem]⟩

theorem open_H (C : AdelicGLComponentProperties k n) (M : (Ad k)ˣ) : IsOpen (LevelNeighbourhood M : Set (G k n)) := by
  rw [isOpen_iff_mem_nhds]
  intro y hy
  have hU := C.opn 1 M one_pos
  have hc : ContinuousAt (fun g : G k n => y⁻¹ * g) y := (continuous_const.mul continuous_id).continuousAt
  have h1 : {u : G k n | Near Set.univ 1 M u} ∈ 𝓝 (y⁻¹ * y) := by rwa [inv_mul_cancel]
  refine Filter.mem_of_superset (hc.preimage_mem_nhds h1) fun g hg => ?_
  have hu : y⁻¹ * g ∈ LevelNeighbourhood M := by
    have hg' : Near Set.univ 1 M (y⁻¹ * g) := hg
    refine ⟨by rw [ginf_fn_eq_one C]; simp, fun v hv => absurd (Set.mem_univ v) hv, fun v => ?_⟩
    rw [gv_fn_eq C]; exact hg'.2.2 v
  have := (mem_mul C y _ hu).2 hy
  rwa [mul_inv_cancel_left] at this

theorem Zs_zero_iff_unipotent {R : Type} [CommRing R] (y : GL (Fin n) R) : IsUnipotentTrivialColumns₂ 0 y ↔ Uni y :=
  ⟨fun h => h.1, fun h => ⟨h, fun a b hb => absurd hb (Nat.not_lt_zero _)⟩⟩
theorem Qs_zero_iff_unipotent {R : Type} [CommRing R] (y : GL (Fin n) R) : IsUnipotentFromRow 0 y ↔ Uni y :=
  ⟨fun h a b hab => h a b (Nat.zero_le _) hab, fun h a b _ hab => h a b hab⟩
theorem unipotent_arch_embedding_of_unipotent {y : GL (Fin n) (EE k)} (h : Uni y) : Uni (jE y : G k n) := fun a b c => by
  simp only [jE, emb, Units.coe_map, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply, h a b c, Matrix.one_apply,
    sub_self, map_zero, add_zero]
theorem uni_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {y : GL (Fin n) R} (h : Uni y) : Uni (GeneralLinearGroup.map f y) := fun a b c => by
  show f (y.val a b) = _
  rw [h a b c]; split_ifs <;> simp

theorem uni_closed : IsClosed {u : GL (Fin n) (EE k) | Uni u} := by
  have : {u : GL (Fin n) (EE k) | Uni u} = ⋂ (a : Fin n) (b : Fin n) (_ : b ≤ a), {u | u.val a b = if a = b then 1 else 0} := by
    ext u; simp [Uni]
  rw [this]
  refine isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ => ?_
  exact isClosed_eq (Units.continuous_val.matrix_elem a b) continuous_const

end GeneralLinearForms.Proofs₂.InvariantMeasureUnfolding
