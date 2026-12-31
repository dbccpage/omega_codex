import Gln.GaussianModel.AbcAndZeta.Foundations.RankModule.Filtration
import Gln.GaussianModel.AbcAndZeta.Foundations.Filtration.Split

open Set ValuedModule RankModule

variable {R : Type} [CommRing R] {M : RankModule R}

def RankModule.stabilizer (𝒮 : Set M.Filtration) : Subalgebra R (Module.End R M.Carrier) where
  carrier := {u | ∀ x ∈ 𝒮, ∀ a, ∀ v ∈ (x.step a).toSubmodule, u v ∈ (x.step a).toSubmodule}
  mul_mem' h h' x hx a v hv := h x hx a _ (h' x hx a v hv)
  add_mem' h h' x hx a v hv := add_mem (h x hx a v hv) (h' x hx a v hv)
  algebraMap_mem' c _ _ _ _ hv := Submodule.smul_mem _ c hv

theorem RankModule.toSubmodule_iSup {I : Type*} [Finite I] (A : I → M.Sub Unit) :
    (⨆ i, A i).toSubmodule = ⨆ i, (A i).toSubmodule := by
  have := Fintype.ofFinite I
  simpa [Finset.sup_univ_eq_iSup] using!
    Finset.apply_sup_eq_sup_comp (s := .univ) (f := A) _ Sub.toSubmodule_sup Sub.toSubmodule_bot

namespace RealFiltration.Splitting

open Submodule (projection_apply_mem sub_projection_mem projection_apply_of_mem_left
  projection_apply_of_mem_right)

variable (n : Splitting (M.Sub Unit)) {m : Splitting (M.Sub Unit)} (a : ℝ) {v : M.Carrier}

theorem isCompl_step_below : IsCompl (n.up.step a).toSubmodule (n.below a).toSubmodule := by
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← Sub.toSubmodule_inf, (n.disjoint_step_below a).eq_bot, Sub.toSubmodule_bot]
  · have spans : n.up.step a ⊔ n.below a = ⊤ := by
      simpa [step_zero] using
        Splits.step_le_inf_sup_inf (z := 0) (by simp [EuclideanCone.Splits]) 0 a
    simp [← Sub.toSubmodule_sup, spans]

noncomputable def projection : Module.End R M.Carrier :=
  Submodule.projection _ _ (n.isCompl_step_below a)

theorem projection_mem : n.projection a ∈ M.stabilizer {x | n.Splits x} := fun x hx c v hv => by
  obtain ⟨u, hu, d, hd, rfl⟩ :=
    Submodule.mem_sup.1 ((Sub.toSubmodule_sup ..).le (hx.step_le_inf_sup_inf c a hv))
  have compl := n.isCompl_step_below a
  rw [map_add, projection, projection_apply_of_mem_left compl (Sub.mem_inf.1 hu).2,
    projection_apply_of_mem_right compl (Sub.mem_inf.1 hd).2, add_zero]
  exact (Sub.mem_inf.1 hu).1

variable (r : ℕ)

noncomputable def level (l : Fin (r + 1)) : Module.End R M.Carrier :=
  (if l = 0 then 1 else n.projection l) - if l = .last r then 0 else n.projection (l + 1)

variable {r} {k l : Fin (r + 1)}

theorem level_mem_stabilizer : n.level r l ∈ M.stabilizer {x | n.Splits x} :=
  sub_mem (ite_mem.2 ⟨fun _ => one_mem _, fun _ => n.projection_mem _⟩)
    (ite_mem.2 ⟨fun _ => zero_mem _, fun _ => n.projection_mem _⟩)

variable {n}

theorem level_apply_mem_step (hv : l = 0 → v ∈ (n.up.step 0).toSubmodule) :
    n.level r l v ∈ (n.up.step l).toSubmodule := by
  have above (a : ℝ) (le : l ≤ a) : n.projection a v ∈ (n.up.step l).toSubmodule :=
    n.up.antitone_step le (projection_apply_mem (n.isCompl_step_below a) v)
  refine sub_mem ?_ ?_ <;> split_ifs <;> simp_all

theorem step_le_ker_level (ne : l ≠ .last r) :
    (n.up.step (l + 1)).toSubmodule ≤ (n.level r l).ker := fun v hv => by
  have fixed (a : ℝ) (le : a ≤ l + 1) : n.projection a v = v :=
    projection_apply_of_mem_left _ (n.up.antitone_step le hv)
  simp [level, ne, DFunLike.ite_apply, fixed]

theorem level_mul_level (up : m.up = n.up) (lt : k < l) : n.level r k * m.level r l = 0 :=
  have le : (k + 1 : ℝ) ≤ l := mod_cast Nat.succ_le_of_lt lt
  LinearMap.ext fun _ => step_le_ker_level (ne_top_of_lt lt) <| n.up.antitone_step le <|
    up ▸ level_apply_mem_step (absurd · (ne_bot_of_gt lt))

theorem level_apply_mem_below (ne : l ≠ .last r) :
    n.level r l v ∈ (n.below (l + 1)).toSubmodule := by
  have rest (a : ℝ) (le : a ≤ l + 1) : v - n.projection a v ∈ (n.below (l + 1)).toSubmodule :=
    n.below_mono le (sub_projection_mem (n.isCompl_step_below a) v)
  obtain rfl | pos := eq_or_ne l 0
  · simpa [level, ne] using rest _ le_rfl
  · simpa [level, ne, pos] using sub_mem (rest _ le_rfl) (rest l (by simp))

theorem below_le_ker_level (ne : l ≠ 0) : (n.below l).toSubmodule ≤ (n.level r l).ker :=
  fun v hv => by
  have zero (a : ℝ) (le : l ≤ a) : n.projection a v = 0 :=
    projection_apply_of_mem_right _ (n.below_mono le hv)
  simp [level, ne, DFunLike.ite_apply, zero]

variable (n r) in
theorem completeOrthogonalIdempotents_level : CompleteOrthogonalIdempotents (n.level r) := by
  refine .iff_ortho_complete.2 ⟨fun k l ne => ?orthogonal, ?complete⟩
  case orthogonal =>
    obtain lt | lt := ne.lt_or_gt
    · exact level_mul_level rfl lt
    · have le : n.below (l + 1) ≤ n.below k := n.below_mono (mod_cast Nat.succ_le_of_lt lt)
      exact LinearMap.ext fun _ =>
        below_le_ker_level (ne_bot_of_gt lt) (le (level_apply_mem_below (ne_top_of_lt lt)))
  case complete =>
    simp only [level, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp

variable {K : Type} [Field K] {M : RankModule K} (m n : Splitting (M.Sub Unit)) (r : ℕ) (τ : K)

noncomputable def torus : Module.End K M.Carrier := ∑ l : Fin _, τ ^ (l : ℕ) • n.level r l

theorem torus_mem_stabilizer : n.torus r τ ∈ M.stabilizer {x | n.Splits x} :=
  sum_mem fun _ _ => SMulMemClass.smul_mem _ n.level_mem_stabilizer

noncomputable def transition : Module.End K M.Carrier :=
  ∑ k : Fin _, ∑ l : Fin _, τ ^ (k - l : ℕ) • (m.level r k * n.level r l)

variable {m n} (up : n.up = m.up)
include up

theorem transition_eq_torus_mul_torus (t : Kˣ) :
    m.transition n r t = m.torus r t * n.torus r (t⁻¹ : Kˣ) := by
  simp only [torus, transition, Finset.sum_mul_sum, smul_mul_smul_comm]
  congr! 2 with k _ l
  obtain lt | le := lt_or_ge k l
  · simp [level_mul_level up lt]
  · simp [pow_sub₀ _ t.ne_zero le]

theorem transition_mul_transition : m.transition n r τ * n.transition m r τ = 1 := by
  have hm := m.completeOrthogonalIdempotents_level r
  have hn := n.completeOrthogonalIdempotents_level r
  let path (k j l) := m.level r k * n.level r j * m.level r l
  have factor (k j l : Fin _) : τ ^ (k - j + (j - l) : ℕ) • path k j l =
      τ ^ (k - l : ℕ) • path k j l := by
    obtain lt | le := lt_or_ge k j
    · simp [path, level_mul_level up lt]
    obtain lt | le' := lt_or_ge j l
    · simp [path, mul_assoc, level_mul_level up.symm lt]
    · rw [Nat.sub_add_sub_cancel le le']
  calc _ = ∑ j : Fin _, ∑ l : Fin _, ∑ k : Fin _, τ ^ (k - j + (j - l) : ℕ) • path k j l := by
        simp [transition, path, Finset.sum_mul, Finset.mul_sum, mul_assoc, pow_add, smul_smul,
          ← mul_assoc (n.level r _), hn.mul_eq, Finset.smul_sum, mul_comm]
    _ = ∑ l : Fin _, ∑ k : Fin _, τ ^ (k - l : ℕ) • ∑ j, path k j l := by
        simp only [factor, Finset.smul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = 1 := by simp [path, ← Finset.sum_mul, ← Finset.mul_sum, hn.complete, hm.mul_eq, hm.complete]

end RealFiltration.Splitting
