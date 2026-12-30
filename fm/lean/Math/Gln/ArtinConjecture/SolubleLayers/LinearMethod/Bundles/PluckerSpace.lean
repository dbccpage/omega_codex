import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Bundles.Basic
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Lagrangian
import Gln.ArtinConjecture.SolubleLayers.Algebra.PluckerCharts.Rank
noncomputable section
namespace ArtinSoluble.L.LagrangianBundles.TorusRestriction
open Charts Function Matrix
variable {ι κ A A' K : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [CommRing A'] [Field K]

def gen (w : (ι → κ) → A) (x : (ι → κ) × ι) (k : κ) : A := w (update x.1 x.2 k)
theorem gen_map (f : A →+* A') (w : (ι → κ) → A) (x) : gen (f ∘ w) x = f ∘ gen w x := rfl
theorem space_span (w : (ι → κ) → A) : space w = .span A (.range (gen w)) := by
  simp only [space, colSpan, range_mulVecLin, Submodule.span_range_eq_iSup, iSup_prod]; rfl
theorem gen_mem (w : (ι → κ) → A) (x) : gen w x ∈ space w := space_span w ▸ Submodule.subset_span ⟨x, rfl⟩
theorem space_le {w : (ι → κ) → A} (V : Submodule A (κ → A)) (h : ∀ x, gen w x ∈ V) : space w ≤ V :=
  space_span w ▸ Submodule.span_le.2 (Set.range_subset_iff.2 h)
theorem smul_le (c : A) (w : (ι → κ) → A) : space (c • w) ≤ space w := space_le _ fun x => Submodule.smul_mem _ c (gen_mem w x)
theorem space_smul {c : K} (h : c ≠ 0) (w : (ι → κ) → K) : space (c • w) = space w :=
  (smul_le c w).antisymm (by simpa [h] using smul_le c⁻¹ (c • w))

theorem cramer {w : (ι → κ) → K} (h : IsPluckerVector w) {a} (ha : w a ≠ 0) {v} (hv : v ∈ space w) : w a • v = ∑ j, v (a j) • gen w (a, j) := by
  have e := h.inverse_cols_submatrix ha.isUnit
  rw [h.eq_smul_pluckerVector₂ ha.isUnit, space_smul_pluckerVector₂ (a := a) ha.isUnit (by rw [pluckerVector₂, e]; simp)] at hv
  obtain ⟨x, hx⟩ := hv
  have k : v ∘ a = x := hx ▸ (congrArg (· *ᵥ x) e).trans (one_mulVec x)
  simp only [show ∀ j, v (a j) = x j from congrFun k]
  ext; simp [← hx, ha, mulVec, dotProduct, cols, gen, mul_comm (x _), Finset.mul_sum, mul_assoc]

variable {K' : Type} [Field K'] {i : A →+* K} (hi : Injective i) (r : A →+* K')
include hi in
theorem ne_up {a : A} (h : r a ≠ 0) : i a ≠ 0 := (map_ne_zero_iff i hi).2 (ne_zero_of_map h)

include hi in
theorem mem_down {w : (ι → κ) → A} {v : κ → A} (h : IsPluckerVector (i ∘ w)) (n : r ∘ w ≠ 0) (m : i ∘ w ≠ 0 → i ∘ v ∈ space (i ∘ w)) : r ∘ v ∈ space (r ∘ w) := by
  obtain ⟨a, ha : r (w a) ≠ 0⟩ := ne_iff.1 n
  have e (k) : w a * v k = ∑ j, v (a j) * gen w (a, j) k :=
    hi (by simpa [gen] using congrFun (cramer h (ne_up hi r ha) (m (ne_iff.2 ⟨a, ne_up hi r ha⟩))) k)
  rw [← Submodule.smul_mem_iff _ ha, show r (w a) • r ∘ v = ∑ j, r (v (a j)) • gen (r ∘ w) (a, j) from funext fun k => by simpa [gen] using congrArg r (e k)]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (gen_mem _ _)

theorem rank_flag (w : Pair ι K) : Module.finrank K (flag w true) = (Matrix.of fun k (x : Bool × _) => gen (w x.1) x.2 k).rank := by
  rw [rank_eq_finrank_span_cols, flag, space_span, space_span, Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup, Submodule.span_range_eq_iSup,
    iSup_prod (β := Bool), iSup_bool_eq]; rfl

theorem form_zero {c : ι → ι} {w : (ι → ι ⊕ ι) → A} {u v} (hv : v ∈ space w) (h : ∀ x, form c (gen w x) u = 0) : form c u v = 0 :=
  space_le (LinearMap.ker (⟨⟨form c u, fun a b => by simp only [form, ← Finset.sum_add_distrib, Pi.add_apply]; congr 1; ext; ring⟩,
    fun a b => by simp [form, Finset.mul_sum, mul_add, mul_left_comm]⟩ : _ →ₗ[A] A)) (fun x => (form_comm ..).trans (h x)) hv

include hi in
theorem exists_univ [IsAlgClosed K] [CharZero K] {G : Type} [Group G] [Fintype G] (ab : ∀ a b : G, a * b = b * a) :
    ∃ (B : Type) (_ : CommRing B) (f : A →+* B) (η : G →* B), (∀ x y, (∀ φ : B →+* K, (∀ a, φ (f a) = i a) → φ x = φ y) → x = y) ∧
      ∀ (f' : A →+* A') (η' : G →* A'), ∃ φ : B →+* A', (∀ a, φ (f a) = f' a) ∧ ∀ g, φ (η g) = η' g := by
  let _ : CommGroup G := { mul_comm := ab }
  refine ⟨MonoidAlgebra A G, inferInstance, algebraMap _ _, MonoidAlgebra.of A G, fun x y h => ?_,
    fun f η => ⟨MonoidAlgebra.liftNCRingHom f η fun _ _ => .all _ _, by simp, by simp⟩⟩
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have li := (linearIndependent_monoidHom (G →* K) K).comp (fun g : G => MonoidHom.eval g) fun a b e =>
    (CommGroup.forall_apply_eq_apply_iff G (M := K)).1 fun φ => Units.ext (DFunLike.congr_fun e ((Units.coeHom K).comp φ))
  obtain ⟨x, rfl⟩ := (MonoidAlgebra.basis G A).equivFun.symm.surjective x
  obtain ⟨y, rfl⟩ := (MonoidAlgebra.basis G A).equivFun.symm.surjective y
  refine congrArg _ (funext fun g => hi (Fintype.linearIndependent_iffₛ.1 li (i ∘ x) (i ∘ y) (funext fun η => ?_) g))
  simpa using h (MonoidAlgebra.liftNCRingHom i η fun _ _ => .all _ _) (by simp)

theorem pluck_sum {X : Type} [Fintype X] (c : ι → X → A) (v : X → κ → A) (a) :
    pluckerVector₂ (.of fun k j => ∑ x, c j x * v x k) a = ∑ x : ι → X, (∏ j, c j (x j)) * pluckerVector₂ (.of fun k j => v (x j) k) a := by
  simp only [pluckerVector₂, det_apply', submatrix_apply, of_apply, id, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm ..)
theorem map_pluck (f : A →+* A') (v : κ → ι → A) (a) : f (pluckerVector₂ (.of v) a) = pluckerVector₂ (.of fun k j => f (v k j)) a := f.map_det _
end ArtinSoluble.L.LagrangianBundles.TorusRestriction
