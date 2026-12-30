import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.CohomologyCoordinates
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.ClassCoordinates

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter PowerSeries ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Matrix Pointwise
theorem row_sum_twist_eq_sum {D : Type} [CommRing D] {r : ℕ} (σ : D ≃+* D) {T : Finset (Fin r)} {c y f a₀ : D} {a v v' : Fin r → D} {M R : Fin r → Fin r → D} {j : Fin r} (tr : ∀ n, σ a₀ * v' n = ∑ m, M n m * σ (v m))
    (e : ∀ k, c * (y * σ f * (∑ n, R j n * M n k) - f * a₀ * σ (R j k)) = ∑ n ∈ T, a n * σ (R n k)) :
    c * (y * σ (f * a₀) * (∑ n, R j n * v' n) - f * a₀ * σ (∑ k, R j k * v k)) = ∑ n ∈ T, a n * σ (∑ k, R n k * v k) := by
  have h : σ a₀ * ∑ n, R j n * v' n = ∑ k, (∑ n, R j n * M n k) * σ (v k) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_left_comm (σ a₀), tr, mul_assoc]
    exact Finset.sum_comm
  simp only [map_sum, map_mul, Finset.mul_sum _ _ (a _), ← mul_assoc (a _)]
  rw [Finset.sum_comm, mul_assoc y, mul_assoc (σ f), h]
  simp only [← Finset.sum_mul, ← e]
  simp only [Finset.mul_sum _ (fun k => _ * σ (v k))]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring
variable {p : ℕ} [Fact p.Prime] {Q : Type} {r : ℕ} {l : Q → ℂ_[p]} {x : Fin (r + 1) → Q}
theorem dotProduct_z3P_add_eq (g : Fin (r + 1) → ℂ_[p]⟦X⟧) (d : Q → ℂ_[p]⟦X⟧) : (fun k : Fin r => g k.succ) ⬝ᵥ freeClassCoordinates l x d + d (x 0) * (g ⬝ᵥ ((ex ∘ l - 1) ∘ x)) = (ex (l (x 0)) - 1) * (g ⬝ᵥ (d ∘ x)) := by
  simp only [dotProduct, Fin.sum_univ_succ, freeClassCoordinates, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, Pi.sub_apply, Pi.one_apply, mul_add, Finset.mul_sum]
  rw [add_left_comm, ← Finset.sum_add_distrib]
  exact congrArg₂ _ (by ring) (Finset.sum_congr rfl fun _ _ => by ring)
theorem z3P_mem_subring {L : Subring ℂ_[p]⟦X⟧} (r1 : ∀ u, ex (l u) - 1 ∈ L) {d : Q → ℂ_[p]⟦X⟧} (h : ∀ u, d u ∈ L) (j) : freeClassCoordinates l x d j ∈ L := sub_mem (mul_mem (r1 _) (h _)) (mul_mem (r1 _) (h _))
variable [Group Q] [TopologicalSpace Q] (U : dp_U p ⊤ x) (hl : NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l) {F : Fin r → Q → ℂ_[p]⟦X⟧} (hF : ∀ k, F k ∈ formalCocycleModule l ∧ F k ∘ x = Pi.single k.succ 1)
include U hl hF
theorem freeClassCoordinates_transport (σ : ℂ_[p]⟦X⟧ ≃+* ℂ_[p]⟦X⟧) (φ : Q → Q) (h : ∀ u, σ (ex (l (φ u))) = ex (l u)) {d} (o : d ∈ formalCocycleModule l) (n) :
    σ (ex (l (x 0)) - 1) * freeClassCoordinates l x (σ ∘ d ∘ φ) n = ∑ m, freeClassCoordinates l x (σ ∘ F m ∘ φ) n * σ (freeClassCoordinates l x d m) := by
  have k := fun i => congrArg σ (congrFun (z3_T U hl hF o) (φ (x i)))
  generalize freeClassCoordinates l x d = v at k ⊢
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Function.comp_apply, Pi.one_apply, map_sum, map_mul, map_sub, map_one, h] at k
  simp only [freeClassCoordinates, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply, sub_mul _ _ (σ (v _)), Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  simp only [mul_comm (σ (F _ _)), ← k, map_sub, map_one]
  ring
theorem exists_isActionMatrix_of_det_ne_zero (x0 : l (x 0) ≠ 0) {L : Subring ℂ_[p]⟦X⟧} (r1 : ∀ u, ex (l u) - 1 ∈ L) (fl : ∀ k u, F k u ∈ L) (R : (Q → ℂ_[p]⟦X⟧) →ₗ[ℂ_[p]⟦X⟧] Fin r → ℂ_[p]⟦X⟧) (P : Matrix (Fin r) (Fin r) ℂ_[p]⟦X⟧)
    (pl : ∀ j k, P j k ∈ L) (d0 : P.det ≠ 0) (e : ∀ d, (ex (l (x 0)) - 1) • R d = P *ᵥ freeClassCoordinates l x d) : IsCohomologyCoordinates l R ∧ ∀ κ, IsTrivialOnHoms p ⊤ κ → ∃ c ∈ L, ∃ N, IsActionMatrix l R κ c N ∧ ∀ j k, N j k ∈ L := by
  have a0 := z3_d x0
  refine ⟨⟨fun d o => ⟨fun z => ⟨_, a0, d (x 0), sub_eq_zero.1 ((z3_T U hl hF o).trans ?_)⟩, fun ⟨a, n, b, z⟩ => (smul_eq_zero.1 ((e d).trans ?_)).resolve_left a0⟩, F, fun k => (hF k).1, ?_⟩, fun κ t => ?_⟩
  · simp [Matrix.eq_zero_of_mulVec_eq_zero d0 ((e d).symm.trans (by rw [z, smul_zero]))]
  · have := congrArg (freeClassCoordinates l x) z
    rw [map_smul, map_smul, z3_P0, smul_zero] at this
    rw [(smul_eq_zero.1 this).resolve_left n, Matrix.mulVec_zero]
  · convert d0 using 2
    ext1 j k
    have f : ∀ i, F k (x i) = _ := congrFun (hF k).2
    refine mul_left_cancel₀ a0 ((congrFun (e (F k)) j).trans ?_)
    simp [freeClassCoordinates, Matrix.mulVec, dotProduct, f, Pi.single_apply, (Fin.succ_ne_zero _).symm, mul_comm]
  obtain ⟨P, rfl⟩ : ∃ P' : Matrix (Fin r) (Fin r) L, P = L.subtype.mapMatrix P' := ⟨fun j k => ⟨_, pl j k⟩, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin r) (Fin r) L, ∀ d, IsFormalCocycle l d → (ex (l (x 0)) - 1) • freeClassCoordinates l x (d ∘ κ.symm) = L.subtype.mapMatrix M *ᵥ freeClassCoordinates l x d :=
    ⟨fun n m => ⟨_, z3P_mem_subring r1 (d := F m ∘ κ.symm) (fun _ => fl _ _) n⟩, fun d o => funext (freeClassCoordinates_transport U hl hF (.refl _) κ.symm (fun u => congrArg ex ((t.2 l hl _ trivial).symm.trans (by simp))) o)⟩
  refine ⟨_, mul_mem (L.subtype.map_det P ▸ P.det.2) (r1 (x 0)), L.subtype.mapMatrix (P * M * P.adjugate), ⟨mul_ne_zero d0 a0, fun d o => smul_right_injective _ a0 ?_⟩, fun j k => ((P * M * P.adjugate) j k).2⟩
  beta_reduce
  rw [← Matrix.mulVec_smul, e, smul_comm, e, mul_smul, ← Matrix.mulVec_smul, hM d o, map_mul, map_mul, RingHom.map_adjugate, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc _ _ (L.subtype.mapMatrix P),
    Matrix.adjugate_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
end ProPGrothendieck.HyperbolicCurves
