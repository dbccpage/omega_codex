import Gln.ArtinConjecture.AllFields.EveryField.Operators.ConstantTermRatio.StepFunctions
import Gln.ArtinConjecture.AllFields.EveryField.Operators.Measure
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open Filter Topology Function
namespace ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
open ArtinAllFields.Cx (integ)
open ArtinAllFields.Cx.Lc
open ArtinAllFields.Kron (IsDist IsTest)
open IsLocalRing
open ArtinSoluble (PComplete IsFiniteZpModule)
open ArtinSoluble.L ArtinSoluble.L.Loc ArtinSoluble.L.Vec
open ArtinSoluble.C.Rec (Pole)
open scoped Weak
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {𝔈 : Curve p} {K : PField p} [FiniteDimensional ℚ_[p] K] (F : Model 𝔈 K) (s : Bool) {N a b : ℕ}
  [NeZero N] [NeZero a] [NeZero b] {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] {E : Edge p G} (S : Site K E) (Λ : Type) [CommRing Λ] [IsLocalRing Λ]
  [IsNoetherianRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ] [PComplete p Λ] [Algebra (Z2 p) Λ]

theorem unr_congr {B : Type} [Monoid B] {δ : Kˣ →* B} (u : ∀ z : Kˣ, ‖z.val‖ = 1 → δ z = 1) {x y : Kˣ} (e : ‖x.val‖ = ‖y.val‖) : δ x = δ y := by
  rw [← div_mul_cancel x y, map_mul, u _ (by simp [e]), one_mul]

theorem smooth_unr {B : Type} [Monoid B] {δ : Kˣ →* B} (u : ∀ z : Kˣ, ‖z.val‖ = 1 → δ z = 1) : IsLocallyConstant fun g : GL (Fin N) K => δ g.det :=
  (IsLocallyConstant.iff_exists_open _).2 fun g => ⟨_, (IsUltrametricDist.isOpen_sphere (0 : K) (norm_ne_zero_iff.2 g.det.ne_zero)).preimage
    Units.continuous_val.matrix_det, mem_sphere_zero_iff_norm.2 rfl, fun _ k => unr_congr u (mem_sphere_zero_iff_norm.1 k)⟩

variable {G' Λ' : Type} [CommGroup G'] [TopologicalSpace G'] [IsFiniteZpModule p G'] {E' : Edge p G'} (S' : Site K E') [CommRing Λ'] [IsLocalRing Λ'] [IsNoetherianRing Λ']
  [IsAdicComplete (maximalIdeal Λ') Λ'] [PComplete p Λ'] [Algebra (Z2 p) Λ'] {φ : G →ₜ* G'} (hφ : E.IsHom E' φ) (j : Λ →+* Λ') [IsLocalHom j]

theorem map_le : E.𝕀 Λ ≤ (E'.𝕀 Λ').comap (Edge.map hφ j) := Ideal.map_le_iff_le_comap.2 fun x hx => by
  rw [Ideal.mem_comap, Ideal.mem_comap, Edge.map_algebraMap]; exact Ideal.mem_map_of_mem _ (hφ.I_le j hx)

theorem exists_unr (hS : ∀ z : Kˣ, ‖(z : K)‖ = 1 → φ (S.π z) = S'.π z) (hj : ∀ z : Z2 p, j (algebraMap _ Λ z) = algebraMap _ Λ' z) :
    ∃ δ : Kˣ →* E'.𝔸 Λ', (∀ z, δ z = E'.univ Λ' (S'.π z / φ (S.π z))) ∧ (∀ z : Kˣ, ‖z.val‖ = 1 → δ z = 1) ∧ ∀ {N} [NeZero N] {f : GL (Fin N) K → E.𝔸 Λ}, IsCont (E.𝕀 Λ) f →
      ∀ α, Edge.map hφ j (mu F s S Λ f α) = mu F s S' Λ' (fun g => δ g.det * Edge.map hφ j (f g)) α := by
  obtain ⟨δ, q⟩ : ∃ δ : Kˣ →* E'.𝔸 Λ', ∀ z, δ z = E'.univ Λ' (S'.π z / φ (S.π z)) :=
    ⟨((Units.coeHom _).comp (E'.univ Λ')).comp (.mk' (fun z => S'.π z / φ (S.π z)) (by simp [mul_div_mul_comm])), fun _ => rfl⟩
  have u (z : Kˣ) (h : ‖z.val‖ = 1) : δ z = 1 := by rw [q, hS z h, div_self', map_one, Units.val_one]
  refine ⟨δ, q, u, fun {N} _ f c α => ?_⟩
  have d := (isMeas F s N S Λ).dist α
  have d' := (isMeas F s N S' Λ').dist α
  have dφ : IsDist .univ fun U => Edge.map hφ j (meas F s S Λ α U) := d.map (Edge.map hφ j).toAddMonoidHom
  have lc (e : ℕ) := (smooth_unr (N := N) u).comp (Ideal.Quotient.mk (E'.𝕀 Λ' ^ e))
  refine (map_adic d c _ (map_le Λ hφ j)).trans (adic_dens d' lc dφ (fun U t => ?_) (c.map _ (map_le Λ hφ j)))
  refine LocalMeasure.eq_of_pre RationalInterpolation.isClopen_cpt.2 RationalInterpolation.one_mem_cpt dφ (dist_dens d' lc) t fun g W _ w => ?_
  have (x : GL (Fin N) K) : δ x.det * (LocalMeasure.pre g 1 W).indicator 1 x = if x ∈ LocalMeasure.pre g 1 W then δ g.det⁻¹ else 0 := by
    split_ifs with k
    · rw [Set.indicator_of_mem k, Pi.one_apply, mul_one, ← mul_one (δ _⁻¹), ← u (g * x * 1).det (w.3 k).2, ← δ.map_mul]; simp
    · rw [Set.indicator_of_notMem k, mul_zero]
  simp only [this, adic_ite d' (LocalMeasure.test_pre w g 1)]
  have e (β) := meas_map F s S Λ S' hφ j hS hj (U := W) (fun _ m => hS _ (w.3 m).2) β
  have un (x : G) : Edge.map hφ j (E.univ Λ x) = E'.univ Λ' (φ x) := by simp
  have sm (a : Λ) (x : E.𝔸 Λ) : Edge.map hφ j (a • x) = j a • Edge.map hφ j x := by simp [CoefficientExtension₂.smul_eq]
  have := (LocalMeasure.hasSum_meas F s S Λ g 1 W α).map _ (Weak.continuous_map hφ j)
  simp only [comp_def, sm, hj, e, (Edge.map hφ j).map_mul, un] at this
  refine (Units.mul_right_inj _).1 ((this.unique (LocalMeasure.hasSum_meas F s S' Λ' g 1 W α)).trans ?_)
  rw [mul_comm _ (δ _), ← mul_assoc, q, ← Units.val_mul, ← (E'.univ Λ').map_mul, mul_one, map_inv S.π, map_inv S'.π, mul_div_cancel]

end ArtinAllFields.EF.Op.ConstantTermRatio.OneFunction
