import Gln.GaussianModel.Arakelov.Hodge.NeutralClass
import Gln.GaussianModel.Arakelov.Hodge.IdealPowerRegularity
import Gln.GaussianModel.Arakelov.Hodge.DifferentialForms.InducedMaps

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Hodge
open CategoryTheory MonoidalCategory CartesianMonoidalCategory GaussianVarieties GaussianVarieties.Weil GaussianFoundations.Laurent RamanujanBound ComplexConjugate Super Module
variable {F R : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] {γ : Germs F R} [Algebra Qbar ℂ] {V W : Obj} [V.HasMovingFactors] [W.HasMovingFactors]
open Filter Topology

theorem Arrow.vanishes (f g : Arrow V W) {Z : Set (AmbientAffineSpace V.S)} (e : ∀ φ, Smooth φ → ∀ x ∈ Z, φ (f.fn x) = φ (g.fn x)) {a} (m : a ∈ basic W.S) : Vanishes Z (f.pull a - g.pull a) := by
  obtain ⟨α, b : Basic α, rfl : res α = a⟩ := m
  have t {φ} (s : Smooth φ) : Smooth (φ ∘ f.fn - φ ∘ g.fn) := sub_mem (H := smooths _) (f.isMap.smooth_comp s) (g.isMap.smooth_comp s)
  induction b with
  | fn s => simpa [Arrow.pull, IsMap.pull_res] using Vanishes.fn (t s) fun x m => sub_eq_zero.2 (e _ s x m)
  | df s =>
    refine (congrArg _ ((res_congr fun x m => ?_).trans (map_sub res (Hodge.pull f.fn _) (Hodge.pull g.fn _)))).mp (Vanishes.df (t s) fun x m => sub_eq_zero.2 (e _ s x m))
    have d (f : Arrow V W) := (s.smooth (f.isMap.maps x m).1).diff.hasFDerivAt.comp x (f.isMap.diff x).hasFDerivAt
    simp [((d f).sub (d g)).fderiv, Hodge.pull_apply]
  | add _ _ a b => simpa only [map_add, add_sub_add_comm] using a.add b
  | mul u v a b => simpa [mul_sub, sub_mul] using (a.right (b := f.pull _) (f.isMap.pull_basic v.mem)).add (b.left (a := g.pull _) (g.isMap.pull_basic u.mem))

theorem Arrow.agree {U : Obj} (f g : Arrow V W) (i : U ⟶ V) (e : i ≫ f.hom = i ≫ g.hom) {φ} (s : Smooth φ) {x} (m : x ∈ locus V.S)
    (z : ∀ p, V.e.reduce p ∈ i.map.imageIdeal → p.aeval x = 0) : φ (f.fn x) = φ (g.fn x) := by
  have minor (k a b) : f.fn x ⟨k, a⟩ * g.fn x ⟨k, b⟩ = f.fn x ⟨k, b⟩ * g.fn x ⟨k, a⟩ := by
    choose p _ hp vp using f.lifts
    choose q _ hq vq using g.lifts
    have deg (a b) := SetLike.mul_mem_graded (f.hom.map.map_mem ((W.e.system k).mem a)) (g.hom.map.map_mem ((W.e.system k).mem b))
    have same (y) : i.map.ring (f.hom.map.ring y) = i.map.ring (g.hom.map.ring y) := congr(($e).map.ring y)
    simpa [vp, vq, sub_eq_zero] using z (p ⟨k, a⟩ * q ⟨k, b⟩ - p ⟨k, b⟩ * q ⟨k, a⟩) (by
      simp only [map_sub, map_mul, hp, hq]; exact (i.map.mem_imageIdeal (sub_mem (deg a b) (deg b a))).2 (by simp [same, mul_comm]))
  choose a p using (f.isMap.maps x m).1.1
  choose b q using (g.isMap.maps x m).1.1
  refine (s.2 (t := fun k => g.fn x ⟨k, a k⟩ / f.fn x ⟨k, a k⟩) (fun k => div_ne_zero (right_ne_zero_of_mul (minor .. ▸ mul_ne_zero (p k) (q k))) (p k)) _).symm.trans (congrArg φ (funext fun j => ?_))
  rw [torus_apply, div_mul_eq_mul_div, div_eq_iff (p _)]; linear_combination minor j.1 j.2 (a j.1)

variable [IsHard (lin F)] [AlgClosed F] [γ.HasModels] (C : Currents γ) [o : C.Supports]

theorem Currents.graph (f : Arrow V W) {a} (h : a ∈ cycles W.S 0) :
    H.pull (lift (𝟙 V) f.hom) (C.cls _ (((Arrow.fst V W).comp f).pull a - (Arrow.snd V W).pull a)) = 0 := by
  have m := sub_mem (((Arrow.fst V W).comp f).pull_cycles h) ((Arrow.snd V W).pull_cycles h)
  have v := ((Arrow.fst V W).comp f).vanishes (.snd V W) (Z := {x ∈ locus _ | ∀ p, (V ⊗ W).e.reduce p ∈ (lift (𝟙 V) f.hom).map.imageIdeal → p.aeval x = 0})
    (fun _ s _ m => Arrow.agree _ _ _ (by simp) s m.1 m.2) (closed_basic h.1)
  generalize _ - (Arrow.snd V W).pull a = b at *
  suffices toH γ (Λ.push (lift (𝟙 V) f.hom).map 1) * C.cls _ b = 0 from H.eq_zero fun y => by
    have k := chi_push_mul γ (lift (𝟙 V) f.hom) 1 (H.pull (fst ..) y * C.cls _ b)
    rwa [(commute_toH ..).left_comm, this, mul_zero, map_zero, map_one, one_mul, map_mul, H.pull_pull, lift_fst, H.pull_id, eq_comm] at k
  refine ext_even (by rw [map_mul, par_toH, C.par_cls]) (map_zero _) fun x => ?_
  let ℓ : Λ (V ⊗ W).var γ →ₗ[ℝ] ℂ := (H.chi ∘ₗ .mulRight ℂ (C.cls _ b)).restrictScalars ℝ ∘ₗ (toH γ).toLinearMap
  rw [← mul_assoc, ← map_mul, mul_zero, map_zero]
  refine LinearMap.congr_fun (LinearMap.ext_on (span_thick γ f.hom) (f := ℓ ∘ₗ .mulRight ℝ _) (g := 0) ?_) x
  rintro _ ⟨B, a₀, ⟨r, thick⟩, rfl⟩
  obtain ⟨grid, high, bound⟩ := o.out (V ⊗ W) (lift (𝟙 V) f.hom).map.imageIdeal (a₀ + 1)
  obtain ⟨p, cont, top, eq⟩ := power_eq γ (lift (𝟙 V) f.hom) (V.dim_tensor W).symm
  let g (y : Λ (V ⊗ W).var γ) : ℝ := ∑ k ∈ grid, Λ.chi (Λ.line _ γ (fun _ => k) * (γ.cl _ B * y))
  have key (ε) (pos : 0 < ε) : ‖ℓ (γ.cl _ B * p 0)‖ ≤ ε * g (p 0) := by
    refine le_of_tendsto_of_tendsto (b := 𝓝[>] 0) ((ℓ.continuous_of_finiteDimensional.comp (continuous_const.mul cont)).norm.continuousWithinAt)
      (show Continuous fun δ => ε * g (p δ) by fun_prop).continuousWithinAt ?_
    filter_upwards [bound b m.1 m.2 v ε pos, Ioc_mem_nhdsGT one_pos] with δ bound l
    obtain ⟨t, le, s, cl⟩ := thick δ l
    have := bound B _ _ (fun _ m => eventually_le_mark f.hom (le m)) (r.mono le_self_add) (s.mono le_self_add) (C.has_cls _)
    rw [Finset.sum_congr rfl fun k m => by rw [dim_regular γ r (high k m), dim_regular γ s (high k m)], cl, eq δ l.1] at this
    change ‖ℓ _‖ ≤ _ at this
    exact le_of_mul_le_mul_left (by simpa [g, mul_sub, abs_of_pos l.1, ← Finset.mul_sum, mul_left_comm ε] using this) (pow_pos l.1 W.dim)
  have := norm_le_zero_iff.1 ((ge_of_tendsto (x := 𝓝[>] 0) (continuous_mul_const (g (p 0))).continuousWithinAt (eventually_mem_nhdsWithin.mono key)).trans (zero_mul _).le)
  simp [← top, this]

end Arakelov.Hodge
