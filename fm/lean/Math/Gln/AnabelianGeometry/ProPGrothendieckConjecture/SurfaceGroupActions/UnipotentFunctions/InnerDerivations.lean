import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.UnipotentFunctions.FreeProPEvaluation
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.Derivations.InnerDerivations

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix Filter
variable {p : ℕ} [Fact p.Prime] {X : Fr p} {O : Subgroup X.Q} {σ n : Type}
theorem kf_df {c} {f : X.F} (h : IsKilledByIteratedDifferences O (c + 1) f) {x} (m : x ∈ O) : IsKilledByIteratedDifferences O c ((fun y => f (x * y)) - f) :=
  ⟨(h.1.comp (continuous_const_mul x)).sub h.1, fun l u v => iteratedDifference_concat_eq_sub l x f ▸ h.2 _ (by simp [u]) fun z w => (List.mem_append.1 w).elim (v z) fun e => List.mem_singleton.1 e ▸ m⟩
theorem degreeBelow_mul_of_add_eq (k) : ∀ c d (f h : X.F), c + d = k → IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O d h → IsKilledByIteratedDifferences O k (f * h) := by
  induction k with
  | zero => intro c d f h e a b; obtain rfl : c = 0 := by omega
            rw [show f = 0 from a.2 [] rfl (by simp), zero_mul]; exact (evP O 0).zero_mem
  | succ k i =>
    rintro (_ | c) (_ | d) f h e a b
    any_goals rw [show f = 0 from a.2 [] rfl (by simp), zero_mul]; exact (evP O _).zero_mem
    · rw [show h = 0 from b.2 [] rfl (by simp), mul_zero]; exact (evP O _).zero_mem
    refine ⟨a.1.mul b.1, fun l u v => ?_⟩
    obtain rfl | ⟨l, x, rfl⟩ := l.eq_nil_or_concat'
    · simp at u
    have m := v x (by simp)
    rw [iteratedDifference_concat_eq_sub, show (fun y => (f * h) (x * y)) - f * h = ((fun y => f (x * y)) - f) * ((fun y => h (x * y)) - h + h) + f * ((fun y => h (x * y)) - h) from funext fun y => by simp; ring]
    exact ((evP O k).add_mem (i c (d + 1) _ _ (by omega) (kf_df a m) ((evP O _).add_mem (unipotent_mono (kf_df b m) le_rfl d.le_succ) b)) (i (c + 1) d _ _ (by omega) a (kf_df b m))).2 l
      (by simpa using u) fun z w => v z (by simp [w])
variable (O) in
def kfS : Submodule ℂ_[p] X.F where
  carrier := {f | ∃ c, IsKilledByIteratedDifferences O c f}
  zero_mem' := ⟨0, (evP O 0).zero_mem⟩
  add_mem' := fun ⟨c, a⟩ ⟨d, b⟩ => ⟨c + d, (evP O _).add_mem (unipotent_mono a le_rfl (by omega)) (unipotent_mono b le_rfl (by omega))⟩
  smul_mem' r _ := fun ⟨c, a⟩ => ⟨c, (evP O c).smul_mem r a⟩
theorem kf_cm {κ : Type} [Finite κ] {u : κ → X.F} (h : ∀ k, u k ∈ kfS O) : ∀ᶠ c in atTop, ∀ k, IsKilledByIteratedDifferences O c (u k) :=
  eventually_all.2 fun k => let ⟨c, a⟩ := h k; (eventually_ge_atTop c).mono fun _ b => unipotent_mono a le_rfl b
variable [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
theorem matrix_mul_mem_and_coeffwise_leibniz {T : X.F →ₗ[ℂ_[p]] X.F} (h : ∀ c f g, IsKilledByIteratedDifferences O c f → IsKilledByIteratedDifferences O c g → T (f * g) = T f * g + f * T g) {U V : X.Q → Matrix n n (PS p σ)}
    (a : U ∈ evM X σ n (kfS O)) (b : V ∈ evM X σ n (kfS O)) : U * V ∈ evM X σ n (kfS O) ∧ cw T (U * V) = cw T U * V + U * cw T V := by
  classical
  have e : ∀ k l I, (fun q => (U * V) q k l I) = ∑ j : n × Finset.HasAntidiagonal.antidiagonal I, (fun q => U q k j.1 j.2.1.1) * fun q => V q j.1 l j.2.1.2 := fun k l I =>
    funext fun q => (kf_co _ _ I).trans (by rw [Finset.sum_apply]; rfl)
  refine ⟨fun k l I => e k l I ▸ Submodule.sum_mem _ fun j _ => let ⟨c, s⟩ := a k j.1 j.2.1.1; let ⟨d, t⟩ := b j.1 l j.2.1.2; ⟨_, degreeBelow_mul_of_add_eq _ c d _ _ rfl s t⟩,
    funext fun q => Matrix.ext fun k l => funext fun I => ?_⟩
  refine .trans ?_ ((congrArg₂ (· + ·) (kf_co _ _ I) (kf_co _ _ I)).trans Finset.sum_add_distrib.symm).symm
  show T (fun q => (U * V) q k l I) q = _
  rw [e, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨c, s⟩ := a k j.1 j.2.1.1
  obtain ⟨d, t⟩ := b j.1 l j.2.1.2
  exact congrFun (h (c + d) _ _ (unipotent_mono s le_rfl (by omega)) (unipotent_mono t le_rfl (by omega))) q
theorem kf_in {ρ : X.Q →* Matrix n n (PS p σ)} (f : IsIntegralFamily₂ ρ) (Z) : (IsFamilyDerivation ρ fun q => Z * ρ q - ρ q * Z) ∧ IsInnerUpToScalar₂ ρ fun q => Z * ρ q - ρ q * Z := by
  refine ⟨⟨fun k l I => ?_, fun x y => by simp only [map_mul]; noncomm_ring⟩, 1, Z, one_ne_zero, fun _ => one_smul _ _⟩
  classical
  refine .congr ?_ fun q => (congrArg₂ (· - ·) (kf_co _ _ I) (kf_co _ _ I)).symm
  exact (continuous_finsetSum _ fun _ _ => (f _ _ _).1.const_mul _).sub (continuous_finsetSum _ fun _ _ => (f _ _ _).1.mul_const _)
end ProPGrothendieck.SurfaceGroupOuterActions.K
