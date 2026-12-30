import Gln.ArtinConjecture.GaloisFields.Analysis.GaussianMoments.VanishingDerivatives
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.GaussianMoments.LoopEquations.ClassicalGroups

noncomputable section
open MeasureTheory Finset ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.GaussianLocalMoments

namespace ArtinSoluble.X.Mom
variable {B : Base}

def idx (p : B.P) : ℤ := if p.1.2.1 then -(deg p : ℤ) else deg p

theorem natAbs_idx (p : B.P) : (idx p).natAbs = deg p := by unfold idx; split_ifs <;> simp

open Classical in
theorem val_bar (p : B.P) : (bar p).1 = (p.1.1, if B.split p.1.1 then !p.1.2.1 else p.1.2.1, p.1.2.2) := by
  split_ifs with h
  exacts [congrArg Subtype.val (dif_pos h), congrArg Subtype.val (dif_neg h)]

open Classical in
theorem κ_idx {v} {p r : B.P} (hp : pl p = v) (hr : pl r = v) : κ (if B.split v then 0 else 1) (-idx p) (idx r) = if r = bar p then 1 else 0 := by
  have a := p.2
  have b := r.2
  have c := p.1.2.2.pos
  simp only [show r = bar p ↔ r.1 = (bar p).1 from Subtype.ext_iff, val_bar, κ, idx, deg, Prod.ext_iff, ← PNat.coe_inj, pl] at hp hr ⊢
  grind

theorem deriv_phi (W : TowerWithFamilies B) (i v) [IsProbabilityMeasure (W.hμ v)] [(W.hμ v).IsMulLeftInvariant] {b : B.P → ℂ} {F : Finset B.P}
    (hF : ∀ p, b p ≠ 0 → p ∈ F) {j : ℕ} (j0 : 0 < j) (le : j ≤ W.n) : iteratedDeriv j (phi W i v b) 0 = 0 := by
  classical
  obtain ⟨ζ, H, hζ⟩ : ∃ ζ, Stein (if B.split v then 0 else 1) W.n
      ((mean (W.hμ v)).1 ∘ₗ (MvPolynomial.aeval (tr (if B.split v then 0 else 1) ζ)).toLinearMap) ∧ ζ = if B.split v then W.ζ i v else 1 := by
    split_ifs with h
    exacts [⟨_, stein_specialUnitary _ h _, rfl⟩, ⟨_, stein_symplectic _ h, rfl⟩]
  have x (p : B.P) (e : pl p = v) (h) : W.x i p (associatedPoint W v h) = tr (if B.split v then 0 else 1) ζ (idx p) h / √(deg p) := by
    subst e
    refine congrArg (· / _) ?_
    by_cases t : p.1.2.1
    · have s : B.split (pl p) := p.2 t
      rw [idx, if_pos t, tr_neg]; simp [TowerWithFamilies.tracePowerAtPrime, mu, associatedPoint, s, t, tr_apply, tw_val, hζ]
    have o : ((deg p % 2 : ℤ) : ℂ) = if Odd (deg p) then 1 else 0 := by simp only [Nat.odd_iff]; split_ifs <;> norm_cast; omega
    by_cases s : B.split (pl p) <;> simp [idx, TowerWithFamilies.tracePowerAtPrime, mu, associatedPoint, s, t, tr_apply, tw_val, hζ, o]
  have off (z p) (h : p ∉ F.filter (pl · = v)) : loc v (zs b z) p = 0 :=
    ite_eq_right_iff.2 fun e => mul_eq_zero_of_left (by_contra fun n => h (mem_filter.2 ⟨hF p n, e⟩)) _
  have d0 (p : B.P) : deg p ≠ 0 := PNat.ne_zero _
  refine (congrArg (iteratedDeriv j · 0) (funext fun z => ?_)).trans (Stein.gauss H (by simp [mean_apply]) (F.filter (pl · = v)) (k := idx)
    (fun p e => d0 p (by rw [← natAbs_idx, e]; rfl)) (fun p z => loc v (zs b z) p / √(deg p)) (c := fun p => loc v b p / √(deg p))
    (fun p z => by simp only [loc, zs, natAbs_idx]; split_ifs <;> ring) (Q := fun z => pr (loc v (zs b z)) (loc v (zs b z))) (fun z => ?_) j0 le)
  · rw [mean_apply, ← integral_const_mul, phi]
    congr 1; ext h
    have e (f : C(grp W.n (B.split v), ℂ)) : NormedSpace.exp f h = Complex.exp (f h) :=
      Complex.exp_eq_exp_ℂ ▸ NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ h) (continuous_eval_const h) f
    rw [e, ← Complex.exp_add, neg_add_eq_sub, LocalGroupFactor, TowerWithFamilies.NormalizedExponentialFunction, tsum_eq_sum fun p n => mul_eq_zero_of_left (off z p n) _, ContinuousMap.sum_apply,
      sum_congr rfl]
    intro p m
    rw [x p (mem_filter.1 m).2, ContinuousMap.smul_apply, smul_eq_mul]; ring
  refine (tsum_eq_sum fun p n => mul_eq_zero_of_left (off z p n) _).trans (sum_congr rfl fun p m => ?_)
  replace m := (mem_filter.1 m).2
  rw [sum_eq_single (bar p) (fun r hr n => by simp [κ_idx m (mem_filter.1 hr).2, n]) fun n => by simp [off z _ n],
    κ_idx m (by rw [pl, val_bar]; exact m), if_pos rfl, natAbs_idx, show deg (bar p) = deg p by rw [deg, val_bar]; rfl,
    show (deg p : ℂ) = (√(deg p) : ℝ) ^ 2 by norm_cast; simp, Nat.cast_one]
  have : (√(deg p) : ℂ) ≠ 0 := by simpa using d0 p
  field_simp

theorem localMeanDerivativesVanish_holds : ArtinGalois.GaussianLocalMoments.LocalMeanDerivativesVanish := by
  intro k k' L K _ _ _ _ hS T Tw n gc D prob i v b F hF j j0 le
  refine @deriv_phi _ _ i v (prob v) ?_ b F hF j j0 le
  have inv (sp) (d : Decidable (∃ μ : Measure (grp n sp), IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant)) :
      (@dite (Measure (grp n sp)) _ d (·.choose) fun _ => 0).IsMulLeftInvariant := by
    split_ifs with h
    exacts [h.choose_spec.2, ⟨fun _ => Measure.map_zero _⟩]
  exact inv _ _

end ArtinSoluble.X.Mom
