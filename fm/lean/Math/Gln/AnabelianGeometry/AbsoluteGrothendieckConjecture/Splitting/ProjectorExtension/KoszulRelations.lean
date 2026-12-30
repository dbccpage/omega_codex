import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.Saturation

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

def chainBoundaryLinearMap (A : ChainFormData p) : A.P →ₗ[padicIntMvPowerSeries p A.h] padicIntMvPowerSeries p A.h where
  toFun := A.d
  map_add' := ex_d_add A
  map_smul' := fun a y => ex_d_smul A a y

def ex_lin (A : ChainFormData p) (t : Fin A.R → A.P) : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P where
  toFun := fun y => ∑ r, y r • t r
  map_add' := by intro y z; simp [add_smul, Finset.sum_add_distrib]
  map_smul' := by intro a y; simp [Finset.smul_sum, mul_smul]

theorem ex_lin_apply (t : Fin A.R → A.P) (y : A.P) : ex_lin A t y = ∑ r, y r • t r := rfl

theorem ex_decomp (y : A.P) : y = ∑ r, y r • (Pi.single r (1 : LA) : A.P) := by
  funext i; simp [Finset.sum_apply, Pi.single_apply]

theorem ex_map_decomp (F : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (y : A.P) :
    F y = ∑ r, y r • F (Pi.single r (1 : LA)) := by
  conv_lhs => rw [ex_decomp y]
  simp [map_sum, map_smul]

theorem exists_maps_with_koszul_relations (hA : A.Ok) (h4 : 4 ≤ A.h) (hrk : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {c : ℕ}
    (hCharacterProjectionTrace : ∀ y, A.d y = 0 → ∃ z, ex_Rel A c y z) :
    ∃ (g : Fin A.h → A.P) (L : Fin A.h → A.P →ₗ[padicIntMvPowerSeries p A.h] A.P), (∀ k, A.d (g k) = X k) ∧
      (∀ k y, ex_Rel A c ((X k : LA) • y - A.d y • g k) (L k y)) ∧
      ∃ m : Fin A.h → A.P, ∀ k l y, ∃ e : LA,
        (X l : LA) • (L k y - A.d y • m k) - (X k : LA) • (L l y - A.d y • m l) = e • A.ρ := by
  have h3 : 3 ≤ A.h := by omega
  choose g hg using fun k => Ideal.mem_span_range_iff_exists_fun.1 (ex_X_mem A.δ hA.1 k)
  have hdg : ∀ k, A.d (g k) = X k := fun k => hg k
  let π : Fin A.h → A.P →ₗ[padicIntMvPowerSeries p A.h] A.P := fun k => (X k : LA) • LinearMap.id - (chainBoundaryLinearMap A).smulRight (g k)
  have hπ : ∀ k y, π k y = (X k : LA) • y - A.d y • g k := fun k y => rfl
  have hπd : ∀ k y, A.d (π k y) = 0 := by
    intro k y; rw [hπ, ex_d_sub, ex_d_smul, ex_d_smul, hdg]; ring
  choose zz hzz using fun k r => hCharacterProjectionTrace _ (hπd k (Pi.single r (1 : LA)))
  let L : Fin A.h → A.P →ₗ[padicIntMvPowerSeries p A.h] A.P := fun k => ex_lin A (zz k)
  have hL : ∀ k y, ex_Rel A c (π k y) (L k y) := by
    intro k y
    rw [ex_map_decomp (π k) y]
    exact ex_Rel_sum _ _ _ _ (hzz k)
  refine ⟨g, L, hdg, fun k y => (hπ k y) ▸ hL k y, ?_⟩
  let κ : Fin A.h → Fin A.h → A.P := fun k l => (X l : LA) • g k - (X k : LA) • g l
  have hκd : ∀ k l, A.d (κ k l) = 0 := by
    intro k l; simp only [κ]; rw [ex_d_sub, ex_d_smul, ex_d_smul, hdg, hdg]; ring
  choose nn hnn using fun k l => hCharacterProjectionTrace _ (hκd k l)
  have hcomp : ∀ k l y, ∃ e : LA, (X l : LA) • L k y - (X k : LA) • L l y + A.d y • nn k l = e • A.ρ := by
    intro k l y
    have h1 := ex_Rel_sub (ex_Rel_smul (X l) (hL k y)) (ex_Rel_smul (X k) (hL l y))
    have h2 := ex_Rel_smul (-(A.d y)) (hnn k l)
    have e1 : (X l : LA) • π k y - (X k : LA) • π l y = -(A.d y) • κ k l := by
      funext r
      simp only [hπ, κ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e1] at h1
    obtain ⟨e, he⟩ := sub_eq_smul_rho_of_rel hA h3 hrk h1 h2
    exact ⟨e, by rw [← he]; simp [neg_smul, sub_neg_eq_add]⟩
  have hcoc : ∀ j k l, ∃ e : LA, ∀ r,
      X j * nn k l r - X k * nn j l r + X l * nn j k r = e * A.ρ r := by
    intro j k l
    have h1 := ex_Rel_sub (ex_Rel_sub (ex_Rel_smul (X j) (hnn k l)) (ex_Rel_smul (X k) (hnn j l)))
      (ex_Rel_smul (-(X l)) (hnn j k))
    have e0 : (X j : LA) • κ k l - (X k : LA) • κ j l - (-(X l : LA)) • κ j k = 0 := by
      funext r
      simp only [κ, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
      ring
    rw [e0] at h1
    obtain ⟨e, he⟩ := sub_eq_smul_rho_of_rel hA h3 hrk h1 (rel_zero_of_mem_orthogonalOfJ (zero_mem _) c)
    refine ⟨e, fun r => ?_⟩
    have := congrFun he r
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul, sub_neg_eq_add, Pi.zero_apply,
      sub_zero] at this
    linear_combination this
  obtain ⟨r0, hr0⟩ := ex_rho_ne hA (by omega)
  obtain ⟨m, s, hms⟩ := koszul_exact_degree_two_mod_vector A.ρ hr0 (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
    (d := ⟨3, by omega⟩) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) nn hcoc
  refine ⟨m, fun k l y => ?_⟩
  obtain ⟨e, he⟩ := hcomp k l y
  refine ⟨e - A.d y * s k l, ?_⟩
  funext r
  have h1 := congrFun he r
  have h2 := hms k l r
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  linear_combination h1 - A.d y * h2

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
