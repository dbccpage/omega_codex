import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ProjectorExtension.KoszulRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.ChainComplexLemmas.Basic

namespace AbsoluteGrothendieck.WeightTowerSplitting.Ext
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.DeterminantFactorization AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas MvPowerSeries Matrix
open AbsoluteGrothendieck.L0 (dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : ChainFormData p}

local notation "LA" => padicIntMvPowerSeries p A.h

theorem ex_d_rho (hA : A.Ok) : A.d A.ρ = 0 := hA.2.2.2.2.2.2 _ hA.2.2.2.2.2.1

theorem ex_nil_cancel (hA : A.Ok) (h3 : 3 ≤ A.h) {a e : LA} (ha : a ≠ 0) {u : A.P} (hu : a • u = e • A.ρ) :
    A.Nil u := by
  apply (ex_Kos p A hA h3).2.1
  intro i j
  apply mul_left_cancel₀ ha
  have hi := congrFun hu i
  have hj := congrFun hu j
  simp only [Pi.smul_apply, smul_eq_mul] at hi hj
  linear_combination A.ρ i * hj - A.ρ j * hi

theorem exists_projector_extension_to_chains (hA : A.Ok) (h4 : 4 ≤ A.h) (hrk : Module.finrank (padicIntMvPowerSeries p A.h) A.rad = 1) {c : ℕ}
    (hCharacterProjectionTrace : ∀ y, A.d y = 0 → ∃ z, ex_Rel A c y z) :
    ∃ (Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (μ : LA), (∀ y, A.d (Φ y) = μ * A.d y) ∧
      ∀ y, A.d y = 0 → ex_Rel A c y (Φ y) := by
  have h3 : 3 ≤ A.h := by omega
  obtain ⟨g, L, hdg, hL, m, hm⟩ := exists_maps_with_koszul_relations hA h4 hrk hCharacterProjectionTrace
  obtain ⟨r0, hr0⟩ := ex_rho_ne hA (by omega)
  let L' : Fin A.h → A.P →ₗ[padicIntMvPowerSeries p A.h] A.P := fun k => L k - (chainBoundaryLinearMap A).smulRight (m k)
  have hL' : ∀ k y, L' k y = L k y - A.d y • m k := fun k y => rfl
  have key : ∀ y : A.P, ∃ (t : A.P) (s : Fin A.h → LA), ∀ k r, L' k y r = X k * t r + s k * A.ρ r := by
    intro y
    refine koszul_exact_degree_one_mod_vector A.ρ hr0 (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
      (by simp) (by simp) (by simp) (fun k => L' k y) (fun k l => ?_)
    obtain ⟨e, he⟩ := hm l k y
    exact ⟨e, fun r => congrFun he r⟩
  choose T S hTS using fun r => key (Pi.single r (1 : LA))
  have hΦ : ∀ k y, ∃ e : LA, L' k y = (X k : LA) • ex_lin A T y + e • A.ρ := by
    intro k y
    refine ⟨∑ r, y r * S r k, ?_⟩
    rw [ex_map_decomp (L' k) y, ex_lin_apply]
    funext i
    simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hTS, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hd : ∀ k y, X k * A.d (ex_lin A T y) = -(A.d y * A.d (m k)) := by
    intro k y
    obtain ⟨e, he⟩ := hΦ k y
    have h1 := congrArg A.d he
    rw [hL', ex_d_sub, ex_d_add, ex_d_smul, ex_d_smul, ex_d_smul, ex_d_rho hA, d_eq_zero_of_mem_saturationOfJ hA (hL k y).1] at h1
    linear_combination -h1
  let o : Fin A.h := ⟨0, by omega⟩
  obtain ⟨ν, hν⟩ := koszul_exact_degree_one (fun r : Fin A.h => (X r : LA)) (a := o) (b := ⟨1, by omega⟩) (by simp [o]) exists_sum_mul_X_eq_X
    (fun k => A.d (m k)) (fun i j => by
      apply mul_left_cancel₀ (ex_X_ne (K := ℤ_[p]) o)
      have h1 := hd i (g o)
      have h2 := hd j (g o)
      rw [hdg] at h1 h2
      linear_combination (X i) * h2 - (X j) * h1)
  refine ⟨ex_lin A T, -ν, fun y => ?_, fun y hy => ?_⟩
  · apply mul_left_cancel₀ (ex_X_ne (K := ℤ_[p]) o)
    have h1 := hd o y
    have h2 : A.d (m o) = ν * X o := congrFun hν o
    rw [h2] at h1
    linear_combination h1
  · obtain ⟨z, hz⟩ := hCharacterProjectionTrace y hy
    obtain ⟨e, he⟩ := hΦ o y
    have h1 := hL o y
    rw [hL', hy, zero_smul, sub_zero] at he
    rw [hy, zero_smul, sub_zero] at h1
    obtain ⟨e', he'⟩ := sub_eq_smul_rho_of_rel hA h3 hrk h1 (ex_Rel_smul (X o) hz)
    obtain ⟨f, hf⟩ := ex_nil_cancel hA h3 (ex_X_ne (K := ℤ_[p]) o) (u := ex_lin A T y - z) (e := e' - e) (by
      rw [smul_sub, sub_smul, ← he', he]; abel)
    have : ex_lin A T y = z + f • A.ρ := by rw [← hf]; abel
    rw [this]
    exact ex_Rel_add_rho hA f hz

theorem ex_d_const (t : A.P) : constantCoeff (A.d t) = 0 := by
  simp only [ChainFormData.d, dZ, map_sum, map_mul, map_sub, map_one]
  exact Finset.sum_eq_zero fun r _ => by
    rw [ap_th_grp, ((w64_GR p A.h).2.2.1 (A.δ r)).1, sub_self, mul_zero]

theorem ex_d_onto (hA : A.Ok) {ν : LA} (hν : constantCoeff ν = 0) : ∃ t : A.P, A.d t = ν := by
  have h1 := ex_mem_span_X ν hν
  have h2 : ν ∈ Ideal.span (Set.range fun r => th p (A.δ r) - 1) :=
    Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact ex_X_mem A.δ hA.1 k) h1
  exact Ideal.mem_span_range_iff_exists_fun.1 h2

theorem ex_mu (hA : A.Ok) (h3 : 3 ≤ A.h) (Ψ : A.P →ₗ[padicIntMvPowerSeries p A.h] A.P) (ν : LA)
    (hd : ∀ y, A.d (Ψ y) = ν * A.d y) (hN : ∀ y, A.d y = 0 → A.Nil (Ψ y)) : constantCoeff ν = 0 := by
  choose g hg using fun k : Fin A.h => ex_d_onto hA (ν := X k) (by simp)
  obtain ⟨r0, hr0⟩ := ex_rho_ne hA (by omega)
  obtain ⟨t, s, hts⟩ := koszul_exact_degree_one_mod_vector A.ρ hr0 (a := ⟨0, by omega⟩) (b := ⟨1, by omega⟩) (c := ⟨2, by omega⟩)
    (by simp) (by simp) (by simp) (fun k => Ψ (g k)) (fun k l => by
      obtain ⟨e, he⟩ := hN ((X k : LA) • g l - (X l : LA) • g k) (by
        rw [ex_d_sub, ex_d_smul, ex_d_smul, hg, hg]; ring)
      rw [map_sub, map_smul, map_smul] at he
      exact ⟨e, fun r => congrFun he r⟩)
  let o : Fin A.h := ⟨0, by omega⟩
  have h1 : Ψ (g o) = (X o : LA) • (show A.P from t) + s o • A.ρ := funext (hts o)
  have h2 := hd (g o)
  rw [h1, ex_d_add, ex_d_smul, ex_d_smul, ex_d_rho hA, hg] at h2
  have h3 : ν = A.d t := by
    apply mul_left_cancel₀ (ex_X_ne (K := ℤ_[p]) o)
    linear_combination -h2
  rw [h3, ex_d_const]

end
end AbsoluteGrothendieck.WeightTowerSplitting.Ext
