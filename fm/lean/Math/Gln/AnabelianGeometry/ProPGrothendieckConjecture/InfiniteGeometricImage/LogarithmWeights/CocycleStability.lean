import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.PolynomialFunctionOperators

noncomputable section
namespace ProPGrothendieck.SO.P
open PowerSeries ProPGrothendieck.VirtuallySolubleAction ProPGrothendieck.IR Filter Topology
open ProPGrothendieck.HyperbolicCurves (lg lw)
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {Q : Type} [Group Q] {U : Subgroup Q} {E c c' : U → PolynomialPowerSeries ℂ_[p]⟦X⟧} {G K : Subgroup (MulAut Q)} {L : (Q → ℂ_[p]) → Q → ℂ_[p]}
theorem cf_planeCharacter (x : Q → ℂ_[p]) (a) (t : U →* ℂ_[p]) (y i n j) : cf i n j (PlaneCharacter x a t y) = t y / j.factorial * (x y ^ i / i.factorial * (a y ^ j).coeff n) := by
  simp only [cf, PlaneCharacter, coeff_mk, Polynomial.coeff_smul, Polynomial.coeff_C_mul, Polynomial.coeff_map, map_smul, coeff_mul_C, coeff_rescale, coeff_exp, smul_eq_mul]; simp [div_eq_mul_inv]
variable [TopologicalSpace Q]
theorem mem_of_ax_of_lw_approximation {T : Set (U → PolynomialPowerSeries ℂ_[p]⟦X⟧)} (cl : IsClosed T) (a : IsCoefficientwiseImage L c c') {g : MulAut Q → U → PolynomialPowerSeries ℂ_[p]⟦X⟧} (hg : ∀ k ∈ K, ActsOnCoefficients (lg k) c (g k))
    (h : ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ K) ∧ (∀ φ ∈ S, L φ = lw b φ) ∧ (b.sum fun k s => s • g k) ∈ T) : c' ∈ T := by
  choose b b1 b2 b3 using fun N => h ((Finset.range N ×ˢ Finset.range N ×ˢ Finset.range N).image fun x => xt x.1 x.2.1 x.2.2 c) fun φ m => by obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 m; exact (a ..).1
  refine cl.mem_of_tendsto (b := atTop) (tendsto_pi_nhds.2 fun y => tendsto_iff_tendsto_cf.2 fun i n j => tendsto_const_nhds.congr' ((eventually_gt_atTop (i + n + j)).mono fun N l => ?_)) (.of_forall b3)
  rw [← extendByZero_apply_coe₂, (a i n j).2, b2 N _ (Finset.mem_image.2 ⟨(i, n, j), by simp; omega, rfl⟩)]
  simp only [lw, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, polynomialPowerSeries_coeff_sum, polynomialPowerSeries_coeff_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun k m => congrArg _ (hg k (b1 N k m) i n j y).symm
variable [IsTopologicalGroup Q] (H : AdK p G)
include H
theorem tendsto_inv_pow_smul_sub_of_ac_lg {k} (m : k ∈ G) (q : ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (a : ActsOnCoefficients (lg k) c c') (y : U) (f : ℕ → U) (h : ∀ N, (f N).1 = (k ^ p ^ N) y) : Tendsto (fun N : ℕ => ((p : ℂ_[p]) ^ N)⁻¹ • (c (f N) - c y)) atTop (𝓝 (c' y)) :=
  tendsto_iff_tendsto_cf.2 fun i n j => by simp only [a i n j y, polynomialPowerSeries_coeff_smul, polynomialPowerSeries_coeff_sub, ← extendByZero_apply_coe₂, h]; exact ad_tend H m (q i n j) y
theorem cocycle_of_actsOnCoefficients_log {k} (s : k ∈ G) (h : ∀ (N : ℕ) (y : U), ∃ y' : U, y'.1 = (k ^ N) y ∧ E y' = E y) (m : c ∈ PlaneCocycles E) (q : ∀ i n j, IsPolynomialAlongLayer (xt i n j c)) (a : ActsOnCoefficients (lg k) c c') (y z) : c' (y * z) = c' y + E y * c' z := by
  choose f f1 f2 using fun N => h (p ^ N)
  refine tendsto_nhds_unique (tendsto_inv_pow_smul_sub_of_ac_lg H s q a _ (fun N => f N y * f N z) fun N => by simp [f1]) (((tendsto_inv_pow_smul_sub_of_ac_lg H s q a y _ (f1 · y)).add ((tendsto_inv_pow_smul_sub_of_ac_lg H s q a z _ (f1 · z)).const_mul (E y))).congr fun N => ?_)
  simp only [(mem_planeCocycles_iff.1 m).2, f2, Algebra.smul_def]; ring
theorem mem_Zq_of_lw_approximation (le : K ≤ G) (h : ∀ k ∈ K, ∀ y : U, ∃ y' : U, y'.1 = k y ∧ E y' = E y) (ea : ∀ k ∈ G, ∃ c', ActsOnCoefficients (lg k) c c') (lo : Lo U L) (m : c ∈ PlaneCocycles E) (a : IsCoefficientwiseImage L c c')
    (w : ∀ S : Finset (Q → ℂ_[p]), (∀ φ ∈ S, IsPolynomialAlongLayer φ) → ∃ b : MulAut Q →₀ ℂ_[p], (∀ k ∈ b.support, k ∈ K) ∧ ∀ φ ∈ S, L φ = lw b φ) : c' ∈ PlaneCocycles E := by
  choose! g hg using ea
  refine mem_planeCocycles_iff.2 ⟨continuous_iff_continuous_cf.2 fun i n j => ((lo _ (a i n j).1).1.1.comp continuous_subtype_val).congr fun y => (a.ac i n j y).symm, fun y z => ?_⟩
  have cl : IsClosed {f : U → PolynomialPowerSeries ℂ_[p]⟦X⟧ | f (y * z) = f y + E y * f z} := isClosed_eq (by fun_prop) (by fun_prop)
  refine mem_of_ax_of_lw_approximation cl a (fun k o => hg k (le o)) fun S s => (w S s).imp fun b o => ⟨o.1, o.2, ?_⟩
  simp only [Set.mem_ofPred_eq, Finsupp.sum, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k s => ?_
  rw [cocycle_of_actsOnCoefficients_log H (le (o.1 k s)) (fun N => h _ (pow_mem (o.1 k s) N)) m (fun i n j => (a i n j).1) (hg k (le (o.1 k s)))]
  simp only [Algebra.smul_def]; ring
end ProPGrothendieck.SO.P
