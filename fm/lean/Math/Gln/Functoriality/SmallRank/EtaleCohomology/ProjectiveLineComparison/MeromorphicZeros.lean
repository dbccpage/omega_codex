import Mathlib
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.GluingRectangles
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.Statements
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.SphereCharts
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.InverseLimits
import Gln.Functoriality.SmallRank.EtaleCohomology.ProjectiveLineComparison.PlacesCompact
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace MeromorphicZerosFinite
theorem ev_ne_open {f : ℂ → ℂ} {x : ℂ} (h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝[≠] y, f z ≠ 0 := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h.eventually_nhds] with y hy
  by_cases hyx : y = x
  · subst hyx; exact eventually_nhdsWithin_iff.2 hy
  · apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hy, isOpen_ne.mem_nhds hyx] with z hz hzx using hz hzx
theorem ev_eq_open {f : ℂ → ℂ} {x : ℂ} (h : ∀ᶠ z in 𝓝[≠] x, f z = 0) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝[≠] y, f z = 0 := by
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h.eventually_nhds] with y hy
  by_cases hyx : y = x
  · subst hyx; exact eventually_nhdsWithin_iff.2 hy
  · apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [hy, isOpen_ne.mem_nhds hyx] with z hz hzx using hz hzx
theorem ev_ne_all {f : ℂ → ℂ} (hf : ∀ x, MeromorphicAt f x) {x0 : ℂ} (hx0 : ∀ᶠ z in 𝓝 x0, f z ≠ 0) :
    ∀ x, ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
  set Ω := {x | ∀ᶠ z in 𝓝[≠] x, f z = 0} with hΩ
  have ho : IsOpen Ω := isOpen_iff_eventually.2 fun x hx => ev_eq_open hx
  have hc : IsClosed Ω := by
    rw [← isOpen_compl_iff]
    refine isOpen_iff_eventually.2 fun x hx => ?_
    have hx' : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := (hf x).eventually_eq_zero_or_eventually_ne_zero.resolve_left hx
    filter_upwards [ev_ne_open hx'] with y hy hy'
    exact (hy.and hy').exists.elim fun z hz => hz.1 hz.2
  have h0 : x0 ∉ Ω := fun h => ((eventually_nhdsWithin_of_eventually_nhds hx0).and h).exists.elim fun z hz => hz.1 hz.2
  have he : Ω = ∅ := by
    rcases isClopen_iff.1 ⟨hc, ho⟩ with h | h
    · exact h
    · exact absurd (h ▸ Set.mem_univ x0) h0
  intro x
  have : x ∉ Ω := he ▸ Set.notMem_empty x
  exact (hf x).eventually_eq_zero_or_eventually_ne_zero.resolve_left this
theorem zeros_finite {f : ℂ → ℂ} (hf : ∀ x, MeromorphicAt f x) {x0 : ℂ} (hx0 : ∀ᶠ z in 𝓝 x0, f z ≠ 0)
    {S : Set ℂ} (hS : Bornology.IsBounded S) : {z | z ∈ S ∧ f z = 0}.Finite := by
  by_contra hinf
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf hS.isCompact_closure
    (fun z hz => subset_closure hz.1)
  rw [accPt_iff_frequently_nhdsNE] at hx
  exact (hx.and_eventually (ev_ne_all hf hx0 x)).exists.elim fun z hz => hz.2 hz.1.2
end MeromorphicZerosFinite
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace MeromorphicMatrixAlgebra
variable {N : ℕ} {x : ℂ}
theorem analyticAt_matrix_mul {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun z => B z i j) x) (i j : Fin N) : AnalyticAt ℂ (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hA i k).fun_mul (hB k j)
theorem analyticAt_matrix_det₂ {A : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x) :
    AnalyticAt ℂ (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun k _ => hA _ _)
theorem analyticAt_matrix_inv {A : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j, AnalyticAt ℂ (fun z => A z i j) x)
    (hd : (A x).det ≠ 0) (i j : Fin N) : AnalyticAt ℂ (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((analyticAt_matrix_det₂ hA).inv hd).fun_mul (analyticAt_matrix_det₂ fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, if_true]; exact analyticAt_const
  · simp only [h, if_false]; exact hA k l
theorem meromorphicAt_matrix_mul {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j, MeromorphicAt (fun z => A z i j) x)
    (hB : ∀ i j, MeromorphicAt (fun z => B z i j) x) (i j : Fin N) : MeromorphicAt (fun z => (A z * B z) i j) x := by
  simp only [Matrix.mul_apply]
  exact MeromorphicAt.fun_sum fun k _ => (hA i k).mul (hB k j)
theorem meromorphicAt_matrix_det {A : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j, MeromorphicAt (fun z => A z i j) x) :
    MeromorphicAt (fun z => (A z).det) x := by
  simp only [Matrix.det_apply']
  exact MeromorphicAt.fun_sum fun σ _ => (MeromorphicAt.const _ _).mul (MeromorphicAt.fun_prod fun k _ => hA _ _)
theorem meromorphicAt_matrix_inv {A : ℂ → Matrix (Fin N) (Fin N) ℂ} (hA : ∀ i j, MeromorphicAt (fun z => A z i j) x)
    (i j : Fin N) : MeromorphicAt (fun z => (A z)⁻¹ i j) x := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  refine ((meromorphicAt_matrix_det hA).inv).mul (meromorphicAt_matrix_det fun k l => ?_)
  simp only [Matrix.updateRow_apply]
  by_cases h : k = j
  · simp only [h, if_true]; exact MeromorphicAt.const _ _
  · simp only [h, if_false]; exact hA k l
end MeromorphicMatrixAlgebra
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace TransitionMatrixAnalytic
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {R : Finset ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
def auxChoiceValue (hcov : ∀ c : ℂ, ∃ a, c ∈ U a) (z : ℂ) : ι := Classical.choose (hcov z)
theorem mem_cover_chz (hcov : ∀ c : ℂ, ∃ a, c ∈ U a) (z : ℂ) : z ∈ U (auxChoiceValue hcov z) := Classical.choose_spec (hcov z)
def chartTransitionMatrix (hcov : ∀ c : ℂ, ∃ a, c ∈ U a) (F G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  (F (auxChoiceValue hcov z) z)⁻¹ * G (auxChoiceValue hcov z) z
theorem analyticAt_frame {S : Set ℂ} {F : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {P : Set ℂ} (hc : IsMatrixCocycle U R g)
    (hF : IsFrm U g S F P) (hS : IsOpen S) {a : ι} {z : ℂ} (ha : z ∈ U a) (hz : z ∈ S) (hp : z ∉ P) (i j : Fin N) :
    AnalyticAt ℂ (fun y => F a y i j) z :=
  AnalyticOn.analyticAt (((hc.op a).inter hS).sdiff hF.fin.isClosed |>.mem_nhds ⟨⟨ha, hz⟩, hp⟩) (hF.an a i j)
variable {S1 S2 : Set ℂ} {F G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {PF PG : Set ℂ}
theorem frameTransition_eq (hc : IsMatrixCocycle U R g) (hF : IsFrm U g S1 F PF) (hG : IsFrm U g S2 G PG) {z : ℂ} {a : ι}
    (h1 : z ∈ S1) (h2 : z ∈ S2) (hpf : z ∉ PF) (hpg : z ∉ PG) (ha : z ∈ U a) :
    chartTransitionMatrix hc.cov F G z = (F a z)⁻¹ * G a z := by
  set b := auxChoiceValue hc.cov z
  have hb : z ∈ U b := mem_cover_chz hc.cov z
  have hFb : F b z = g b a z * F a z := hF.rel b a z ⟨⟨⟨hb, ha⟩, h1⟩, hpf⟩
  have hGb : G b z = g b a z * G a z := hG.rel b a z ⟨⟨⟨hb, ha⟩, h2⟩, hpg⟩
  have hd : (F b z).det ≠ 0 := hF.det b z ⟨⟨hb, h1⟩, hpf⟩
  have hg : (g b a z).det ≠ 0 := by
    intro h0; rw [hFb, Matrix.det_mul, h0, zero_mul] at hd; exact hd rfl
  show (F b z)⁻¹ * G b z = _
  rw [hFb, hGb, Matrix.mul_inv_rev, mul_assoc, ← mul_assoc (g b a z)⁻¹,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), one_mul]
theorem frame_mul_frameTransition (hc : IsMatrixCocycle U R g) (hF : IsFrm U g S1 F PF) (hG : IsFrm U g S2 G PG) {z : ℂ} {a : ι}
    (h1 : z ∈ S1) (h2 : z ∈ S2) (hpf : z ∉ PF) (hpg : z ∉ PG) (ha : z ∈ U a) :
    F a z * chartTransitionMatrix hc.cov F G z = G a z := by
  rw [frameTransition_eq hc hF hG h1 h2 hpf hpg ha, ← mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hF.det a z ⟨⟨ha, h1⟩, hpf⟩)), one_mul]
theorem det_frameTransition_ne_zero (hc : IsMatrixCocycle U R g) (hF : IsFrm U g S1 F PF) (hG : IsFrm U g S2 G PG) {z : ℂ}
    (h1 : z ∈ S1) (h2 : z ∈ S2) (hpf : z ∉ PF) (hpg : z ∉ PG) : (chartTransitionMatrix hc.cov F G z).det ≠ 0 := by
  have ha := mem_cover_chz hc.cov z
  rw [frameTransition_eq hc hF hG h1 h2 hpf hpg ha, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact mul_ne_zero (inv_ne_zero (hF.det _ z ⟨⟨ha, h1⟩, hpf⟩)) (hG.det _ z ⟨⟨ha, h2⟩, hpg⟩)
theorem analyticAt_trs (hc : IsMatrixCocycle U R g) (hF : IsFrm U g S1 F PF) (hG : IsFrm U g S2 G PG) (hS1 : IsOpen S1)
    (hS2 : IsOpen S2) {z : ℂ} (h1 : z ∈ S1) (h2 : z ∈ S2) (hpf : z ∉ PF) (hpg : z ∉ PG) (i j : Fin N) :
    AnalyticAt ℂ (fun y => chartTransitionMatrix hc.cov F G y i j) z := by
  set a := auxChoiceValue hc.cov z
  have ha : z ∈ U a := mem_cover_chz hc.cov z
  have hW : ((U a ∩ S1 ∩ S2) \ (PF ∪ PG)) ∈ 𝓝 z :=
    (((hc.op a).inter hS1).inter hS2).sdiff (hF.fin.union hG.fin).isClosed |>.mem_nhds
      ⟨⟨⟨ha, h1⟩, h2⟩, fun h => h.elim hpf hpg⟩
  have hA := MeromorphicMatrixAlgebra.analyticAt_matrix_mul (MeromorphicMatrixAlgebra.analyticAt_matrix_inv (analyticAt_frame hc hF hS1 ha h1 hpf) (hF.det a z ⟨⟨ha, h1⟩, hpf⟩))
    (analyticAt_frame hc hG hS2 ha h2 hpg) i j
  refine hA.congr ?_
  filter_upwards [hW] with y hy
  have hy' : y ∉ PF ∧ y ∉ PG := ⟨fun h => hy.2 (Or.inl h), fun h => hy.2 (Or.inr h)⟩
  rw [frameTransition_eq hc hF hG hy.1.1.2 hy.1.2 hy'.1 hy'.2 hy.1.1.1]
end TransitionMatrixAnalytic
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace RationalMatrixGrowth
variable {N : ℕ}
theorem rat_apply {m : ℕ} (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i j : Fin N) :
    SimplePoleRationalMatrix w A z i j = ∑ k, (w k - z)⁻¹ * A k i j := by
  simp [SimplePoleRationalMatrix, Matrix.sum_apply]
theorem analyticAt_rationalMatrix {m : ℕ} (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) {z : ℂ} (hz : ∀ k, w k ≠ z)
    (i j : Fin N) : AnalyticAt ℂ (fun y => SimplePoleRationalMatrix w A y i j) z := by
  simp only [rat_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    ((analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.2 (hz k))).fun_mul analyticAt_const
theorem meromorphicAt_rationalMatrix {m : ℕ} (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) (z : ℂ) (i j : Fin N) :
    MeromorphicAt (fun y => SimplePoleRationalMatrix w A y i j) z := by
  simp only [rat_apply]
  exact MeromorphicAt.fun_sum fun k _ =>
    (analyticAt_const.sub analyticAt_id).meromorphicAt.inv.mul (MeromorphicAt.const _ _)
theorem mul_le {A B : Matrix (Fin N) (Fin N) ℂ} {α β : ℝ} (hA : ∀ i j, ‖A i j‖ ≤ α) (hB : ∀ i j, ‖B i j‖ ≤ β) (i j : Fin N) : ‖(A * B) i j‖ ≤ N * (α * β) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ∀ k ∈ Finset.univ, ‖A i k * B k j‖ ≤ α * β := fun k _ => by
    rw [norm_mul]; exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k))
  refine (Finset.sum_le_sum this).trans ?_
  simp
theorem ent_bound {K : Set ℂ} (hK : IsCompact K) {τ : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hτ : ∀ i j, ContinuousOn (fun z => τ z i j) K) : ∃ β, 0 ≤ β ∧ ∀ z ∈ K, ∀ i j, ‖τ z i j‖ ≤ β := by
  have hc : ContinuousOn (fun z => ∑ i, ∑ j, ‖τ z i j‖) K :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => (hτ i j).norm
  obtain ⟨β, hβ⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨|β|, abs_nonneg _, fun z hz i j => ?_⟩
  have h1 := hβ z hz
  replace h1 := (Real.le_norm_self _).trans h1
  have h2 : ‖τ z i j‖ ≤ ∑ j, ‖τ z i j‖ :=
    Finset.single_le_sum (f := fun j => ‖τ z i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
  have h3 : ∑ j, ‖τ z i j‖ ≤ ∑ i, ∑ j, ‖τ z i j‖ :=
    Finset.single_le_sum (f := fun i => ∑ j, ‖τ z i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i)
  linarith [le_abs_self β]
end RationalMatrixGrowth
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace CartanRationalStep
open TransitionMatrixAnalytic RationalMatrixGrowth
def RationalApproximationOn (N : ℕ) (K : Set ℂ) : Prop := ∀ (V : Set ℂ) (τ : ℂ → Matrix (Fin N) (Fin N) ℂ), IsOpen V → K ⊆ V →
  (∀ i j, DifferentiableOn ℂ (fun z => τ z i j) V) → ∀ ε > 0,
  ∃ (m : ℕ) (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ), (∀ k, w k ∉ K) ∧
    ∀ z ∈ K, ∀ i j, ‖τ z i j - SimplePoleRationalMatrix w A z i j‖ ≤ ε
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {R : Finset ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
variable {S1 S2 : Set ℂ} {F G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {PF PG : Set ℂ}
theorem cartan_factorisation_of_frames (hc : IsMatrixCocycle U R g) (hF : IsFrm U g S1 F PF) (hG : IsFrm U g S2 G PG) (hS1 : IsOpen S1)
    (hS2 : IsOpen S2) {K K₁ K₂ : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ (S1 ∩ S2) \ (PF ∪ PG))
    (hKK : K ⊆ K₁ ∩ K₂) (hCart : CartanLemmaNearIdentity N K K₁ K₂) (hRat : RationalApproximationOn N K) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) (f₁ f₂ : ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ k, w k ∉ K) ∧ (∀ i j, ContinuousHolomorphicOn K₁ (fun z => f₁ z i j)) ∧ (∀ z ∈ K₁, (f₁ z).det ≠ 0) ∧
      (∀ i j, ContinuousHolomorphicOn K₂ (fun z => f₂ z i j)) ∧ (∀ z ∈ K₂, (f₂ z).det ≠ 0) ∧
      (∀ z ∈ K, (SimplePoleRationalMatrix w A z).det ≠ 0) ∧
      ∀ z ∈ K, ∀ a, z ∈ U a → F a z * (SimplePoleRationalMatrix w A z)⁻¹ * f₁ z = G a z * f₂ z := by
  set V0 := (S1 ∩ S2) \ (PF ∪ PG) with hV0d
  have hV0 : IsOpen V0 := (hS1.inter hS2).sdiff (hF.fin.union hG.fin).isClosed
  have mem : ∀ z ∈ V0, z ∈ S1 ∧ z ∈ S2 ∧ z ∉ PF ∧ z ∉ PG := fun z hz =>
    ⟨hz.1.1, hz.1.2, fun h => hz.2 (Or.inl h), fun h => hz.2 (Or.inr h)⟩
  set τ := chartTransitionMatrix hc.cov F G
  set σ := chartTransitionMatrix hc.cov G F
  have hτan : ∀ z ∈ V0, ∀ i j, AnalyticAt ℂ (fun y => τ y i j) z := fun z hz i j =>
    analyticAt_trs hc hF hG hS1 hS2 (mem z hz).1 (mem z hz).2.1 (mem z hz).2.2.1 (mem z hz).2.2.2 i j
  have hσan : ∀ z ∈ V0, ∀ i j, AnalyticAt ℂ (fun y => σ y i j) z := fun z hz i j =>
    analyticAt_trs hc hG hF hS2 hS1 (mem z hz).2.1 (mem z hz).1 (mem z hz).2.2.2 (mem z hz).2.2.1 i j
  have hστ : ∀ z ∈ V0, σ z * τ z = 1 := by
    intro z hz
    obtain ⟨h1, h2, h3, h4⟩ := mem z hz
    have ha := mem_cover_chz hc.cov z
    show chartTransitionMatrix hc.cov G F z * chartTransitionMatrix hc.cov F G z = 1
    rw [frameTransition_eq hc hG hF h2 h1 h4 h3 ha, frameTransition_eq hc hF hG h1 h2 h3 h4 ha, mul_assoc, ← mul_assoc (F _ z),
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hF.det _ z ⟨⟨ha, h1⟩, h3⟩)), one_mul,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hG.det _ z ⟨⟨ha, h2⟩, h4⟩))]
  obtain ⟨ε, hε, hC⟩ := hCart
  obtain ⟨β, hβ0, hβ⟩ := ent_bound hK (τ := τ) fun i j z hz =>
    (hτan z (hKS hz) i j).continuousAt.continuousWithinAt
  have hNβ : (0 : ℝ) ≤ N * β := mul_nonneg (Nat.cast_nonneg N) hβ0
  set ε' := ε / (N * β + 1) with hε'd
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨m, w, A, hw, happ⟩ := hRat V0 σ hV0 hKS
    (fun i j z hz => (hσan z hz i j).differentiableAt.differentiableWithinAt) ε' hε'
  set h : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => SimplePoleRationalMatrix w A z * τ z - 1 with hhd
  set V1 := V0 \ Set.range w
  have hK1 : K ⊆ V1 := fun z hz => ⟨hKS hz, fun ⟨k, hk⟩ => hw k (hk ▸ hz)⟩
  have hhan : ∀ z ∈ V1, ∀ i j, AnalyticAt ℂ (fun y => h y i j) z := by
    intro z hz i j
    simp only [hhd, Matrix.sub_apply]
    exact (MeromorphicMatrixAlgebra.analyticAt_matrix_mul (fun i j => analyticAt_rationalMatrix w A (fun k hk => hz.2 ⟨k, hk⟩) i j) (hτan z hz.1) i j).sub
      analyticAt_const
  have hHol : ∀ i j, ContinuousHolomorphicOn K (fun z => h z i j) := fun i j =>
    ⟨fun z hz => (hhan z (hK1 hz) i j).continuousAt.continuousWithinAt,
     fun z hz => (hhan z (hK1 (interior_subset hz)) i j).differentiableAt.differentiableWithinAt⟩
  have hbd : ∀ z ∈ K, ∀ i j, ‖h z i j‖ ≤ ε := by
    intro z hz i j
    have e : h z = (SimplePoleRationalMatrix w A z - σ z) * τ z := by
      simp only [hhd, Matrix.sub_mul, hστ z (hKS hz)]
    rw [e]
    refine (mul_le (α := ε') (β := β) (fun i j => ?_) (hβ z hz) i j).trans ?_
    · rw [Matrix.sub_apply, norm_sub_rev]; exact happ z hz i j
    · have : ε' * (N * β + 1) = ε := div_mul_cancel₀ ε (by linarith)
      nlinarith
  obtain ⟨f₁, f₂, hf1, hd1, -, hf2, hd2, -, hrel⟩ := hC h hHol hbd
  have e1 : ∀ z, 1 + h z = SimplePoleRationalMatrix w A z * τ z := fun z => by simp [hhd]
  have hdR : ∀ z ∈ K, (SimplePoleRationalMatrix w A z).det ≠ 0 := by
    intro z hz h0
    have := congrArg Matrix.det (hrel z hz)
    rw [e1, Matrix.det_mul, Matrix.det_mul, h0, zero_mul, zero_mul] at this
    exact hd1 z (hKK hz).1 this
  refine ⟨m, w, A, f₁, f₂, hw, hf1, hd1, hf2, hd2, hdR, fun z hz a ha => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := mem z (hKS hz)
  rw [hrel z hz, e1]
  simp only [← mul_assoc]
  rw [mul_assoc (F a z) _ (SimplePoleRationalMatrix w A z), Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hdR z hz)), mul_one,
    frame_mul_frameTransition hc hF hG h1 h2 h3 h4 ha]
end CartanRationalStep
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology Set
namespace UniformisedCohomology
namespace CartanRotation
open CartanRationalStep
variable {N : ℕ} {u : ℂ}
theorem int_pre (hu : u ≠ 0) {K : Set ℂ} {w : ℂ} (hw : w ∈ interior ((fun y => u * y) ⁻¹' K)) :
    u * w ∈ interior K := by
  have h1 : (fun z => u⁻¹ * z) ⁻¹' ((fun y => u * y) ⁻¹' K) = K := by
    ext z; simp [← mul_assoc, mul_inv_cancel₀ hu]
  have h2 := preimage_interior_subset_interior_preimage (f := fun z => u⁻¹ * z) (continuous_const.mul continuous_id)
    (t := (fun y => u * y) ⁻¹' K)
  rw [h1] at h2
  apply h2
  simp [← mul_assoc, inv_mul_cancel₀ hu, hw]
theorem int_pre' (hu : u ≠ 0) {K : Set ℂ} {z : ℂ} (hz : z ∈ interior K) :
    u⁻¹ * z ∈ interior ((fun y => u * y) ⁻¹' K) := by
  apply preimage_interior_subset_interior_preimage (continuous_const.mul continuous_id)
  simp [← mul_assoc, mul_inv_cancel₀ hu, hz]
theorem holC_comp_inv_mul (hu : u ≠ 0) {K : Set ℂ} {φ : ℂ → ℂ} (h : ContinuousHolomorphicOn ((fun y => u * y) ⁻¹' K) φ) :
    ContinuousHolomorphicOn K (fun z => φ (u⁻¹ * z)) := by
  refine ⟨h.1.comp (continuous_const.mul continuous_id).continuousOn fun z hz => ?_, fun z hz => ?_⟩
  · simp [← mul_assoc, mul_inv_cancel₀ hu, hz]
  · have hd := h.2.differentiableAt (isOpen_interior.mem_nhds (int_pre' hu hz))
    exact (hd.comp z ((differentiableAt_id.const_mul _))).differentiableWithinAt
theorem holC_comp_mul (hu : u ≠ 0) {K : Set ℂ} {φ : ℂ → ℂ} (h : ContinuousHolomorphicOn K φ) :
    ContinuousHolomorphicOn ((fun y => u * y) ⁻¹' K) (fun w => φ (u * w)) := by
  refine ⟨h.1.comp (continuous_const.mul continuous_id).continuousOn fun z hz => hz, fun z hz => ?_⟩
  have hd := h.2.differentiableAt (isOpen_interior.mem_nhds (int_pre hu hz))
  exact (hd.comp z ((differentiableAt_id.const_mul _))).differentiableWithinAt
theorem cartanLemmaNearIdentity_preimage_mul (hu : u ≠ 0) {K K₁ K₂ : Set ℂ} (hC : CartanLemmaNearIdentity N K K₁ K₂) :
    CartanLemmaNearIdentity N ((fun y => u * y) ⁻¹' K) ((fun y => u * y) ⁻¹' K₁) ((fun y => u * y) ⁻¹' K₂) := by
  obtain ⟨ε, hε, hC⟩ := hC
  refine ⟨ε, hε, fun h hh hb => ?_⟩
  have hK : ∀ z ∈ K, u⁻¹ * z ∈ (fun y => u * y) ⁻¹' K := fun z hz => by
    simp [← mul_assoc, mul_inv_cancel₀ hu, hz]
  obtain ⟨f₁, f₂, h1, d1, b1, h2, d2, b2, hr⟩ :=
    hC (fun z => h (u⁻¹ * z)) (fun i j => holC_comp_inv_mul hu (hh i j)) (fun z hz => hb _ (hK z hz))
  obtain ⟨B1, hB1⟩ := b1
  obtain ⟨B2, hB2⟩ := b2
  refine ⟨fun w => f₁ (u * w), fun w => f₂ (u * w), fun i j => holC_comp_mul hu (h1 i j), fun w hw => d1 _ hw,
    ⟨B1, fun w hw => hB1 _ hw⟩, fun i j => holC_comp_mul hu (h2 i j), fun w hw => d2 _ hw, ⟨B2, fun w hw => hB2 _ hw⟩,
    fun w hw => ?_⟩
  have := hr (u * w) hw
  simp only [← mul_assoc, inv_mul_cancel₀ hu, one_mul] at this
  exact this
theorem rat_rot (hu : u ≠ 0) {K : Set ℂ} (hR : RationalApproximationOn N K) : RationalApproximationOn N ((fun y => u * y) ⁻¹' K) := by
  intro V τ hV hKV hτ ε hε
  obtain ⟨m, w, A, hw, ha⟩ := hR ((fun z => u⁻¹ * z) ⁻¹' V) (fun z => τ (u⁻¹ * z))
    (hV.preimage (continuous_const.mul continuous_id))
    (fun z hz => hKV (by simp [← mul_assoc, mul_inv_cancel₀ hu, hz]))
    (fun i j z hz => (hτ i j (u⁻¹ * z) hz).comp z ((differentiableAt_id.const_mul u⁻¹).differentiableWithinAt)
      (fun y hy => hy)) ε hε
  refine ⟨m, fun k => u⁻¹ * w k, fun k => u⁻¹ • A k,
    fun k hk => hw k (by simpa [← mul_assoc, mul_inv_cancel₀ hu] using hk), fun z hz i j => ?_⟩
  have := ha (u * z) hz i j
  simp only [← mul_assoc, inv_mul_cancel₀ hu, one_mul] at this
  have e : SimplePoleRationalMatrix (fun k => u⁻¹ * w k) (fun k => u⁻¹ • A k) z = SimplePoleRationalMatrix w A (u * z) := by
    unfold SimplePoleRationalMatrix
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, ← mul_inv]
    congr 2
    show (u⁻¹ * w k - z) * u = w k - u * z
    rw [sub_mul, mul_comm u⁻¹ (w k), mul_assoc, inv_mul_cancel₀ hu, mul_one, mul_comm z u]
  rw [e]; exact this
end CartanRotation
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
theorem cartan_annulus_of_neumann_of_splitting (hNeu : CartanOfBoundedSplittingNeumann) (hSplA : StSplA) : CartanLemmaAnnulus := by
  intro N r R hr hrR
  obtain ⟨P, Q, C, h⟩ := hSplA r R hr hrR
  exact hNeu N _ _ _ P Q C (fun z hz => ⟨hz.1, mem_closedBall_zero_iff.2 hz.2⟩) h
namespace RectangleCartanStep
open TransitionMatrixAnalytic RationalMatrixGrowth CartanRationalStep
theorem rectOpen (a b p q : ℝ) : IsOpen (Rect a b p q) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter ((isOpen_lt Complex.continuous_re continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)))
theorem exists_Icc_avoiding_finite {X : Set ℝ} (hX : X.Finite) {b' b : ℝ} (h : b' < b) :
    ∃ c0 c1, b' < c0 ∧ c0 < c1 ∧ c1 < b ∧ ∀ x ∈ X, x < c0 ∨ c1 < x := by
  have hO : IsOpen (Set.Ioo b' b \ X) := isOpen_Ioo.sdiff hX.isClosed
  obtain ⟨x, hx⟩ := ((Set.Ioo_infinite h).sdiff hX).nonempty
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO x hx
  have m1 : x - r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have m2 : x + r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨x - r / 2, x + r / 2, (hb m1).1.1, by linarith, (hb m2).1.2, fun y hy => ?_⟩
  by_contra hc
  push Not at hc
  have : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hc.1, hc.2]
  exact (hb this).2 hy
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {R : Finset ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
variable {S : Set ℂ} {G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {PG : Set ℂ}
theorem cstep (hc : IsMatrixCocycle U R g) (hG : IsFrm U g S G PG) (hS : IsOpen S) {a₀ : ι} {K K₁ K₂ : Set ℂ}
    (hK : IsCompact K) (hKS : K ⊆ (U a₀ ∩ S) \ PG) (hCart : CartanLemmaNearIdentity N K K₁ K₂) (hRat : RationalApproximationOn N K) :
    ∃ (m : ℕ) (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) (f₁ f₂ : ℂ → Matrix (Fin N) (Fin N) ℂ),
      (∀ k, w k ∉ K) ∧ (∀ i j, ContinuousHolomorphicOn K₁ (fun z => f₁ z i j)) ∧ (∀ z ∈ K₁, (f₁ z).det ≠ 0) ∧
      (∃ B, ∀ z ∈ K₁, ∀ i j, ‖f₁ z i j‖ ≤ B) ∧ (∀ i j, ContinuousHolomorphicOn K₂ (fun z => f₂ z i j)) ∧
      ∀ z ∈ K, f₁ z = G a₀ z * SimplePoleRationalMatrix w A z * f₂ z := by
  set V0 := (U a₀ ∩ S) \ PG with hV0d
  have hV0 : IsOpen V0 := ((hc.op a₀).inter hS).sdiff hG.fin.isClosed
  have hτan : ∀ z ∈ V0, ∀ i j, AnalyticAt ℂ (fun y => G a₀ y i j) z := fun z hz i j =>
    analyticAt_frame hc hG hS hz.1.1 hz.1.2 hz.2 i j
  have hσan : ∀ z ∈ V0, ∀ i j, AnalyticAt ℂ (fun y => (G a₀ y)⁻¹ i j) z := fun z hz i j =>
    MeromorphicMatrixAlgebra.analyticAt_matrix_inv (hτan z hz) (hG.det a₀ z hz) i j
  obtain ⟨ε, hε, hC⟩ := hCart
  obtain ⟨β, hβ0, hβ⟩ := ent_bound hK (τ := fun z => G a₀ z) fun i j z hz =>
    (hτan z (hKS hz) i j).continuousAt.continuousWithinAt
  have hNβ : (0 : ℝ) ≤ N * β := mul_nonneg (Nat.cast_nonneg N) hβ0
  set ε' := ε / (N * β + 1) with hε'd
  have hε' : 0 < ε' := div_pos hε (by linarith)
  obtain ⟨m, w, A, hw, happ⟩ := hRat V0 (fun z => (G a₀ z)⁻¹) hV0 hKS
    (fun i j z hz => (hσan z hz i j).differentiableAt.differentiableWithinAt) ε' hε'
  set h : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => G a₀ z * SimplePoleRationalMatrix w A z - 1 with hhd
  have hK1 : ∀ z ∈ K, z ∈ V0 ∧ ∀ k, w k ≠ z := fun z hz => ⟨hKS hz, fun k hk => hw k (hk ▸ hz)⟩
  have hhan : ∀ z ∈ K, ∀ i j, AnalyticAt ℂ (fun y => h y i j) z := by
    intro z hz i j
    simp only [hhd, Matrix.sub_apply]
    exact (MeromorphicMatrixAlgebra.analyticAt_matrix_mul (hτan z (hK1 z hz).1) (fun i j => analyticAt_rationalMatrix w A (hK1 z hz).2 i j) i j).sub
      analyticAt_const
  have hHol : ∀ i j, ContinuousHolomorphicOn K (fun z => h z i j) := fun i j =>
    ⟨fun z hz => (hhan z hz i j).continuousAt.continuousWithinAt,
     fun z hz => (hhan z (interior_subset hz) i j).differentiableAt.differentiableWithinAt⟩
  have hbd : ∀ z ∈ K, ∀ i j, ‖h z i j‖ ≤ ε := by
    intro z hz i j
    have e : h z = G a₀ z * (SimplePoleRationalMatrix w A z - (G a₀ z)⁻¹) := by
      simp only [hhd, Matrix.mul_sub, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hG.det a₀ z (hKS hz)))]
    rw [e]
    refine (mul_le (α := β) (β := ε') (hβ z hz) (fun i j => ?_) i j).trans ?_
    · rw [Matrix.sub_apply, norm_sub_rev]; exact happ z hz i j
    · have : ε' * (N * β + 1) = ε := div_mul_cancel₀ ε (by linarith)
      nlinarith
  obtain ⟨f₁, f₂, hf1, hd1, hB1, hf2, -, -, hrel⟩ := hC h hHol hbd
  refine ⟨m, w, A, f₁, f₂, hw, hf1, hd1, hB1, hf2, fun z hz => ?_⟩
  rw [hrel z hz]
  simp [hhd, mul_assoc]
end RectangleCartanStep
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology
namespace UniformisedCohomology
namespace MeromorphicSectionExtension
open TransitionMatrixAnalytic RationalMatrixGrowth MeromorphicMatrixAlgebra
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {R : Finset ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
variable {S : Set ℂ} {G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {PG : Set ℂ}
def gluedFrame (G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ) (g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ) (a₀ : ι) {m : ℕ}
    (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ) (f₁ f₂ : ℂ → Matrix (Fin N) (Fin N) ℂ) (μ : ℝ)
    (a : ι) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  if ‖z‖ < μ then G a z * SimplePoleRationalMatrix w A z * f₂ z else g a a₀ z * f₁ z
theorem ev_punct (E : Finset ℂ) (z : ℂ) : ∀ᶠ y in 𝓝[≠] z, y ∉ E := by
  have h1 : ((E.erase z : Finset ℂ) : Set ℂ)ᶜ ∈ 𝓝 z :=
    (E.erase z).finite_toSet.isClosed.compl_mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with y h1 h2 hy
  exact h1 (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨h2, hy⟩))
theorem ev_off (E : Finset ℂ) {z : ℂ} (hz : z ∉ E) : ∀ᶠ y in 𝓝 z, y ∉ E :=
  Filter.eventually_of_mem (E.finite_toSet.isClosed.compl_mem_nhds hz) fun _ hy => hy
theorem sec_of (hN : 0 < N) (hc : IsMatrixCocycle U R g) {a₀ : ι} {ρ : ℝ} (ha₀ : U a₀ = {c | ρ < ‖c‖})
    (hG : IsFrm U g S G PG) (hS : IsOpen S) {r s : ℝ} (hρr : ρ < r) (hr : 0 < r) (hrs : r < s)
    (hBS : Metric.closedBall (0 : ℂ) s ⊆ S) {m : ℕ} (w : Fin m → ℂ) (A : Fin m → Matrix (Fin N) (Fin N) ℂ)
    {f₁ f₂ : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf1 : ∀ i j, ContinuousHolomorphicOn {z | r ≤ ‖z‖} (fun z => f₁ z i j))
    (hd1 : ∀ z ∈ {z : ℂ | r ≤ ‖z‖}, (f₁ z).det ≠ 0) (hB1 : ∃ B, ∀ z ∈ {z : ℂ | r ≤ ‖z‖}, ∀ i j, ‖f₁ z i j‖ ≤ B)
    (hf2 : ∀ i j, ContinuousHolomorphicOn (Metric.closedBall 0 s) (fun z => f₂ z i j))
    (hrel : ∀ z ∈ ClosedAnnulus r s, f₁ z = G a₀ z * SimplePoleRationalMatrix w A z * f₂ z) :
    ∃ (f : ι → ℂ → Fin N → ℂ) (R' : Finset ℂ), (∀ a i, MeromorphicOn (fun c => f a c i) (U a)) ∧
    (∀ a i, AnalyticOn ℂ (fun c => f a c i) (U a \ (R' : Set ℂ))) ∧
    (∀ a b c, c ∈ (U a ∩ U b) \ (R' : Set ℂ) → f a c = Matrix.mulVec (g a b c) (f b c)) ∧
    (∃ (k : ℕ) (C ρ' : ℝ), ∀ c, ρ' ≤ ‖c‖ → ‖f a₀ c‖ ≤ C * ‖c‖ ^ k) ∧ ∃ a c, c ∈ U a \ (R' : Set ℂ) ∧ f a c ≠ 0 := by
  obtain ⟨B, hB⟩ := hB1
  set E : Finset ℂ := R ∪ hG.fin.toFinset ∪ Finset.univ.image w with hEd
  have nE : ∀ z, z ∉ E → z ∉ R ∧ z ∉ PG ∧ ∀ k, w k ≠ z := fun z hz =>
    ⟨fun h => hz (Finset.mem_union_left _ (Finset.mem_union_left _ h)),
     fun h => hz (Finset.mem_union_left _ (Finset.mem_union_right _ (hG.fin.mem_toFinset.2 h))),
     fun k hk => hz (Finset.mem_union_right _ (Finset.mem_image.2 ⟨k, Finset.mem_univ _, hk⟩))⟩
  have inS : ∀ z : ℂ, ‖z‖ ≤ s → z ∈ S := fun z hz => hBS (mem_closedBall_zero_iff.2 hz)
  have in0 : ∀ z : ℂ, r ≤ ‖z‖ → z ∈ U a₀ := fun z hz => by rw [ha₀]; exact lt_of_lt_of_le hρr hz
  have hanalyticOutside : ∀ z : ℂ, r < ‖z‖ → ∀ i j, AnalyticAt ℂ (fun y => f₁ y i j) z := fun z hz i j =>
    (hf1 i j).2.analyticAt (isOpen_interior.mem_nhds (interior_maximal (s := {z : ℂ | r ≤ ‖z‖}) (t := {y : ℂ | r < ‖y‖})
      (fun y (hy : r < ‖y‖) => le_of_lt hy) (isOpen_lt continuous_const continuous_norm) hz))
  have hanalyticInside : ∀ z : ℂ, ‖z‖ < s → ∀ i j, AnalyticAt ℂ (fun y => f₂ y i j) z := fun z hz i j =>
    (hf2 i j).2.analyticAt (isOpen_interior.mem_nhds (Metric.ball_subset_interior_closedBall (mem_ball_zero_iff.2 hz)))
  have agree : ∀ a z, z ∈ U a → z ∈ ClosedAnnulus r s → z ∉ PG → G a z * SimplePoleRationalMatrix w A z * f₂ z = g a a₀ z * f₁ z := by
    intro a z ha hz hp
    rw [hrel z hz, hG.rel a a₀ z ⟨⟨⟨ha, in0 z hz.1⟩, inS z hz.2⟩, hp⟩]
    simp only [mul_assoc]
  have secA : ∀ a z, z ∈ U a → ‖z‖ < s → z ∉ PG →
      gluedFrame G g a₀ w A f₁ f₂ ((r + s) / 2) a z = G a z * SimplePoleRationalMatrix w A z * f₂ z := by
    intro a z ha hz hp
    unfold gluedFrame
    split_ifs with h
    · rfl
    · exact (agree a z ha ⟨by linarith [not_lt.1 h], hz.le⟩ hp).symm
  have secB : ∀ a z, z ∈ U a → r < ‖z‖ → z ∉ PG →
      gluedFrame G g a₀ w A f₁ f₂ ((r + s) / 2) a z = g a a₀ z * f₁ z := by
    intro a z ha hz hp
    unfold gluedFrame
    split_ifs with h
    · exact agree a z ha ⟨hz.le, by linarith⟩ hp
    · rfl
  have hW : ∀ a (z : ℂ) (t : ℝ), z ∈ U a → ‖z‖ < t → ∀ᶠ y in 𝓝 z, y ∈ U a ∧ ‖y‖ < t := fun a z t ha hz =>
    ((hc.op a).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨ha, hz⟩
  have hW' : ∀ a (z : ℂ) (t : ℝ), z ∈ U a → t < ‖z‖ → ∀ᶠ y in 𝓝 z, y ∈ U a ∧ t < ‖y‖ := fun a z t ha hz =>
    ((hc.op a).inter (isOpen_lt continuous_const continuous_norm)).mem_nhds ⟨ha, hz⟩
  have gan : ∀ a z, z ∈ U a → r ≤ ‖z‖ → z ∉ R → ∀ i j, AnalyticAt ℂ (fun y => g a a₀ y i j) z :=
    fun a z ha hz hR i j => (hc.an a a₀ i j).analyticAt
      (((hc.op a).inter (hc.op a₀)).sdiff R.finite_toSet.isClosed |>.mem_nhds ⟨⟨ha, in0 z hz⟩, hR⟩)
  set ρ' : ℝ := s + 1 + ∑ x ∈ E, ‖x‖ with hρ'd
  have hE0 : 0 ≤ ∑ x ∈ E, ‖x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have far : ∀ c : ℂ, ρ' ≤ ‖c‖ → c ∉ E ∧ r ≤ ‖c‖ ∧ gluedFrame G g a₀ w A f₁ f₂ ((r + s) / 2) a₀ c = f₁ c := by
    intro c hc'
    have hcE : c ∉ E := fun h => by
      have : ‖c‖ ≤ ∑ x ∈ E, ‖x‖ := Finset.single_le_sum (f := fun x : ℂ => ‖x‖) (fun _ _ => norm_nonneg _) h
      linarith
    obtain ⟨nR, nP, -⟩ := nE c hcE
    have hrc : r ≤ ‖c‖ := by linarith
    refine ⟨hcE, hrc, ?_⟩
    rw [secB a₀ c (in0 c hrc) (by linarith) nP, hc.one a₀ c ⟨in0 c hrc, nR⟩, one_mul]
  refine ⟨fun a z i => gluedFrame G g a₀ w A f₁ f₂ ((r + s) / 2) a z i ⟨0, hN⟩, E, ?_, ?_, ?_, ?_, ?_⟩
  · intro a i z ha
    rcases lt_or_ge ‖z‖ s with hz | hz
    · refine (meromorphicAt_matrix_mul (meromorphicAt_matrix_mul (fun i j => hG.mer a i j z ⟨ha, inS z hz.le⟩) (meromorphicAt_rationalMatrix w A z))
        (fun i j => (hanalyticInside z hz i j).meromorphicAt) i ⟨0, hN⟩).congr ?_
      filter_upwards [nhdsWithin_le_nhds (hW a z s ha hz), ev_punct E z] with y hy hyE
      exact congrFun (congrFun (secA a y hy.1 hy.2 (nE y hyE).2.1).symm i) _
    · have hz' : r < ‖z‖ := by linarith
      refine (meromorphicAt_matrix_mul (fun i j => hc.mer a a₀ i j z ⟨ha, in0 z hz'.le⟩)
        (fun i j => (hanalyticOutside z hz' i j).meromorphicAt) i ⟨0, hN⟩).congr ?_
      filter_upwards [nhdsWithin_le_nhds (hW' a z r ha hz'), ev_punct E z] with y hy hyE
      exact congrFun (congrFun (secB a y hy.1 hy.2 (nE y hyE).2.1).symm i) _
  · intro a i z hz
    have hzE : z ∉ E := hz.2
    obtain ⟨nR, nP, nw⟩ := nE z hzE
    refine AnalyticAt.analyticWithinAt ?_
    rcases lt_or_ge ‖z‖ s with hs | hs
    · refine (analyticAt_matrix_mul (analyticAt_matrix_mul (analyticAt_frame hc hG hS hz.1 (inS z hs.le) nP) (analyticAt_rationalMatrix w A nw)) (hanalyticInside z hs) i ⟨0, hN⟩).congr ?_
      filter_upwards [hW a z s hz.1 hs, ev_off E hzE] with y hy hyE
      exact congrFun (congrFun (secA a y hy.1 hy.2 (nE y hyE).2.1).symm i) _
    · have hz' : r < ‖z‖ := by linarith
      refine (analyticAt_matrix_mul (gan a z hz.1 hz'.le nR) (hanalyticOutside z hz') i ⟨0, hN⟩).congr ?_
      filter_upwards [hW' a z r hz.1 hz', ev_off E hzE] with y hy hyE
      exact congrFun (congrFun (secB a y hy.1 hy.2 (nE y hyE).2.1).symm i) _
  · intro a b c hc'
    obtain ⟨nR, nP, -⟩ := nE c hc'.2
    have key : gluedFrame G g a₀ w A f₁ f₂ ((r + s) / 2) a c = g a b c * gluedFrame G g a₀ w A f₁ f₂ ((r + s) / 2) b c := by
      unfold gluedFrame
      split_ifs with h
      · rw [hG.rel a b c ⟨⟨hc'.1, inS c (by linarith)⟩, nP⟩]; simp only [mul_assoc]
      · rw [← hc.matrixCocycle a b a₀ c ⟨⟨hc'.1, in0 c (by linarith [not_lt.1 h])⟩, nR⟩, mul_assoc]
    funext i
    simp only [key, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  · refine ⟨0, max B 0, ρ', fun c hc' => ?_⟩
    obtain ⟨-, hrc, e⟩ := far c hc'
    simp only [pow_zero, mul_one]
    refine (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun i => ?_
    simp only [e]
    exact (hB c hrc i _).trans (le_max_left _ _)
  · have hn : ‖(ρ' : ℂ)‖ = ρ' := by rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    obtain ⟨hcE, hrc, e⟩ := far ρ' hn.ge
    refine ⟨a₀, ρ', ⟨in0 _ hrc, hcE⟩, fun h0 => hd1 _ hrc (Matrix.det_eq_zero_of_column_eq_zero ⟨0, hN⟩ fun i => ?_)⟩
    have := congrFun h0 i
    simp only [e, Pi.zero_apply] at this
    exact this
end MeromorphicSectionExtension
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
theorem stInf (hNeu : CartanOfBoundedSplittingNeumann) (hSplA : StSplA) (hRationalMatrixFunctionalEquation : StRatA) : StInf := by
  intro N ι _ U a₀ ρ R g hN hc ha₀ hsq
  obtain ⟨G, PG, hG⟩ := hsq (|ρ| + 3) (by positivity)
  obtain ⟨r, s, h1, h2, h3, hX⟩ :=
    RectangleCartanStep.exists_Icc_avoiding_finite ((R.finite_toSet.union hG.fin).image norm) (show |ρ| + 1 < |ρ| + 2 by linarith)
  have hρ := le_abs_self ρ
  have habs := abs_nonneg ρ
  have hS : IsOpen (Rect (-(|ρ| + 3)) (|ρ| + 3) (-(|ρ| + 3)) (|ρ| + 3)) := RectangleCartanStep.rectOpen _ _ _ _
  have hBS : Metric.closedBall (0 : ℂ) s ⊆ Rect (-(|ρ| + 3)) (|ρ| + 3) (-(|ρ| + 3)) (|ρ| + 3) := fun z hz => by
    have hz' := mem_closedBall_zero_iff.1 hz
    have e1 := Complex.abs_re_le_norm z
    have e2 := Complex.abs_im_le_norm z
    exact ⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re], by linarith [neg_abs_le z.im],
      by linarith [le_abs_self z.im]⟩
  have hK : IsCompact (ClosedAnnulus r s) :=
    (isCompact_closedBall (0 : ℂ) s).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun z hz => mem_closedBall_zero_iff.2 hz.2)
  have hKS : ClosedAnnulus r s ⊆ (U a₀ ∩ Rect (-(|ρ| + 3)) (|ρ| + 3) (-(|ρ| + 3)) (|ρ| + 3)) \ PG := fun z hz =>
    ⟨⟨by rw [ha₀]; show ρ < ‖z‖; linarith [hz.1], hBS (mem_closedBall_zero_iff.2 hz.2)⟩, fun hp => by
      rcases hX ‖z‖ ⟨z, Or.inr hp, rfl⟩ with h | h <;> linarith [hz.1, hz.2]⟩
  obtain ⟨m, w, A, f₁, f₂, -, hf1, hd1, hB1, hf2, hrel⟩ := RectangleCartanStep.cstep hc hG hS hK hKS
    (cartan_annulus_of_neumann_of_splitting hNeu hSplA N r s (by linarith) h2)
    (fun V τ hV hKV hτ ε hε => hRationalMatrixFunctionalEquation N V τ r s (by linarith) h2 hV hKV hτ ε hε)
  exact MeromorphicSectionExtension.sec_of hN hc ha₀ hG hS (by linarith) (by linarith) h2 hBS w A hf1 hd1 hB1 hf2 hrel
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology Classical
namespace UniformisedCohomology
namespace LocalFrameCases
open TransitionMatrixAnalytic RationalMatrixGrowth CartanRationalStep MeromorphicMatrixAlgebra
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {R : Finset ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
variable {S1 S2 : Set ℂ} {F G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {PF PG : Set ℂ}
theorem loc_cases {K K₁ K₂ S T : Set ℂ} (hT1 : S ∩ T ⊆ interior K₁ ∩ S1) (hT2 : S \ T ⊆ interior K₂ ∩ S2)
    (hT3 : S ∩ frontier T ⊆ interior K) (hKK : K ⊆ K₁ ∩ K₂) (hKS : K ⊆ S2) {H L Rr : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hH : ∀ z, H z = if z ∈ T then L z else Rr z) (hag : ∀ z ∈ K, L z = Rr z) {z : ℂ} (hz : z ∈ S) :
    (H =ᶠ[𝓝 z] Rr ∧ z ∈ interior K₂ ∧ z ∈ S2) ∨ (H =ᶠ[𝓝 z] L ∧ z ∈ interior K₁ ∧ z ∈ S1) := by
  by_cases hK : z ∈ interior K
  · left
    refine ⟨?_, interior_mono (fun y hy => (hKK hy).2) hK, hKS (interior_subset hK)⟩
    filter_upwards [isOpen_interior.mem_nhds hK] with y hy
    rw [hH]; split_ifs
    · exact hag y (interior_subset hy)
    · rfl
  · have hf : z ∉ frontier T := fun h => hK (hT3 ⟨hz, h⟩)
    by_cases hc : z ∈ closure T
    · right
      have hi : z ∈ interior T := by
        by_contra h; exact hf ⟨hc, h⟩
      have := hT1 ⟨hz, interior_subset hi⟩
      refine ⟨?_, this.1, this.2⟩
      filter_upwards [isOpen_interior.mem_nhds hi] with y hy
      rw [hH, if_pos (interior_subset hy)]
    · left
      have hi : z ∈ interior Tᶜ := by rw [interior_compl]; exact hc
      have := hT2 ⟨hz, interior_subset hi⟩
      refine ⟨?_, this.1, this.2⟩
      filter_upwards [isOpen_interior.mem_nhds hi] with y hy
      rw [hH, if_neg (interior_subset hy)]
end LocalFrameCases
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology Classical
namespace UniformisedCohomology
namespace MatrixFrameGluing
open TransitionMatrixAnalytic RationalMatrixGrowth CartanRationalStep LocalFrameCases MeromorphicMatrixAlgebra
variable {N : ℕ} {ι : Type} {U : ι → Set ℂ} {R : Finset ℂ} {g : ι → ι → ℂ → Matrix (Fin N) (Fin N) ℂ}
variable {S1 S2 : Set ℂ} {F G : ι → ℂ → Matrix (Fin N) (Fin N) ℂ} {PF PG : Set ℂ}
theorem ent_ev {H L : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ} (h : H =ᶠ[𝓝 z] L) (i j : Fin N) :
    (fun y => L y i j) =ᶠ[𝓝 z] (fun y => H y i j) :=
  h.mono fun _ hy => (congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) hy).symm
theorem glue_abs (hc : IsMatrixCocycle U R g) (hF : IsFrm U g S1 F PF) (hG : IsFrm U g S2 G PG) (hS1 : IsOpen S1)
    (hS2 : IsOpen S2) {K K₁ K₂ S T : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKS : K ⊆ (S1 ∩ S2) \ (PF ∪ PG)) (hKK : K ⊆ K₁ ∩ K₂) (hCart : CartanLemmaNearIdentity N K K₁ K₂) (hRat : RationalApproximationOn N K)
    (hSb : Bornology.IsBounded S) (hT1 : S ∩ T ⊆ interior K₁ ∩ S1) (hT2 : S \ T ⊆ interior K₂ ∩ S2)
    (hT3 : S ∩ frontier T ⊆ interior K) : HasFrm U g S := by
  obtain ⟨m, w, A, f₁, f₂, hw, hf1, hd1, hf2, hd2, hdR, hrel⟩ :=
    cartan_factorisation_of_frames hc hF hG hS1 hS2 hK hKS hKK hCart hRat
  obtain ⟨x0, hx0⟩ := hKne
  have hZ : {z | z ∈ S ∧ (SimplePoleRationalMatrix w A z).det = 0}.Finite := by
    refine MeromorphicZerosFinite.zeros_finite (x0 := x0) (fun x => meromorphicAt_matrix_det (meromorphicAt_rationalMatrix w A x)) ?_ hSb
    exact (analyticAt_matrix_det₂ (analyticAt_rationalMatrix w A (fun k hk => hw k (hk ▸ hx0)))).continuousAt.eventually_ne (hdR x0 hx0)
  have hP : (PF ∪ PG ∪ Set.range w ∪ {z | z ∈ S ∧ (SimplePoleRationalMatrix w A z).det = 0}).Finite :=
    ((hF.fin.union hG.fin).union (Set.finite_range w)).union hZ
  have hanalyticOutside : ∀ z ∈ interior K₁, ∀ i j, AnalyticAt ℂ (fun y => f₁ y i j) z := fun z hz i j =>
    ((hf1 i j).2).analyticAt (isOpen_interior.mem_nhds hz)
  have hanalyticInside : ∀ z ∈ interior K₂, ∀ i j, AnalyticAt ℂ (fun y => f₂ y i j) z := fun z hz i j =>
    ((hf2 i j).2).analyticAt (isOpen_interior.mem_nhds hz)
  have hKS2 : K ⊆ S2 := fun z hz => (hKS hz).1.2
  have cases : ∀ a z, z ∈ U a → z ∈ S →
      ((fun y => if y ∈ T then F a y * (SimplePoleRationalMatrix w A y)⁻¹ * f₁ y else G a y * f₂ y) =ᶠ[𝓝 z]
        (fun y => G a y * f₂ y) ∧ z ∈ interior K₂ ∧ z ∈ S2) ∨
      ((fun y => if y ∈ T then F a y * (SimplePoleRationalMatrix w A y)⁻¹ * f₁ y else G a y * f₂ y) =ᶠ[𝓝 z]
        (fun y => F a y * (SimplePoleRationalMatrix w A y)⁻¹ * f₁ y) ∧ z ∈ interior K₁ ∧ z ∈ S1) := by
    intro a z ha hz
    have hi : interior (K ∩ U a) = interior K ∩ U a := by
      rw [interior_inter, (hc.op a).interior_eq]
    refine loc_cases (S := S ∩ U a) (K := K ∩ U a) (T := T)
      (fun y hy => hT1 ⟨hy.1.1, hy.2⟩) (fun y hy => hT2 ⟨hy.1.1, hy.2⟩)
      (fun y hy => hi ▸ ⟨hT3 ⟨hy.1.1, hy.2⟩, hy.1.2⟩) (fun y hy => hKK hy.1) (fun y hy => hKS2 hy.1)
      (fun y => rfl) (fun y hy => hrel y hy.1 a hy.2) ⟨hz, ha⟩
  refine ⟨fun a z => if z ∈ T then F a z * (SimplePoleRationalMatrix w A z)⁻¹ * f₁ z else G a z * f₂ z, _, ⟨hP, ?_, ?_, ?_, ?_⟩⟩
  · intro a i j z hz
    rcases cases a z hz.1 hz.2 with ⟨he, hi, hs⟩ | ⟨he, hi, hs⟩
    · exact (meromorphicAt_matrix_mul (fun i j => hG.mer a i j z ⟨hz.1, hs⟩) (fun i j => (hanalyticInside z hi i j).meromorphicAt) i j).congr
        ((ent_ev he i j).filter_mono nhdsWithin_le_nhds)
    · exact (meromorphicAt_matrix_mul (meromorphicAt_matrix_mul (fun i j => hF.mer a i j z ⟨hz.1, hs⟩) (meromorphicAt_matrix_inv fun i j => meromorphicAt_rationalMatrix w A z i j))
        (fun i j => (hanalyticOutside z hi i j).meromorphicAt) i j).congr ((ent_ev he i j).filter_mono nhdsWithin_le_nhds)
  · intro a i j z hz
    have hnP : z ∉ PF ∧ z ∉ PG ∧ (∀ k, w k ≠ z) ∧ (SimplePoleRationalMatrix w A z).det ≠ 0 :=
      ⟨fun h => hz.2 (Or.inl (Or.inl (Or.inl h))), fun h => hz.2 (Or.inl (Or.inl (Or.inr h))),
       fun k hk => hz.2 (Or.inl (Or.inr ⟨k, hk⟩)), fun h => hz.2 (Or.inr ⟨hz.1.2, h⟩)⟩
    refine AnalyticAt.analyticWithinAt ?_
    rcases cases a z hz.1.1 hz.1.2 with ⟨he, hi, hs⟩ | ⟨he, hi, hs⟩
    · exact (analyticAt_matrix_mul (analyticAt_frame hc hG hS2 hz.1.1 hs hnP.2.1) (hanalyticInside z hi) i j).congr (ent_ev he i j)
    · exact (analyticAt_matrix_mul (analyticAt_matrix_mul (analyticAt_frame hc hF hS1 hz.1.1 hs hnP.1) (analyticAt_matrix_inv (analyticAt_rationalMatrix w A hnP.2.2.1) hnP.2.2.2))
        (hanalyticOutside z hi) i j).congr (ent_ev he i j)
  · intro a z hz
    have hdz : (SimplePoleRationalMatrix w A z).det ≠ 0 := fun h => hz.2 (Or.inr ⟨hz.1.2, h⟩)
    by_cases hT : z ∈ T
    · have hs := hT1 ⟨hz.1.2, hT⟩
      simp only [if_pos hT, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_ne_zero (mul_ne_zero (hF.det a z ⟨⟨hz.1.1, hs.2⟩, fun h => hz.2 (Or.inl (Or.inl (Or.inl h)))⟩)
        (inv_ne_zero hdz)) (hd1 z (interior_subset hs.1))
    · have hs := hT2 ⟨hz.1.2, hT⟩
      simp only [if_neg hT, Matrix.det_mul]
      exact mul_ne_zero (hG.det a z ⟨⟨hz.1.1, hs.2⟩, fun h => hz.2 (Or.inl (Or.inl (Or.inr h)))⟩)
        (hd2 z (interior_subset hs.1))
  · intro a b z hz
    by_cases hT : z ∈ T
    · have hs := hT1 ⟨hz.1.2, hT⟩
      simp only [if_pos hT]
      rw [hF.rel a b z ⟨⟨hz.1.1, hs.2⟩, fun h => hz.2 (Or.inl (Or.inl (Or.inl h)))⟩]
      simp only [mul_assoc]
    · have hs := hT2 ⟨hz.1.2, hT⟩
      simp only [if_neg hT]
      rw [hG.rel a b z ⟨⟨hz.1.1, hs.2⟩, fun h => hz.2 (Or.inl (Or.inl (Or.inr h)))⟩]
      simp only [mul_assoc]
end MatrixFrameGluing
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology Set
namespace UniformisedCohomology
namespace RectangleGapInterval
open CartanRationalStep MatrixFrameGluing
theorem rect_eq (a b p q : ℝ) : Rect a b p q = Ioo a b ×ℂ Ioo p q := by
  ext z; simp [Rect, Complex.mem_reProdIm, and_assoc]
theorem closedRect_eq_reProdIm (a b p q : ℝ) : ClosedRectangle a b p q = Icc a b ×ℂ Icc p q := by
  ext z; simp [ClosedRectangle, Complex.mem_reProdIm, and_assoc]
theorem leftHalfStrip_eq_reProdIm (b p q : ℝ) : ClosedLeftHalfStrip b p q = Iic b ×ℂ Icc p q := by
  ext z; simp [ClosedLeftHalfStrip, Complex.mem_reProdIm]
theorem rightHalfStrip_eq_reProdIm (a p q : ℝ) : ClosedRightHalfStrip a p q = Ici a ×ℂ Icc p q := by
  ext z; simp [ClosedRightHalfStrip, Complex.mem_reProdIm]
theorem rect_open (a b p q : ℝ) : IsOpen (Rect a b p q) := by
  rw [rect_eq]; exact isOpen_Ioo.reProdIm isOpen_Ioo
theorem rect_bdd (a b p q : ℝ) : Bornology.IsBounded (Rect a b p q) := by
  rw [rect_eq]; exact Metric.isBounded_Ioo a b |>.reProdIm (Metric.isBounded_Ioo p q)
theorem isCompact_closedRect (a b p q : ℝ) : IsCompact (ClosedRectangle a b p q) := by
  rw [closedRect_eq_reProdIm]; exact isCompact_Icc.reProdIm isCompact_Icc
theorem exists_interval_avoiding_finite {X : Set ℝ} (hX : X.Finite) {b' b : ℝ} (h : b' < b) :
    ∃ c0 c1, b' < c0 ∧ c0 < c1 ∧ c1 < b ∧ ∀ x ∈ X, x < c0 ∨ c1 < x := by
  have hO : IsOpen (Ioo b' b \ X) := isOpen_Ioo.sdiff hX.isClosed
  obtain ⟨x, hx⟩ := ((Set.Ioo_infinite h).sdiff hX).nonempty
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hO x hx
  have m1 : x - r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  have m2 : x + r / 2 ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨x - r / 2, x + r / 2, (hb m1).1.1, by linarith, (hb m2).1.2, fun y hy => ?_⟩
  by_contra hc
  push Not at hc
  have : y ∈ Metric.ball x r := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hc.1, hc.2]
  exact (hb this).2 hy
end RectangleGapInterval
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology Set
namespace UniformisedCohomology
namespace HalfStripInterior
open CartanRationalStep MatrixFrameGluing RectangleGapInterval
theorem mem_interior_leftHalfStrip {c1 p q : ℝ} {z : ℂ} (h1 : z.re < c1) (h2 : p < z.im) (h3 : z.im < q) :
    z ∈ interior (ClosedLeftHalfStrip c1 p q) := by
  rw [leftHalfStrip_eq_reProdIm, Complex.interior_reProdIm, interior_Iic, interior_Icc]; exact ⟨h1, h2, h3⟩
theorem mem_interior_rightHalfStrip {c0 p q : ℝ} {z : ℂ} (h1 : c0 < z.re) (h2 : p < z.im) (h3 : z.im < q) :
    z ∈ interior (ClosedRightHalfStrip c0 p q) := by
  rw [rightHalfStrip_eq_reProdIm, Complex.interior_reProdIm, interior_Ici, interior_Icc]; exact ⟨h1, h2, h3⟩
theorem mem_interior_closedRect {a b p q : ℝ} {z : ℂ} (h1 : a < z.re) (h1' : z.re < b) (h2 : p < z.im) (h3 : z.im < q) :
    z ∈ interior (ClosedRectangle a b p q) := by
  rw [closedRect_eq_reProdIm, Complex.interior_reProdIm, interior_Icc, interior_Icc]; exact ⟨⟨h1, h1'⟩, h2, h3⟩
end HalfStripInterior
open CartanRationalStep MatrixFrameGluing RectangleGapInterval HalfStripInterior in
theorem frame_gluing_rectangle_of_cartan (hC : CartanLemmaRectangle) (hRt : StRatR) : StGlueR := by
  intro N ι _ U R g hc a b b' c p q p' q' hab' hb'b hbc hpp' hp'q' hq'q ⟨F, PF, hF⟩ ⟨G, PG, hG⟩
  obtain ⟨c0, c1, h1, h2, h3, hX⟩ := exists_interval_avoiding_finite ((hF.fin.union hG.fin).image Complex.re) hb'b
  refine glue_abs (K := ClosedRectangle c0 c1 p' q') (K₁ := ClosedLeftHalfStrip c1 p' q') (K₂ := ClosedRightHalfStrip c0 p' q')
    (T := {z : ℂ | z.re < (c0 + c1) / 2}) hc hF hG (rect_open _ _ _ _) (rect_open _ _ _ _) (isCompact_closedRect _ _ _ _)
    ⟨⟨c0, p'⟩, ?_⟩ ?_ ?_ (hC N c0 c1 p' q' h2 hp'q')
    (fun V τ hV hKV hτ ε hε => hRt N V τ c0 c1 p' q' hV hKV hτ ε hε) (rect_bdd _ _ _ _) ?_ ?_ ?_
  · exact ⟨le_rfl, h2.le, le_rfl, hp'q'.le⟩
  · rintro z ⟨hz1, hz2, hz3, hz4⟩
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
      fun hm => ?_⟩
    rcases hX z.re ⟨z, hm, rfl⟩ with h | h <;> linarith
  · rintro z ⟨hz1, hz2, hz3, hz4⟩
    exact ⟨⟨hz2, hz3, hz4⟩, ⟨hz1, hz3, hz4⟩⟩
  · rintro z ⟨⟨hz1, hz2, hz3, hz4⟩, hT⟩
    have hT' : z.re < (c0 + c1) / 2 := hT
    exact ⟨mem_interior_leftHalfStrip (by linarith) hz3 hz4, ⟨hz1, by linarith, by linarith, by linarith⟩⟩
  · rintro z ⟨⟨hz1, hz2, hz3, hz4⟩, hT⟩
    have hT' : (c0 + c1) / 2 ≤ z.re := not_lt.1 hT
    exact ⟨mem_interior_rightHalfStrip (by linarith) hz3 hz4, ⟨by linarith, hz2, by linarith, by linarith⟩⟩
  · rintro z ⟨⟨hz1, hz2, hz3, hz4⟩, hF'⟩
    have he : z.re = (c0 + c1) / 2 :=
      frontier_lt_subset_eq Complex.continuous_re continuous_const hF'
    exact mem_interior_closedRect (by linarith) (by linarith) hz3 hz4
end UniformisedCohomology
end
end
section
noncomputable section
open Filter Topology Set
namespace UniformisedCohomology
namespace PlaneRotationCoordinates
open CartanRationalStep MatrixFrameGluing RectangleGapInterval HalfStripInterior CartanRotation
theorem rot_re (w : ℂ) : (-Complex.I * w).re = w.im := by simp
theorem rot_im (w : ℂ) : (-Complex.I * w).im = -w.re := by simp
theorem rot_ne : -Complex.I ≠ 0 := neg_ne_zero.2 Complex.I_ne_zero
theorem mem_interior_preimage_neg_I_mul {K : Set ℂ} {w : ℂ} (h : -Complex.I * w ∈ interior K) :
    w ∈ interior ((fun y => -Complex.I * y) ⁻¹' K) := by
  have := int_pre' rot_ne h
  rwa [← mul_assoc, inv_mul_cancel₀ rot_ne, one_mul] at this
end PlaneRotationCoordinates
open CartanRationalStep MatrixFrameGluing RectangleGapInterval HalfStripInterior CartanRotation PlaneRotationCoordinates in
theorem frame_gluing_vertical_of_cartan (hC : CartanLemmaRectangle) (hRt : StRatR) : StGlueV := by
  intro N ι _ U R g hc a b b' c p q p' q' hab' hb'b hbc hpp' hp'q' hq'q ⟨F, PF, hF⟩ ⟨G, PG, hG⟩
  obtain ⟨c0, c1, h1, h2, h3, hX⟩ := exists_interval_avoiding_finite ((hF.fin.union hG.fin).image Complex.im) hb'b
  refine glue_abs (K := (fun y => -Complex.I * y) ⁻¹' ClosedRectangle c0 c1 (-q') (-p'))
    (K₁ := (fun y => -Complex.I * y) ⁻¹' ClosedLeftHalfStrip c1 (-q') (-p')) (K₂ := (fun y => -Complex.I * y) ⁻¹' ClosedRightHalfStrip c0 (-q') (-p'))
    (T := {z : ℂ | z.im < (c0 + c1) / 2}) hc hF hG (rect_open _ _ _ _) (rect_open _ _ _ _)
    ((Homeomorph.mulLeft₀ (-Complex.I) rot_ne).isCompact_preimage.2 (isCompact_closedRect _ _ _ _))
    ⟨⟨p', c0⟩, ?_⟩ ?_ ?_ (cartanLemmaNearIdentity_preimage_mul rot_ne (hC N c0 c1 (-q') (-p') h2 (by linarith)))
    (rat_rot rot_ne (fun V τ hV hKV hτ ε hε => hRt N V τ c0 c1 (-q') (-p') hV hKV hτ ε hε)) (rect_bdd _ _ _ _)
    ?_ ?_ ?_
  · show _ ∈ ClosedRectangle _ _ _ _
    simp only [ClosedRectangle, mem_ofPred_eq, rot_re, rot_im]
    exact ⟨le_rfl, h2.le, by linarith, le_rfl⟩
  · intro z hz
    have hz' : _ ∈ ClosedRectangle _ _ _ _ := hz
    simp only [ClosedRectangle, mem_ofPred_eq, rot_re, rot_im] at hz'
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hz'
    refine ⟨⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith, by linarith, by linarith⟩⟩,
      fun hm => ?_⟩
    rcases hX z.im ⟨z, hm, rfl⟩ with h | h <;> linarith
  · intro z hz
    have hz' : _ ∈ ClosedRectangle _ _ _ _ := hz
    simp only [ClosedRectangle, mem_ofPred_eq, rot_re, rot_im] at hz'
    obtain ⟨hz1, hz2, hz3, hz4⟩ := hz'
    refine ⟨?_, ?_⟩
    · show _ ∈ ClosedLeftHalfStrip _ _ _; simp only [ClosedLeftHalfStrip, mem_ofPred_eq, rot_re, rot_im]; exact ⟨hz2, hz3, hz4⟩
    · show _ ∈ ClosedRightHalfStrip _ _ _; simp only [ClosedRightHalfStrip, mem_ofPred_eq, rot_re, rot_im]; exact ⟨hz1, hz3, hz4⟩
  · rintro z ⟨⟨hz1, hz2, hz3, hz4⟩, hT⟩
    have hT' : z.im < (c0 + c1) / 2 := hT
    refine ⟨mem_interior_preimage_neg_I_mul (mem_interior_leftHalfStrip ?_ ?_ ?_), ⟨by linarith, by linarith, hz3, by linarith⟩⟩ <;> simp only [rot_re, rot_im] <;> linarith
  · rintro z ⟨⟨hz1, hz2, hz3, hz4⟩, hT⟩
    have hT' : (c0 + c1) / 2 ≤ z.im := not_lt.1 hT
    refine ⟨mem_interior_preimage_neg_I_mul (mem_interior_rightHalfStrip ?_ ?_ ?_), ⟨by linarith, by linarith, by linarith, hz4⟩⟩ <;> simp only [rot_re, rot_im] <;> linarith
  · rintro z ⟨⟨hz1, hz2, hz3, hz4⟩, hF'⟩
    have he : z.im = (c0 + c1) / 2 :=
      frontier_lt_subset_eq Complex.continuous_im continuous_const hF'
    refine mem_interior_preimage_neg_I_mul (mem_interior_closedRect ?_ ?_ ?_ ?_) <;> simp only [rot_re, rot_im] <;> linarith
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace SegmentCauchyIntegral
open Complex Set MeasureTheory Filter Topology
open scoped Interval

variable {u v : ℝ}

theorem aestronglyMeasurable_mul_of_continuousOn {A h : ℝ → ℂ} (huv : u ≤ v) (hA : ContinuousOn A (Icc u v)) (hh : Measurable h) :
    AEStronglyMeasurable (fun t => A t * h t) (volume.restrict (Ι u v)) := by
  refine AEStronglyMeasurable.mul ?_ hh.aestronglyMeasurable
  rw [uIoc_of_le huv]
  exact (hA.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self

theorem intervalIntegrable_of_norm_le {f : ℝ → ℂ} (hm : AEStronglyMeasurable f (volume.restrict (Ι u v))) (C : ℝ)
    (h : ∀ t ∈ Ι u v, ‖f t‖ ≤ C) : IntervalIntegrable f volume u v := by
  refine (intervalIntegrable_const (c := (C : ℂ))).mono_fun hm ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun t ht => ?_)
  simp only [norm_real, Real.norm_eq_abs]
  exact (h t ht).trans (le_abs_self C)

theorem mem_Icc_of {t : ℝ} (huv : u ≤ v) (ht : t ∈ Ι u v) : t ∈ Icc u v := by
  rw [uIoc_of_le huv] at ht
  exact Ioc_subset_Icc_self ht

theorem kbound {k : ℂ → ℂ} {L M : ℝ} (hL0 : 0 ≤ L) (hL : ∀ w x, ‖k w - k x‖ ≤ L * ‖w - x‖)
    {a w x : ℂ} (ha : ‖a‖ ≤ M) : ‖(k w - k x) * a * (w - x)⁻¹‖ ≤ L * M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans ha
  rw [norm_mul, norm_mul, norm_inv]
  by_cases h : w = x
  · simp [h]; positivity
  have hp : 0 < ‖w - x‖ := norm_pos_iff.2 (sub_ne_zero.2 h)
  calc ‖k w - k x‖ * ‖a‖ * ‖w - x‖⁻¹ ≤ (L * ‖w - x‖) * M * ‖w - x‖⁻¹ := by gcongr; exact hL w x
    _ = L * M := by field_simp

theorem cont_k {k : ℂ → ℂ} {L M : ℝ} (hk : Continuous k) (hL0 : 0 ≤ L) (hL : ∀ w x, ‖k w - k x‖ ≤ L * ‖w - x‖)
    {A γ : ℝ → ℂ} (huv : u ≤ v) (hA : ContinuousOn A (Icc u v)) (hM : ∀ t ∈ Icc u v, ‖A t‖ ≤ M)
    (hγ : Continuous γ) (hinj : Function.Injective γ) :
    Continuous fun x => ∫ t in u..v, (k (γ t) - k x) * A t * (γ t - x)⁻¹ := by
  rw [continuous_iff_continuousAt]
  intro x0
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => L * M) ?_ ?_
    intervalIntegrable_const ?_
  · exact Eventually.of_forall fun x => aestronglyMeasurable_mul_of_continuousOn huv (((hk.comp hγ).sub continuous_const).continuousOn.mul hA)
      (hγ.measurable.sub measurable_const).inv
  · exact Eventually.of_forall fun x => ae_of_all _ fun t ht => kbound hL0 hL (hM t (mem_Icc_of huv ht))
  · have hae : ∀ᵐ t ∂(volume : Measure ℝ), γ t ≠ x0 := by
      by_cases hx : ∃ s, γ s = x0
      · obtain ⟨s, hs⟩ := hx
        filter_upwards [Measure.ae_ne volume s] with t ht
        exact fun e => ht (hinj (e.trans hs.symm))
      · exact ae_of_all _ (not_exists.1 hx)
    filter_upwards [hae] with t ht _
    have hne : γ t - x0 ≠ 0 := sub_ne_zero.2 ht
    exact ((continuousAt_const.sub hk.continuousAt).mul continuousAt_const).mul
      ((continuousAt_const.sub continuousAt_id).inv₀ hne)

theorem diff_seg {g γ : ℝ → ℂ} {M δ : ℝ} (huv : u ≤ v) (hg : ContinuousOn g (Icc u v))
    (hM : ∀ t ∈ Icc u v, ‖g t‖ ≤ M) (hγ : Continuous γ) {z0 : ℂ} (hδ : 0 < δ)
    (hfar : ∀ t ∈ Icc u v, g t ≠ 0 → δ ≤ ‖γ t - z0‖) :
    DifferentiableAt ℂ (fun z => ∫ t in u..v, g t * (γ t - z)⁻¹) z0 := by
  have key : ∀ t ∈ Icc u v, ∀ x ∈ Metric.ball z0 (δ / 2), g t ≠ 0 → δ / 2 ≤ ‖γ t - x‖ := by
    intro t ht x hx h0
    have h1 := hfar t ht h0
    have h2 : ‖x - z0‖ < δ / 2 := by rwa [← dist_eq_norm]
    have h3 : ‖γ t - z0‖ ≤ ‖γ t - x‖ + ‖x - z0‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    linarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM u ⟨le_rfl, huv⟩)
  have hz0 : z0 ∈ Metric.ball z0 (δ / 2) := Metric.mem_ball_self (by positivity)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F' := fun x t => g t * ((γ t - x) ^ 2)⁻¹) (bound := fun _ => M * ((δ / 2) ^ 2)⁻¹)
    (Metric.ball_mem_nhds z0 (by positivity : 0 < δ / 2))
    (Eventually.of_forall fun x => aestronglyMeasurable_mul_of_continuousOn huv hg (hγ.measurable.sub measurable_const).inv)
    (intervalIntegrable_of_norm_le (aestronglyMeasurable_mul_of_continuousOn huv hg (hγ.measurable.sub measurable_const).inv) (M * (δ / 2)⁻¹) ?_)
    (aestronglyMeasurable_mul_of_continuousOn huv hg ((hγ.measurable.sub measurable_const).pow_const 2).inv) ?_ intervalIntegrable_const
    ?_).2.differentiableAt
  · intro t ht
    have ht' := mem_Icc_of huv ht
    by_cases h0 : g t = 0
    · simp [h0]; positivity
    have hk := key t ht' z0 hz0 h0
    simp only [Pi.inv_apply, Pi.sub_apply]
    rw [norm_mul, norm_inv]
    exact mul_le_mul (hM t ht') (inv_anti₀ (by positivity) hk) (by positivity) hM0
  · refine ae_of_all _ fun t ht x hx => ?_
    have ht' := mem_Icc_of huv ht
    by_cases h0 : g t = 0
    · simp [h0]; positivity
    have hk := key t ht' x hx h0
    rw [norm_mul, norm_inv, norm_pow]
    exact mul_le_mul (hM t ht') (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hk 2))
      (by positivity) hM0
  · refine ae_of_all _ fun t ht x hx => ?_
    have ht' := mem_Icc_of huv ht
    by_cases h0 : g t = 0
    · simp only [h0, zero_mul]
      exact hasDerivAt_const x 0
    have hne : γ t - x ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) (key t ht' x hx h0))
    have := (((hasDerivAt_id x).const_sub (γ t)).inv hne).const_mul (g t)
    have e : g t * ((γ t - x) ^ 2)⁻¹ = g t * (-(-1) / (γ t - id x) ^ 2) := by simp
    rw [e]
    exact this

end SegmentCauchyIntegral
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace CircleCauchyIntegral
open Complex Set Metric MeasureTheory Filter Topology SegmentCauchyIntegral
open scoped Real

def CircleCauchyIntegral₂ (ρ : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := (2 * π * I)⁻¹ * ∮ ζ in C(0, ρ), (ζ - z)⁻¹ * φ ζ

variable {ρ : ℝ} {φ : ℂ → ℂ}

theorem cauchyIntegral_eq_integral (ρ : ℝ) (φ : ℂ → ℂ) (z : ℂ) : CircleCauchyIntegral₂ ρ φ z = (2 * π * I)⁻¹ *
    ∫ θ in 0..2 * π, (circleMap 0 ρ θ * I * φ (circleMap 0 ρ θ)) * (circleMap 0 ρ θ - z)⁻¹ := by
  simp only [CircleCauchyIntegral₂, circleIntegral, deriv_circleMap, smul_eq_mul]
  congr 2; funext θ; ring

theorem ne_circ (hz : ‖z‖ ≠ ρ) : ∀ ζ ∈ sphere (0 : ℂ) ρ, ζ - z ≠ 0 := fun ζ hζ e => by
  rw [sub_eq_zero] at e
  rw [mem_sphere_zero_iff_norm, e] at hζ
  exact hz hζ

theorem differentiableAt_cauchyIntegral (hρ : 0 < ρ) (hφ : ContinuousOn φ (sphere 0 ρ)) {B : ℝ} (hB : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖φ ζ‖ ≤ B)
    {z0 : ℂ} (hz : ‖z0‖ ≠ ρ) : DifferentiableAt ℂ (CircleCauchyIntegral₂ ρ φ) z0 := by
  have e : CircleCauchyIntegral₂ ρ φ = fun z => (2 * π * I)⁻¹ *
      ∫ θ in 0..2 * π, (circleMap 0 ρ θ * I * φ (circleMap 0 ρ θ)) * (circleMap 0 ρ θ - z)⁻¹ :=
    funext fun z => cauchyIntegral_eq_integral ρ φ z
  rw [e]
  refine (diff_seg (u := 0) (v := 2 * π) (by positivity)
    (g := fun θ => circleMap 0 ρ θ * I * φ (circleMap 0 ρ θ)) (γ := circleMap 0 ρ)
    (((continuous_circleMap 0 ρ).mul continuous_const).continuousOn.mul
      (hφ.comp (continuous_circleMap 0 ρ).continuousOn fun θ _ => circleMap_mem_sphere 0 hρ.le θ))
    (M := ρ * B) (fun θ _ => ?_) (continuous_circleMap 0 ρ) (δ := |ρ - ‖z0‖|)
    (abs_pos.2 (sub_ne_zero.2 (Ne.symm hz))) (fun θ _ _ => ?_)).const_mul _
  · rw [norm_mul, norm_mul, norm_I, mul_one, norm_circleMap_zero, abs_of_pos hρ]
    exact mul_le_mul_of_nonneg_left (hB _ (circleMap_mem_sphere 0 hρ.le θ)) hρ.le
  · have := abs_norm_sub_norm_le (circleMap 0 ρ θ) z0
    rwa [norm_circleMap_zero, abs_of_pos hρ] at this

theorem norm_cauchyIntegral_le₂ (hρ : 0 < ρ) {B δ : ℝ} (hδ : 0 < δ) (hB : ∀ ζ ∈ sphere (0 : ℂ) ρ, ‖φ ζ‖ ≤ B) {z : ℂ}
    (hz : ∀ ζ ∈ sphere (0 : ℂ) ρ, δ ≤ ‖ζ - z‖) : ‖CircleCauchyIntegral₂ ρ φ z‖ ≤ ρ * (δ⁻¹ * B) := by
  have h := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (c := 0) hρ.le
    (f := fun ζ => (ζ - z)⁻¹ * φ ζ) (C := δ⁻¹ * B) (fun ζ hζ => by
      rw [norm_mul, norm_inv]
      have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ζ hζ)
      exact mul_le_mul (inv_anti₀ hδ (hz ζ hζ)) (hB ζ hζ) (norm_nonneg _) (by positivity))
  rw [smul_eq_mul] at h
  exact h

theorem cauchyIntegral_sub (hρ : 0 < ρ) {ψ : ℂ → ℂ} (hφ : ContinuousOn φ (sphere 0 ρ)) (hψ : ContinuousOn ψ (sphere 0 ρ))
    {z : ℂ} (hz : ‖z‖ ≠ ρ) : CircleCauchyIntegral₂ ρ (φ - ψ) z = CircleCauchyIntegral₂ ρ φ z - CircleCauchyIntegral₂ ρ ψ z := by
  have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 ρ) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (ne_circ hz)
  simp only [CircleCauchyIntegral₂, Pi.sub_apply, mul_sub]
  rw [circleIntegral.integral_sub (f := fun ζ => (ζ - z)⁻¹ * φ ζ) (g := fun ζ => (ζ - z)⁻¹ * ψ ζ)
    ((hW.mul hφ).circleIntegrable hρ.le) ((hW.mul hψ).circleIntegrable hρ.le), mul_sub]

theorem circleIntegral_dslope_eq (hρ : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≠ ρ) (hφ : ContinuousOn φ (sphere 0 ρ)) :
    (∮ ζ in C(0, ρ), dslope φ z ζ) =
      (∮ ζ in C(0, ρ), (ζ - z)⁻¹ * φ ζ) - φ z * ∮ ζ in C(0, ρ), (ζ - z)⁻¹ := by
  have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere 0 ρ) :=
    (continuousOn_id.sub continuousOn_const).inv₀ (ne_circ hz)
  rw [circleIntegral.integral_congr hρ.le (g := fun ζ => (ζ - z)⁻¹ * φ ζ - φ z * (ζ - z)⁻¹) (fun ζ hζ => ?_)]
  · rw [circleIntegral.integral_sub (f := fun ζ => (ζ - z)⁻¹ * φ ζ) (g := fun ζ => φ z * (ζ - z)⁻¹)
      ((hW.mul hφ).circleIntegrable hρ.le) ((continuousOn_const.mul hW).circleIntegrable hρ.le),
      circleIntegral.integral_const_mul]
  · have hne : ζ ≠ z := sub_ne_zero.1 (ne_circ hz ζ hζ)
    simp only
    rw [dslope_of_ne _ hne, slope_def_field, div_eq_mul_inv]
    ring

end CircleCauchyIntegral
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace AnnulusSplittingHolomorphic
open Complex Set Metric Filter Topology CircleCauchyIntegral
open scoped Real

def OpenAnnulus (r R : ℝ) : Set ℂ := {z | r < ‖z‖ ∧ ‖z‖ < R}

def AnnulusOuterPart (r R : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ (r + R) / 2 then φ z - CircleCauchyIntegral₂ R φ z else -CircleCauchyIntegral₂ r φ z
def AnnulusInnerPart (r R : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ (r + R) / 2 then CircleCauchyIntegral₂ R φ z else φ z + CircleCauchyIntegral₂ r φ z

variable {r R : ℝ} {φ : ℂ → ℂ}

theorem closedAnnulus_eq_diff (r R : ℝ) : ClosedAnnulus r R = closedBall (0 : ℂ) R \ ball 0 r := by
  ext w; simp [ClosedAnnulus, and_comm]

theorem oAnn_eq (r R : ℝ) : OpenAnnulus r R = ball (0 : ℂ) R \ closedBall 0 r := by
  ext w; simp [OpenAnnulus, and_comm]

theorem isOpen_oAnn : IsOpen (OpenAnnulus r R) := by
  rw [oAnn_eq]; exact isOpen_ball.sdiff isClosed_closedBall

theorem oAnn_sub : OpenAnnulus r R ⊆ ClosedAnnulus r R := fun _ hw => ⟨hw.1.le, hw.2.le⟩

theorem laurent (hr : 0 < r) (hrR : r < R) (hc : ContinuousOn φ (ClosedAnnulus r R))
    (hd : DifferentiableOn ℂ φ (OpenAnnulus r R)) {z : ℂ} (hz : z ∈ OpenAnnulus r R) : φ z = CircleCauchyIntegral₂ R φ z - CircleCauchyIntegral₂ r φ z := by
  have hN : ClosedAnnulus r R ∈ 𝓝 z := mem_of_superset (isOpen_oAnn.mem_nhds hz) oAnn_sub
  have hdz : DifferentiableAt ℂ φ z := hd.differentiableAt (isOpen_oAnn.mem_nhds hz)
  have hc' : ContinuousOn (dslope φ z) (ClosedAnnulus r R) := (continuousOn_dslope hN).2 ⟨hc, hdz⟩
  have h := circleIntegral_eq_of_differentiable_on_annulus_off_countable (c := 0) hr hrR.le
    (countable_singleton z) (by rw [← closedAnnulus_eq_diff]; exact hc') (fun x hx =>
      (differentiableAt_dslope_of_ne hx.2).2 (hd.differentiableAt (isOpen_oAnn.mem_nhds (by
        rw [oAnn_eq]; exact hx.1))))
  have hsR : sphere (0 : ℂ) R ⊆ ClosedAnnulus r R := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw; exact ⟨by rw [hw]; exact hrR.le, hw.le⟩
  have hsr : sphere (0 : ℂ) r ⊆ ClosedAnnulus r R := fun w hw => by
    rw [mem_sphere_zero_iff_norm] at hw; exact ⟨hw.ge, by rw [hw]; exact hrR.le⟩
  have I0 : (∮ ζ in C(0, r), (ζ - z)⁻¹) = 0 := by
    have hne : ∀ ζ ∈ closedBall (0 : ℂ) r, ζ - z ≠ 0 := fun ζ hζ e => by
      rw [sub_eq_zero] at e
      rw [mem_closedBall_zero_iff, e] at hζ
      linarith [hz.1]
    exact circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty
      ((continuousOn_id.sub continuousOn_const).inv₀ hne) (fun x hx =>
        (differentiableAt_id.sub_const z).inv (hne x (ball_subset_closedBall hx.1)))
  rw [circleIntegral_dslope_eq (by linarith) (ne_of_lt hz.2) (hc.mono hsR), circleIntegral_dslope_eq hr (ne_of_gt hz.1) (hc.mono hsr),
    circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hz.2), I0] at h
  have key : (∮ ζ in C(0, R), (ζ - z)⁻¹ * φ ζ) - (∮ ζ in C(0, r), (ζ - z)⁻¹ * φ ζ) = 2 * π * I * φ z := by
    linear_combination h
  simp only [CircleCauchyIntegral₂]
  rw [← mul_sub, key, inv_mul_cancel_left₀ two_pi_I_ne_zero]

theorem sph_sub {ρ : ℝ} (h1 : r ≤ ρ) (h2 : ρ ≤ R) : sphere (0 : ℂ) ρ ⊆ ClosedAnnulus r R := fun w hw => by
  rw [mem_sphere_zero_iff_norm] at hw; exact ⟨by rw [hw]; exact h1, by rw [hw]; exact h2⟩

section
variable (hr : 0 < r) (hrR : r < R) (hc : ContinuousOn φ (ClosedAnnulus r R)) (hd : DifferentiableOn ℂ φ (OpenAnnulus r R))
  {B : ℝ} (hB : ∀ z ∈ ClosedAnnulus r R, ‖φ z‖ ≤ B)
include hr hrR hc hd hB

theorem differentiableAt_circleCauchyIntegral {z : ℂ} (hz : ‖z‖ ≠ R) : DifferentiableAt ℂ (CircleCauchyIntegral₂ R φ) z :=
  differentiableAt_cauchyIntegral (by linarith) (hc.mono (sph_sub hrR.le le_rfl)) (fun ζ hζ =>
    hB ζ (sph_sub hrR.le le_rfl hζ)) hz

theorem Icr_diff {z : ℂ} (hz : ‖z‖ ≠ r) : DifferentiableAt ℂ (CircleCauchyIntegral₂ r φ) z :=
  differentiableAt_cauchyIntegral hr (hc.mono (sph_sub le_rfl hrR.le)) (fun ζ hζ =>
    hB ζ (sph_sub le_rfl hrR.le hζ)) hz

omit hB in
theorem PA_eq_neg_cauchyIntegral {z : ℂ} (hz : r < ‖z‖) : AnnulusOuterPart r R φ z = -CircleCauchyIntegral₂ r φ z := by
  unfold AnnulusOuterPart
  split_ifs with h
  · rw [laurent hr hrR hc hd ⟨hz, by linarith⟩]; ring
  · rfl

omit hB in
theorem QA_eq_cauchyIntegral {z : ℂ} (hz : ‖z‖ < R) : AnnulusInnerPart r R φ z = CircleCauchyIntegral₂ R φ z := by
  unfold AnnulusInnerPart
  split_ifs with h
  · rfl
  · rw [laurent hr hrR hc hd ⟨by linarith, hz⟩]; ring

theorem holC_PA : ContinuousHolomorphicOn {z : ℂ | r ≤ ‖z‖} (AnnulusOuterPart r R φ) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousOn (AnnulusOuterPart r R φ) {z : ℂ | r ≤ ‖z‖ ∧ ‖z‖ ≤ (r + R) / 2} := by
      refine ContinuousOn.congr (f := fun z => φ z - CircleCauchyIntegral₂ R φ z) ((hc.mono fun z hz => ⟨hz.1, by linarith [hz.2]⟩).sub
        fun z hz => (differentiableAt_circleCauchyIntegral hr hrR hc hd hB (by linarith [hz.2])).continuousAt.continuousWithinAt) ?_
      intro z hz; simp only [AnnulusOuterPart, if_pos hz.2]
    have h2 : ContinuousOn (AnnulusOuterPart r R φ) {z : ℂ | (r + R) / 2 ≤ ‖z‖} := by
      refine ContinuousOn.congr (f := fun z => -CircleCauchyIntegral₂ r φ z) (fun z hz =>
        (Icr_diff hr hrR hc hd hB (by linarith [show (r + R) / 2 ≤ ‖z‖ from hz])).neg.continuousAt.continuousWithinAt) ?_
      intro z hz; exact PA_eq_neg_cauchyIntegral hr hrR hc hd (by linarith [show (r + R) / 2 ≤ ‖z‖ from hz])
    refine (h1.union_of_isClosed h2 ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) (isClosed_le continuous_const continuous_norm)).mono ?_
    intro z hz
    rcases le_total ‖z‖ ((r + R) / 2) with h | h
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr h
  · have e : {z : ℂ | r ≤ ‖z‖} = (ball 0 r)ᶜ := by ext z; simp
    have hi : interior {z : ℂ | r ≤ ‖z‖} ⊆ {z : ℂ | r < ‖z‖} := by
      rw [e, interior_compl, closure_ball 0 hr.ne']
      intro z hz; simpa using hz
    refine DifferentiableOn.mono (fun z hz => ?_) hi
    have hz' : r < ‖z‖ := hz
    refine ((Icr_diff hr hrR hc hd hB hz'.ne').neg.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz'] with w hw
    exact PA_eq_neg_cauchyIntegral hr hrR hc hd hw

theorem holC_QA : ContinuousHolomorphicOn (closedBall (0 : ℂ) R) (AnnulusInnerPart r R φ) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousOn (AnnulusInnerPart r R φ) {z : ℂ | ‖z‖ ≤ (r + R) / 2} := by
      refine ContinuousOn.congr (f := fun z => CircleCauchyIntegral₂ R φ z) (fun z hz =>
        (differentiableAt_circleCauchyIntegral hr hrR hc hd hB (by linarith [show ‖z‖ ≤ (r + R) / 2 from hz])).continuousAt.continuousWithinAt) ?_
      intro z hz; simp only [AnnulusInnerPart, if_pos (show ‖z‖ ≤ (r + R) / 2 from hz)]
    have h2 : ContinuousOn (AnnulusInnerPart r R φ) {z : ℂ | (r + R) / 2 ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
      refine ContinuousOn.congr (f := fun z => φ z + CircleCauchyIntegral₂ r φ z) ((hc.mono fun z hz => ⟨by linarith [hz.1], hz.2⟩).add
        fun z hz => (Icr_diff hr hrR hc hd hB (by linarith [hz.1])).continuousAt.continuousWithinAt) ?_
      intro z hz
      by_cases h : ‖z‖ ≤ (r + R) / 2
      · simp only [AnnulusInnerPart, if_pos h]
        rw [laurent hr hrR hc hd ⟨by linarith [hz.1], by linarith⟩]; ring
      · simp only [AnnulusInnerPart, if_neg h]
    refine (h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))).mono ?_
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    rcases le_total ‖z‖ ((r + R) / 2) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, hz⟩
  · rw [interior_closedBall 0 (by linarith : R ≠ 0)]
    intro z hz
    have hz' : ‖z‖ < R := mem_ball_zero_iff.1 hz
    refine ((differentiableAt_circleCauchyIntegral hr hrR hc hd hB hz'.ne).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact QA_eq_cauchyIntegral hr hrR hc hd (mem_ball_zero_iff.1 hw)

end

end AnnulusSplittingHolomorphic
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace AnnulusSplittingBound
open Complex Set Metric CircleCauchyIntegral AnnulusSplittingHolomorphic
open scoped Real

variable {r R : ℝ} {φ : ℂ → ℂ}

theorem far_R {z : ℂ} (hz : ‖z‖ ≤ (r + R) / 2) : ∀ ζ ∈ sphere (0 : ℂ) R, R - (r + R) / 2 ≤ ‖ζ - z‖ :=
  fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    have := norm_sub_norm_le ζ z
    linarith

theorem far_r {z : ℂ} (hz : (r + R) / 2 < ‖z‖) : ∀ ζ ∈ sphere (0 : ℂ) r, (r + R) / 2 - r ≤ ‖ζ - z‖ :=
  fun ζ hζ => by
    rw [mem_sphere_zero_iff_norm] at hζ
    have := norm_sub_norm_le z ζ
    rw [norm_sub_rev] at this
    linarith

theorem bounds (hr : 0 < r) (hrR : r < R) {B : ℝ} (hB : ∀ z ∈ ClosedAnnulus r R, ‖φ z‖ ≤ B) :
    (∀ z ∈ {z : ℂ | r ≤ ‖z‖}, ‖AnnulusOuterPart r R φ z‖ ≤
      (1 + R * (R - (r + R) / 2)⁻¹ + r * ((r + R) / 2 - r)⁻¹) * B) ∧
    ∀ z ∈ closedBall (0 : ℂ) R, ‖AnnulusInnerPart r R φ z‖ ≤
      (1 + R * (R - (r + R) / 2)⁻¹ + r * ((r + R) / 2 - r)⁻¹) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB (r : ℂ) (by simp [ClosedAnnulus, abs_of_pos hr, hrR.le]))
  have hBR : ∀ ζ ∈ sphere (0 : ℂ) R, ‖φ ζ‖ ≤ B := fun ζ hζ => hB ζ (sph_sub hrR.le le_rfl hζ)
  have hBr : ∀ ζ ∈ sphere (0 : ℂ) r, ‖φ ζ‖ ≤ B := fun ζ hζ => hB ζ (sph_sub le_rfl hrR.le hζ)
  have d1 : 0 < R - (r + R) / 2 := by linarith
  have d2 : 0 < (r + R) / 2 - r := by linarith
  have n1 : 0 ≤ R * ((R - (r + R) / 2)⁻¹ * B) := mul_nonneg (by linarith) (mul_nonneg (inv_nonneg.2 d1.le) hB0)
  have n2 : 0 ≤ r * (((r + R) / 2 - r)⁻¹ * B) := mul_nonneg hr.le (mul_nonneg (inv_nonneg.2 d2.le) hB0)
  have e : (1 + R * (R - (r + R) / 2)⁻¹ + r * ((r + R) / 2 - r)⁻¹) * B =
      B + R * ((R - (r + R) / 2)⁻¹ * B) + r * (((r + R) / 2 - r)⁻¹ * B) := by ring
  rw [e]
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · unfold AnnulusOuterPart
    split_ifs with h
    · have h1 := hB z ⟨hz, by linarith⟩
      have h2 := norm_cauchyIntegral_le₂ (by linarith) d1 hBR (far_R h)
      have := norm_sub_le (φ z) (CircleCauchyIntegral₂ R φ z)
      linarith
    · have h2 := norm_cauchyIntegral_le₂ hr d2 hBr (far_r (not_le.1 h))
      rw [norm_neg]
      linarith
  · rw [mem_closedBall_zero_iff] at hz
    unfold AnnulusInnerPart
    split_ifs with h
    · have h2 := norm_cauchyIntegral_le₂ (by linarith) d1 hBR (far_R h)
      linarith
    · have h1 := hB z ⟨by linarith [not_le.1 h], hz⟩
      have h2 := norm_cauchyIntegral_le₂ hr d2 hBr (far_r (not_le.1 h))
      have := norm_add_le (φ z) (CircleCauchyIntegral₂ r φ z)
      linarith

theorem bounded_splitting_annulus (hr : 0 < r) (hrR : r < R) : IsBoundedAdditiveSplitting (ClosedAnnulus r R) {z : ℂ | r ≤ ‖z‖} (closedBall 0 R) (AnnulusOuterPart r R) (AnnulusInnerPart r R)
    (1 + R * (R - (r + R) / 2)⁻¹ + r * ((r + R) / 2 - r)⁻¹) := by
  refine ⟨fun φ hφ hB => ?_, fun φ ψ hφ hψ _ _ => ?_⟩
  · obtain ⟨hc, hd⟩ := hφ
    have hd' := hd.mono (interior_maximal oAnn_sub isOpen_oAnn)
    obtain ⟨B, hB⟩ := hB
    exact ⟨holC_PA hr hrR hc hd' hB, holC_QA hr hrR hc hd' hB,
      fun z _ => by unfold AnnulusOuterPart AnnulusInnerPart; split_ifs <;> ring, fun B' hB' => bounds hr hrR hB'⟩
  · have sR := sph_sub (r := r) hrR.le (le_refl R)
    have sr := sph_sub (R := R) (le_refl r) hrR.le
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · unfold AnnulusOuterPart
      split_ifs with h
      · rw [cauchyIntegral_sub (by linarith) (hφ.1.mono sR) (hψ.1.mono sR) (by linarith : ‖z‖ ≠ R)]
        simp only [Pi.sub_apply]; ring
      · rw [cauchyIntegral_sub hr (hφ.1.mono sr) (hψ.1.mono sr) (by linarith [not_le.1 h] : ‖z‖ ≠ r)]
        ring
    · unfold AnnulusInnerPart
      split_ifs with h
      · exact cauchyIntegral_sub (by linarith) (hφ.1.mono sR) (hψ.1.mono sR) (by linarith : ‖z‖ ≠ R)
      · rw [cauchyIntegral_sub hr (hφ.1.mono sr) (hψ.1.mono sr) (by linarith [not_le.1 h] : ‖z‖ ≠ r)]
        simp only [Pi.sub_apply]; ring

end AnnulusSplittingBound
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleSideIntegrable
open Complex Set MeasureTheory Filter Topology SegmentCauchyIntegral RectangleCauchyFormula
open scoped Real Interval

def chi (c0 c1 : ℝ) (z : ℂ) : ℂ := ((max 0 (min 1 ((c1 - z.re) / (c1 - c0))) : ℝ) : ℂ)

variable {c0 c1 : ℝ}

theorem chi_one (hc : c0 < c1) {z : ℂ} (h : z.re ≤ c0) : chi c0 c1 z = 1 := by
  have : 1 ≤ (c1 - z.re) / (c1 - c0) := by rw [le_div_iff₀ (by linarith)]; linarith
  simp [chi, min_eq_left this]

theorem chi_zero (hc : c0 < c1) {z : ℂ} (h : c1 ≤ z.re) : chi c0 c1 z = 0 := by
  have : (c1 - z.re) / (c1 - c0) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [chi, max_eq_left ((min_le_right _ _).trans this)]

theorem clamp_lip (x y : ℝ) : |max 0 (min 1 x) - max 0 (min 1 y)| ≤ |x - y| := by
  have h1 := abs_max_sub_max_le_max 0 (min 1 x) 0 (min 1 y)
  have h2 := abs_min_sub_min_le_max 1 x 1 y
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min 1 x - min 1 y))] at h1
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (x - y))] at h2
  exact h1.trans h2

theorem chi_lip (hc : c0 < c1) (w x : ℂ) : ‖chi c0 c1 w - chi c0 c1 x‖ ≤ (c1 - c0)⁻¹ * ‖w - x‖ := by
  simp only [chi]
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  refine (clamp_lip _ _).trans ?_
  rw [div_sub_div_same, abs_div, abs_of_pos (sub_pos.2 hc), div_eq_inv_mul]
  have h := abs_re_le_norm (w - x)
  rw [sub_re] at h
  rw [show c1 - w.re - (c1 - x.re) = -(w.re - x.re) by ring, abs_neg]
  gcongr

theorem chi_cont (c0 c1 : ℝ) : Continuous (chi c0 c1) :=
  continuous_ofReal.comp (continuous_const.max (continuous_const.min
    ((continuous_const.sub continuous_re).div_const _)))

theorem chi_norm (z : ℂ) : ‖chi c0 c1 z‖ ≤ 1 := by
  simp only [chi, norm_real, Real.norm_eq_abs]
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem one_sub_chi_norm (z : ℂ) : ‖1 - chi c0 c1 z‖ ≤ 1 := by
  simp only [chi]
  rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
  have h1 := le_max_left 0 (min 1 ((c1 - z.re) / (c1 - c0)))
  have h2 : max 0 (min 1 ((c1 - z.re) / (c1 - c0))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> linarith

variable {a b p q : ℝ}

theorem memS1 (hpq : p ≤ q) {t : ℝ} (ht : t ∈ Icc a b) : (t : ℂ) + p * I ∈ Sides a b p q :=
  ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
theorem memS2 (hpq : p ≤ q) {t : ℝ} (ht : t ∈ Icc a b) : (t : ℂ) + q * I ∈ Sides a b p q :=
  ⟨by simpa [ClosedRectangle] using ⟨ht.1, ht.2, hpq⟩, by simp⟩
theorem right_side_mem_sides (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc p q) : (b : ℂ) + t * I ∈ Sides a b p q :=
  ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩
theorem left_side_mem_sides (hab : a ≤ b) {t : ℝ} (ht : t ∈ Icc p q) : (a : ℂ) + t * I ∈ Sides a b p q :=
  ⟨by simpa [ClosedRectangle] using ⟨hab, ht.1, ht.2⟩, by simp⟩

theorem four (A B C D : ℂ) : ‖A - B + I * C - I * D‖ ≤ ‖A‖ + ‖B‖ + ‖C‖ + ‖D‖ := by
  have h1 := norm_sub_le (A - B + I * C) (I * D)
  have h2 := norm_add_le (A - B) (I * C)
  have h3 := norm_sub_le A B
  rw [norm_mul, norm_I, one_mul] at h1 h2
  linarith

theorem bd_norm_le {K : ℝ} (hab : a ≤ b) (hpq : p ≤ q) {F : ℂ → ℂ} (hF : ∀ ζ ∈ Sides a b p q, ‖F ζ‖ ≤ K) :
    ‖Bd a b p q F‖ ≤ K * (2 * (b - a) + 2 * (q - p)) := by
  have i1 : ‖∫ x : ℝ in a..b, F (x + p * I)‖ ≤ K * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hF _ (memS1 hpq (mem_Icc_of hab ht))
  have i2 : ‖∫ x : ℝ in a..b, F (x + q * I)‖ ≤ K * |b - a| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hF _ (memS2 hpq (mem_Icc_of hab ht))
  have i3 : ‖∫ y : ℝ in p..q, F (b + y * I)‖ ≤ K * |q - p| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hF _ (right_side_mem_sides hab (mem_Icc_of hpq ht))
  have i4 : ‖∫ y : ℝ in p..q, F (a + y * I)‖ ≤ K * |q - p| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => hF _ (left_side_mem_sides hab (mem_Icc_of hpq ht))
  rw [abs_of_nonneg (sub_nonneg.2 hab)] at i1 i2
  rw [abs_of_nonneg (sub_nonneg.2 hpq)] at i3 i4
  exact (four _ _ _ _).trans (by linarith)

def SideII (a b p q : ℝ) (F : ℂ → ℂ) : Prop :=
  IntervalIntegrable (fun x : ℝ => F (x + p * I)) volume a b ∧
    IntervalIntegrable (fun x : ℝ => F (x + q * I)) volume a b ∧
    IntervalIntegrable (fun y : ℝ => F (b + y * I)) volume p q ∧
    IntervalIntegrable (fun y : ℝ => F (a + y * I)) volume p q

theorem boundaryIntegral_sub_const_mul {F W : ℂ → ℂ} (c : ℂ) (hF : SideII a b p q F) (hW : SideII a b p q W) :
    Bd a b p q (fun ζ => F ζ - c * W ζ) = Bd a b p q F - c * Bd a b p q W := by
  obtain ⟨f1, f2, f3, f4⟩ := hF
  obtain ⟨w1, w2, w3, w4⟩ := hW
  simp only [Bd]
  rw [intervalIntegral.integral_sub f1 (w1.const_mul c), intervalIntegral.integral_sub f2 (w2.const_mul c),
    intervalIntegral.integral_sub f3 (w3.const_mul c), intervalIntegral.integral_sub f4 (w4.const_mul c)]
  simp only [intervalIntegral.integral_const_mul]
  ring

end RectangleSideIntegrable
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleCauchyTransform
open Complex Set MeasureTheory Filter Topology SegmentCauchyIntegral RectangleCauchyFormula RectangleSideIntegrable
open scoped Real Interval

def CauchyCommutatorIntegral (a b p q : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * π * I)⁻¹ * Bd a b p q (fun ζ => (chi a b ζ - chi a b z) * φ ζ * (ζ - z)⁻¹)

def BoundaryCauchyIntegral (a b p q : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ := (2 * π * I)⁻¹ * Bd a b p q (fun ζ => f ζ * (ζ - z)⁻¹)

theorem inj1 (p : ℝ) : Function.Injective (fun t : ℝ => (t : ℂ) + p * I) := fun s t h => by
  simpa using congrArg re h
theorem injective_vertical_line (b : ℝ) : Function.Injective (fun t : ℝ => (b : ℂ) + t * I) := fun s t h => by
  simpa using congrArg im h

variable {a b p q : ℝ}

theorem intervalIntegrable_cutoff_cauchy_kernel (hab : a < b) {u v : ℝ} (huv : u ≤ v) {γ : ℝ → ℂ} (hγ : Continuous γ) {S : Set ℂ}
    (hmem : ∀ t ∈ Icc u v, γ t ∈ S) {φ : ℂ → ℂ} (hφ : ContinuousOn φ S) {B : ℝ} (hB : ∀ ζ ∈ S, ‖φ ζ‖ ≤ B)
    (z : ℂ) : IntervalIntegrable (fun t => (chi a b (γ t) - chi a b z) * φ (γ t) * (γ t - z)⁻¹) volume u v :=
  intervalIntegrable_of_norm_le (aestronglyMeasurable_mul_of_continuousOn huv ((((chi_cont a b).comp hγ).sub continuous_const).continuousOn.mul
    (hφ.comp hγ.continuousOn hmem)) (hγ.measurable.sub measurable_const).inv) _
    (fun t ht => kbound (inv_nonneg.2 (sub_nonneg.2 hab.le)) (chi_lip hab) (hB _ (hmem t (mem_Icc_of huv ht))))

theorem gII (hab : a < b) (hpq : p ≤ q) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (ClosedRectangle a b p q)) {B : ℝ}
    (hB : ∀ ζ ∈ ClosedRectangle a b p q, ‖φ ζ‖ ≤ B) (z : ℂ) :
    SideII a b p q (fun ζ => (chi a b ζ - chi a b z) * φ ζ * (ζ - z)⁻¹) :=
  ⟨intervalIntegrable_cutoff_cauchy_kernel hab hab.le (γ := fun t : ℝ => (t : ℂ) + p * I) (by fun_prop) (fun t ht => (memS1 hpq ht).1) hφ hB z,
   intervalIntegrable_cutoff_cauchy_kernel hab hab.le (γ := fun t : ℝ => (t : ℂ) + q * I) (by fun_prop) (fun t ht => (memS2 hpq ht).1) hφ hB z,
   intervalIntegrable_cutoff_cauchy_kernel hab hpq (γ := fun t : ℝ => (b : ℂ) + t * I) (by fun_prop) (fun t ht => (right_side_mem_sides hab.le ht).1) hφ hB z,
   intervalIntegrable_cutoff_cauchy_kernel hab hpq (γ := fun t : ℝ => (a : ℂ) + t * I) (by fun_prop) (fun t ht => (left_side_mem_sides hab.le ht).1) hφ hB z⟩

theorem G_cont (hab : a < b) (hpq : p ≤ q) {φ : ℂ → ℂ} (hφ : ContinuousOn φ (ClosedRectangle a b p q)) {B : ℝ}
    (hB : ∀ ζ ∈ ClosedRectangle a b p q, ‖φ ζ‖ ≤ B) : Continuous (CauchyCommutatorIntegral a b p q φ) := by
  have L0 : 0 ≤ (b - a)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hab.le)
  have c1 := cont_k (chi_cont a b) L0 (chi_lip hab) (A := fun t : ℝ => φ ((t : ℂ) + p * I))
    (γ := fun t : ℝ => (t : ℂ) + p * I) hab.le
    (hφ.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + p * I).continuousOn fun t ht => (memS1 hpq ht).1)
    (fun t ht => hB _ (memS1 hpq ht).1) (by fun_prop) (inj1 p)
  have c2 := cont_k (chi_cont a b) L0 (chi_lip hab) (A := fun t : ℝ => φ ((t : ℂ) + q * I))
    (γ := fun t : ℝ => (t : ℂ) + q * I) hab.le
    (hφ.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + q * I).continuousOn fun t ht => (memS2 hpq ht).1)
    (fun t ht => hB _ (memS2 hpq ht).1) (by fun_prop) (inj1 q)
  have c3 := cont_k (chi_cont a b) L0 (chi_lip hab) (A := fun t : ℝ => φ ((b : ℂ) + t * I))
    (γ := fun t : ℝ => (b : ℂ) + t * I) hpq
    (hφ.comp (by fun_prop : Continuous fun t : ℝ => (b : ℂ) + t * I).continuousOn fun t ht => (right_side_mem_sides hab.le ht).1)
    (fun t ht => hB _ (right_side_mem_sides hab.le ht).1) (by fun_prop) (injective_vertical_line b)
  have c4 := cont_k (chi_cont a b) L0 (chi_lip hab) (A := fun t : ℝ => φ ((a : ℂ) + t * I))
    (γ := fun t : ℝ => (a : ℂ) + t * I) hpq
    (hφ.comp (by fun_prop : Continuous fun t : ℝ => (a : ℂ) + t * I).continuousOn fun t ht => (left_side_mem_sides hab.le ht).1)
    (fun t ht => hB _ (left_side_mem_sides hab.le ht).1) (by fun_prop) (injective_vertical_line a)
  show Continuous fun z => CauchyCommutatorIntegral a b p q φ z
  simp only [CauchyCommutatorIntegral, Bd]
  exact continuous_const.mul (((c1.sub c2).add (continuous_const.mul c3)).sub (continuous_const.mul c4))

theorem G_bound (hab : a < b) (hpq : p ≤ q) {φ : ℂ → ℂ} {B : ℝ} (hB : ∀ ζ ∈ ClosedRectangle a b p q, ‖φ ζ‖ ≤ B)
    (z : ℂ) : ‖CauchyCommutatorIntegral a b p q φ z‖ ≤ (2 * π)⁻¹ * ((b - a)⁻¹ * B * (2 * (b - a) + 2 * (q - p))) := by
  have L0 : 0 ≤ (b - a)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hab.le)
  have h := bd_norm_le hab.le hpq (K := (b - a)⁻¹ * B)
    (F := fun ζ => (chi a b ζ - chi a b z) * φ ζ * (ζ - z)⁻¹) (fun ζ hζ => kbound L0 (chi_lip hab) (hB ζ hζ.1))
  have hn : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by simp [abs_of_pos Real.pi_pos]
  simp only [CauchyCommutatorIntegral]
  rw [norm_mul, hn]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem G_sub (hab : a < b) (hpq : p ≤ q) {φ ψ : ℂ → ℂ} (hφ : ContinuousOn φ (ClosedRectangle a b p q))
    (hψ : ContinuousOn ψ (ClosedRectangle a b p q)) {B B' : ℝ} (hB : ∀ ζ ∈ ClosedRectangle a b p q, ‖φ ζ‖ ≤ B)
    (hB' : ∀ ζ ∈ ClosedRectangle a b p q, ‖ψ ζ‖ ≤ B') (z : ℂ) :
    CauchyCommutatorIntegral a b p q (φ - ψ) z = CauchyCommutatorIntegral a b p q φ z - CauchyCommutatorIntegral a b p q ψ z := by
  have e : Bd a b p q (fun ζ => (chi a b ζ - chi a b z) * (φ - ψ) ζ * (ζ - z)⁻¹) =
      Bd a b p q (fun ζ => (chi a b ζ - chi a b z) * φ ζ * (ζ - z)⁻¹ -
        1 * ((chi a b ζ - chi a b z) * ψ ζ * (ζ - z)⁻¹)) := by
    congr 1; funext ζ; simp only [Pi.sub_apply]; ring
  simp only [CauchyCommutatorIntegral]
  rw [e, boundaryIntegral_sub_const_mul 1 (gII hab hpq hφ hB z) (gII hab hpq hψ hB' z), one_mul, mul_sub]

theorem differentiableAt_rectCauchyIntegral (hab : a ≤ b) (hpq : p ≤ q) {f : ℂ → ℂ} (hf : ContinuousOn f (ClosedRectangle a b p q)) {M : ℝ}
    (hM : ∀ ζ ∈ ClosedRectangle a b p q, ‖f ζ‖ ≤ M) {z0 : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hfar : ∀ ζ ∈ Sides a b p q, f ζ ≠ 0 → δ ≤ ‖ζ - z0‖) : DifferentiableAt ℂ (BoundaryCauchyIntegral a b p q f) z0 := by
  have d1 := diff_seg hab (g := fun t : ℝ => f ((t : ℂ) + p * I)) (γ := fun t : ℝ => (t : ℂ) + p * I)
    (hf.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + p * I).continuousOn fun t ht => (memS1 hpq ht).1)
    (fun t ht => hM _ (memS1 hpq ht).1) (by fun_prop) hδ (fun t ht h => hfar _ (memS1 hpq ht) h)
  have d2 := diff_seg hab (g := fun t : ℝ => f ((t : ℂ) + q * I)) (γ := fun t : ℝ => (t : ℂ) + q * I)
    (hf.comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) + q * I).continuousOn fun t ht => (memS2 hpq ht).1)
    (fun t ht => hM _ (memS2 hpq ht).1) (by fun_prop) hδ (fun t ht h => hfar _ (memS2 hpq ht) h)
  have d3 := diff_seg hpq (g := fun t : ℝ => f ((b : ℂ) + t * I)) (γ := fun t : ℝ => (b : ℂ) + t * I)
    (hf.comp (by fun_prop : Continuous fun t : ℝ => (b : ℂ) + t * I).continuousOn fun t ht => (right_side_mem_sides hab ht).1)
    (fun t ht => hM _ (right_side_mem_sides hab ht).1) (by fun_prop) hδ (fun t ht h => hfar _ (right_side_mem_sides hab ht) h)
  have d4 := diff_seg hpq (g := fun t : ℝ => f ((a : ℂ) + t * I)) (γ := fun t : ℝ => (a : ℂ) + t * I)
    (hf.comp (by fun_prop : Continuous fun t : ℝ => (a : ℂ) + t * I).continuousOn fun t ht => (left_side_mem_sides hab ht).1)
    (fun t ht => hM _ (left_side_mem_sides hab ht).1) (by fun_prop) hδ (fun t ht h => hfar _ (left_side_mem_sides hab ht) h)
  show DifferentiableAt ℂ (fun z => BoundaryCauchyIntegral a b p q f z) z0
  simp only [BoundaryCauchyIntegral, Bd]
  exact (((d1.sub d2).add (d3.const_mul I)).sub (d4.const_mul I)).const_mul _

theorem bd_neg (F : ℂ → ℂ) : Bd a b p q (fun ζ => -F ζ) = -Bd a b p q F := by
  simp only [Bd, intervalIntegral.integral_neg]; ring

theorem G_left (hab : a < b) (φ : ℂ → ℂ) {z : ℂ} (hz : z.re ≤ a) :
    CauchyCommutatorIntegral a b p q φ z = -BoundaryCauchyIntegral a b p q (fun ζ => (1 - chi a b ζ) * φ ζ) z := by
  simp only [CauchyCommutatorIntegral, BoundaryCauchyIntegral, chi_one hab hz]
  rw [← mul_neg, ← bd_neg]
  congr 2; funext ζ; ring

theorem G_right (hab : a < b) (φ : ℂ → ℂ) {z : ℂ} (hz : b ≤ z.re) :
    CauchyCommutatorIntegral a b p q φ z = BoundaryCauchyIntegral a b p q (fun ζ => chi a b ζ * φ ζ) z := by
  simp only [CauchyCommutatorIntegral, BoundaryCauchyIntegral, chi_zero hab hz]
  congr 2; funext ζ; ring

end RectangleCauchyTransform
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleSplittingHolomorphic
open Complex Set MeasureTheory Filter Topology SegmentCauchyIntegral RectangleCauchyFormula RectangleSideIntegrable RectangleCauchyTransform
open scoped Real Interval

def RectangleLeftPart (a b p q : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := (1 - chi a b z) * φ z - CauchyCommutatorIntegral a b p q φ z
def RectangleRightPart (a b p q : ℝ) (φ : ℂ → ℂ) (z : ℂ) : ℂ := chi a b z * φ z + CauchyCommutatorIntegral a b p q φ z

variable {a b p q : ℝ}

theorem isClosed_closedRect : IsClosed (ClosedRectangle a b p q) := by
  rw [closedRectangle_eq_reProdIm]; exact isClosed_Icc.reProdIm isClosed_Icc

theorem interior_leftHalfStrip : interior (ClosedLeftHalfStrip b p q) = {z : ℂ | z.re < b ∧ p < z.im ∧ z.im < q} := by
  have e : ClosedLeftHalfStrip b p q = Iic b ×ℂ Icc p q := by ext z; simp [ClosedLeftHalfStrip, mem_reProdIm]
  rw [e, interior_reProdIm, interior_Iic, interior_Icc]; ext z; simp [mem_reProdIm]

theorem interior_rightHalfStrip : interior (ClosedRightHalfStrip a p q) = {z : ℂ | a < z.re ∧ p < z.im ∧ z.im < q} := by
  have e : ClosedRightHalfStrip a p q = Ici a ×ℂ Icc p q := by ext z; simp [ClosedRightHalfStrip, mem_reProdIm]
  rw [e, interior_reProdIm, interior_Ici, interior_Icc]; ext z; simp [mem_reProdIm]

theorem interior_closedRect : interior (ClosedRectangle a b p q) = Rect a b p q := by
  rw [closedRectangle_eq_reProdIm, rect_eq, interior_reProdIm, interior_Icc, interior_Icc]

theorem re_im_sub_le_norm_sub (ζ z : ℂ) : ζ.re - z.re ≤ ‖ζ - z‖ ∧ z.re - ζ.re ≤ ‖ζ - z‖ ∧ ζ.im - z.im ≤ ‖ζ - z‖ ∧
    z.im - ζ.im ≤ ‖ζ - z‖ := by
  have h1 := abs_re_le_norm (ζ - z)
  have h2 := abs_im_le_norm (ζ - z)
  rw [sub_re] at h1
  rw [sub_im] at h2
  refine ⟨(le_abs_self _).trans h1, ?_, (le_abs_self _).trans h2, ?_⟩
  · have := neg_abs_le (ζ.re - z.re); linarith
  · have := neg_abs_le (ζ.im - z.im); linarith

theorem ne_of_sides {z : ℂ} (hz : z ∈ Rect a b p q) : ∀ ζ ∈ Sides a b p q, ζ ≠ z := by
  obtain ⟨h1, h2, h3, h4⟩ := hz
  rintro ζ ⟨-, h | h | h | h⟩ rfl <;> linarith

section
variable (hab : a < b) (hpq : p < q) {φ : ℂ → ℂ} (hc : ContinuousOn φ (ClosedRectangle a b p q))
  (hd : DifferentiableOn ℂ φ (Rect a b p q))
include hab hpq hc hd

theorem G_int {z : ℂ} (hz : z ∈ Rect a b p q) :
    CauchyCommutatorIntegral a b p q φ z = BoundaryCauchyIntegral a b p q (fun ζ => chi a b ζ * φ ζ) z - chi a b z * φ z := by
  have hne := ne_of_sides hz
  have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Sides a b p q) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne ζ hζ)
  have hS : Sides a b p q ⊆ ClosedRectangle a b p q := fun ζ h => h.1
  have hF : ContinuousOn (fun ζ => chi a b ζ * φ ζ * (ζ - z)⁻¹) (Sides a b p q) :=
    ((chi_cont a b).continuousOn.mul (hc.mono hS)).mul hW
  have hV : ContinuousOn (fun ζ => φ ζ * (ζ - z)⁻¹) (Sides a b p q) := (hc.mono hS).mul hW
  have e : Bd a b p q (fun ζ => (chi a b ζ - chi a b z) * φ ζ * (ζ - z)⁻¹) =
      Bd a b p q (fun ζ => chi a b ζ * φ ζ * (ζ - z)⁻¹ - chi a b z * (φ ζ * (ζ - z)⁻¹)) := by
    congr 1; funext ζ; ring
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  simp only [CauchyCommutatorIntegral, BoundaryCauchyIntegral]
  rw [e, bd_sub_mul (chi a b z) hab.le hpq.le hF hV, cauchy hab hpq hc hd hz, mul_sub]
  congr 1
  field_simp

theorem Cf_one_sub_chi_mul {z : ℂ} (hz : z ∈ Rect a b p q) :
    BoundaryCauchyIntegral a b p q (fun ζ => (1 - chi a b ζ) * φ ζ) z = φ z - BoundaryCauchyIntegral a b p q (fun ζ => chi a b ζ * φ ζ) z := by
  have hne := ne_of_sides hz
  have hW : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (Sides a b p q) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne ζ hζ)
  have hS : Sides a b p q ⊆ ClosedRectangle a b p q := fun ζ h => h.1
  have hF : ContinuousOn (fun ζ => chi a b ζ * φ ζ * (ζ - z)⁻¹) (Sides a b p q) :=
    ((chi_cont a b).continuousOn.mul (hc.mono hS)).mul hW
  have hV : ContinuousOn (fun ζ => φ ζ * (ζ - z)⁻¹) (Sides a b p q) := (hc.mono hS).mul hW
  have e : Bd a b p q (fun ζ => (1 - chi a b ζ) * φ ζ * (ζ - z)⁻¹) =
      Bd a b p q (fun ζ => φ ζ * (ζ - z)⁻¹ - 1 * (chi a b ζ * φ ζ * (ζ - z)⁻¹)) := by
    congr 1; funext ζ; ring
  have h2 : (2 * π * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  simp only [BoundaryCauchyIntegral]
  rw [e, bd_sub_mul 1 hab.le hpq.le hV hF, cauchy hab hpq hc hd hz, one_mul, mul_sub, inv_mul_cancel_left₀ h2]

theorem P_hol {B : ℝ} (hB : ∀ z ∈ ClosedRectangle a b p q, ‖φ z‖ ≤ B) : ContinuousHolomorphicOn (ClosedLeftHalfStrip b p q) (RectangleLeftPart a b p q φ) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousOn (fun z => (1 - chi a b z) * φ z) ({z : ℂ | z.re ≤ a} ∪ ClosedRectangle a b p q) := by
      refine ContinuousOn.union_of_isClosed ?_ (((continuous_const.sub (chi_cont a b)).continuousOn).mul hc)
        (isClosed_le continuous_re continuous_const) isClosed_closedRect
      refine (continuousOn_const (c := (0 : ℂ))).congr (fun z hz => ?_)
      simp only [chi_one hab (show z.re ≤ a from hz), sub_self, zero_mul]
    have hsub : ClosedLeftHalfStrip b p q ⊆ {z : ℂ | z.re ≤ a} ∪ ClosedRectangle a b p q := fun z hz => by
      by_cases h : z.re ≤ a
      · exact Or.inl h
      · exact Or.inr ⟨(not_le.1 h).le, hz.1, hz.2.1, hz.2.2⟩
    exact (h1.mono hsub).sub (G_cont hab hpq.le hc hB).continuousOn
  · rw [interior_leftHalfStrip]
    have hE : EqOn (RectangleLeftPart a b p q φ) (BoundaryCauchyIntegral a b p q (fun ζ => (1 - chi a b ζ) * φ ζ))
        {z : ℂ | z.re < b ∧ p < z.im ∧ z.im < q} := by
      intro z hz
      simp only [RectangleLeftPart]
      by_cases h : z.re ≤ a
      · rw [G_left hab φ h, chi_one hab h]; ring
      · have hz' : z ∈ Rect a b p q := ⟨not_le.1 h, hz.1, hz.2.1, hz.2.2⟩
        rw [G_int hab hpq hc hd hz', Cf_one_sub_chi_mul hab hpq hc hd hz']; ring
    refine DifferentiableOn.congr (fun z hz => ?_) hE
    obtain ⟨z1, z2, z3⟩ := hz
    refine (differentiableAt_rectCauchyIntegral hab.le hpq.le (f := fun ζ => (1 - chi a b ζ) * φ ζ) (((continuous_const.sub (chi_cont a b)).continuousOn).mul hc) (M := B)
      (fun ζ hζ => ?_) (δ := min (b - z.re) (min (z.im - p) (q - z.im)))
      (lt_min (sub_pos.2 z1) (lt_min (sub_pos.2 z2) (sub_pos.2 z3))) ?_).differentiableWithinAt
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (one_sub_chi_norm ζ)).trans (hB ζ hζ)
    · intro ζ hζ hne
      have hre : a < ζ.re := by
        by_contra h
        exact hne (by simp [chi_one hab (not_lt.1 h)])
      obtain ⟨r1, r2, i1, i2⟩ := re_im_sub_le_norm_sub ζ z
      have m1 := min_le_left (b - z.re) (min (z.im - p) (q - z.im))
      have m2 := min_le_right (b - z.re) (min (z.im - p) (q - z.im))
      have m3 := min_le_left (z.im - p) (q - z.im)
      have m4 := min_le_right (z.im - p) (q - z.im)
      rcases hζ.2 with h | h | h | h <;> linarith

theorem Q_hol {B : ℝ} (hB : ∀ z ∈ ClosedRectangle a b p q, ‖φ z‖ ≤ B) : ContinuousHolomorphicOn (ClosedRightHalfStrip a p q) (RectangleRightPart a b p q φ) := by
  refine ⟨?_, ?_⟩
  · have h1 : ContinuousOn (fun z => chi a b z * φ z) ({z : ℂ | b ≤ z.re} ∪ ClosedRectangle a b p q) := by
      refine ContinuousOn.union_of_isClosed ?_ ((chi_cont a b).continuousOn.mul hc)
        (isClosed_le continuous_const continuous_re) isClosed_closedRect
      refine (continuousOn_const (c := (0 : ℂ))).congr (fun z hz => ?_)
      simp only [chi_zero hab (show b ≤ z.re from hz), zero_mul]
    have hsub : ClosedRightHalfStrip a p q ⊆ {z : ℂ | b ≤ z.re} ∪ ClosedRectangle a b p q := fun z hz => by
      by_cases h : b ≤ z.re
      · exact Or.inl h
      · exact Or.inr ⟨hz.1, (not_le.1 h).le, hz.2.1, hz.2.2⟩
    exact (h1.mono hsub).add (G_cont hab hpq.le hc hB).continuousOn
  · rw [interior_rightHalfStrip]
    have hE : EqOn (RectangleRightPart a b p q φ) (BoundaryCauchyIntegral a b p q (fun ζ => chi a b ζ * φ ζ))
        {z : ℂ | a < z.re ∧ p < z.im ∧ z.im < q} := by
      intro z hz
      simp only [RectangleRightPart]
      by_cases h : b ≤ z.re
      · rw [G_right hab φ h, chi_zero hab h]; ring
      · have hz' : z ∈ Rect a b p q := ⟨hz.1, not_le.1 h, hz.2.1, hz.2.2⟩
        rw [G_int hab hpq hc hd hz']; ring
    refine DifferentiableOn.congr (fun z hz => ?_) hE
    obtain ⟨z1, z2, z3⟩ := hz
    refine (differentiableAt_rectCauchyIntegral hab.le hpq.le (f := fun ζ => chi a b ζ * φ ζ) ((chi_cont a b).continuousOn.mul hc) (M := B)
      (fun ζ hζ => ?_) (δ := min (z.re - a) (min (z.im - p) (q - z.im)))
      (lt_min (sub_pos.2 z1) (lt_min (sub_pos.2 z2) (sub_pos.2 z3))) ?_).differentiableWithinAt
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (chi_norm ζ)).trans (hB ζ hζ)
    · intro ζ hζ hne
      have hre : ζ.re < b := by
        by_contra h
        exact hne (by simp [chi_zero hab (not_lt.1 h)])
      obtain ⟨r1, r2, i1, i2⟩ := re_im_sub_le_norm_sub ζ z
      have m1 := min_le_left (z.re - a) (min (z.im - p) (q - z.im))
      have m2 := min_le_right (z.re - a) (min (z.im - p) (q - z.im))
      have m3 := min_le_left (z.im - p) (q - z.im)
      have m4 := min_le_right (z.im - p) (q - z.im)
      rcases hζ.2 with h | h | h | h <;> linarith

end

end RectangleSplittingHolomorphic
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
namespace RectangleSplittingBound
open Complex Set RectangleCauchyFormula RectangleSideIntegrable RectangleCauchyTransform RectangleSplittingHolomorphic
open scoped Real

variable {a b p q : ℝ}

theorem norm_rectangle_splitting_le (hab : a < b) (hpq : p < q) {φ : ℂ → ℂ} {B : ℝ} (hB : ∀ z ∈ ClosedRectangle a b p q, ‖φ z‖ ≤ B) :
    (∀ z ∈ ClosedLeftHalfStrip b p q, ‖RectangleLeftPart a b p q φ z‖ ≤ (1 + (2 * π)⁻¹ * ((b - a)⁻¹ * (2 * (b - a) + 2 * (q - p)))) * B) ∧
    ∀ z ∈ ClosedRightHalfStrip a p q, ‖RectangleRightPart a b p q φ z‖ ≤ (1 + (2 * π)⁻¹ * ((b - a)⁻¹ * (2 * (b - a) + 2 * (q - p)))) * B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB ((a : ℂ) + p * I) (by simp [ClosedRectangle, hab.le, hpq.le]))
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have h1 : ‖(1 - chi a b z) * φ z‖ ≤ B := by
      by_cases h : z.re ≤ a
      · simp [chi_one hab h, hB0]
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (one_sub_chi_norm z)).trans
          (hB z ⟨(not_le.1 h).le, hz.1, hz.2.1, hz.2.2⟩)
    have h2 := G_bound hab hpq.le hB z
    calc ‖RectangleLeftPart a b p q φ z‖ ≤ ‖(1 - chi a b z) * φ z‖ + ‖CauchyCommutatorIntegral a b p q φ z‖ := norm_sub_le _ _
      _ ≤ B + (2 * π)⁻¹ * ((b - a)⁻¹ * B * (2 * (b - a) + 2 * (q - p))) := add_le_add h1 h2
      _ = _ := by ring
  · have h1 : ‖chi a b z * φ z‖ ≤ B := by
      by_cases h : b ≤ z.re
      · simp [chi_zero hab h, hB0]
      · rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (chi_norm z)).trans
          (hB z ⟨hz.1, (not_le.1 h).le, hz.2.1, hz.2.2⟩)
    have h2 := G_bound hab hpq.le hB z
    calc ‖RectangleRightPart a b p q φ z‖ ≤ ‖chi a b z * φ z‖ + ‖CauchyCommutatorIntegral a b p q φ z‖ := norm_add_le _ _
      _ ≤ B + (2 * π)⁻¹ * ((b - a)⁻¹ * B * (2 * (b - a) + 2 * (q - p))) := add_le_add h1 h2
      _ = _ := by ring

theorem bounded_splitting_rectangle (hab : a < b) (hpq : p < q) : IsBoundedAdditiveSplitting (ClosedRectangle a b p q) (ClosedLeftHalfStrip b p q) (ClosedRightHalfStrip a p q) (RectangleLeftPart a b p q)
    (RectangleRightPart a b p q) (1 + (2 * π)⁻¹ * ((b - a)⁻¹ * (2 * (b - a) + 2 * (q - p)))) := by
  refine ⟨fun φ hφ hB => ?_, fun φ ψ hφ hψ hB hB' => ?_⟩
  · obtain ⟨hc, hd⟩ := hφ
    rw [interior_closedRect] at hd
    obtain ⟨B, hB⟩ := hB
    exact ⟨P_hol hab hpq hc hd hB, Q_hol hab hpq hc hd hB, fun z _ => by simp only [RectangleLeftPart, RectangleRightPart]; ring,
      fun B' hB' => norm_rectangle_splitting_le hab hpq hB'⟩
  · obtain ⟨B, hB⟩ := hB
    obtain ⟨B', hB'⟩ := hB'
    refine ⟨fun z _ => ?_, fun z _ => ?_⟩ <;> simp only [RectangleLeftPart, RectangleRightPart, Pi.sub_apply] <;>
      rw [G_sub hab hpq.le hφ.1 hψ.1 hB hB'] <;> ring

end RectangleSplittingBound
end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology

theorem stSplR : StSplR := fun _ _ _ _ h1 h2 => ⟨_, _, _, RectangleSplittingBound.bounded_splitting_rectangle h1 h2⟩

theorem stSplA : StSplA := fun _ _ hr hrR => ⟨_, _, _, AnnulusSplittingBound.bounded_splitting_annulus hr hrR⟩

end UniformisedCohomology
end
end
section
noncomputable section
namespace UniformisedCohomology
theorem meromorphicCocycleSection_of_frame (hS : FrameOverEverySquare) (hI : StInf) : MeromorphicCocycleSection := by
  intro N ι _ U a₀ ρ R g hN hU hU0 hcov hmer han hcoc hone
  have hc : IsMatrixCocycle U R g := ⟨hU, hcov, hmer, han, hcoc, hone⟩
  exact hI N ι U a₀ ρ R g hN hc hU0 (hS N ι U R g hc)
theorem cartan_rectangle_of_neumann_of_splitting (hNeu : CartanOfBoundedSplittingNeumann) (hSR : StSplR) : CartanLemmaRectangle := by
  intro N c0 c1 y0 y1 h h'
  obtain ⟨P, Q, C, hs⟩ := hSR c0 c1 y0 y1 h h'
  exact hNeu N _ _ _ P Q C (fun z hz => ⟨⟨hz.2.1, hz.2.2⟩, ⟨hz.1, hz.2.2⟩⟩) hs
theorem meromorphicCocycleSection_of_splitting (hNeu : CartanOfBoundedSplittingNeumann) (hSR : StSplR) (hRR : StRatR) (hI : StInf) : MeromorphicCocycleSection :=
  meromorphicCocycleSection_of_frame (sweep_of (frame_gluing_rectangle_of_cartan (cartan_rectangle_of_neumann_of_splitting hNeu hSR) hRR) (frame_gluing_vertical_of_cartan (cartan_rectangle_of_neumann_of_splitting hNeu hSR) hRR)) hI
end UniformisedCohomology
end
end
section
namespace UniformisedCohomology
theorem meromorphicCocycleSection_holds : MeromorphicCocycleSection := meromorphicCocycleSection_of_splitting stNeu stSplR stRatR (stInf stNeu stSplA stRatA)
end UniformisedCohomology
end
section
open EtaleCohomologyTheory
noncomputable section
namespace UniformisedCohomology
theorem placeSpaceHOneVanishing_of_constantCoeffHOne (Λ : Type) [CommRing Λ] (n : ℕ) [Tor Λ n] (hCO : InverseLimitContinuity Λ) (hH1c : ConstantCoeffHOne Λ) : PlaceSpaceHOneVanishing Λ n :=
  phTop Λ n hCO hH1c placesCompactHausdorff_holds stPlRes phRedM fun L _ _ _ _ hAC hAlg K hK d hdn => by
    haveI := hK
    have hd : 0 < d := Nat.pos_of_ne_zero fun h => Tor.ne (Λ := Λ) (zero_dvd_iff.1 (h ▸ hdn))
    exact phGlue L K hAC (phDense (fun K _ _ _ _ _ => stOpenZ K) stPlRes L hAlg) d hd
      fun ι _ U z hz => phCore phTriv meromorphicFiniteSingularities_holds phLaurF phLaurI phLin K meromorphicCocycleSection_holds (stCov K) (stCoefL K) (stCoefG K)
        (stOpenZ K) (placesCompactHausdorff_holds K) d hd ι U z hz
end UniformisedCohomology
end
end
