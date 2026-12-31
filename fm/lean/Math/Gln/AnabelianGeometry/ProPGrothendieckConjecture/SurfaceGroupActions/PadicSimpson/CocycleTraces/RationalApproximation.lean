import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.PadicSimpson.Inertia.RamificationIndex

noncomputable section
namespace ProPGrothendieck.PadicSimpsonCocycles
open NormedSpace IntermediateField Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence
open scoped Pointwise Topology
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {t : X.Ω} {B : Set (Qb p)} {k : AnnulusChart X} {a : Qb p} {η δ : ℝ}
theorem norm_le_of_yi_of_forall_Y0_norm_e_le (yi : NormOffFiniteFibres) (hp : p ≠ 2) (M : CompletedChartRing k) (x : M.A) (m : ℝ) (h : ∀ W : k.Y, W.1 ∈ k.Y0 → ‖M.e W x‖ ≤ m) : ‖x‖ ≤ m :=
  yi p X hp k M x m ((eventually_cofinite_ne 0).mono fun _ n W e => h W ⟨W.2.1, W.2.2.1, W.2.2.2, e ▸ n⟩)
theorem cocycle_eq_zC_mul_ev_mul_e_of_km (hth : FieldOnChart) (yi : NormOffFiniteFibres) (hcr : CornerRules) (hp : p ≠ 2) (M : CompletedChartRing k) {J : Subgroup X.Au} {l l' c : X.Au → ℂ_[p]} (h : IsUnramifiedContinuousRep X t B J fun s => !![1, l s, c s; 0, 1, l' s; 0, 0, 1])
    (hJ : J ≤ X.PointwiseFixingSubgroup {t}) (l1 : ∀ s ∈ J, ‖l s‖ ≤ 1) (l0 : ∀ W ∈ X.PP t Bᶜ, cr X t 1 l W = 0) (nm : PlaceFunctionBoundCondition t B (cr X t 1 l') η) (ne : IsNearestPoint t B k a) (y : k.Y0 ⊆ X.PP t Bᶜ) : ∃ θ : M.A,
    (∀ W : k.Y, W.1 ∈ k.Y0 → M.e W θ = ((X.ev W t - a : Qb p) : ℂ_[p]) * th X t (fun s => !![1, l s, c s; 0, 1, l' s; 0, 0, 1]) W 0 2) ∧ (∀ s : k.G, s.1 ∈ J → ‖s • θ - θ‖ ≤ η) ∧
    ∀ (W : k.Y) (r : ℕ → X.Ω) w', IsParameterWithDlog t B W (r 0) w' → (∀ m, r (m + 1) ^ p = r m) → ∀ s ∈ J, ∀ x, s • W.1 = W.1 → X.Km r s x → c s = zC p x * X.ev W (w' / (t - X.c a)) * M.e W θ := by
  obtain ⟨Θ, h1, h2, h3⟩ := hth p X hp k M t B J 3 _ a h hJ y ne.2.1
  have s1 : ∀ W : k.Y, W.1 ∈ k.Y0 → ∃ b, ∀ i j, M.e W (Θ i j) = ((X.ev W t - a : Qb p) : ℂ_[p]) * !![0, 0, b; 0, 0, cr X t 1 l' W; 0, 0, 0] i j := fun W m => by
    obtain ⟨b, e⟩ := ((hcr p X hp t B J W (y m)).2 l l' c).2.2 h
    refine ⟨b, fun i j => ?_⟩
    have := congrFun (congrFun (h1 W m) i) j
    rwa [e, l0 _ (y m)] at this
  have z : ∀ i j, (∀ b b' : ℂ_[p], !![0, 0, b; 0, 0, b'; 0, 0, 0] i j = 0) → Θ i j = 0 := fun i j e => norm_le_zero_iff.1 (norm_le_of_yi_of_forall_Y0_norm_e_le yi hp M _ _ fun W m => by
    obtain ⟨b, q⟩ := s1 W m
    simp only [q, e, mul_zero, norm_zero, le_refl])
  have s2 : Θ = !![0, 0, Θ 0 2; 0, 0, Θ 1 2; 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> first | rfl | exact z _ _ fun _ _ => rfl
  have s3 : ‖Θ 1 2‖ ≤ η := norm_le_of_yi_of_forall_Y0_norm_e_le yi hp M _ _ fun W m => by
    obtain ⟨b, q⟩ := s1 W m
    obtain ⟨b', m', q'⟩ := nm W (y m)
    refine le_trans ?_ q'
    rw [q, norm_mul, mul_comm, PadicComplex.norm_extends]
    exact mul_le_mul_of_nonneg_left (ne.2.2 W m b' m') (norm_nonneg _)
  refine ⟨Θ 0 2, fun W m => congrFun (congrFun (h1 W m) 0) 2, fun s m => ?_, fun W r w' pm rt s m x e km => ?_⟩
  · have := congrFun (congrFun (h2 s m) 0) 2
    rw [s2] at this
    simp [Matrix.mul_apply, Fin.sum_univ_three] at this
    rw [← norm_neg, show -(s • Θ 0 2 - Θ 0 2) = M.k (l s) * s • Θ 1 2 by linear_combination -this, norm_k_mul, norm_G_smul_eq]
    exact (mul_le_of_le_one_left (norm_nonneg _) (l1 s m)).trans s3
  · obtain ⟨N, n, q⟩ := h3 W r w' pm rt s m x e km
    rw [mul_assoc, show Θ.map (M.e W) = !![0, 0, M.e W (Θ 0 2); 0, 0, M.e W (Θ 1 2); 0, 0, 0] by
      rw [s2]; ext i j; fin_cases i <;> fin_cases j <;> simp] at q
    exact corner_eq_of_unitriangular_pow_eq_exp n q
theorem exists_rational_approx_sum_e_conj (fx : FX) (hp : p ≠ 2) (M : CompletedChartRing k) {J : Subgroup X.Au} {ι : Type} [Fintype ι] {r : ι → X.Au} (h : IsCosetRepresentativeSystem₂ (X.PointwiseFixingSubgroup (insert (k.τ 0) X.ConstantField₃)) J r) {θ : M.A}
    (d : 0 < δ) (hθ : ∀ s : k.G, s.1 ∈ J → ‖s • θ - θ‖ ≤ δ) : ∃ f ∈ (Qb p)⟮k.τ 0⟯, f ∈ k.Rb ∧ ∀ (W : k.Y) (U : ι → k.Y), (∀ q, (U q).1 = (r q)⁻¹ • W.1) →
      ‖∑ q, M.e (U q) θ - X.ev W f‖ ≤ p ^ 8 * δ := by
  let g : ι → k.G := fun q => ⟨r q, (mem_fx_insert_tau_iff.1 (h.1 q)).1⟩
  obtain ⟨f, m, b, e⟩ := (fx p X hp k M).1 (∑ q, g q • θ) δ d fun s hs => by
    obtain ⟨σ, hσ⟩ := exists_perm_reps_inv_mul_mem h (mem_fx_insert_tau_iff.2 ⟨s.2, hs⟩)
    rw [Finset.smul_sum, ← σ.sum_comp fun q => g q • θ, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d.le fun q _ => ?_
    rw [← norm_G_smul_eq M (g (σ q))⁻¹, smul_sub, inv_smul_smul, ← mul_smul, ← mul_smul, mul_assoc]
    exact hθ _ (hσ q)
  refine ⟨f, m, b, fun W U hU => le_of_eq_of_le (congrArg norm ?_) ((norm_e_le_norm M W _).trans e)⟩
  rw [map_sub, M.ej _ b, map_sum]
  exact congrArg (· - _) (Finset.sum_congr rfl fun q _ => (e_smul_eq_of_mem_fx_Cs M (s := g q) (mem_fx_insert_tau_iff.1 (h.1 q)).2 _ _ (by simp [hU, g]) _).symm)
end ProPGrothendieck.PadicSimpsonCocycles
