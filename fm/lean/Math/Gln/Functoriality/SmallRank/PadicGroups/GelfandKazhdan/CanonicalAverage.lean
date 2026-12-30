import Gln.Functoriality.SmallRank.PadicGroups.GeometricLemma.SubgroupHaarMeasures
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.ProductMeasures
open Set Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace LocalHarmonicAnalysis.GelfandKazhdan
open SymplecticTransfer SymplecticTransfer.GeometricLemmaDoubleCoset
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V} {κ : G → ℂ} {J J' N : Subgroup G}
structure Chr (N : Subgroup G) (κ : G → ℂ) : Prop where
  lc : IsLocallyConstant κ
  mul : ∀ a ∈ N, ∀ b ∈ N, κ (a * b) = κ a * κ b
  one : κ 1 = 1
theorem Chr.mono (h : Chr N κ) (l : J ≤ N) : Chr J κ := ⟨h.lc, fun a x b y => h.mul a (l x) b (l y), h.one⟩
theorem Chr.ne (h : Chr N κ) {a} (ha : a ∈ N) : κ a ≠ 0 := fun e => by
  have := h.mul a ha _ (N.inv_mem ha)
  rw [mul_inv_cancel, h.one, e] at this; simp at this
theorem chr_one (N : Subgroup G) : Chr N fun _ => 1 := ⟨IsLocallyConstant.const _, by simp, rfl⟩
theorem orb_lc (hs : Smooth π) (y : V) : IsLocallyConstant fun g => π g y := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun g : G => x⁻¹ * g := by fun_prop
  have : ∀ᶠ g in nhds x, π (x⁻¹ * g) y = y :=
    hc.continuousAt.preimage_mem_nhds ((hs y).mem_nhds (by simp))
  filter_upwards [this] with g hg
  rw [← mul_inv_cancel_left x g, map_mul, Module.End.mul_apply, hg]
theorem dual_ext {x y : V} (h : ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ x = ℓ y) : x = y := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  exact fun ℓ => by rw [map_sub, h, sub_self]
def avF (π : Representation ℂ G V) (J : Subgroup G) (κ : G → ℂ) (y : V) : V :=
  Classical.epsilon fun z => ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ j : J, κ j * ℓ (π j y) ∂normalizedHaar J univ
theorem exists_finite_average_eq_integral (hs : Smooth π) (hJ : IsCompact (J : Set G)) (hκ : IsLocallyConstant κ) (y : V) :
    ∃ (s : Finset (ℂ × V)) (r : ℂ × V → J) (c : ℂ × V → ℂ), ∑ m ∈ s, c m = 1 ∧ ∀ ℓ : V →ₗ[ℂ] ℂ,
      ℓ (∑ m ∈ s, c m • κ (r m) • π (r m) y) = ∫ j : J, κ j * ℓ (π j y) ∂normalizedHaar J univ := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  obtain ⟨s, r, c, -, e⟩ := quad (G := J) _ ((hκ.prodMk (orb_lc hs y)).comp_continuous continuous_subtype_val)
    (normalizedHaar J univ) _ isCompact_univ
  refine ⟨s, r, c, by simpa using (e fun _ => 1).symm, fun ℓ => ?_⟩
  simpa [map_sum] using (e fun m => m.1 * ℓ m.2).symm
theorem dual_average_eq_integral (hs : Smooth π) (hJ : IsCompact (J : Set G)) (hκ : IsLocallyConstant κ) (y : V) (ℓ : V →ₗ[ℂ] ℂ) :
    ℓ (avF π J κ y) = ∫ j : J, κ j * ℓ (π j y) ∂normalizedHaar J univ :=
  let ⟨_, _, _, _, e⟩ := exists_finite_average_eq_integral hs hJ hκ y
  Classical.epsilon_spec (p := fun z => ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ j : J, κ j * ℓ (π j y) ∂normalizedHaar J univ) ⟨_, e⟩ ℓ
theorem integrable_average_integrand (hs : Smooth π) (hJ : IsCompact (J : Set G)) (hκ : IsLocallyConstant κ) (y : V) (ℓ : V →ₗ[ℂ] ℂ) :
    Integrable (fun j : J => κ j * ℓ (π j y)) (normalizedHaar J univ) := by
  have : CompactSpace J := isCompact_iff_compactSpace.1 hJ
  exact Continuous.integrable_of_hasCompactSupport ((hκ.continuous.mul ((orb_lc hs y).comp ℓ).continuous).comp
    continuous_subtype_val) (HasCompactSupport.of_compactSpace _)
structure AD (π : Representation ℂ G V) (J : Subgroup G) (κ : G → ℂ) : Prop where
  s : Smooth π
  c : IsCompact (J : Set G)
  k : Chr J κ
def av (A : AD π J κ) : V →ₗ[ℂ] V where
  toFun := avF π J κ
  map_add' x y := dual_ext fun ℓ => by
    rw [map_add, dual_average_eq_integral A.s A.c A.k.lc, dual_average_eq_integral A.s A.c A.k.lc, dual_average_eq_integral A.s A.c A.k.lc,
      ← integral_add (integrable_average_integrand A.s A.c A.k.lc _ _) (integrable_average_integrand A.s A.c A.k.lc _ _)]
    simp [mul_add]
  map_smul' c x := dual_ext fun ℓ => by
    rw [map_smul, dual_average_eq_integral A.s A.c A.k.lc, dual_average_eq_integral A.s A.c A.k.lc, smul_eq_mul, ← integral_const_mul]
    simp [mul_left_comm]
variable (A : AD π J κ)
theorem linear_av_eq_integral (y : V) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (av A y) = ∫ j : J, κ j * ℓ (π j y) ∂normalizedHaar J univ :=
  dual_average_eq_integral A.s A.c A.k.lc y ℓ
theorem average_eq_finite_sum (y : V) : ∃ (s : Finset (ℂ × V)) (r : ℂ × V → J) (c : ℂ × V → ℂ), ∑ m ∈ s, c m = 1 ∧
    av A y = ∑ m ∈ s, c m • κ (r m) • π (r m) y :=
  let ⟨s, r, c, a, e⟩ := exists_finite_average_eq_integral A.s A.c A.k.lc y
  ⟨s, r, c, a, dual_ext fun ℓ => (linear_av_eq_integral A y ℓ).trans (e ℓ).symm⟩
theorem smul_action_average {j} (hj : j ∈ J) (y : V) : κ j • π j (av A y) = av A y := dual_ext fun ℓ => by
  have : CompactSpace J := isCompact_iff_compactSpace.1 A.c
  rw [map_smul, show ℓ (π j (av A y)) = _ from linear_av_eq_integral A y (ℓ ∘ₗ π j), linear_av_eq_integral, smul_eq_mul, ← integral_const_mul,
    ← integral_mul_left_eq_self (fun i : J => κ i * ℓ (π i y)) ⟨j, hj⟩]
  congr 1; ext i
  simp [A.k.mul j hj i i.2, mul_assoc]
theorem average_smul_action {j} (hj : j ∈ J) (y : V) : av A (κ j • π j y) = av A y := dual_ext fun ℓ => by
  have : CompactSpace J := isCompact_iff_compactSpace.1 A.c
  rw [linear_av_eq_integral, linear_av_eq_integral, ← integral_mul_right_eq_self (fun i : J => κ i * ℓ (π i y)) ⟨j, hj⟩]
  congr 1; ext i
  simp [A.k.mul i i.2 j hj, mul_assoc]
theorem map_average_eq_of_forall {W : Type} [AddCommGroup W] [Module ℂ W] (D : V →ₗ[ℂ] W) {y : V} {z : W}
    (h : ∀ j ∈ J, D (κ j • π j y) = z) : D (av A y) = z := by
  obtain ⟨s, r, c, a, e⟩ := average_eq_finite_sum A y
  rw [e, map_sum]
  simp only [map_smul D (c _), h _ (r _).2]
  rw [← Finset.sum_smul, a, one_smul]
theorem average_eq_self_of_fixed₂ {y : V} (h : ∀ j ∈ J, κ j • π j y = y) : av A y = y := map_average_eq_of_forall A LinearMap.id h
theorem average_mem_submodule {W : Submodule ℂ V} {y : V} (h : ∀ j ∈ J, π j y ∈ W) : av A y ∈ W := by
  obtain ⟨s, r, c, -, e⟩ := average_eq_finite_sum A y
  rw [e]
  exact W.sum_mem fun m _ => W.smul_mem _ (W.smul_mem _ (h _ (r m).2))
theorem average_average_of_le (A' : AD π J' κ) (l : J' ≤ J) (y : V) : av A (av A' y) = av A y :=
  map_average_eq_of_forall A' (av A) fun _ hj => average_smul_action A (l hj) y
theorem map_average_comm (Φ : V →ₗ[ℂ] V) (h : ∀ j ∈ J, ∀ y, Φ (π j y) = π j (Φ y)) (y : V) : Φ (av A y) = av A (Φ y) :=
  dual_ext fun ℓ => by
    rw [show ℓ (Φ (av A y)) = _ from linear_av_eq_integral A y (ℓ ∘ₗ Φ), linear_av_eq_integral]
    congr 1; ext i
    simp [h _ i.2]
end LocalHarmonicAnalysis.GelfandKazhdan
