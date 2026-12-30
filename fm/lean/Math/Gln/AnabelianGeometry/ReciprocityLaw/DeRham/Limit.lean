import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.Action
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.AlmostInvariant

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open Filter Topology Module

variable {p : ℕ} [Fact p.Prime]

namespace Limit
variable {N : ℕ} {G : OpenSubgroup (LocalGroup p)} {τ : LocalRep p N} {E E₀ E₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℚ_[p] E] [NormedAddCommGroup E₀] [NormedSpace ℚ_[p] E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℚ_[p] E₁] {ρ : G → E →L[ℚ_[p]] E}

variable (τ ρ) in
def tensor (g : G) : (Fin N → E) →L[ℚ_[p]] (Fin N → E) :=
  .pi fun i => ∑ j, τ g i j • (ρ g).comp (.proj j)

theorem tensor_apply (g : G) (x : Fin N → E) (i : Fin N) :
    tensor τ ρ g x i = ∑ j, τ g i j • ρ g (x j) := by simp [tensor]

theorem norm_tensor_le {g : G} (hρ : ∀ x, ‖ρ g x‖ = ‖x‖) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i j, ‖τ g i j‖ ≤ C) (x : Fin N → E) : ‖tensor τ ρ g x‖ ≤ N * C * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [tensor_apply]
  refine (norm_sum_le_of_le _ (n := fun _ => C * ‖x‖) fun j _ => ?_).trans (by simp [mul_assoc])
  rw [norm_smul, hρ]
  exact mul_le_mul (h i j) (norm_le_pi_norm x j) (norm_nonneg _) hC

theorem exists_bound_tensor (hτ : IsRep G τ) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) :
    ∃ C : ℝ, ∀ g x, ‖tensor τ ρ g x‖ ≤ C * ‖x‖ := by
  obtain ⟨C, hC⟩ := G.isClosed.isCompact.exists_bound_of_continuousOn
    (continuousOn_pi.2 fun a : Fin N × Fin N => hτ.continuousOn_entry a.1 a.2)
  have h₀ := (norm_nonneg _).trans (hC 1 G.one_mem)
  exact ⟨_, fun g => norm_tensor_le (hρ g) h₀ fun i j =>
    (pi_norm_le_iff_of_nonneg h₀).1 (hC g g.2) (i, j)⟩

theorem IsExtension.tensor {ρ₀ : G → E₀ →L[ℚ_[p]] E₀} {ρ₁ : G → E₁ →L[ℚ_[p]] E₁}
    {i : E₀ →L[ℚ_[p]] E} {π : E →L[ℚ_[p]] E₁} (h : IsExtension ρ₀ ρ ρ₁ i π) (τ : LocalRep p N) :
    IsExtension (tensor τ ρ₀) (tensor τ ρ) (tensor τ ρ₁) (.piMap fun _ => i)
      (.piMap fun _ => π) where
  left g u := by ext; simp [tensor_apply, h.left]
  right g x := by ext; simp [tensor_apply, h.right]
  exact x := by simp [funext_iff, h.exact, Classical.skolem]
  norm_le := h.norm_le.imp fun c ⟨hc, hi⟩ => ⟨hc, fun u =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      (hi _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (i ∘ u) j) hc.le)⟩
  exists_lift := h.exists_lift.imp fun c ⟨hc, hπ⟩ => ⟨hc, fun z => by
    choose s hs hsc using hπ
    exact ⟨s ∘ z, funext fun _ => hs _, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j =>
      (hsc _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) hc.le)⟩⟩

variable (G) in
def twist (j : ℤ) (g : G) : ℂ_[p] →L[ℚ_[p]] ℂ_[p] :=
  cyclotomic g.1 ^ j • ⟨⟨⟨act g.1, map_add _⟩, act_smul _⟩, continuous_act _⟩

theorem twist_apply (j : ℤ) (g : G) (z : ℂ_[p]) : twist G j g z = cyclotomic g.1 ^ j • act g z := rfl

theorem tensor_twist (j : ℤ) (g : G) (z : Fin N → ℂ_[p]) :
    tensor τ (twist G j) g z = cyclotomic g.1 ^ j • action τ g z := by
  ext
  simp [tensor_apply, twist_apply, action, Finset.smul_sum, smul_comm (cyclotomic g.1 ^ j)]

theorem invariants_twist (hA : AxSenTate p) {j : ℤ} (hj : j ≠ 0) : invariants (twist G j) = ⊥ :=
  eq_bot_iff.2 fun z hz => hA.twisted G j z hj fun g hg => hz ⟨g, hg⟩

theorem finiteDimensional_twist (hA : AxSenTate p) (j : ℤ) :
    FiniteDimensional ℚ_[p] (invariants (twist G j)) := by
  obtain hj | rfl := ne_or_eq j 0
  · exact Submodule.finiteDimensional_of_le (invariants_twist hA hj).le
  obtain ⟨k, _, hk⟩ := (krullTopology_mem_nhds_one_iff _ _ _).1 G.mem_nhds_one
  refine Submodule.finiteDimensional_of_le (S₂ :=
    ((IsScalarTower.toAlgHom ℚ_[p] (PadicAlgCl p) ℂ_[p]).comp k.val).toLinearMap.range) fun z hz => ?_
  have hz (g) (hg : g ∈ G) : act g z = z := by simpa [twist_apply] using hz ⟨g, hg⟩
  obtain ⟨x, rfl⟩ := hA.invariants G z hz
  refine ⟨⟨x, (InfiniteGalois.fixedField_fixingSubgroup k).le fun g => ?_⟩, rfl⟩
  exact UniformSpace.Completion.coe_injective _ ((act_coe _ _).symm.trans (hz g (hk g.2)))

theorem isProper_twist (hA : AxSenTate p) (j : ℤ) : IsProper (twist G j) := by
  have := finiteDimensional_twist (G := G) hA j
  obtain ⟨c, hc, h⟩ := hA.closedRange G j
  refine isProper_of_closedRange hc fun z ε hz => ?_
  obtain ⟨y, hy, hyz⟩ := h z ε fun g hg => hz ⟨g, hg⟩
  exact ⟨⟨y, fun g => hy g g.2⟩, hyz⟩

theorem exists_decomposition (hW : WeightDescent p) (hτ : IsRep G τ) (h : IsHodgeTate τ) :
    ∃ (e : (Fin N → ℂ_[p]) ≃L[ℚ_[p]] (Fin N → ℂ_[p])) (w : Fin N → ℕ), (∀ k, w k ≤ 1) ∧
      ∀ (j : ℤ) k g x, twist G (j + w k) g (e x k) = e (tensor τ (twist G j) g x) k := by
  rw [IsHodgeTate, hW N G τ 0 hτ, hW N G τ 1 hτ, ← Submodule.span_union] at h
  let b := (Basis.ofSpan h.ge).reindex ((Basis.ofSpan h.ge).indexEquiv (Pi.basisFun _ _))
  have (k : Fin N) : ∃ w : ℕ, w ≤ 1 ∧ ∀ g ∈ G, action τ g (b k) = cyclotomic g ^ w • b k :=
    (Basis.ofSpan_subset h.ge ⟨_, (Basis.reindex_apply _ _ k).symm⟩).elim
      (⟨0, zero_le_one, ·⟩) (⟨1, le_rfl, ·⟩)
  choose w hw hb using this
  refine ⟨b.equivFunL.restrictScalars ℚ_[p], w, hw, fun j k g x => ?_⟩
  rw [tensor_twist, map_smul, twist_apply, zpow_add₀ (cyclotomic_ne_zero _), mul_smul, zpow_natCast]
  exact congrArg _ (repr_action b (fun k => hb k g g.2) x k).symm

section
variable (hA : AxSenTate p) (hW : WeightDescent p) (hτ : IsRep G τ) (h : IsHodgeTate τ)
include hA hW hτ h

theorem isProper_tensor (j : ℤ) : IsProper (tensor τ (twist G j)) := by
  obtain ⟨e, w, -, he⟩ := exists_decomposition hW hτ h
  exact isProper_of_pi e (he j) fun _ => isProper_twist hA _

theorem finiteDimensional_tensor (j : ℤ) :
    FiniteDimensional ℚ_[p] (invariants (tensor τ (twist G j))) := by
  obtain ⟨e, w, -, he⟩ := exists_decomposition hW hτ h
  have := finiteDimensional_twist (G := G) hA
  exact (invariantsPi e (he j)).symm.finiteDimensional

theorem finrank_add_finrank : finrank ℚ_[p] (invariants (tensor τ (twist G (-1)))) +
    finrank ℚ_[p] (invariants (tensor τ (twist G 0))) =
      N * finrank ℚ_[p] (invariants (twist G 0)) := by
  obtain ⟨e, w, hw, he⟩ := exists_decomposition hW hτ h
  have := finiteDimensional_twist (G := G) hA
  let d (j : ℤ) := finrank ℚ_[p] (invariants (twist G j))
  have hd (j) (hj : j ≠ 0) : d j = 0 := Submodule.finrank_eq_zero.2 (invariants_twist hA hj)
  have hk (k) : d (-1 + w k) + d (0 + w k) = d 0 := by
    obtain hk | hk := Nat.le_one_iff_eq_zero_or_eq_one.1 (hw k) <;> simp [hk, hd]
  rw [(invariantsPi e (he _)).finrank_eq, (invariantsPi e (he _)).finrank_eq, finrank_pi_fintype,
    finrank_pi_fintype, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => hk k, Fin.sum_const]
  rfl

end

theorem exists_quotient {M : Type} [AddCommGroup M] [Module ℚ_[p] M] (ν : Seminorm ℚ_[p] M) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℚ_[p] E) (q : M →ₗ[ℚ_[p]] E),
      Function.Surjective q ∧ ∀ b, ‖q b‖ = ν b := by
  let _ := ν.toAddGroupSeminorm.toSeminormedAddCommGroup
  let _ : NormedSpace ℚ_[p] M := ⟨fun c b => (map_smul_eq_mul ν c b).le⟩
  exact ⟨SeparationQuotient M, inferInstance, inferInstance,
    (SeparationQuotient.mkCLM ℚ_[p] M).toLinearMap, SeparationQuotient.surjective_mk, fun _ => rfl⟩

theorem exists_factorization {M : Type} [AddCommGroup M] [Module ℚ_[p] M] {q : M →ₗ[ℚ_[p]] E}
    (hq : Function.Surjective q) (f : M →ₗ[ℚ_[p]] E₁) (c : ℝ) (hf : ∀ b, ‖f b‖ ≤ c * ‖q b‖) :
    ∃ φ : E →L[ℚ_[p]] E₁, ∀ b, φ (q b) = f b := by
  obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hq)
  have hs (x) : q (s x) = x := LinearMap.congr_fun hs x
  exact ⟨(f ∘ₗ s).mkContinuous c fun x => by simpa [hs] using hf (s x),
    fun b => by simpa [hs, sub_eq_zero] using hf (s (q b) - b)⟩

variable {P : DeRhamRing p}

theorem norm_eq_zero_iff {b : P.B} : P.norm 1 b = 0 ↔ P.t ^ 2 ∣ b := by
  obtain ⟨c, -, hc⟩ := P.θ_bounded 1
  obtain ⟨d, -, hd⟩ := P.norm_graded 1
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, rfl⟩ := (P.θ_eq_zero b).1 (by simpa [h] using hc b)
    exact sq P.t ▸ mul_dvd_mul_left _ ((P.θ_eq_zero a).1 (by simpa [h] using (hd a).1))
  · rintro ⟨a, rfl⟩
    exact le_antisymm (by simpa [sq, mul_assoc] using (hd (P.t * a)).2) (apply_nonneg _ _)

variable {q : P.B →ₗ[ℚ_[p]] E} {π : E →L[ℚ_[p]] ℂ_[p]} (hq : Function.Surjective q)
  (hn : ∀ b, ‖q b‖ = P.norm 1 b) (hρ : ∀ g b, ρ g (q b) = (cyclotomic g.1)⁻¹ • q (P.gal g b))
  (hπ : ∀ b, π (q b) = P.θ b)
include hq hn hρ hπ

theorem exists_isExtension : ∃ i, IsExtension (twist G 0) ρ (twist G (-1)) i π := by
  obtain ⟨c, hc, h⟩ := P.norm_graded 1
  simp only [pow_one, ← hn] at h
  obtain ⟨i, hi⟩ : ∃ i : ℂ_[p] →L[ℚ_[p]] E, ∀ b, i (P.θ b) = q (P.t * b) :=
    exists_factorization (q := P.θ.toLinearMap) P.θ_surjective (q ∘ₗ .mulLeft _ P.t) c
      fun b => (h b).2
  refine ⟨i, fun g => P.θ_surjective.forall.2 fun b => ?_, fun g => hq.forall.2 fun b => ?_,
    hq.forall.2 fun b => ⟨fun hb => ?_, ?_⟩,
    ⟨c, hc, P.θ_surjective.forall.2 fun b => hi b ▸ (h b).1⟩, ?_⟩
  · simp [twist_apply, ← P.θ_gal, hi, hρ, P.gal_t]
  · simp [twist_apply, P.θ_gal, hπ, hρ]
  · obtain ⟨a, rfl⟩ := (P.θ_eq_zero b).1 (hπ b ▸ hb)
    exact ⟨_, hi a⟩
  · rintro ⟨u, hu⟩
    obtain ⟨a, rfl⟩ := P.θ_surjective u
    simp [← hu, hi, hπ]
  · simpa only [hq.exists, hπ, hn] using P.exists_lift 1

theorem isDeRham_iff (hL : Lifting P) (hτ : IsRep G τ) (h : IsHodgeTate τ) :
    P.IsDeRham τ ↔ invariants (tensor τ (twist G (-1))) ≤
      (invariants (tensor τ ρ)).map (ContinuousLinearMap.piMap fun _ => π).toLinearMap := by
  have key (x : Fin N → P.B) (g : G) (i) :
      tensor τ ρ g (q ∘ x) i = q (x i) ↔ P.t ^ 2 ∣ P.action τ g x i - cyclotomic g.1 • x i := by
    rw [← norm_eq_zero_iff, ← hn, norm_eq_zero, map_sub, sub_eq_zero, map_smul,
      ← inv_smul_eq_iff₀ (cyclotomic_ne_zero _)]
    simp [tensor_apply, hρ, DeRhamRing.action, Finset.smul_sum, smul_comm (cyclotomic g.1)⁻¹]
  rw [hL.criterion N G τ hτ, and_iff_right h]
  refine forall_congr' fun z => imp_congr ?_ ?_
  · simp [mem_invariants, tensor_twist, inv_smul_eq_iff₀]
  · rw [Submodule.mem_map, hq.comp_left.exists]
    simp [mem_invariants, funext_iff, key, hπ, and_comm]

theorem isDeRham_iff_le_finrank (hA : AxSenTate p) (hW : WeightDescent p) (hL : Lifting P)
    (hτ : IsRep G τ) (h : IsHodgeTate τ) : P.IsDeRham τ ↔
      N * finrank ℚ_[p] (invariants (twist G 0)) ≤ finrank ℚ_[p] (invariants (tensor τ ρ)) := by
  obtain ⟨i, hi⟩ := exists_isExtension hq hn hρ hπ
  have := finiteDimensional_tensor hA hW hτ h
  have hle := (hi.tensor τ).map_le
  rw [isDeRham_iff hq hn hρ hπ hL hτ h, ← finrank_add_finrank hA hW hτ h,
    finrank_eq_of_rank_eq (hi.tensor τ).rank_eq, add_le_add_iff_right]
  exact ⟨fun h => by rw [hle.antisymm h], fun h => (Submodule.eq_of_le_of_finrank_le hle h).ge⟩

end Limit

open Limit in
theorem limitIsDeRham {P : DeRhamRing p} (hA : AxSenTate p) (hW : WeightDescent p) (hL : Lifting P) :
    LimitIsDeRham P := by
  intro N G τ hτ h happrox
  choose σ hσ hdR hστ using fun n : ℕ => happrox (1 / (n + 1)) (by positivity)
  obtain ⟨E, _, _, q, hq, hn⟩ := exists_quotient (P.norm 1)
  obtain ⟨c, -, hc⟩ := P.θ_bounded 1
  obtain ⟨π, hπ⟩ := exists_factorization hq P.θ.toLinearMap c fun b => hn b ▸ hc b
  choose ρ hρ using fun g : G => exists_factorization hq
    ((cyclotomic g.1)⁻¹ • q ∘ₗ (P.gal g).toLinearMap) 1 (by simp [norm_smul, hn, P.norm_gal])
  have hiso (g) : ∀ x, ‖ρ g x‖ = ‖x‖ := hq.forall.2 (by simp [hρ, norm_smul, hn, P.norm_gal])
  obtain ⟨i, hi⟩ := exists_isExtension hq hn hρ hπ
  obtain ⟨C, hC⟩ := exists_bound_tensor hτ hiso
  have := finiteDimensional_tensor hA hW hτ h
  have := Module.finite_of_rank_eq_nat (hi.tensor τ).rank_eq
  have hproper := isProper_tensor hA hW hτ h
  obtain ⟨n, hle⟩ := ((hi.tensor τ).isProper hC (hproper _) (hproper _)).exists_finrank_le
    (fun n => tensor (σ n) ρ) (ε := fun n => N * (1 / (n + 1)))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (N : ℝ)) fun n g x => by
      have : tensor (σ n) ρ g x - tensor τ ρ g x = tensor (σ n - τ) ρ g x := by
        ext
        simp [tensor_apply, sub_smul]
      rw [norm_sub_rev, this]
      exact norm_tensor_le (hiso g) (by positivity) (fun i j => (hστ n g g.2 i j).le) x
  exact (isDeRham_iff_le_finrank hq hn hρ hπ hA hW hL hτ h).2 <|
    ((isDeRham_iff_le_finrank hq hn hρ hπ hA hW hL (hσ n) (hdR n).isHodgeTate).1 (hdR n)).trans hle

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
