import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.MarkedExtensions₂.B
open Module Submodule
variable {O K X : Type} [Group O] [TopologicalSpace O] [Field K] [TopologicalSpace K] [IsTopologicalRing K] [TopologicalSpace X] (χ ψ : O →* K)
def continuousCocycleSubmodule : Submodule K (O → K) where
  carrier := {z | IsContinuousCocycle₃ ψ z}
  zero_mem' := ⟨continuous_const, by simp⟩
  add_mem' := fun a b => ⟨a.1.add b.1, fun x y => by simp only [Pi.add_apply, a.2 x y, b.2 x y]; ring⟩
  smul_mem' := fun c _ a => ⟨a.1.const_smul c, fun x y => by simp only [Pi.smul_apply, smul_eq_mul, a.2 x y]; ring⟩
theorem Zs_id_eq_cocycle_submodule : CocycleSpan ψ (RingHom.id K) = continuousCocycleSubmodule ψ :=
  le_antisymm (span_le.2 fun _ ⟨_, h, e⟩ => e ▸ h) fun z h => subset_span ⟨z, h, rfl⟩
def characterCoboundary : O → K := fun x => ψ x - 1
def boundsCupProduct (m b c : O → K) : Prop := Continuous c ∧ ∀ x y, c (x * y) = c x + χ x * ψ x * c y + m x * ψ x * b y
variable {χ ψ}
theorem cocycle_principal_of_continuous (h : Continuous ψ) : IsContinuousCocycle₃ ψ (characterCoboundary ψ) := ⟨h.sub continuous_const, fun x y => by simp only [characterCoboundary, map_mul]; ring⟩
theorem isContinuousCocycle_sub_of_boundsCupProduct {m b c c' : O → K} (h : boundsCupProduct χ ψ m b c) (h' : boundsCupProduct χ ψ m b c') : IsContinuousCocycle₃ (χ * ψ) (c - c') :=
  ⟨h.1.sub h'.1, fun x y => by simp only [Pi.sub_apply, MonoidHom.mul_apply, h.2 x y, h'.2 x y]; ring⟩
omit [TopologicalSpace O] [TopologicalSpace K] [IsTopologicalRing K] in
theorem exists_dual_apply_eq_one_of_ne_one (h : ψ ≠ 1) : ∃ l : Dual K (O → K), l (characterCoboundary ψ) = 1 := by
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 h
  exact ⟨(ψ x - 1)⁻¹ • LinearMap.proj x, inv_mul_cancel₀ (sub_ne_zero.2 hx)⟩

theorem exists_bilinear_boundsCupProduct (hχ : Continuous χ) (hψ : Continuous ψ) (χ1 : χ ≠ 1) (ψ1 : ψ ≠ 1) (h : ∀ m b, IsContinuousCocycle₃ χ m → IsContinuousCocycle₃ ψ b → ∃ c, boundsCupProduct χ ψ m b c) :
    ∃ k : (O → K) →ₗ[K] (O → K) →ₗ[K] (O → K), (∀ m b, IsContinuousCocycle₃ χ m → IsContinuousCocycle₃ ψ b → boundsCupProduct χ ψ m b (k m b)) ∧ (∀ m, k m (characterCoboundary ψ) = m * ψ) ∧
      ∃ l : Dual K (O → K), ∀ b, k (characterCoboundary χ) b = l b • characterCoboundary (χ * ψ) - b := by
  let d : C(O, K) →ₗ[K] (O → O → K) := ⟨⟨fun c x y => c (x * y) - c x - χ x * ψ x * c y, fun a b => by ext; simp; ring⟩, fun a b => by ext; simp; ring⟩
  obtain ⟨g0, hg0⟩ := d.rangeRestrict.exists_rightInverse_of_surjective d.range_rangeRestrict
  obtain ⟨g, hg⟩ := g0.exists_extend
  let u : (O → K) →ₗ[K] (O → K) →ₗ[K] (O → O → K) := LinearMap.mk₂ K (fun m b x y => m x * ψ x * b y) (fun _ _ _ => by ext; simp; ring) (fun _ _ _ => by ext; simp; ring)
    (fun _ _ _ => by ext; simp; ring) (fun _ _ _ => by ext; simp; ring)
  have H : ∀ m b, IsContinuousCocycle₃ χ m → IsContinuousCocycle₃ ψ b → boundsCupProduct χ ψ m b (g (u m b)) := fun m b hm hb => by
    obtain ⟨c, c1, c2⟩ := h m b hm hb
    have e : d ⟨c, c1⟩ = u m b := by ext x y; simp [d, u, c2]; ring
    have := congrArg Subtype.val (LinearMap.congr_fun hg0 ⟨_, _, e⟩)
    rw [← hg] at this
    exact ⟨(g _).continuous, fun x y => by have := congrFun₂ this x y; simp [d, u] at this ⊢; linear_combination this⟩
  obtain ⟨μ, hμ⟩ := exists_dual_apply_eq_one_of_ne_one χ1
  obtain ⟨l, hl⟩ := exists_dual_apply_eq_one_of_ne_one ψ1
  let n := 1 - μ.smulRight (characterCoboundary χ)
  let n' := 1 - l.smulRight (characterCoboundary ψ)
  refine ⟨LinearMap.mk₂ K (fun m b => g (u (n m) (n' b)) + l b • (m * ψ) - μ m • n' b) (fun _ _ _ => by ext; simp; ring) (fun _ _ _ => by ext; simp; ring)
    (fun _ _ _ => by ext; simp; ring) (fun _ _ _ => by ext; simp; ring), fun m b hm hb => ?_, fun m => by simp [n', hl], l, fun b => ?_⟩
  · have hb' : IsContinuousCocycle₃ ψ (n' b) := (continuousCocycleSubmodule ψ).sub_mem hb (smul_mem _ _ (cocycle_principal_of_continuous hψ))
    obtain ⟨c1, c2⟩ := H (n m) _ ((continuousCocycleSubmodule χ).sub_mem hm (smul_mem _ _ (cocycle_principal_of_continuous hχ))) hb'
    refine ⟨(c1.add ((hm.1.mul hψ).const_smul _)).sub (hb'.1.const_smul _), fun x y => ?_⟩
    simp only [LinearMap.mk₂_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, c2, hm.2 x y, hb'.2 x y, map_mul]
    simp [n, n', characterCoboundary]; ring
  · ext x; simp [n, n', hμ]; simp [characterCoboundary]; ring

omit [Group O] [TopologicalSpace O] in
theorem continuous_dual_apply_of_pointwise (S : Submodule K (O → K)) [Module.Finite K S] (g : X → S) (h : ∀ y, Continuous fun x => (g x).1 y) (l : Dual K S) : Continuous fun x => l (g x) := by
  have : l ∈ span K (Set.range fun y : O => LinearMap.proj y ∘ₗ S.subtype) := FiniteDimensional.mem_span_of_iInf_ker_le_ker fun z hz => by
    rw [show z = 0 from Subtype.ext (funext fun y => (mem_iInf _).1 hz y)]; exact zero_mem _
  induction this using span_induction with
  | mem _ k => obtain ⟨y, rfl⟩ := k; exact h y
  | zero => exact continuous_const
  | add _ _ _ _ a b => exact a.add b
  | smul c _ _ a => exact a.const_smul c

omit [Group O] [TopologicalSpace O] in
theorem continuous_bilinear_apply (S S' : Submodule K (O → K)) [Module.Finite K S] [Module.Finite K S'] (g : X → S) (g' : X → S') (h : ∀ y, Continuous fun x => (g x).1 y)
    (h' : ∀ y, Continuous fun x => (g' x).1 y) (k : (O → K) →ₗ[K] (O → K) →ₗ[K] (O → K)) (y : O) : Continuous fun x => k (g x) (g' x) y := by
  let e := finBasis K S
  have : ∀ x, k (g x) (g' x) y = ∑ i, e.coord i (g x) * (LinearMap.proj y ∘ₗ k (e i) ∘ₗ S'.subtype) (g' x) := fun x => by
    conv_lhs => rw [← e.sum_repr (g x)]
    simp [-Basis.sum_repr]
  simp only [this]
  exact continuous_finsetSum _ fun i _ => (continuous_dual_apply_of_pointwise S g h _).mul (continuous_dual_apply_of_pointwise S' g' h' _)

omit [IsTopologicalRing K] in
theorem cocycle_inv_and_conj_of_eq_one {z : O → K} (h : IsContinuousCocycle₃ ψ z) {g : O} (e : ψ g = 1) : z g⁻¹ = -z g ∧ (fun y => z (g * y * g⁻¹)) = z - z g • characterCoboundary ψ := by
  have h1 : z 1 = 0 := by simpa using h.2 1 1
  have h2 : z g⁻¹ = -z g := by have := h.2 g g⁻¹; rw [mul_inv_cancel, h1, e] at this; linear_combination -this
  exact ⟨h2, funext fun y => by simp [h.2, h2, e, characterCoboundary]; ring⟩

omit [IsTopologicalRing K] in
theorem bilinear_conj_sub_eq_smul_characterCoboundary {k : (O → K) →ₗ[K] (O → K) →ₗ[K] (O → K)} {m b : O → K} (hm : IsContinuousCocycle₃ χ m) (hb : IsContinuousCocycle₃ ψ b) (h : boundsCupProduct χ ψ m b (k m b)) (k2 : ∀ m, k m (characterCoboundary ψ) = m * ψ)
    {l : Dual K (O → K)} (k3 : ∀ b, k (characterCoboundary χ) b = l b • characterCoboundary (χ * ψ) - b) {g : O} (e : χ g = 1) (e' : ψ g = 1) :
    (fun y => k m b (g * y * g⁻¹)) - k (fun y => m (g * y * g⁻¹)) (fun y => b (g * y * g⁻¹)) = (m g * l b - k m b g) • characterCoboundary (χ * ψ) := by
  have b1 : b 1 = 0 := by simpa using hb.2 1 1
  have h1 : k m b 1 = 0 := by simpa [b1] using h.2 1 1
  have h2 : k m b g⁻¹ = m g * b g - k m b g := by have := h.2 g g⁻¹; rw [mul_inv_cancel, h1, e, e', (cocycle_inv_and_conj_of_eq_one hb e').1] at this; linear_combination -this
  rw [(cocycle_inv_and_conj_of_eq_one hm e).2, (cocycle_inv_and_conj_of_eq_one hb e').2, map_sub, map_smul, k2, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, k3]
  ext y
  simp [h.2, hm.2, h2, (cocycle_inv_and_conj_of_eq_one hb e').1, e, e', characterCoboundary]; ring
end ProPGrothendieck.MarkedExtensions₂.B
