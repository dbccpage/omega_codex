import Gln.ForMathlib.Lie.CompactGroups.Structure.Proof.Torus

open NormedSpace
open scoped Matrix

namespace Science.CompactGroups

open QuantumControl

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "⟪" X ", " Y "⟫" => traceInner X Y

variable {G n : Type*} [Fintype n] [DecidableEq n]

theorem exists_commute_imp {𝔱 : Submodule ℝ (Matrix n n ℝ)} (skew : ∀ X ∈ 𝔱, Xᵀ = -X)
    (comm : ∀ X ∈ 𝔱, ∀ Y ∈ 𝔱, Commute X Y) : ∃ Y ∈ 𝔱, ∀ X, Commute Y X → ∀ H ∈ 𝔱, Commute H X := by
  let ad := LieAlgebra.ad ℝ (Matrix n n ℝ)
  obtain ⟨_, ⟨Y, hY, rfl⟩, min⟩ := (wellFounded_lt (α := Submodule ℝ (Matrix n n ℝ))).has_min
    ((fun Y => LinearMap.ker (ad Y)) '' 𝔱) ⟨_, 0, zero_mem _, rfl⟩
  refine ⟨Y, hY, fun X hX H hH => ?_⟩
  have swap (Z : Matrix n n ℝ) : ⁅H, ⁅Y, Z⁆⁆ = ⁅Y, ⁅H, Z⁆⁆ := by
    rw [leibniz_lie, (comm H hH Y hY).lie_eq, zero_lie, zero_add]
  let f : Module.End ℝ (LinearMap.range (ad Y)) := (ad Y).restrict fun Z _ => ⟨Z, rfl⟩
  let g : Module.End ℝ (LinearMap.range (ad Y)) := (ad H).restrict (by rintro _ ⟨Z, rfl⟩; exact ⟨_, (swap Z).symm⟩)
  let e := LinearEquiv.ofInjectiveEndo f ((injective_iff_map_eq_zero f).2 (by
    rintro ⟨_, Z, rfl⟩ h
    refine Subtype.ext (traceInner_self_eq_zero.1 ((traceInner_lie (skew Y hY) ..).trans ?_))
    rw [show ⁅Y, ad Y Z⁆ = 0 from congrArg Subtype.val h, map_zero, neg_zero]))
  obtain ⟨μ, hμ⟩ := (Module.End.finite_hasEigenvalue (e.symm.toLinearMap ∘ₗ g)).exists_notMem
  have eq : LinearMap.ker (ad (H - μ • Y)) = LinearMap.ker (ad Y) := by
    refine eq_of_le_of_not_lt (fun Z hZ => by_contra fun ne => hμ ?_) (min _ ⟨_, sub_mem hH (𝔱.smul_mem μ hY), rfl⟩)
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨_, Z, rfl⟩) ⟨Module.End.mem_eigenspace_iff.2
      (e.symm_apply_eq.2 (Subtype.ext ?_)), fun h => ne (congrArg Subtype.val h)⟩
    have : ⁅H - μ • Y, Z⁆ = 0 := hZ
    rw [sub_lie, smul_lie, sub_eq_zero] at this
    exact (swap Z).trans (congrArg (⁅Y, ·⁆) this)
  have : ⁅H - μ • Y, X⁆ = 0 := eq.ge hX.lie_eq
  rwa [sub_lie, smul_lie, hX.lie_eq, smul_zero, sub_zero, ← commute_iff_lie_eq] at this

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {σ : G →* Matrix n n ℝ}
  (hσ : Continuous σ) {H S T : Subgroup G} {X : Matrix n n ℝ}

include hσ

open scoped Matrix.Norms.Operator in
theorem exists_commute_conj (orth : ∀ g, σ g ∈ Matrix.orthogonalGroup n ℝ) (closed : IsClosed (H : Set G))
    {A B : Matrix n n ℝ} (hA : A ∈ lieAlgebra σ H) (hB : B ∈ lieAlgebra σ H) :
    ∃ g ∈ H, Commute A (σ g * B * σ g⁻¹) := by
  obtain ⟨k, hk, max⟩ := closed.isCompact.exists_isMaxOn ⟨1, one_mem _⟩ (f := fun g => ⟪A, σ g * B * σ g⁻¹⟫)
    (continuous_traceInner.comp (f := fun g => (A, σ g * B * σ g⁻¹)) (by fun_prop)).continuousOn
  have hZ := conj_mem_lieAlgebra hσ closed closed (fun x hx => mul_mem (mul_mem hk hx) (inv_mem hk)) hB
  refine ⟨k, hk, ?_⟩
  have bound (t : ℝ) : ⟪A, exp (t • ⁅A, σ k * B * σ k⁻¹⁆) * (σ k * B * σ k⁻¹) * exp (t • -⁅A, σ k * B * σ k⁻¹⁆)⟫ ≤
      ⟪A, σ k * B * σ k⁻¹⟫ := by
    obtain ⟨u, hu, e⟩ := (mem_lieAlgebra hσ closed).1 ((lieAlgebra σ H).lie_mem hA hZ) t
    rw [smul_neg, ← map_inv_eq_exp e, ← e]
    simpa only [mul_inv_rev, map_mul, mul_assoc] using isMaxOn_iff.1 max _ (mul_mem hu hk)
  generalize σ k * B * σ k⁻¹ = Z at hZ bound
  have := IsLocalMax.hasDerivAt_eq_zero (.of_forall fun t => (bound t).trans_eq (by simp))
    ((LinearMap.toContinuousLinearMap (traceInner A)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_conj ⁅A, Z⁆ Z))
  rw [commute_iff_lie_eq, ← traceInner_self_eq_zero]
  nth_rw 1 [← lie_skew A Z]
  rw [map_neg, LinearMap.neg_apply, traceInner_lie (transpose_eq_neg_of_mem_lieAlgebra hσ orth hZ), neg_neg,
    ← lie_skew Z, map_neg, neg_eq_zero]
  exact this

variable (inj : Function.Injective σ)

include inj

theorem exists_isTorus {𝔞 : Submodule ℝ (Matrix n n ℝ)} (le : ∀ X ∈ 𝔞, X ∈ lieAlgebra σ ⊤)
    (comm : ∀ X ∈ 𝔞, ∀ Y ∈ 𝔞, Commute X Y) : ∃ T : Subgroup G, IsTorus T ∧ ∀ X ∈ 𝔞, X ∈ lieAlgebra σ T :=
  let ⟨T, h, le⟩ := exists_isMulCommutative hσ inj le comm
  have := h.2.2
  ⟨T, isTorus_of_isMulCommutative hσ inj h.1 h.2.1.2, le⟩

theorem IsTorus.exists_le_of_commute (hS : IsTorus S) (hX : X ∈ lieAlgebra σ ⊤)
    (comm : ∀ Y ∈ lieAlgebra σ S, Commute Y X) : ∃ T, IsTorus T ∧ S ≤ T ∧ X ∈ lieAlgebra σ T := by
  have := (hσ.isClosedEmbedding inj).t2Space
  obtain ⟨closed, connected, _⟩ := hS.isClosed_and
  have split {Y} (hY : Y ∈ (lieAlgebra σ S).toSubmodule ⊔ ℝ ∙ X) : ∃ A ∈ lieAlgebra σ S, ∃ c : ℝ, A + c • X = Y := by
    simpa [Submodule.mem_sup, Submodule.mem_span_singleton] using hY
  obtain ⟨T, hT, le⟩ := exists_isTorus hσ inj (𝔞 := (lieAlgebra σ S).toSubmodule ⊔ ℝ ∙ X) (fun Y hY => by
      obtain ⟨A, hA, c, rfl⟩ := split hY
      exact add_mem (lieAlgebra_mono le_top hA) ((lieAlgebra σ ⊤).smul_mem c hX)) fun Y hY Z hZ => by
    obtain ⟨A, hA, c, rfl⟩ := split hY
    obtain ⟨B, hB, d, rfl⟩ := split hZ
    exact ((commute_of_isMulCommutative hσ closed hA hB).add_right ((comm A hA).smul_right d)).add_left
      (((comm B hB).symm.add_right ((Commute.refl X).smul_right d)).smul_left c)
  exact ⟨T, hT, le_of_lieAlgebra_le hσ inj closed connected.2 hT.isClosed_and.1 fun Y hY =>
    le Y (Submodule.mem_sup_left hY), le X (Submodule.mem_sup_right (Submodule.mem_span_singleton_self X))⟩

theorem IsMaximalTorus.mem_lieAlgebra (hT : IsMaximalTorus T) (hX : X ∈ lieAlgebra σ ⊤)
    (comm : ∀ Y ∈ lieAlgebra σ T, Commute Y X) : X ∈ lieAlgebra σ T :=
  let ⟨_, h, le, mem⟩ := hT.1.exists_le_of_commute hσ inj hX comm
  lieAlgebra_mono (hT.2 h le) mem

variable (orth : ∀ g, σ g ∈ Matrix.orthogonalGroup n ℝ)

include orth

omit [IsTopologicalGroup G] inj in
theorem IsTorus.exists_commute_imp [T2Space G] (hS : IsTorus S) :
    ∃ Y ∈ lieAlgebra σ S, ∀ X, Commute Y X → ∀ Z ∈ lieAlgebra σ S, Commute Z X :=
  let ⟨closed, _, _⟩ := hS.isClosed_and
  CompactGroups.exists_commute_imp (𝔱 := (lieAlgebra σ S).toSubmodule)
    (fun _ => transpose_eq_neg_of_mem_lieAlgebra hσ orth) fun _ hX _ hY => commute_of_isMulCommutative hσ closed hX hY

theorem IsMaximalTorus.exists_map_conj_le (hT : IsMaximalTorus T) (hS : IsTorus S) :
    ∃ g, S.map (MulAut.conj g).toMonoidHom ≤ T := by
  have := (hσ.isClosedEmbedding inj).t2Space
  obtain ⟨Y, hY, regY⟩ := hT.1.exists_commute_imp hσ orth
  obtain ⟨Z, hZ, regZ⟩ := hS.exists_commute_imp hσ orth
  obtain ⟨g, -, comm⟩ := exists_commute_conj hσ orth (H := ⊤) (by simp) (lieAlgebra_mono le_top hY)
    (lieAlgebra_mono le_top hZ)
  refine ⟨g, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨X, hX, e⟩ := exists_exp_eq_of_mem hσ hS.isClosed_and.1 hS.isClosed_and.2.1.2 hs
  obtain ⟨t, ht, e'⟩ := exists_map_eq_exp hσ hT.1.isClosed_and.1 (hT.mem_lieAlgebra hσ inj
    (conj_mem_lieAlgebra hσ (g := g) hS.isClosed_and.1 (by simp) (by simp) hX) fun W hW => by
      have := commute_map_conj (σ := σ) g⁻¹ (regY _ comm W hW)
      rw [map_inv_conj] at this
      exact (map_conj_inv (σ := σ) g W ▸ commute_map_conj (σ := σ) g (regZ _ this.symm X hX)).symm)
  rw [exp_map_conj, e, ← map_mul, ← map_mul] at e'
  exact Set.mem_of_eq_of_mem (inj e').symm ht

open scoped Matrix.Norms.Operator in
theorem IsMaximalTorus.lieAlgebra_le (hT : IsMaximalTorus T) (closed : IsClosed (H : Set G))
    (le : H ≤ Subgroup.normalizer (T : Set G)) : lieAlgebra σ H ≤ lieAlgebra σ T := fun X hX => by
  have := (hσ.isClosedEmbedding inj).t2Space
  obtain ⟨hc, -, _⟩ := hT.1.isClosed_and
  refine hT.mem_lieAlgebra hσ inj (lieAlgebra_mono le_top hX) fun Y hY => ?_
  have mem : ⁅Y, X⁆ ∈ lieAlgebra σ T := lie_skew Y X ▸ neg_mem
    (deriv_mem (S := (lieAlgebra σ T).toSubmodule) (hasDerivAt_conj X Y) fun t _ => by
      obtain ⟨u, hu, e⟩ := (CompactGroups.mem_lieAlgebra hσ closed).1 hX t
      have := conj_mem_lieAlgebra hσ hc hc (fun x hx => (le hu x).1 hx) hY
      rwa [map_inv_eq_exp e, e, ← smul_neg] at this)
  rw [commute_iff_lie_eq, ← traceInner_self_eq_zero, traceInner_lie (transpose_eq_neg_of_mem_lieAlgebra hσ orth hY),
    (commute_of_isMulCommutative hσ hc hY mem).lie_eq, map_zero, neg_zero]

end Science.CompactGroups
