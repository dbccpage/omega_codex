import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.CuspAutomorphisms.InnerExponent

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles
section
variable {p : ℕ} [Fact p.Prime] {g n j : ℕ} {F G : Type} [Group F] [TopologicalSpace F] [Group G]

abbrev tupleMulAction (ac : G →* MulAut F) (j : ℕ) : MulAction G (Fin j → F) where
  smul x t := ac x ∘ t
  one_smul t := by change ac 1 ∘ t = t; simp
  mul_smul x y t := by change ac (x * y) ∘ t = ac x ∘ ac y ∘ t; rw [map_mul]; rfl

def cuspStabilizer (c : Multiplicative ℤ_[p] →ₜ* F) (χ : G →* ℤ_[p]ˣ) (ac : G →* MulAut F) : Subgroup G where
  carrier := {x | ∀ s, ac x (c (ofAdd s)) = c (ofAdd (χ x * s))}
  one_mem' s := by simp
  mul_mem' {x y} a b s := by rw [map_mul, MulAut.mul_apply, b, a, map_mul χ, Units.val_mul, mul_assoc]
  inv_mem' {x} a s := by
    apply (ac x).injective
    rw [a]; simp

variable [TopologicalSpace G]
theorem continuousSMul_tuples_of_continuous_action (ac : G →* MulAut F) (h : Continuous fun z : G × F => ac z.1 z.2) : letI := tupleMulAction ac j; ContinuousSMul G (Fin j → F) :=
  letI := tupleMulAction ac j
  ⟨continuous_pi fun i => h.comp (f := fun z : G × (Fin j → F) => (z.1, z.2 i)) (by fun_prop)⟩

variable [Pf F] {S : ProPSurfaceGroup p g n F} {χ : G →* ℤ_[p]ˣ} {ac : G →* MulAut F} {N : Subgroup G} (hF : IsCompactMarkedAutGroup S χ ac N) {o o' : F → TestFunctionFunctional p (Fin j → F)}
include hF
omit [Pf F] in
theorem continuous_action_apply₂ (x : G) : Continuous (ac x) := hF.2.1.comp (f := fun f => (x, f)) (by fun_prop)

theorem action_cusp_eq_conj_cusp (x : G) (i : Fin n) : ∃ i' y, ∀ s, ac x (S.c i (ofAdd s)) = y * S.c i' (ofAdd (χ x * s)) * y⁻¹ := by
  obtain ⟨i', h⟩ := (hF.2.2.1 x).1 i
  obtain ⟨y, h⟩ := isConj_iff.1 h
  exact ⟨i', y, map_apply_ofAdd_eq_conj_of_one (S.c i) (S.c i') (ac x).toMonoidHom (continuous_action_apply₂ hF x) _ y h.symm⟩

theorem vanishesOnCuspGroups_of_Mv {x : G} (h : IsScaledTransportOf (ac x) (χ x) o o') (a : vanishesOnCuspGroups S o) : vanishesOnCuspGroups S o' := fun i y s k φ e => by
  obtain ⟨i', z, hz⟩ := action_cusp_eq_conj_cusp hF x⁻¹ i
  have H : ∀ s : ℤ_[p], ac x (ac x⁻¹ y * z * S.c i' (ofAdd (χ x⁻¹ * s)) * (ac x⁻¹ y * z)⁻¹) = y * S.c i (ofAdd s) * y⁻¹ := fun s => by
    rw [show ∀ a b d : F, a * b * d * (a * b)⁻¹ = a * (b * d * b⁻¹) * a⁻¹ from fun a b d => by group, ← hz]; simp
  obtain ⟨ψ, hψ⟩ := exists_Tv_of_continuous ((χ x : ℤ_[p]) ^ j) (ac x ∘ · : (Fin j → F) → _) (continuous_comp_left_tuple _ (continuous_action_apply₂ hF x)) φ
  have := H (toAdd s)
  rw [ofAdd_toAdd] at this
  rw [← this, h _ k φ ψ hψ]
  refine a _ _ _ k ψ fun s' t => ?_
  have := H (χ x * toAdd s')
  rw [show ((χ x⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (χ x * toAdd s') = toAdd s' by simp, ofAdd_toAdd] at this
  exact Tv_conj_invariant hψ (by rw [this]; exact e _) t

omit [Pf F] in
theorem action_eq_conj_of_mem {x : G} (h : x ∈ N) : ∃ y, ac x = MulAut.conj y := by
  obtain ⟨y, hy⟩ : ac x ∈ MulAut.conj.range := hF.2.2.2.2.2 ▸ Subgroup.mem_map_of_mem ac h
  exact ⟨y, hy.symm⟩

omit [Pf F] in
theorem exists_mem_action_eq_conj (y : F) : ∃ x ∈ N, ac x = MulAut.conj y := by
  have : MulAut.conj y ∈ N.map ac := hF.2.2.2.2.2 ▸ ⟨y, rfl⟩
  exact this

theorem le_character_ker_of_hyperbolic (hC : HyperbolicSurfaceCuspLemma) (hK : SurfaceGroupBasicProperties) (hg : 2 < 2 * g + n) : N ≤ χ.ker := fun x h => by
  obtain ⟨y, hy⟩ := action_eq_conj_of_mem hF h
  exact unit_eq_one_of_inner hC hK hg y _ (hy ▸ hF.2.2.1 x)

theorem isOfFinOrder_character_of_fixed_tuple (hL : LF) (hg : 2 < 2 * g + n) (x : G) (t : Fin j → F) (ht : t ≠ 1) (h : ac x ∘ t = t) : IsOfFinOrder (χ x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
  refine hL p g n F S { ac x with continuous_toFun := continuous_action_apply₂ hF x, continuous_invFun := ?_ } (χ x) (t i) hg (hF.2.2.1 x) hi (congrFun h i)
  have := continuous_action_apply₂ hF x⁻¹
  rwa [map_inv] at this

theorem isClosed_cuspStabilizer (i : Fin n) : IsClosed (cuspStabilizer (S.c i) χ ac : Set G) := by
  have := hF.1
  have e : (cuspStabilizer (S.c i) χ ac : Set G) = ⋂ s, {x | ac x (S.c i (ofAdd s)) = S.c i (ofAdd (χ x * s))} := Set.ofPred_forall _
  rw [e]
  exact isClosed_iInter fun s => isClosed_eq (hF.2.1.comp (f := fun x => (x, S.c i (ofAdd s))) (by fun_prop)) (by fun_prop)

theorem finiteIndex_cuspStabilizer_sup (hN : N ≤ χ.ker) (i : Fin n) : (cuspStabilizer (S.c i) χ ac ⊔ N).FiniteIndex := by
  choose a y h using fun x => action_cusp_eq_conj_cusp hF x i
  have : Finite (G ⧸ (cuspStabilizer (S.c i) χ ac ⊔ N)) := Finite.of_injective (fun q => a q.out) fun q q' e => by
    rw [← q.out_eq, ← q'.out_eq]
    beta_reduce at e
    generalize q.out = x, q'.out = x' at e ⊢
    refine QuotientGroup.eq.2 ?_
    obtain ⟨z, hz, e'⟩ := exists_mem_action_eq_conj hF (y x * (y x')⁻¹)
    have h1 : x⁻¹ * z * x' ∈ cuspStabilizer (S.c i) χ ac := fun s => by
      apply (ac x).injective
      have : χ z = 1 := hN hz
      simp only [map_mul, MulAut.mul_apply, h, e', e, this]
      simp [mul_assoc]
    have h2 := hF.2.2.2.1.conj_mem _ (inv_mem hz) x⁻¹
    convert mul_mem (Subgroup.mem_sup_right h2) (Subgroup.mem_sup_left h1) using 1
    group
  exact Subgroup.finiteIndex_of_finite_quotient

theorem exists_pow_eq_cuspStabilizer_mul (hN : N ≤ χ.ker) (x : G) : ∃ k, 0 < k ∧ ∀ i, ∃ a ∈ cuspStabilizer (S.c i) χ ac, ∃ b ∈ N, a * b = x ^ k := by
  have := hF.2.2.2.1
  obtain ⟨k, h, -, e⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.finiteIndex_iInf (finiteIndex_cuspStabilizer_sup hF hN)).index_ne_zero x
  exact ⟨k, h, fun i => Subgroup.mem_sup_of_normal_right.1 (Subgroup.mem_iInf.1 e i)⟩

theorem key_eq_of_isScaledPullback_conj_invariant {o o' : F → TestFunctionFunctional p (Fin (j + 1) → F)} (ho : Zce o) {c : Multiplicative ℤ_[p] →ₜ* F} {x : G} (hx : x ∈ cuspStabilizer c χ ac) (h : IsScaledTransportOf (ac x) (χ x) o o')
    {k : ℕ} (φ ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) (e : ∀ t, φ (MulAut.conj (c (ofAdd 1)) ∘ t) = φ t)
    (hψ : IsScaledPullback ((χ x : ℤ_[p]) ^ j) (ac x ∘ ·) φ ψ) : o' (c (ofAdd 1)) k φ = o (c (ofAdd 1)) k ψ := by
  obtain ⟨ξ, hξ⟩ := exists_Tv_of_continuous ((χ x : ℤ_[p]) ^ (j + 1)) (ac x ∘ · : (Fin (j + 1) → F) → _) (continuous_comp_left_tuple _ (continuous_action_apply₂ hF x)) φ
  have h1 := h (c (ofAdd ((χ x)⁻¹ : ℤ_[p]ˣ))) k φ ξ hξ
  rw [hx, Units.mul_inv, cocycle_cusp_eq_toZModPow_mul ho c ξ (Tv_conj_invariant hξ (by rw [hx]; exact conj_invariant_of_invariant_generator c φ e _)),
    Mz_map_const_mul (ho.1.1 _) (PadicInt.toZModPow k (χ x)) ψ ξ fun t => by rw [hξ, hψ, pow_succ', map_mul, mul_assoc], ← mul_assoc, ← map_mul] at h1
  simpa using h1

theorem invariant_cuspStabilizer_iff (hC : HyperbolicSurfaceCuspLemma) (hg : 2 < 2 * g + n) (hN : N ≤ χ.ker) (i : Fin n) {R : Type} (φ : LocallyConstant (Fin j → F) R) :
    (∀ (x : N.subgroupOf (cuspStabilizer (S.c i) χ ac)) t, φ (ac x.1.1 ∘ t) = φ t) ↔ ∀ t, φ (MulAut.conj (S.c i (ofAdd 1)) ∘ t) = φ t := by
  constructor
  · intro h t
    obtain ⟨x, hx, e⟩ := exists_mem_action_eq_conj hF (S.c i (ofAdd 1))
    have h1 : χ x = 1 := hN hx
    have := h ⟨⟨x, fun s => by rw [e, h1]; simp [← map_mul, mul_comm (ofAdd (1 : ℤ_[p])), mul_inv_eq_iff_eq_mul]⟩, hx⟩ t
    rwa [e] at this
  · rintro h ⟨⟨x, hx⟩, hx'⟩ t
    obtain ⟨y, e⟩ := action_eq_conj_of_mem hF (show x ∈ N from hx')
    have h1 : χ x = 1 := hN hx'
    have h2 := hx 1
    rw [e, h1, Units.val_one, one_mul, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h2
    obtain ⟨s, rfl⟩ := ((hC p g n F S hg).2.2 i).2.1 y h2
    simp only [e]
    exact conj_invariant_of_invariant_generator _ φ h s t

omit hF [Pf F] in
theorem functional_eq_zero_of_sub_const {m : TestFunctionFunctional p (Fin j → F)} (h : M0 m) {k : ℕ} (φ : LocallyConstant (Fin j → F) (ZMod (p ^ k)))
    (e : m k (φ - LocallyConstant.const _ (φ 1)) = 0) : m k φ = 0 := by
  have h3 := h.1.1 k (φ - LocallyConstant.const _ (φ 1)) (LocallyConstant.const _ (φ 1))
  rwa [sub_add_cancel, h.2, add_zero, e] at h3
end
end ProPGrothendieck.CuspidalExtension
