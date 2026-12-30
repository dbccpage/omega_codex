import Gln.AnabelianGeometry.ReciprocityLaw.Degeneration.HomologyCovers.Layers
import Gln.AnabelianGeometry.ReciprocityLaw.GoodPlaces.Action

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
open Filter Matrix Module GoodPlaces Levels

namespace Roots

section matrices
variable {k : Type} [Field k] {N : ℕ} {A : Matrix (Fin N) (Fin N) k}

theorem eq_zero_of_orthogonal {x} (hx : x ∈ rootPart A) (h : ∀ c ∈ rootPart Aᵀ, x ⬝ᵥ c = 0) :
    x = 0 := by
  obtain ⟨n, hn, m, hm⟩ := mem_rootPart.1 hx
  obtain ⟨j, hj, hmj⟩ := ((toLin' (Aᵀ ^ n - 1)).eventually_codisjoint_ker_pow_range_pow.and
    (eventually_ge_atTop m)).exists
  rw [← toLin'_pow] at hj
  have hx' : x ᵥ* (Aᵀ ^ n - 1) ^ j = 0 := by
    rw [← mulVec_transpose, transpose_pow, transpose_sub, transpose_pow, transpose_transpose,
      transpose_one, ← Nat.sub_add_cancel hmj, pow_add, ← mulVec_mulVec, hm, mulVec_zero]
  refine dotProduct_eq_zero x fun c => ?_
  obtain ⟨a, ha, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (hj.top_le (Submodule.mem_top (x := c)))
  rw [dotProduct_add, h a (mem_rootPart.2 ⟨n, hn, j, ha⟩), toLin'_apply, dotProduct_mulVec, hx',
    zero_dotProduct, add_zero]

theorem exists_equiv_dual (A : Matrix (Fin N) (Fin N) k) :
    ∃ Φ : rootPart Aᵀ ≃ₗ[k] Dual k (rootPart A), ∀ c x, Φ c x = c.1 ⬝ᵥ x.1 := by
  let p := (dotProductEquiv k (Fin N)).toLinearMap.domRestrict₁₂ (rootPart Aᵀ) (rootPart A)
  have : p.IsPerfPair := .of_injective
    ((injective_iff_map_eq_zero _).2 fun c h => Subtype.ext <|
      eq_zero_of_orthogonal c.2 fun x hx => LinearMap.congr_fun h ⟨x, hx⟩)
    ((injective_iff_map_eq_zero _).2 fun x h => Subtype.ext <|
      eq_zero_of_orthogonal x.2 fun c hc =>
        (dotProduct_comm _ _).trans (LinearMap.congr_fun h ⟨c, hc⟩))
  exact ⟨p.toPerfPair, fun _ _ => rfl⟩

end matrices

theorem fixedCosets_map {G : Type} [Group G] {α : G →* G} (hα : Function.Injective α)
    (U P H : Subgroup G) (g : G) :
    fixedCosets (U.map α) (P.map α) (H.map α) (α g) = fixedCosets U P H g := by
  have h (x) : DoubleCoset.doubleCoset (α x) (U.map α) (H.map α) =
      α '' DoubleCoset.doubleCoset x U H := by
    simp only [DoubleCoset.doubleCoset, Set.image_mul, Set.image_singleton, Subgroup.coe_map]
  refine Eq.trans (congrArg Set.ncard (Set.ext fun s => ⟨?_, ?_⟩))
    (Set.ncard_image_of_injective _ hα.image_injective)
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl, hg⟩
    exact ⟨_, ⟨x, hx, rfl, by rwa [h, ← map_mul, hα.mem_set_image] at hg⟩, (h x).symm⟩
  · rintro ⟨_, ⟨x, hx, rfl, hg⟩, rfl⟩
    exact ⟨α x, ⟨x, hx, rfl⟩, (h x).symm, _, hg, map_mul ..⟩

theorem fixedCosets_conj {G : Type} [Group G] (U P H : Subgroup G) [U.Normal] [P.Normal] (a g : G) :
    fixedCosets U P H (a * g * a⁻¹) = fixedCosets U P (H.map (MulAut.conj a⁻¹).toMonoidHom) g := by
  have h (M : Subgroup G) [M.Normal] : M.map (MulAut.conj a⁻¹).toMonoidHom = M :=
    Subgroup.Normal.conj_smul_eq_self a⁻¹ M
  rw [← fixedCosets_map (α := (MulAut.conj a⁻¹).toMonoidHom) (MulEquiv.injective _), h U, h P]
  congr 1
  simp [mul_assoc]

variable {K : Type} [Field K] [NumberField K] {X : Extension K} {u : Place K} (Γ : DualGraph X u)
  {ℓ : ℕ} [Fact ℓ.Prime]

theorem homs_eq_bot (hX : X.cuspGroups = ∅) (h : Γ.edges = 0) {U : Subgroup X.E} (hU : U ≤ X.Δ) :
    homs ℚ_[ℓ] U (conjugates X.Δ Γ.D) = ⊥ := by
  obtain ⟨-, v, hv⟩ := Γ.smooth hX h
  refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun x => ?_
  by_cases hx : x ∈ U
  · exact hf.2.2.2 x ⟨v, 1, one_mem _, by simpa [hv] using hU hx⟩
  · exact hf.2.2.1 x hx

variable {Y : X.Level} {V : Y.Layer ℓ} {ρ : X.E →ₜ* GL (Fin V.N) ℚ_[ℓ]} (hρ : V.ExtendsTo ρ)
  (ht : IsTame X u Y.geom ℓ) {e : X.E} (he : IsFrobenius u (X.proj e))
include hρ ht he

theorem exists_map_rootPart : ∃ a, (rootPart (ρ (a * e * a⁻¹)).valᵀ).map (dualClass V) =
    homs ℚ_[ℓ] Y.geom (conjugates X.Δ Γ.D) := by
  obtain ⟨e', hc, h⟩ := Γ.frobenius e he
  obtain ⟨a, ha⟩ := isConj_iff.1 hc
  obtain ⟨⟨n, hn, hfix⟩, hquot⟩ := h _ ℓ ht
  have key (n : ℕ) (c) : dualClass V (((ρ e').valᵀ ^ n - 1) *ᵥ c) =
      dualClass V c ∘ MulAut.conj (e' ^ n) - dualClass V c := by
    rw [dualClass_conj_of_extendsTo hρ ht.normal, sub_mulVec, one_mulVec, map_sub, map_pow,
      Units.val_pow_eq_pow_val, transpose_pow]
  use a
  rw [ha]
  refine le_antisymm ?_ fun f hf => ?_
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨n, hn, m, hm⟩ := mem_rootPart.1 hc
    clear hc
    induction m generalizing c with
    | zero => simp [show c = 0 by simpa using hm]
    | succ m ih =>
      rw [pow_succ, ← mulVec_mulVec] at hm
      exact hquot n hn.bot_lt _ (homs_antitone (Set.empty_subset _) (dualClass_mem V c))
        (key n c ▸ ih _ hm)
  · obtain ⟨c, rfl⟩ := (range_dualClass V).ge (homs_antitone Γ.cuspidal hf)
    refine ⟨c, mem_rootPart.2 ⟨n, hn.ne', 1, dualClass_injective V ?_⟩, rfl⟩
    rw [pow_one, key, hfix _ hf, sub_self, map_zero]

theorem exists_equiv_dual_rootPart : ∃ (a : X.E)
    (Φ : homs ℚ_[ℓ] Y.geom (conjugates X.Δ Γ.D) ≃ₗ[ℚ_[ℓ]] Dual ℚ_[ℓ] (rootPart (ρ e).val)),
    ∀ f c, dualClass V c = f.1 → ∀ x, Φ f x = c ⬝ᵥ (ρ a).val *ᵥ x.1 := by
  obtain ⟨a, ha⟩ := exists_map_rootPart Γ hρ ht he
  obtain ⟨Φ, hΦ⟩ := exists_equiv_dual (ρ (a * e * a⁻¹)).val
  let Ψ := (Submodule.equivMapOfInjective _ (dualClass_injective V) _).trans (.ofEq _ _ ha)
  refine ⟨a, Ψ.symm.trans (Φ.trans (rootPartConj ρ a e).dualMap), fun f c hc x => ?_⟩
  obtain ⟨c', rfl⟩ := Ψ.surjective f
  obtain rfl : c = c'.1 := dualClass_injective V hc
  rw [LinearEquiv.trans_apply, Ψ.symm_apply_apply]
  exact hΦ c' (rootPartConj ρ a e x)

theorem finrank_rootPart : finrank ℚ_[ℓ] (rootPart (ρ e).val) =
    finrank ℚ_[ℓ] (homs ℚ_[ℓ] Y.geom (conjugates X.Δ Γ.D)) := by
  obtain ⟨-, Φ, -⟩ := exists_equiv_dual_rootPart Γ hρ ht he
  rw [Φ.finrank_eq, Subspace.dual_finrank_eq]

theorem exists_trace_eq : ∃ a, ∀ g ∈ X.Δ, ∀ T : End ℚ_[ℓ] (rootPart (ρ e).val),
    (∀ x, (T x).1 = (ρ g).val *ᵥ x.1) → LinearMap.trace _ _ T =
      1 - ∑ v, (fixedCosets Y.geom X.Δ (Γ.D v) (a * g * a⁻¹) : ℚ_[ℓ]) +
        ∑ i, (fixedCosets Y.geom X.Δ (Subgroup.zpowers (Γ.c i)) (a * g * a⁻¹) : ℚ_[ℓ]) := by
  obtain ⟨a, Φ, hΦ⟩ := exists_equiv_dual_rootPart Γ hρ ht he
  refine ⟨a, fun g hg T hT => ?_⟩
  have hg' : a * g * a⁻¹ ∈ X.Δ := X.proj.normal_ker.conj_mem g hg a
  rw [← LinearMap.trace_transpose' T, ← LinearMap.trace_conj' _ Φ.symm]
  refine Γ.trace _ ℓ ht _ hg' _ fun f y => ?_
  obtain ⟨c, hc⟩ := (range_dualClass V).ge (homs_antitone Γ.cuspidal f.2)
  have hf := comp_conj_mem_homs ht.normal f.2 fun _ => conj_mem_conjugates hg'
  suffices h : Φ.symm (Φ f ∘ₗ T) = ⟨_, hf⟩ from congrFun (congrArg Subtype.val h) y
  refine Φ.symm_apply_eq.2 (LinearMap.ext fun x => ?_)
  have hc' := dualClass_conj_of_extendsTo hρ ht.normal (a * g * a⁻¹) c
  rw [hc] at hc'
  rw [LinearMap.comp_apply, hΦ f c hc, hΦ ⟨_, hf⟩ _ hc'.symm, hT, mulVec_transpose,
    ← dotProduct_mulVec]
  simp only [mulVec_mulVec, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]

end Roots

open Roots in
theorem hasGraphCharacters {K : Type} [Field K] [NumberField K] {X : Extension K}
    (_ : X.IsHyperbolic) (h : HasDualGraphs X) : HasGraphCharacters X := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, fun ℓ _ Y V ρ hY hρ => ?_⟩
  filter_upwards [hN, eventually_isTame (isOpenIn_geom Y) hY ℓ] with u hu ht hW e he
  obtain ⟨Γ, hV, hE⟩ := hu hW
  obtain ⟨a, ha⟩ := exists_trace_eq Γ hρ ht he
  simp only [fixedCosets_conj, MonoidHom.map_zpowers] at ha
  refine ⟨_, _, _, _, hV, hE, ?_, fun i => X.proj.normal_ker.conj_mem _ (Γ.mem i) a⁻¹, ha⟩
  rintro v _ ⟨x, hx, rfl⟩
  exact X.proj.normal_ker.conj_mem x (Γ.le v hx) a⁻¹

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Degeneration
