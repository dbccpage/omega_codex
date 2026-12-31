import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Filtration.LevelOfFunction

noncomputable section
namespace ProPGrothendieck.CuspidalExtension
open Multiplicative ProPGrothendieck.MeasureValuedCocycles

theorem exists_apply_mul_eq_add_one {Q R : Type} [Group Q] [Ring R] (γ : Q) (h : ∀ z : ℤ, γ ^ z = 1 → (z : R) = 0) : ∃ θ : Q → R, ∀ x, θ (γ * x) = θ x + 1 := by
  let s : Q → Q := fun x => (Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers γ)) x).out
  have h1 : ∀ x, ∃ z : ℤ, γ ^ z = x * (s x)⁻¹ := fun x =>
    QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel (Subgroup.zpowers γ)) x)
  choose z hz using h1
  refine ⟨fun x => z x, fun x => ?_⟩
  have h2 : s (γ * x) = s x := congrArg Quotient.out (Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp)))
  have := h (z (γ * x) - z x - 1) (by rw [zpow_sub, zpow_sub, hz, hz, h2]; group)
  push_cast at this
  rw [sub_sub, sub_eq_zero] at this
  exact this

theorem exists_locallyConstant_apply_mul_eq_add_one {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [Pf F] (c : Multiplicative ℤ_[p] →ₜ* F)
    (hc : Function.Injective c) (r : ℤ_[p]) (hr : r ≠ 0) (k : ℕ) :
    ∃ θ : F → ZMod (p ^ k), IsLocallyConstant θ ∧ ∀ x, θ (c (ofAdd r) * x) = θ x + 1 ∨ k = 0 := by
  by_cases hk : k = 0
  · exact ⟨0, IsLocallyConstant.const _, fun _ => Or.inr hk⟩
  have hK : IsClosed ((fun t : ℤ_[p] => c (ofAdd (r * t))) '' {t | PadicInt.toZModPow k t = 0}ᶜ) :=
    (((isLocallyConstant_toZModPow₉ k).isOpen_fiber 0).isClosed_compl.isCompact.image (by fun_prop)).isClosed
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hK.isOpen_compl (by
    rintro ⟨t, ht, h⟩
    have : r * t = 0 := hc (h.trans (map_one c).symm)
    exact ht (by simp [(mul_eq_zero.1 this).resolve_left hr]))
  let q := QuotientGroup.mk' U.toSubgroup
  have hq : IsLocallyConstant q := by
    have : DiscreteTopology (F ⧸ U.toSubgroup) := QuotientGroup.discreteTopology U.isOpen
    exact (IsLocallyConstant.iff_continuous _).2 QuotientGroup.continuous_mk
  obtain ⟨θ, hθ⟩ := exists_apply_mul_eq_add_one (R := ZMod (p ^ k)) (q (c (ofAdd r))) fun z hz => by
    rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, mul_comm] at hz
    by_contra h
    exact hU ((QuotientGroup.eq_one_iff _).1 hz) ⟨z, by simpa using h, rfl⟩
  exact ⟨θ ∘ q, hq.comp θ, fun x => Or.inl (by simp only [Function.comp, map_mul, hθ])⟩

theorem counting_TL_holds : ProcyclicSubgroupLemma := by
  intro p _ F _ _ _ c j m hc hm h k φ
  let T (r : ℕ) (ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k))) : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
    ⟨fun t => ψ (c (ofAdd 1) ^ r • t), ψ.isLocallyConstant.comp_continuous (by fun_prop)⟩
  have hT (r : ℕ) (ψ) : m k (T r ψ) = m k ψ := by
    induction r with
    | zero => congr 1; ext t; simp [T]
    | succ c ih =>
      rw [← ih]
      refine (h k _ _ fun t => ?_).symm
      simp only [map_one, one_mul]
      change ψ _ = ψ _
      rw [pow_succ, mul_smul]
  obtain ⟨U, hU⟩ := exists_level_of_locallyConstant_pi φ φ.isLocallyConstant
  have hfin : Finite (F ⧸ U.toSubgroup) := Subgroup.quotient_finite_of_isOpen _ U.isOpen
  have hr := U.toSubgroup.pow_index_mem (c (ofAdd 1))
  have h0 : U.toSubgroup.index ≠ 0 := Subgroup.index_ne_zero_of_finite
  set r := U.toSubgroup.index
  obtain ⟨θ, hl, hθ⟩ := exists_locallyConstant_apply_mul_eq_add_one c hc r (by exact_mod_cast h0) k
  by_cases hk : k = 0
  · subst hk; exact Subsingleton.elim (α := ZMod 1) _ _
  have e : c (ofAdd (r : ℤ_[p])) = c (ofAdd 1) ^ r := by rw [← map_pow, ← ofAdd_nsmul]; simp
  let ψ : LocallyConstant (Fin (j + 1) → F) (ZMod (p ^ k)) :=
    ⟨fun t => φ t * θ (t 0), φ.isLocallyConstant.mul (hl.comp_continuous (continuous_apply 0))⟩
  have : T r ψ = ψ + φ := by
    ext t
    change φ _ * θ (c (ofAdd 1) ^ r * t 0) = φ t * θ (t 0) + φ t
    rw [hU t _ fun i => by have := U.isNormal'.conj_mem _ hr (t i)⁻¹; rw [inv_inv, mul_assoc] at this; exact this, ← e, (hθ _).resolve_right hk]
    ring
  have h2 := hT r ψ
  rw [this, hm.1] at h2
  simpa using h2
end ProPGrothendieck.CuspidalExtension
