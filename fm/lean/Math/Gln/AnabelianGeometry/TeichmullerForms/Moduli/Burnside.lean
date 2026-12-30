import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.SurfaceGroups

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Burnside
open Rigidity

variable {p g : ℕ} [hp : Fact p.Prime] {Q : Type} [Group Q] [Finite Q]

theorem mem_frattini (hQ : IsPGroup p Q) {x : Q} (h : ∀ χ : Q →* Multiplicative (ZMod p), χ x = 1) : x ∈ frattini Q := by
  refine Subgroup.mem_iInf.2 fun M => Subgroup.mem_iInf.2 fun (hM : IsCoatom M) => ?_
  have := hQ.isNilpotent
  have := Subgroup.NormalizerCondition.normal_of_coatom M Group.normalizerCondition_of_isNilpotent hM
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' p
    ((hQ.to_quotient M).card_eq_or_dvd.resolve_left (mt Subgroup.index_eq_one.1 hM.1))
  have injective := Subgroup.comap_injective (QuotientGroup.mk'_surjective M)
  obtain e | e := hM.le_iff.1 (QuotientGroup.le_comap_mk' M (.zpowers y))
  · rw [← Nat.card_zpowers, injective (a₂ := ⊤) e, Subgroup.card_top] at hy
    simpa using h ((mulEquivOfPrimeCardEq hy (by simp)).toMonoidHom.comp (QuotientGroup.mk' M))
  · rw [Subgroup.zpowers_eq_bot.1 (injective (e.trans (by simp))), orderOf_one] at hy
    exact absurd hy.symm hp.out.ne_one

theorem exists_pow_eq_one (hQ : IsPGroup p Q) {β : MulAut Q} (h : ∀ x, x⁻¹ * β x ∈ frattini Q) : ∃ n, β ^ p ^ n = 1 := by
  have power (m : ℕ) (x) : x⁻¹ * (β ^ m) x ∈ frattini Q := by
    induction m with
    | zero => simp
    | succ m ih => simpa [pow_succ', mul_assoc] using mul_mem ih (h ((β ^ m) x))
  refine ⟨_, orderOf_dvd_iff_pow_eq_one.1 (Nat.eq_prime_pow_of_unique_prime_dvd (orderOf_pos β).ne'
    fun {ℓ} hℓ dvd => by_contra fun ne => ?_).dvd⟩
  obtain ⟨α, order, hα⟩ : ∃ α : MulAut Q, orderOf α = ℓ ∧ ∀ x, x⁻¹ * α x ∈ frattini Q :=
    ⟨_, orderOf_pow_orderOf_div (orderOf_pos β).ne' dvd, power _⟩
  have := Fact.mk hℓ
  suffices α.toMonoidHom.eqLocus (.id Q) = ⊤ from
    hℓ.ne_one (order ▸ orderOf_eq_one_iff.2 (MulEquiv.ext fun x => this.ge (Subgroup.mem_top x)))
  refine frattini_nongenerating (top_unique fun x _ => ?_)
  have := Fintype.ofFinite {y // x⁻¹ * y ∈ frattini Q}
  obtain ⟨n, hn⟩ := (hQ.to_subgroup (frattini Q)).exists_card_eq
  obtain ⟨y, hy⟩ := Equiv.Perm.exists_fixed_point_of_prime (p := ℓ) (n := 1) (α := {y // x⁻¹ * y ∈ frattini Q})
    (σ := (MulAut.toPerm Q α).subtypePerm fun y => show x⁻¹ * α y ∈ _ ↔ _ by
      simpa [mul_assoc] using mul_mem_cancel_right (y := x⁻¹ * y) (hα y))
    (by
      rw [← Nat.card_eq_fintype_card,
        Nat.card_congr ((Equiv.mulLeft x⁻¹).subtypeEquiv fun _ => .rfl : {y // x⁻¹ * y ∈ frattini Q} ≃ frattini Q), hn]
      exact mt (Nat.prime_eq_prime_of_dvd_pow hℓ hp.out) ne)
    ((Equiv.Perm.subtypePerm_pow ..).trans (Equiv.ext fun y => Subtype.ext <|
      show (MulAut.toPerm Q α ^ ℓ ^ 1) y = y by simp [← map_pow, ← order]))
  simpa using Subgroup.mul_mem_sup (S := α.toMonoidHom.eqLocus (.id Q)) (x := y) (congrArg Subtype.val hy) (inv_mem y.2)

theorem exists_level {P : ProfiniteGrp.{0}} (hP : IsProSurfaceGroup p g P) : ∃ N : OpenNormalSubgroup P,
    ∀ α : P ≃ₜ* P, (∀ γ, γ⁻¹ * α γ ∈ N) → ∀ N' : OpenNormalSubgroup P, ∃ n, ∀ γ, γ⁻¹ * α^[p ^ n] γ ∈ N' := by
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    ((hP.finite_hom (Multiplicative (ZMod p))).isOpen_biInter fun _ hχ => hχ {1}) (by simp)
  refine ⟨N, fun α hα N' => ?_⟩
  obtain ⟨M, le, hM⟩ := hP.exists_characteristic_le N'
  obtain ⟨β, hβ⟩ : ∃ β : MulAut (P ⧸ M.toSubgroup), ∀ γ : P, β γ = α γ :=
    ⟨QuotientGroup.congr _ _ α.toMulEquiv (le_antisymm (Subgroup.map_le_iff_le_comap.2 (hM α))
      fun γ hγ => ⟨_, hM α.symm γ hγ, α.apply_symm_apply γ⟩), fun _ => rfl⟩
  obtain ⟨n, hn⟩ := exists_pow_eq_one (hP.1 M) (β := β) <| QuotientGroup.forall_mk.2 fun γ => mem_frattini (hP.1 M) fun χ =>
    hβ γ ▸ Set.mem_iInter₂.1 (hN (hα γ)) (χ.comp (QuotientGroup.mk' _)) ((isLocallyConstant_mk M).comp χ)
  have power (m : ℕ) (γ : P) : (β ^ m) γ = α^[m] γ := by
    induction m generalizing γ with
    | zero => rfl
    | succ m ih => rw [pow_succ, MulAut.mul_apply, hβ, ih, Function.iterate_succ_apply]
  exact ⟨n, fun γ => le (QuotientGroup.eq.1 (by rw [← power, hn]; rfl))⟩

end MainClauses.AnabelianReciprocity.Forms.Moduli.Burnside
