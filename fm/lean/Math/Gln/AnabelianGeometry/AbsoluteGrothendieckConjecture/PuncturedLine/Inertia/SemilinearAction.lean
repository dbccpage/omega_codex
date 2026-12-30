import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.FiniteLevel

namespace AbsoluteGrothendieck.PuncturedLineInertia.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem in_mk : Nu_Cut p → Pow_Cut p → Mk_Cut p := by
  intro hNu hPow F _ _ _ _ _ _ π ε O d γ γ' σ T e hF hπ hε hγ hd hT1 hT2 hT3 _ he
  have hp : p.Prime := Fact.out
  have hun : T (un p d) = un p d := by
    cases d with
    | none => show T (tt p)⁻¹ = (tt p)⁻¹; rw [map_inv₀, hT1]
    | some a => show T (tt p - cst p a) = tt p - cst p a; rw [map_sub, hT1, hT2, hd a rfl]
  have hun' : T.symm (un p d) = un p d := by rw [RingEquiv.symm_apply_eq, hun]
  let O' : ValuationSubring (RatFuncAlgClosure p) := O.comap T.symm.toRingHom
  have hm : ∀ z, z ∈ O' ↔ T.symm z ∈ O := fun z => Iff.rfl
  have hO' : IsPlaceOverPoint₃ p O' d := by
    refine ⟨fun c => ?_, ?_⟩
    · have : T.symm (cst p c) = cst p (σ.symm c) := by
        rw [RingEquiv.symm_apply_eq, hT2, AlgEquiv.apply_symm_apply]
      rw [hm, this]
      exact hγ.1.1 _
    · rw [comap_valuation_lt_one_iff₆]
      show O.valuation (T.symm (un p d)) < 1
      rw [hun']
      exact hγ.1.2
  have hI' : Ine p O' γ' := fun z => by
    obtain ⟨z, rfl⟩ := T.surjective z
    rw [hT3, hm, hm, T.symm_apply_apply, T.symm_apply_apply]
    exact hγ.2.1 z
  obtain ⟨g, hg⟩ := (hNu.2 d).2.1 O' O hO' hγ.1
  have hI : Ine p O (g * γ' * g⁻¹) := fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g (γ' (g.symm (g z))) ∈ O
    rw [g.symm_apply_apply, ← hg, ← hg]
    exact hI' z
  have hact : ∀ (k : ℕ) (r : RatFuncAlgClosure p), r ^ p ^ k = un p d → (g * γ' * g⁻¹) r =
      cst p (ε k) ^ (PadicInt.toZModPow k (padicCyclotomicChar σ : ℤ_[p])).val * r := by
    intro k r hr
    obtain ⟨r, rfl⟩ := g.surjective r
    obtain ⟨r, rfl⟩ := T.surjective r
    have h1 : r ^ p ^ k = un p d := by
      apply T.injective
      apply g.injective
      rw [map_pow, map_pow, hr, hun, galois_apply_un]
    show g (γ' (g.symm (g (T r)))) = _
    rw [g.symm_apply_apply, hT3, hγ.2.2 k r h1, map_mul, hT2, map_mul, galois_fixes_const₂,
      padicCyclotomicChar_bar k _ (hε k).1.pow_eq_one, in_cst_pow]
  have key : π (g * γ' * g⁻¹) = e (Multiplicative.ofAdd ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])) := by
    set u : ℤ_[p] := ((padicCyclotomicChar σ : ℤ_[p]ˣ) : ℤ_[p])
    by_contra hne
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := (π (g * γ' * g⁻¹))⁻¹ * e (Multiplicative.ofAdd u)))
      (fun h => hne (inv_mul_eq_one.1 (Eq.symm h)))
    refine hN ?_ rfl
    obtain ⟨k, hk⟩ := hF N.toSubgroup N.isOpen inferInstance
    have hn : 0 < p ^ k := pow_pos hp.pos k
    haveI : Finite (F ⧸ N.toSubgroup) := Nat.finite_of_card_ne_zero (hk ▸ hn.ne' : N.toSubgroup.index ≠ 0)
    haveI : DiscreteTopology (F ⧸ N.toSubgroup) := QuotientGroup.discreteTopology N.isOpen
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (un p d) hn
    let q := QuotientGroup.mk' N.toSubgroup
    have h1 := hPow ε O d γ _ k _ r (F ⧸ N.toSubgroup) (q.comp π) hε hγ hI (dvd_of_eq hk)
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hπ)) hr (hact k r hr)
    set m := (PadicInt.toZModPow k u).val
    obtain ⟨w, hw⟩ : ∃ w : ℤ_[p], u = m • (1 : ℤ_[p]) + p ^ k • w := by
      haveI : NeZero (p ^ k) := ⟨hn.ne'⟩
      have h2 : u - m ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at h2
      obtain ⟨w, hw⟩ := h2
      exact ⟨w, by rw [nsmul_eq_mul, nsmul_eq_mul, mul_one, Nat.cast_pow, ← hw]; ring⟩
    have h3 : q (e (Multiplicative.ofAdd u)) = q (π γ) ^ m := by
      have h4 : ∀ y : F ⧸ N.toSubgroup, y ^ p ^ k = 1 := fun y => by
        rw [← hk]; exact pow_card_eq_one'
      conv_lhs => rw [hw]
      rw [ofAdd_add, ofAdd_nsmul, ofAdd_nsmul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, he, h4,
        mul_one]
    show _ ∈ N.toSubgroup
    rw [← QuotientGroup.eq]
    exact h1.trans h3.symm
  refine ⟨(π g)⁻¹, ?_⟩
  rw [← key, map_mul, map_mul, map_inv]
  group

end
end AbsoluteGrothendieck.PuncturedLineInertia.In
