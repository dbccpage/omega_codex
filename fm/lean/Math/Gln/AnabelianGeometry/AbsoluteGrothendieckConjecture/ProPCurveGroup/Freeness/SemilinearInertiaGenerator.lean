import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.PlacesAboveFinite

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem fr_vle {M : Type} [Field M] (A : ValuationSubring M) (b : RingAut M) (hb : ∀ z : M, z ∈ A ↔ b z ∈ A)
    (x y : M) : A.valuation (b x) ≤ A.valuation (b y) ↔ A.valuation x ≤ A.valuation y := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨b.symm c, ?_⟩, ?_⟩
    · rw [hb, RingEquiv.apply_symm_apply]; exact c.2
    · apply b.injective; rw [map_mul, RingEquiv.apply_symm_apply, hc]
  · rintro ⟨c, hc⟩
    exact ⟨⟨b c, (hb c).1 c.2⟩, by rw [← map_mul, hc]⟩

theorem fr_vlt {M : Type} [Field M] (A : ValuationSubring M) (b : RingAut M) (hb : ∀ z : M, z ∈ A ↔ b z ∈ A)
    (x : M) : A.valuation (b x) < 1 ↔ A.valuation x < 1 := by
  have h := fr_vle A b hb 1 x
  simp only [map_one] at h
  rw [← not_le, ← not_le, h]

theorem fr_unif {k M : Type} [Field k] [Field M] [Algebra k M] (V : Place k M) (b : RingAut M)
    (hb : ∀ z : M, z ∈ V.1 ↔ b z ∈ V.1) {t : M} (ht : IsUnif V t) : IsUnif V (b t) := by
  refine ⟨fun h => ht.1 (b.injective (by rw [h, map_zero])), (fr_vlt V.1 b hb t).2 ht.2.1, fun a ha => ?_⟩
  have h1 : b (b.symm a) = a := b.apply_symm_apply a
  rw [← h1] at ha ⊢
  rw [fr_vle V.1 b hb]
  exact ht.2.2 _ ((fr_vlt V.1 b hb _).1 ha)

theorem fr_mk (hP : Pow_Cut p) : Mk_Cut p := by
  intro M _ _ _ _ _ Ω _ _ _ F _ _ _ _ _ _ π ε V O γ γ' σ a T e hF hπ hε hγ ha hV hT hT' _ he
  have hp : p.Prime := Fact.out
  haveI : IsAlgClosed Ω := IsAlgClosure.isAlgClosed (R := M)
  obtain ⟨-, hconj, hpow⟩ := hP (Qb p) M Ω ε V hε
  have hTs : ∀ z : M, T.symm (algebraMap M Ω z) = algebraMap M Ω (a.symm z) := fun z => by
    rw [RingEquiv.symm_apply_eq, hT, RingEquiv.apply_symm_apply]
  have haS : ∀ z : M, z ∈ V.1 ↔ a.symm z ∈ V.1 := fun z => by
    rw [hV (a.symm z), RingEquiv.apply_symm_apply]
  let O' : ValuationSubring Ω := O.comap T.symm.toRingHom
  have hm : ∀ z, z ∈ O' ↔ T.symm z ∈ O := fun z => Iff.rfl
  have hO' : O'.comap (algebraMap M Ω) = V.1 := by
    ext z
    have h1 : algebraMap M Ω (a.symm z) ∈ O ↔ a.symm z ∈ V.1 := by rw [← hγ.1.1]; rfl
    show T.symm (algebraMap M Ω z) ∈ O ↔ z ∈ V.1
    rw [hTs, h1, ← haS]
  have hI' : ∀ z, z ∈ O' ↔ γ' z ∈ O' := fun z => by
    obtain ⟨z, rfl⟩ := T.surjective z
    rw [hT', hm, hm, T.symm_apply_apply, T.symm_apply_apply]
    exact hγ.1.2 z
  obtain ⟨g, hg, hg1⟩ : ∃ g : Ω ≃ₐ[M] Ω, (∀ z, z ∈ O' ↔ g z ∈ O) ∧
      ((∀ z : Ω, z ∈ O ↔ T z ∈ O) → g = 1) := by
    by_cases hk : ∀ z : Ω, z ∈ O ↔ T z ∈ O
    · refine ⟨1, fun z => ?_, fun _ => rfl⟩
      rw [hm]
      obtain ⟨z, rfl⟩ := T.surjective z
      rw [T.symm_apply_apply]
      exact hk z
    · obtain ⟨g, hg⟩ := hconj O' O hO' hγ.1.1
      exact ⟨g, hg, fun h => absurd h hk⟩
  have hI : Ine V O (g * γ' * g⁻¹) := ⟨hγ.1.1, fun z => by
    obtain ⟨z, rfl⟩ := g.surjective z
    show _ ↔ g (γ' (g.symm (g z))) ∈ O
    rw [g.symm_apply_apply, ← hg, ← hg]
    exact hI' z⟩
  have hact : ∀ (t : M) (k : ℕ) (r : Ω), IsUnif V t → r ^ p ^ k = algebraMap M Ω t → (g * γ' * g⁻¹) r =
      algebraMap M Ω (algebraMap (Qb p) M (ε k)) ^ (PadicInt.toZModPow k (padicCyclotomicChar σ : ℤ_[p])).val * r := by
    intro t k r ht hr
    obtain ⟨r, rfl⟩ := g.surjective r
    obtain ⟨r, rfl⟩ := T.surjective r
    have h1 : r ^ p ^ k = algebraMap M Ω (a.symm t) := by
      apply T.injective; apply g.injective
      rw [map_pow, map_pow, hr, hT, RingEquiv.apply_symm_apply, AlgEquiv.commutes]
    have hu : IsUnif V (a.symm t) := fr_unif V a.symm haS ht
    show g (γ' (g.symm (g (T r)))) = _
    rw [g.symm_apply_apply, hT', hγ.2 (a.symm t) k r hu h1, map_mul, hT, ha,
      padicCyclotomicChar_bar k (ε k) (hε k).1.pow_eq_one σ, map_mul, AlgEquiv.commutes, map_pow, map_pow]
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
    obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hn
    let q := QuotientGroup.mk' N.toSubgroup
    have h1 := hpow O γ (g * γ' * g⁻¹) t k _ r (F ⧸ N.toSubgroup) (q.comp π) hγ hI ht (dvd_of_eq hk)
      ((IsLocallyConstant.iff_continuous _).2 (QuotientGroup.continuous_mk.comp hπ)) hr (hact t k r ht hr)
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
  refine ⟨(π g)⁻¹, ?_, fun h => by rw [hg1 h, map_one, inv_one]⟩
  rw [← key, map_mul, map_mul, map_inv]
  group

end
end AbsoluteGrothendieck.CurveSurfaceGroup
