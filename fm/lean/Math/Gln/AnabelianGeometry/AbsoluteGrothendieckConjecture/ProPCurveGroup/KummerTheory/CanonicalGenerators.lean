import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.MaximalProPExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaOnRoots
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.InertiaImages

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.SecondMomentDistributions
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [Algebra k Ω] [IsScalarTower k M Ω] [IsGalois M Ω] [IsAlgClosed Ω]

theorem canonicalGenerator_of_uniformiser {ε : ℕ → k} {V : Place k M} {O : ValuationSubring Ω} {γ : Ω ≃ₐ[M] Ω} (hγ : Ine V O γ) {t : M}
    (ht : IsUnif V t) (h : ∀ (e : ℕ) (r : Ω), r ^ p ^ e = algebraMap M Ω t → γ r = algebraMap k Ω (ε e) * r) :
    NuO p ε V O γ := by
  refine ⟨hγ, fun t' e r ht' hr => ?_⟩
  have hN : 0 < p ^ e := pow_pos (Fact.out : p.Prime).pos e
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hN
  obtain ⟨w, hw1, ⟨u, hu⟩, hrw⟩ := exists_root_eq_uniformiserRoot_pow_mul_unit hγ.1 ht hN hs ht'.1 hr
  have hγw : γ w = w := stabiliser_fixes_root_of_unit hγ.1 hN hw1 hγ.2 (by rw [hu, AlgEquiv.commutes])
  rw [ord_unif V ht', zpow_one] at hrw
  rw [hrw, map_mul, h e s hs, hγw, mul_assoc, IsScalarTower.algebraMap_apply k M Ω]

theorem exists_canonicalGenerator {ε : ℕ → k} (hε : Eps p ε) {V : Place k M} {O : ValuationSubring Ω}
    (hO : O.comap (algebraMap M Ω) = V.1) : ∃ γ : Ω ≃ₐ[M] Ω, NuO p ε V O γ := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  let C : ℕ → Set (Ω ≃ₐ[M] Ω) := fun e => {γ | stabilisesValuationRing O γ} ∩
    ⋂ r : {r : Ω // r ^ p ^ e = algebraMap M Ω t}, {γ : Ω ≃ₐ[M] Ω | γ r.1 = algebraMap k Ω (ε e) * r.1}
  have hcl : ∀ e, IsClosed (C e) := fun e => (isClosed_stabilisesValuationRing O).inter (isClosed_iInter fun r =>
    isClosed_setOf_algEquiv_apply (F := M) r.1 fun w => w = algebraMap k Ω (ε e) * r.1)
  have hsub : ∀ e, C (e + 1) ⊆ C e := by
    rintro e γ ⟨h1, h2⟩
    refine ⟨h1, Set.mem_iInter.2 fun r => ?_⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r.1 hp.pos
    have h3 : γ s = algebraMap k Ω (ε (e + 1)) * s :=
      Set.mem_iInter.1 h2 ⟨s, by rw [pow_succ', pow_mul, hs, r.2]⟩
    show γ r.1 = _
    rw [← hs, map_pow, h3, mul_pow, ← map_pow, (hε e).2]
  have hne : ∀ e, (C e).Nonempty := by
    intro e
    have hn : 0 < p ^ e := pow_pos hp.pos e
    have : NeZero (p ^ e) := ⟨hn.ne'⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M Ω t) hn
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow hn.ne'] at hr
      exact (map_ne_zero_iff _ (algebraMap M Ω).injective).2 ht.1 hr.symm
    obtain ⟨ν, ζ, h1, h2, h3, -⟩ := stabiliser_cyclic_mod_open_subgroup hO ht ⊤ isOpen_univ hn hr
    obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one (hε e).1.pow_eq_one
    refine ⟨ν ^ i, (valuationRingStabiliser O).pow_mem h1 i, Set.mem_iInter.2 fun s => ?_⟩
    obtain ⟨a, -, ha⟩ := exists_rootOfUnity_mul_of_pow_eq (k := k) hn hr0 (s.2.trans hr.symm)
    show (ν ^ i) s.1 = _
    rw [ha, map_mul, algEquiv_fixes_constant, pow_apply_eq_algebraMap_pow_mul h3, hi, mul_left_comm]
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C hsub hne
    (hcl 0).isCompact hcl
  rw [Set.mem_iInter] at hγ
  exact ⟨γ, canonicalGenerator_of_uniformiser p ⟨hO, (hγ 0).1⟩ ht fun e r hr => Set.mem_iInter.1 (hγ e).2 ⟨r, hr⟩⟩
end

theorem curveGroupExists_of_kummer : CurveGroupExists p := by
  intro k _ _ _ M _ _ _ _ _ Ω _ _ _ S
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M Ω
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed M
  let _ : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  have : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine ⟨exists_compatible_primitiveRoots p k, ?_, fun F _ _ _ _ _ _ π hπ => ⟨proP_curveGroup p hπ, fun ε hε V O hO => exists_canonicalGenerator p hε hO⟩⟩
  have := I_normal (Ω := Ω) p S
  have hc := isClosed_maxProPUnramifiedFixingSubgroup (Ω := Ω) p S
  exact ⟨(Ω ≃ₐ[M] Ω) ⧸ maxProPUnramifiedFixingSubgroup p S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    totallyDisconnectedSpace_quotient_of_isClosed₄ _ hc, QuotientGroup.mk' _, QuotientGroup.continuous_mk, QuotientGroup.mk'_surjective _,
    fun γ => QuotientGroup.eq_one_iff γ⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
