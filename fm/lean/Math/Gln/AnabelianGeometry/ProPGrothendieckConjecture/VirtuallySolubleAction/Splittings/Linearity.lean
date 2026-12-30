import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Splittings.PersistentFamily
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.StableFamilies

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions ProPGrothendieck.IR Submodule
open scoped Classical
theorem splittingsLinearSymmetric_of_uniqueness (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) : SplittingsLinearSymmetric := by
  intro p hp Q _ _ _ _ _ _ g a b G₀ h1 h2 h3 h4 h5 E _ _ _ _ κ cκ sm U₀ cj cr a2 U le o
  obtain ⟨f1, f2, -, sz, gd, ra, ks⟩ := holdsOffThinSet_saturation_inf_sup_annihilator p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr U le o
  obtain ⟨m, pe⟩ := exists_persistent_sat_cocycles p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr
  obtain ⟨h, x, θ, u⟩ := universalStatement_holds p Q g a b G₀ h1 h2 h3 h4 h5 U o
  replace cx := cx p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr U le o h x θ
  replace ft := ft p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr U le o U ⟨o, le_rfl, Subgroup.commutator_le.2 fun _ s _ t => mul_mem (mul_mem (mul_mem s t) (inv_mem s)) (inv_mem t)⟩ (fun _ => sat ContinuousTwistedCocycles) m Set.univ
  have sw := splittingSymmetries_holds p Q g a b G₀ h1 h2 h3 h4 h5 E κ cκ sm U₀ cj cr U le o
  replace a2 := splittingLinear_a2 (a2 U le o)
  generalize κ.range = G at *
  have := f1.1
  have := f2.1
  have := (boundedRingNoetherianFactorial_holds p _ f2).2.1.1
  have c1 : ∀ {Ψ : Pt p (U × U)}, Continuous Ψ → Continuous (Ψ.comp (.inl _ _)) := fun c => c.comp (.prodMk_left 1)
  have c2 : ∀ {Ψ : Pt p (U × U)}, Continuous Ψ → Continuous (Ψ.comp (.inr _ _)) := fun c => c.comp (.prodMk_right 1)
  have c3 : ∀ {Ψ : Pt p (U × U)}, Continuous Ψ → Continuous (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _) : Pt p U) := fun c => (c1 c).mul (c2 c)
  have p1 := @th_pullback_of_surjective₂ p _ _ U _ _ _ _ _ f2 _ _ (.prodMk_left 1) (·.comp (.inl _ _)) (fun _ _ => rfl) fun ψ c => ⟨ψ.comp (.fst _ _), c.comp continuous_fst, rfl⟩
  have p2 := @th_pullback_of_surjective₂ p _ _ U _ _ _ _ _ f2 _ _ (.prodMk_right 1) (·.comp (.inr _ _)) (fun _ _ => rfl) fun ψ c => ⟨ψ.comp (.snd _ _), c.comp continuous_snd, rfl⟩
  have p3 := @th_pullback_of_surjective₂ p _ _ U _ _ _ _ _ f2 _ _ (continuous_id.prodMk continuous_id) (fun Ψ => Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _)) (fun Ψ y => (Ψ.map_mul _ _).symm.trans (by simp))
    fun ψ c => ⟨ψ.comp (.fst _ _), c.comp continuous_fst, MonoidHom.ext fun y => by simp⟩
  have p4 := @th_pullback_of_surjective₂ p _ _ (U × U) _ _ _ _ _ f2 _ _ continuous_swap (·.comp (MulEquiv.prodComm (M := U) (N := U)).toMonoidHom) (fun _ _ => rfl) fun ψ c => ⟨ψ.comp (MulEquiv.prodComm (M := U) (N := U)).toMonoidHom, c.comp continuous_swap, rfl⟩
  have e5 : ∀ (Ψ : Pt p (U × U)) y, (Ψ.comp (.inl _ _)).coprod (invCharacter (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))) y = Ψ (y.1 * y.2⁻¹, y.2⁻¹) := fun Ψ y => by
    simp only [MonoidHom.coprod_apply, invCharacter_apply, MonoidHom.mul_apply, MonoidHom.comp_apply, ← map_mul Ψ]; simp
  have c5 : Continuous fun y : U × U => (y.1 * y.2⁻¹, y.2⁻¹) := by fun_prop
  have p5 := @th_pullback_of_surjective₂ p _ _ (U × U) _ _ _ _ _ f2 _ _ c5 _ e5 fun ψ c => ⟨_, (c.comp c5).congr fun y => (e5 ψ y).symm, MonoidHom.ext fun y => by rw [e5, e5]; simp⟩
  have ne := th_ne u.2.1
  have rz : IsRationalStableFamily G (sat ContinuousTwistedCocycles : Fa p U) := (pe.1.2 U le o).1
  have bl : ∀ {M : Fa p U}, IsRationalStableFamily G M → ∀ χ, TwistedCoboundaries χ ≤ M χ := fun r χ => r.1 ▸ le_sup_left
  obtain ⟨Ψ₀, g0⟩ := (boundedRingNoetherianFactorial_holds p _ f2).2.2.1 ⊥ Ideal.isPrime_bot
  replace g0 := Gp_univ_iff_value_injective.2 ((RingHom.injective_iff_ker_eq_bot _).2 g0)
  have lt : HoldsForDeepGroups p G U fun N => HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → ∀ A C D C' D', IsStableCocycleSubmodule N ψ A → IsStableCocycleSubmodule N χ C → IsStableCocycleSubmodule N (ψ * χ) D → IsStableCocycleSubmodule N χ C' → IsStableCocycleSubmodule N (ψ * χ) D' →
      HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C D → HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) C' D' → HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) (C ⊔ C') (D ⊔ D') ∧ HasInvariantPrimitives N ψ χ A (TwistedCoboundaries χ) (C ⊓ C') (D ⊓ D') := by
    refine ev_mono₃ (ev_and₂ (ev_and₂ gd rz.2) (ft Ψ₀.1 pe (a2 _) (.inr rfl) g0)) ?_
    rintro _ ⟨⟨⟨-, -, K, l, rfl⟩, s⟩, f⟩
    obtain ⟨n, σ, φ, φ1, φ2, -, k⟩ := cx K (sat ContinuousTwistedCocycles) _ _ Ψ₀.1 u l rz.1 s (fun _ => ⟨rfl, rfl⟩) Ψ₀.2 (g0.2.2 _ (p1 ne)) (g0.2.2 _ (p2 ne)) (g0.2.2 _ (p3 ne))
      (holdsOffThinSubset_mono (pe.2 U le o) fun _ _ _ e => e.trans (g0.2.2 _ (p2 (pe.2 U le o))).symm) (f _ _ (MonoidHom.ext fun _ => rfl) (MonoidHom.ext fun _ => rfl))
    refine holdsOffThinSubset_mono (Th_and_of_isDomain (R := (φ · ≠ 0)) ⟨φ, φ1, ⟨_, trivial, Ψ₀.2, φ2⟩, fun _ _ _ => id⟩ (p2 ne)) ?_
    rintro Ψ - c ⟨n1, n2⟩ _ _ rfl rfl A C D C' D' sA sC sD sC' sD' q q'
    replace k := fun C D s t => (k Ψ c).2 n1 A C D sA s (s.2.1.trans (sz _ (c2 c) n2).ge) t
    rw [k _ _ sC sD] at q
    rw [k _ _ sC' sD'] at q'
    refine ⟨(k _ _ (stable_sup₂ sC sC') (stable_sup₂ sD sD')).2 fun j v w d t => ?_, (k _ _ (stable_subspace_inf sC sC') (stable_subspace_inf sD sD')).2 fun j v w d t => ⟨q j v w d t.1, q' j v w d t.2⟩⟩
    obtain ⟨d, t₀, d', t', rfl⟩ := mem_sup.1 t
    simpa only [Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib] using add_mem_sup (q j v w d t₀) (q' j v w d' t')
  refine ⟨rz, ra _ (fun _ _ => le_rfl) (ev_mono₃ gd fun N k ψ c => (stable_coboundaries_and_cocycles k.1 c).1), fun A C D C' D' rA rC rD rC' rD' => ⟨ra _ (fun ψ c => ?_) (ev_mono₃ (ev_and₂ gd rC.2) fun N k ψ c => ?_),
    ra _ (fun ψ _ => le_sup_of_le_left (bl rC ψ)) (ev_mono₃ (ev_and₂ rC.2 rC'.2) fun N k ψ c => stable_sup₂ (k.1 ψ c) (k.2 ψ c)),
    ra _ (fun ψ _ => le_inf (bl rC ψ) (bl rC' ψ)) (ev_mono₃ (ev_and₂ rC.2 rC'.2) fun N k ψ c => stable_subspace_inf (k.1 ψ c) (k.2 ψ c)), th_tt (rC.1 ▸ a2 C), ?_, fun s => ⟨?_, ?_, fun l l' => ?_, fun s' => ?_⟩⟩⟩
  · rw [iInf_mul_eq_one_eq_invCharacter fun χ => pq ψ (C χ)]
    exact coboundaries_le_pq_of_le_cocycles c (rC.1 ▸ saturation_le_cocycles_of_continuous (continuous_invCharacter c))
  · rw [iInf_mul_eq_one_eq_invCharacter fun χ => pq ψ (C χ)]
    exact st_pq_of_st_invCharacter f1 k.1.1 k.1.2.1 c (k.2 _ (continuous_invCharacter c))
  · constructor <;> refine fun s => ev_mono₃ s fun N t => holdsOffThinSubset_mono (Th_and_of_isDomain t (p1 ne)) ?_ <;> rintro Ψ - c ⟨k, n⟩ _ _ rfl rfl <;> have := k _ _ rfl rfl
    · rwa [sz _ (c1 c) n]
    · rwa [sz _ (c1 c) n] at this
  · refine ev_mono₃ (ev_and₂ (ev_and₂ gd s) (ev_and₂ rA.2 rC.2)) fun N ⟨⟨k, t⟩, sA, sC⟩ => holdsOffThinSubset_mono (Th_and_of_isDomain (p4 t) (p2 ne)) ?_
    rintro Ψ - c ⟨t, n⟩ _ _ rfl rfl
    rw [mul_comm]
    exact splitting_swap (fun f m y => let ⟨_, e, _, w⟩ := k.1.2.2 f m; e ▸ ⟨w _ (c2 c) y, w _ (c1 c) y⟩) (sA _ (c2 c)) (sC _ (c1 c)) (t _ _ rfl rfl) n
  · refine ev_mono₃ (ev_and₂ (ev_and₂ gd s) (ev_and₂ rA.2 (ev_and₂ rC.2 rD.2))) fun N ⟨⟨⟨_, _, K, l, e⟩, t⟩, sA, sC, sD⟩ =>
      holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain (p5 t) (Th_and_of_isDomain (p2 ne) (p3 ne))) (Th_and_of_isDomain (p2 (ks D D rD rD)) (p3 (ks C C rC rC)))) ?_
    rintro Ψ - c ⟨⟨t, n, n'⟩, k, k'⟩ _ _ rfl rfl
    have i := invCharacter_mul_self (Ψ.comp (.inl _ _) * Ψ.comp (.inr _ _))
    have i' := (mul_assoc _ _ _).trans ((mul_left_comm _ _ _).trans i)
    rw [k.2.2 _ i', k'.2.2 _ i]
    exact (sw N (e ▸ fun _ ⟨f, m, w⟩ => ⟨f, l m, w⟩) _ _ _ _ _ _ (c1 c) (continuous_invCharacter (c3 c)) (fun z => n' (by rwa [z, one_mul] at i)) n i' (sA _ (c1 c)) (sC _ (continuous_invCharacter (c3 c))) (sD _ ((c1 c).mul (continuous_invCharacter (c3 c))))
      (t _ _ (MonoidHom.coprod_comp_inl _ _).symm (MonoidHom.coprod_comp_inr _ _).symm)).2
  · exact ev_mono₃ s fun N t => holdsOffThinSubset_mono t fun Ψ _ _ k ψ χ e e' => (k ψ χ e e').imp fun S q v w d z => let ⟨a, b, c, r⟩ := q v w d (l χ z); ⟨a, b, c, fun f m => ⟨l' _ (r f m).1, (r f m).2⟩⟩
  have := ev_mono₃ (R' := fun N => HoldsOffThinSet fun Ψ : Pt p (U × U) => ∀ ψ χ, ψ = Ψ.comp (.inl _ _) → χ = Ψ.comp (.inr _ _) → HasInvariantPrimitives N ψ χ (A ψ) (TwistedCoboundaries χ) (sat (C ⊔ C') χ) (sat (D ⊔ D') (ψ * χ)) ∧ HasInvariantPrimitives N ψ χ (A ψ) (TwistedCoboundaries χ) (sat (C ⊓ C') χ) (sat (D ⊓ D') (ψ * χ)))
    (ev_and₂ (ev_and₂ lt (ev_and₂ s s')) (ev_and₂ rA.2 (ev_and₂ rC.2 (ev_and₂ rD.2 (ev_and₂ rC'.2 rD'.2))))) fun N ⟨⟨r, t, t'⟩, sA, sC, sD, sC', sD'⟩ =>
      holdsOffThinSubset_mono (Th_and_of_isDomain (Th_and_of_isDomain r (Th_and_of_isDomain t t')) (Th_and_of_isDomain (p2 (ks C C' rC rC')) (p3 (ks D D' rD rD')))) (by
        rintro Ψ - c ⟨⟨r, t, t'⟩, k, k'⟩ _ _ rfl rfl
        rw [k.1, k.2.1, k'.1, k'.2.1]
        exact r _ _ rfl rfl _ _ _ _ _ (sA _ (c1 c)) (sC _ (c2 c)) (sD _ (c3 c)) (sC' _ (c2 c)) (sD' _ (c3 c)) (t _ _ rfl rfl) (t' _ _ rfl rfl))
  exact ⟨ev_mono₃ this fun N t => holdsOffThinSubset_mono t fun _ _ _ k ψ χ e e' => (k ψ χ e e').1, ev_mono₃ this fun N t => holdsOffThinSubset_mono t fun _ _ _ k ψ χ e e' => (k ψ χ e e').2⟩
theorem splittingsLinearSymmetric_of_splittingSymmetries (_ : BoundedFunctionRingProperties ∧ SpansStabiliseUniformly ∧ CommonConstituentsAreRare ∧ RisingFamiliesPersist ∧ SplittingSymmetries ∧ YK' ∧ StableFamilyInclusion) (cx : SplittingsReadOnFiniteRegularForms) (ft : FT) : SplittingsLinearSymmetric := splittingsLinearSymmetric_of_uniqueness cx ft
end ProPGrothendieck.VirtuallySolubleAction
