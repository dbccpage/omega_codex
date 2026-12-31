import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.SurfaceGroupCase.Main.Part01

noncomputable section
namespace ProPGrothendieck.IR
open IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.OpenSubgroupCriterionFirstCase
theorem i2_red (inn : ForallSurfaceGroupAutomorphisms fun p _ Q _ _ _ _ => ¬ IrreducibleOnCofinalLayers p ((↑) '' ((MulAut.conj : Q →* _).range : Set (MulAut Q)))) (fi : IrreducibleLayersFiniteIndex) : I2 := by
  intro p _ K _ _ hp Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π _ _ hj hi hπ ho hk _ g a b hs hpro hc gl
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : IsAlgClosed (algebraicClosure K Ω) := IsAlgClosure.isAlgClosed K
  have : CharZero (algebraicClosure K Ω) := charZero_of_injective_algebraMap (algebraMap K _).injective
  have : T2Space Q := T2Space.of_injective_continuous hi hj
  obtain ⟨κ, hκ⟩ := exists_mulAut_conj_of_normal_range j hi (hk ▸ inferInstance)
  have k2 : ∀ d, κ (j d) = MulAut.conj d := fun d => MulEquiv.ext fun u => hi (by rw [hκ]; simp)
  have n1 : MulAut.conj.range ≤ ((Ge F).comap π).map κ := by
    rintro _ ⟨q, rfl⟩
    exact ⟨j q, Subgroup.ker_le_comap _ _ (hk.ge ⟨q, rfl⟩), k2 q⟩
  have n2 : ∀ k ∈ ((Ge F).comap π).map κ, Continuous k ∧ ∀ l m : Q →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p (k ∘ a) (k ∘ b) l m = om p a b l m := by
    rintro _ ⟨e, o, rfl⟩
    refine ⟨(continuous_action_of_conj_embedding hj hi hκ).comp (Continuous.prodMk_right e), fun l m u v => ?_⟩
    rw [hc e _ (hκ e) l m u v, CurvesBelowTowersStatements.chi_eq p (algebraicClosure K Ω).val.toRingHom 1 (π e).toRingEquiv
      fun z => ((_root_.mem_fixingSubgroup_iff _).1 o z (mem_algebraicClosure_iff.1 z.2)).symm, map_one, Units.val_one, one_mul]
  by_contra z
  refine inn p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs n1 n2 (fi p Q g a b _ hp (fun N o _ => hpro ⟨N, o⟩) hs n1 n2 _ n1 le_rfl (fun h0 => z ?_) (i1_mono ?_ gl))
  · rw [← Subgroup.relIndex_comap] at h0
    refine Subgroup.relIndex_eq_zero_of_le_left ?_ h0
    refine sup_le ?_ fun e m => ⟨1, MulEquiv.ext fun u => hi ?_⟩
    · rintro _ ⟨q, rfl⟩
      exact ⟨q, (k2 q).symm⟩
    · rw [hκ, ← m _ ⟨u, rfl⟩]
      simp
  · exact fun c ⟨e, e1, e2⟩ => ⟨_, ⟨e, e1, rfl⟩, funext fun q => hi (by rw [e2, hκ])⟩
end ProPGrothendieck.IR
