import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.SurfaceGroupStructure.CanonicalGeneratorsModels
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.KummerTheory.CanonicalGenerators

namespace AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section

theorem as_nu_ex {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
    [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M] {ε : ℕ+ → k} (hε : IsCompatiblePrimitiveRootSystem₃ ε)
    (V : Place k M) : ∃ γ : GaM M, NuA ε V γ := by
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  have := isGalois_of_isAlgClosure_charZero₂ M (AlgebraicClosure M)
  obtain ⟨O, hO⟩ := CompactGroupGalois.exists_valuationSubring_comap_algebraMap_eq₄ (KK := AlgebraicClosure M) V.1
  obtain ⟨t, ht⟩ := exists_isUnif_thm V
  let C : ℕ+ → Set (GaM M) := fun m => {γ | stabilisesValuationRing O γ} ∩
    ⋂ r : {r : AlgebraicClosure M // r ^ (m : ℕ) = algebraMap M _ t}, {γ : GaM M | γ r.1 = algebraMap k _ (ε m) * r.1}
  have hcl : ∀ m, IsClosed (C m) := fun m => (isClosed_stabilisesValuationRing O).inter (isClosed_iInter fun r =>
    isClosed_setOf_algEquiv_apply (F := M) r.1 fun w => w = algebraMap k _ (ε m) * r.1)
  have hsub : ∀ m m', C (m * m') ⊆ C m := by
    rintro m m' γ ⟨h1, h2⟩
    refine ⟨h1, Set.mem_iInter.2 fun r => ?_⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq r.1 m'.pos
    have h3 : γ s = algebraMap k _ (ε (m * m')) * s :=
      Set.mem_iInter.1 h2 ⟨s, by rw [PNat.mul_coe, mul_comm, pow_mul, hs, r.2]⟩
    show γ r.1 = _
    rw [← hs, map_pow, h3, mul_pow, ← map_pow, hε.2]
  have hne : ∀ m, (C m).Nonempty := by
    intro m
    have : NeZero (m : ℕ) := ⟨m.pos.ne'⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) m.pos
    have hr0 : r ≠ 0 := by
      rintro rfl
      rw [zero_pow m.pos.ne'] at hr
      exact (map_ne_zero_iff _ (algebraMap M _).injective).2 ht.1 hr.symm
    obtain ⟨ν, ζ, h1, h2, h3, -⟩ := stabiliser_cyclic_mod_open_subgroup hO ht ⊤ isOpen_univ m.pos hr
    obtain ⟨i, -, hi⟩ := h2.eq_pow_of_pow_eq_one (hε.1 m).pow_eq_one
    refine ⟨ν ^ i, (valuationRingStabiliser O).pow_mem h1 i, Set.mem_iInter.2 fun s => ?_⟩
    obtain ⟨a, -, ha⟩ := exists_rootOfUnity_mul_of_pow_eq (k := k) m.pos hr0 (s.2.trans hr.symm)
    show (ν ^ i) s.1 = _
    rw [ha, map_mul, algEquiv_fixes_constant, pow_apply_eq_algebraMap_pow_mul h3, hi, mul_left_comm]
  obtain ⟨γ, hγ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun m m' => ⟨m * m', hsub m m', mul_comm m m' ▸ hsub m' m⟩) hne (fun m => (hcl m).isCompact) hcl
  rw [Set.mem_iInter] at hγ
  refine ⟨γ, O, ⟨hO, (hγ 1).1⟩, fun t' m r ht' hr => ?_⟩
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap M (AlgebraicClosure M) t) m.pos
  obtain ⟨w, hw1, ⟨u, hu⟩, hrw⟩ := exists_root_eq_uniformiserRoot_pow_mul_unit hO ht m.pos hs ht'.1 hr
  have hγw : γ w = w := stabiliser_fixes_root_of_unit hO m.pos hw1 (hγ 1).1 (by rw [hu, AlgEquiv.commutes])
  have h : γ s = algebraMap k _ (ε m) * s := Set.mem_iInter.1 (hγ m).2 ⟨s, hs⟩
  rw [ord_unif V ht', zpow_one] at hrw
  rw [hrw, map_mul, h, hγw, mul_assoc, IsScalarTower.algebraMap_apply k M]

theorem canonicalGeneratorsExist_statement : Pui_Cut := fun _ _ _ _ _ _ _ _ _ _ _ _ V h h' => ⟨as_nu_ex h V, fun _ _ => conjProcyclic_of_canonicalGenerators h h'⟩

end
end AbsoluteGrothendieck.CurveGroupType.SurfaceGroupStructure
