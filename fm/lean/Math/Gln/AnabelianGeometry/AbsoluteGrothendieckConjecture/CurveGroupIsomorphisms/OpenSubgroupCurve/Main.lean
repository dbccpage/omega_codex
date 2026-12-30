import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.OpenSubgroupCurve.MaximalProPExtension
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupIsomorphisms.OpenSubgroupCurve.CurveOfSubgroup
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.PlaceOrbits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.CompactGroupGalois.AbsoluteGaloisSurjection
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.RiemannHurwitz.UnramifiedOutside

namespace AbsoluteGrothendieck.CurveGroupIsomorphisms.OpenSubgroupCurve
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (InAll Up)
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem proP_group_of_openSubgroup_curve : Lev_Cut p := by
  intro M _ _ _ _ _ F _ _ _ _ _ _ S π U F1 _ _ _ _ _ _ q hc hs hin hC hU hq
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap (Qb p) M).injective
  have hI : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
      CurveSurfaceGroup.Ine V O δ → δ ∈ π.ker := fun V O δ a b => hin δ fun N _ _ h => h V O δ a b
  have hW : IsOpen (U.comap π : Set (GaM M)) := hU.preimage hc
  have hle : π.ker ≤ U.comap π := fun δ h => by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 h]
    exact one_mem _
  obtain ⟨M1, _, _, _, _, _, S1, r, i0, i, g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := exists_functionField_of_openSubgroup ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits
    ProfiniteSurfaceGroupLocal.CompactGroupGalois.absoluteGalois_surjective_onto_group (ProfiniteSurfaceGroupLocal.RiemannHurwitz₂.riemannHurwitzOpenSubgroup_of_place_orbits ProfiniteSurfaceGroupLocal.CompactGroupGalois.compact_group_place_orbits) (Qb p) M S (U.comap π) π.ker hW inferInstance hle hI
  have : CharZero M1 := charZero_of_injective_algebraMap (algebraMap (Qb p) M1).injective
  let ρ : GaM M1 →* U := (π.subgroupComap U).comp r.toMonoidHom
  have p0 : ∀ δ : GaM M1, (ρ δ : F) = π (r δ) := fun _ => rfl
  have p1 : Continuous ρ := ((hc.comp continuous_subtype_val).subtype_mk _).comp g1
  have p2 : Function.Surjective ρ := (π.subgroupComap_surjective_of_surjective U hs).comp r.surjective
  have hr : Continuous r.symm := g1.continuous_symm_of_equiv_compact_to_t2 (f := r.toEquiv)
  have hp : ∀ (O : ValuationSubring (AlgebraicClosure M)) (V1 : Place (Qb p) M1),
      (O.comap (i : AlgebraicClosure M1 →+* AlgebraicClosure M)).comap (algebraMap M1 _) = V1.1 →
      O.comap (algebraMap M (AlgebraicClosure M)) = V1.1.comap (i0 : M →+* M1) := fun O V1 h =>
    ValuationSubring.ext _ _ fun m => by
      rw [← h]
      change algebraMap M _ m ∈ O ↔ i (algebraMap M1 _ (i0 m)) ∈ O
      rw [g2]
  have up : ∀ (V1 : Place (Qb p) M1) (O : ValuationSubring (AlgebraicClosure M1)) (δ : GaM M1), V1 ∉ S1 →
      CurveSurfaceGroup.Ine V1 O δ → ρ δ = 1 := by
    intro V1 O δ a b
    obtain ⟨V, h⟩ := g7 V1
    refine Subtype.ext (hI V (O.comap (i.symm : AlgebraicClosure M →+* AlgebraicClosure M1)) (r δ)
      (fun h1 => a ((g5 V1).2 ⟨V, h1, h⟩)) ⟨(hp _ V1 ?_).trans h, fun z => ?_⟩)
    · rw [← b.1]
      refine ValuationSubring.ext _ _ fun m => ?_
      change i.symm (i _) ∈ O ↔ _
      rw [i.symm_apply_apply]
      rfl
    · obtain ⟨z, rfl⟩ := i.surjective z
      rw [g4]
      change i.symm (i _) ∈ O ↔ i.symm (i _) ∈ O
      rw [i.symm_apply_apply, i.symm_apply_apply]
      exact b.2 z
  have dn : ∀ (V : Place (Qb p) M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M1), V ∉ S →
      CurveSurfaceGroup.Ine V O (r δ : GaM M) → ∃ (V1 : Place (Qb p) M1) (O1 : ValuationSubring (AlgebraicClosure M1)),
        V1 ∉ S1 ∧ CurveSurfaceGroup.Ine V1 O1 δ := by
    intro V O δ a b
    obtain ⟨V1, h⟩ := g8 V O b.1
    refine ⟨V1, _, fun h1 => ?_, h, fun z => ?_⟩
    · obtain ⟨V', c, d⟩ := (g5 V1).1 h1
      exact a ((Subtype.ext (d.symm.trans ((hp O V1 h).symm.trans b.1)) : V' = V) ▸ c)
    · change i z ∈ O ↔ i (δ z) ∈ O
      rw [← g4]
      exact b.2 _
  refine ⟨M1, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, S1, q.comp ρ, i0, i,
    ⟨hq.1.comp p1, hq.2.1.comp p2, fun γ => (hq.2.2 (ρ γ)).trans ⟨fun h N n1 n2 ⟨e, n3⟩ n4 => ?_,
      fun h V v1 v2 ⟨e, v3⟩ => ?_⟩⟩, g2, g3, fun δ => ⟨r δ, (r δ).2, g4 δ⟩, fun δ γ u a b => ?_, g5,
    fun ⟨V, a⟩ => ?_, fun a => ?_⟩
  · let s : π.ker →* GaM M1 := r.symm.toMonoidHom.comp (Subgroup.inclusion hle)
    have s1 : ∀ δ : π.ker, (r (s δ) : GaM M) = δ := fun δ => congrArg Subtype.val (r.apply_symm_apply _)
    have s2 : Continuous s := hr.comp (continuous_inclusion hle)
    have : Finite (GaM M1 ⧸ N) := N.quotient_finite_of_isOpen n2
    have : DiscreteTopology (GaM M1 ⧸ N) := QuotientGroup.discreteTopology n2
    let L : Subgroup (GaM M) := (N.comap r.symm.toMonoidHom).map (U.comap π).subtype
    have l1 : IsOpen (L : Set (GaM M)) := hW.isOpenMap_subtype_val _ (n2.preimage hr)
    have : L.FiniteIndex := @Subgroup.finiteIndex_of_finite_quotient _ _ L (L.quotient_finite_of_isOpen l1)
    have l2 : IsOpen (L.normalCore : Set (GaM M)) :=
      Subgroup.isOpen_of_isClosed_of_finiteIndex _ (L.normalCore_isClosed (L.isClosed_of_isOpen l1))
    have key := hC (GaM M1 ⧸ N) ((QuotientGroup.mk' N).comp s) (IsPGroup.of_card n3)
      ((IsLocallyConstant.of_discrete id).comp_continuous (QuotientGroup.continuous_mk.comp s2)) fun δ hδ => by
        obtain ⟨w, w1, w2⟩ := L.normalCore_le (hδ _ inferInstance l2 fun V O δ' a b g => by
          have c := inertia_conj_comap b g
          obtain ⟨V1, O1, d1, d2⟩ := dn V _ (s ⟨_, hI _ _ _ a c⟩) a (by rw [s1]; exact c)
          exact ⟨⟨_, hle (hI _ _ _ a c)⟩, n4 V1 O1 _ d1 d2, rfl⟩)
        rw [show w = Subgroup.inclusion hle δ from Subtype.ext w2] at w1
        exact (QuotientGroup.eq_one_iff _).2 w1
    have hk : ρ.ker ≤ N := fun δ hδ => by
      have a := (QuotientGroup.eq_one_iff _).1 (key ⟨r δ, congrArg Subtype.val hδ⟩)
      rwa [show s ⟨r δ, congrArg Subtype.val hδ⟩ = δ from r.symm_apply_apply δ] at a
    have hN : (N.map ρ).comap ρ = N := Subgroup.comap_map_eq_self hk
    rw [← hN]
    refine h (N.map ρ) (n1.map ρ p2) ((p1.isClosedMap.isQuotientMap p1 p2).isOpen_preimage.1 ?_)
      ⟨e, by rw [← Subgroup.index_comap_of_surjective _ p2, hN, n3]⟩
    rw [← Subgroup.coe_comap, hN]
    exact n2
  · refine h (V.comap ρ) inferInstance (v2.preimage p1) ⟨e, by rw [Subgroup.index_comap_of_surjective _ p2, v3]⟩
      fun V1 O δ a b => ?_
    rw [Subgroup.mem_comap, up V1 O δ a b]
    exact one_mem _
  · refine congrArg q (Subtype.ext ((p0 δ).trans ((congrArg π (AlgEquiv.ext fun z => ?_)).trans b)))
    obtain ⟨z, rfl⟩ := i.surjective z
    rw [g4, a]
  · obtain ⟨V1, b⟩ := g6 V
    exact ⟨V1, (g5 V1).2 ⟨V, a, b⟩⟩
  · have := (U.comap π).quotient_finite_of_isOpen hW
    have b : (1 : ℤ) ≤ (U.comap π).index := by
      exact_mod_cast Nat.pos_of_ne_zero (Subgroup.index_ne_zero_of_finite (H := U.comap π))
    have c : (1 : ℤ) ≤ 2 * (FunctionFieldAdelesRiemannRoch.gen (Qb p) M : ℤ) - 2 + S.card := by omega
    have d := one_le_mul_of_one_le_of_one_le b c
    omega

end
end AbsoluteGrothendieck.CurveGroupIsomorphisms.OpenSubgroupCurve
