import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.HalfIntegralShift.IsotypicDescent
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HalfIntegralShiftReduction
open ArtinGalois.ZCoh
variable {L : NumberFieldOddRank} {M : Type} [AddCommGroup M] [Module ℂ M] (σ : Representation ℂ (GL (Fin L.N) L.K) M)
  {U U1 U2 U12 : Subgroup (FiniteAdelicGL₁₂ L)} {Uw Uw1 Uw2 localLevelSubgroup₂ : ∀ w : RamanujanSelberg.Pl L.K, Subgroup (GL' L w)}
  {S S1 S2 S12 : Set (RamanujanSelberg.Pl L.K)}

theorem le_of_isProd_of_local_le (h : IsProd L U Uw) (h1 : IsProd L U1 Uw1) (hle : ∀ w, Uw1 w ≤ Uw w) : U1 ≤ U :=
  fun g hg => (mem_U h g).2 fun w => hle w ((mem_U h1 g).1 hg w)

theorem square (hL : Lev L U Uw S) (hL1 : Lev L U1 Uw1 S1) (hL2 : Lev L U2 Uw2 S2) (lieTransportOfStructure₃ : Lev L U12 localLevelSubgroup₂ S12)
    (le1 : U1 ≤ U) (le2 : U2 ≤ U) (l1 : U12 ≤ U1) (l2 : U12 ≤ U2) (hinf : ∀ g, g ∈ U1 → g ∈ U2 → g ∈ U12)
    (hor : ∀ w, Uw1 w = Uw w ∨ Uw2 w = Uw w) :
    incl σ l1 ≫ av σ hL2 lieTransportOfStructure₃ = av σ hL hL1 ≫ incl σ le2 := levelFunctionRep_hom_ext fun f g => by
  show ((LevelCosetFinset hL2 lieTransportOfStructure₃).card : ℂ)⁻¹ • ∑ c ∈ LevelCosetFinset hL2 lieTransportOfStructure₃, f.1 (g * c.out) =
    ((LevelCosetFinset hL hL1).card : ℂ)⁻¹ • ∑ c ∈ LevelCosetFinset hL hL1, f.1 (g * c.out)
  let p : FiniteAdelicGL₁₂ L ⧸ U12 → FiniteAdelicGL₁₂ L ⧸ U1 := fun c => (c.out : FiniteAdelicGL₁₂ L ⧸ U1)
  have pm : ∀ x : FiniteAdelicGL₁₂ L, p (x : FiniteAdelicGL₁₂ L ⧸ U12) = (x : FiniteAdelicGL₁₂ L ⧸ U1) := fun x => by
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul U12 x
    show ((x : FiniteAdelicGL₁₂ L ⧸ U12).out : FiniteAdelicGL₁₂ L ⧸ U1) = _
    rw [hk, QuotientGroup.mk_mul_of_mem _ (l1 k.2)]
  obtain ⟨T, hT⟩ : ∃ T : Finset (RamanujanSelberg.Pl L.K), ∀ w ∉ T, Uw1 w = Uw w := by
    have h : ∀ᶠ w in cofinite, Uw1 w = Uw w := by
      filter_upwards [hL.1.2, hL1.1.2] with w h1 h2
      rw [h1, h2]
    exact ⟨(eventually_cofinite.1 h).toFinset, fun w hw => by simpa using hw⟩
  have hsplit : ∀ u ∈ U, ∃ l ∈ U2, ((l : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U1) = (u : FiniteAdelicGL₁₂ L ⧸ U1) := fun u hu => by
    obtain ⟨l, la, lb⟩ := part (T.filter fun w => Uw1 w ≠ Uw w) u
    refine ⟨l, (mem_U hL2.1 l).2 fun w => ?_, QuotientGroup.eq.2 ((mem_U hL1.1 _).2 fun w => ?_)⟩
    · by_cases h : w ∈ T.filter fun w => Uw1 w ≠ Uw w
      · rw [la w h, (hor w).resolve_left (Finset.mem_filter.1 h).2]; exact (mem_U hL.1 u).1 hu w
      · rw [lb w h]; exact one_mem _
    · rw [map_mul, map_inv]
      by_cases h : w ∈ T.filter fun w => Uw1 w ≠ Uw w
      · rw [la w h, inv_mul_cancel]; exact one_mem _
      · have e : Uw1 w = Uw w := by
          by_contra e
          exact h (Finset.mem_filter.2 ⟨by by_contra hw; exact e (hT w hw), e⟩)
        rw [lb w h, inv_one, one_mul, e]; exact (mem_U hL.1 u).1 hu w
  have hm : ∀ c ∈ LevelCosetFinset hL2 lieTransportOfStructure₃, p c ∈ LevelCosetFinset hL hL1 := fun c hc => by
    obtain ⟨u, rfl⟩ := (quo_fin hL2 lieTransportOfStructure₃).mem_toFinset.1 hc
    exact (quo_fin hL hL1).mem_toFinset.2 ⟨⟨u.1, le2 u.2⟩, (pm (u.1 * 1)).symm⟩
  have hi : Set.InjOn p (LevelCosetFinset hL2 lieTransportOfStructure₃) := fun a ha b hb e => by
    rw [← QuotientGroup.out_eq' a, ← QuotientGroup.out_eq' b, QuotientGroup.eq]
    exact hinf _ (QuotientGroup.eq.1 e)
      (U2.mul_mem (U2.inv_mem (out_mem hL2 lieTransportOfStructure₃ l2 ha)) (out_mem hL2 lieTransportOfStructure₃ l2 hb))
  have hs : (LevelCosetFinset hL2 lieTransportOfStructure₃).image p = LevelCosetFinset hL hL1 := by
    refine Finset.Subset.antisymm (Finset.image_subset_iff.2 hm) fun c hc => ?_
    obtain ⟨u, rfl⟩ := (quo_fin hL hL1).mem_toFinset.1 hc
    obtain ⟨l, hl, e⟩ := hsplit u.1 u.2
    refine Finset.mem_image.2 ⟨((l * 1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U12), (quo_fin hL2 lieTransportOfStructure₃).mem_toFinset.2 ⟨⟨l, hl⟩, rfl⟩, ?_⟩
    rw [pm, mul_one, e]
    show _ = ((u.1 * 1 : FiniteAdelicGL₁₂ L) : FiniteAdelicGL₁₂ L ⧸ U1)
    rw [mul_one]
  rw [← hs, Finset.card_image_of_injOn hi, Finset.sum_image hi]
  refine congrArg _ (Finset.sum_congr rfl fun c _ => (levelFunction_apply_out f g c.out).symm)

theorem two_levels (hL : Lev L U Uw S) (hL1 : Lev L U1 Uw1 S1) (hL2 : Lev L U2 Uw2 S2) (lieTransportOfStructure₃ : Lev L U12 localLevelSubgroup₂ S12)
    (hN1 : Nice U U1) (hN2 : Nice U U2) (hM1 : Nice U1 U12) (hM2 : Nice U2 U12)
    (hinf : ∀ g, g ∈ U1 → g ∈ U2 → g ∈ U12) (hor : ∀ w, Uw1 w = Uw w ∨ Uw2 w = Uw w)
    (s1 : S1 ⊆ S12) (s2 : S2 ⊆ S12) (hcap : ∀ w ∉ S, w ∉ S1 ∨ w ∉ S2)
    (o1 : ∀ w ∉ S1, Uw1 w = Uw w) (o2 : ∀ w ∉ S2, Uw2 w = Uw w)
    (p1 : ∀ w ∉ S12, localLevelSubgroup₂ w = Uw1 w) (p2 : ∀ w ∉ S12, localLevelSubgroup₂ w = Uw2 w)
    {A : RamanujanSelberg.Pl L.K → Multiset ℂ} {i d : ℕ} (e1 : Module.finrank ℂ (GeneralisedEigenspace L U1 σ S1 A i) = d)
    (e2 : Module.finrank ℂ (GeneralisedEigenspace L U2 σ S2 A i) = d) (e12 : Module.finrank ℂ (GeneralisedEigenspace L U12 σ S12 A i) = d)
    (hX : GeneralisedEigenspace L U σ S A i = ⊥) : d = 0 := by
  by_contra hd
  set r1 := InducedCohomologyMap (incl σ hM1.1) i
  set r2 := InducedCohomologyMap (incl σ hM2.1) i
  have : Module.Finite ℂ (GeneralisedEigenspace L U12 σ S12 A i) := Module.finite_of_finrank_pos (by omega)
  have i1 : Function.Injective r1 := cohomologyMap_inclusion_injective σ hL1 lieTransportOfStructure₃ hM1.1 i
  have i2 : Function.Injective r2 := cohomologyMap_inclusion_injective σ hL2 lieTransportOfStructure₃ hM2.1 i
  have f1 : (GeneralisedEigenspace L U1 σ S1 A i).map r1 = GeneralisedEigenspace L U12 σ S12 A i :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun x hx => GE_incl σ hL1 lieTransportOfStructure₃ hM1 s1 p1 hx)
      (((Submodule.equivMapOfInjective r1 i1 _).finrank_eq.symm.trans e1).trans e12.symm)
  have f2 : (GeneralisedEigenspace L U2 σ S2 A i).map r2 = GeneralisedEigenspace L U12 σ S12 A i :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun x hx => GE_incl σ hL2 lieTransportOfStructure₃ hM2 s2 p2 hx)
      (((Submodule.equivMapOfInjective r2 i2 _).finrank_eq.symm.trans e2).trans e12.symm)
  obtain ⟨x, hx, xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := GeneralisedEigenspace L U12 σ S12 A i) fun h => by
    rw [h, finrank_bot] at e12; omega
  obtain ⟨y1, hy1, rfl⟩ := f1.symm ▸ hx
  obtain ⟨y2, hy2, e⟩ := (f2.symm ▸ hx : r1 y1 ∈ (GeneralisedEigenspace L U2 σ S2 A i).map r2)
  have sq := square σ hL hL1 hL2 lieTransportOfStructure₃ hN1.1 hN2.1 hM1.1 hM2.1 hinf hor
  set y := InducedCohomologyMap (av σ hL hL1) i y1
  have ey2 : InducedCohomologyMap (incl σ hN2.1) i y = y2 := by
    rw [← inducedCohomologyMap_comp, ← sq, inducedCohomologyMap_comp, ← e, cohomologyMap_average_inclusion σ hL2 lieTransportOfStructure₃ hM2.1]
  have ey1 : InducedCohomologyMap (incl σ hN1.1) i y = y1 := i1 (by
    rw [← e, ← ey2]
    show InducedCohomologyMap (incl σ hM1.1) i (InducedCohomologyMap (incl σ hN1.1) i y) = InducedCohomologyMap (incl σ hM2.1) i (InducedCohomologyMap (incl σ hN2.1) i y)
    exact (inducedCohomologyMap_comp (incl σ hN1.1) (incl σ hM1.1) i y).symm.trans
      ((congrArg (fun φ => InducedCohomologyMap φ i y) (levelFunctionRep_hom_ext fun f g => rfl)).trans (inducedCohomologyMap_comp (incl σ hN2.1) (incl σ hM2.1) i y)))
  have hy : y ∈ GeneralisedEigenspace L U σ S A i := (mem_GE σ hL).2 fun w hw => (hcap w hw).elim
    (fun h => GE_refl σ hL hL1 hN1 o1 (ey1.symm ▸ hy1) w h) (fun h => GE_refl σ hL hL2 hN2 o2 (ey2.symm ▸ hy2) w h)
  rw [hX, Submodule.mem_bot] at hy
  rw [hy, map_zero] at ey1
  exact xne (by rw [← ey1, map_zero])

end ArtinGaloisProofs.HalfIntegralShiftReduction
