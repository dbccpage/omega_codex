import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProfiniteSurfaceGroup.IntermediateStatements

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
noncomputable section

section
variable {k : Type} [Field k] {G : Type} [Group G] {KK : Type} [Field KK] [Algebra k KK] (af : G →* RingAut KK)

theorem cm_mul (f g : G) (z : KK) : af (f * g) z = af f (af g z) := by rw [map_mul]; rfl

theorem cm_one (z : KK) : af 1 z = z := by rw [map_one]; rfl

theorem cm_inv_app (f : G) (z : KK) : af f⁻¹ (af f z) = z := by rw [← cm_mul, inv_mul_cancel, cm_one]

theorem cm_app_inv (f : G) (z : KK) : af f (af f⁻¹ z) = z := by rw [← cm_mul, mul_inv_cancel, cm_one]

variable {af}

theorem place_ext_of_mem_iff {O O' : Place k KK} (h : ∀ z : KK, z ∈ O.1 ↔ z ∈ O'.1) : O = O' :=
  Subtype.ext (SetLike.ext h)

def cm_mv (hk : ∀ (f : G) (c : k), af f (algebraMap k KK c) = algebraMap k KK c) (f : G) (O : Place k KK) :
    Place k KK :=
  ⟨O.1.comap (af f⁻¹ : KK →+* KK), fun c => by
    show af f⁻¹ (algebraMap k KK c) ∈ O.1
    rw [hk]; exact O.2.1 c, fun h => O.2.2 (by
      rw [eq_top_iff]; intro z _
      have h1 : af f z ∈ O.1.comap (af f⁻¹ : KK →+* KK) := by rw [h]; exact ValuationSubring.mem_top _
      have h2 : af f⁻¹ (af f z) ∈ O.1 := h1
      rwa [cm_inv_app] at h2)⟩

variable (hk : ∀ (f : G) (c : k), af f (algebraMap k KK c) = algebraMap k KK c)

theorem cm_mv_mem (f : G) (O : Place k KK) (z : KK) : z ∈ (cm_mv hk f O).1 ↔ af f⁻¹ z ∈ O.1 := Iff.rfl

theorem cm_Mv_self (f : G) (O : Place k KK) : MapsPlaceTo af f O (cm_mv hk f O) := fun z => by
  rw [cm_mv_mem, cm_inv_app]

theorem cm_Mv_iff (f : G) (O O' : Place k KK) : MapsPlaceTo af f O O' ↔ O' = cm_mv hk f O := by
  constructor
  · intro h
    refine place_ext_of_mem_iff fun w => ?_
    rw [cm_mv_mem, h (af f⁻¹ w), cm_app_inv]
  · rintro rfl
    exact cm_Mv_self hk f O

theorem cm_mv_mul (f g : G) (O : Place k KK) : cm_mv hk (f * g) O = cm_mv hk f (cm_mv hk g O) :=
  place_ext_of_mem_iff fun w => by rw [cm_mv_mem, cm_mv_mem, cm_mv_mem, mul_inv_rev, cm_mul]

theorem cm_mv_one (O : Place k KK) : cm_mv hk 1 O = O :=
  place_ext_of_mem_iff fun w => by rw [cm_mv_mem, inv_one, cm_one]

theorem cm_mv_inv (f : G) (O : Place k KK) : cm_mv hk f⁻¹ (cm_mv hk f O) = O := by
  rw [← cm_mv_mul, inv_mul_cancel, cm_mv_one]

theorem cm_mv_inj (f : G) {O O' : Place k KK} (h : cm_mv hk f O = cm_mv hk f O') : O = O' := by
  rw [← cm_mv_inv hk f O, h, cm_mv_inv]

theorem cm_st (f : G) (O : Place k KK) : MapsPlaceTo af f O O ↔ cm_mv hk f O = O := by
  rw [cm_Mv_iff hk]; exact eq_comm

theorem cm_mv_ker {f : G} (hf : af f = 1) (O : Place k KK) : cm_mv hk f O = O :=
  place_ext_of_mem_iff fun w => by rw [cm_mv_mem, map_inv, hf, inv_one]; rfl

theorem cm_conj (f g : G) (O : Place k KK) :
    MapsPlaceTo af f (cm_mv hk g O) (cm_mv hk g O) ↔ MapsPlaceTo af (g⁻¹ * f * g) O O := by
  rw [cm_st hk, cm_st hk]
  constructor
  · intro h
    rw [cm_mv_mul, cm_mv_mul, h, cm_mv_inv]
  · intro h
    calc cm_mv hk f (cm_mv hk g O) = cm_mv hk g (cm_mv hk (g⁻¹ * f * g) O) := by
          rw [← cm_mv_mul, ← cm_mv_mul]; congr 1; group
      _ = cm_mv hk g O := by rw [h]

end

section
variable {k : Type} [Field k] {G G' : Type} [Group G] [Group G'] {KK : Type} [Field KK] [Algebra k KK]
  {af : G →* RingAut KK} {af' : G' →* RingAut KK}
  (hk : ∀ (f : G) (c : k), af f (algebraMap k KK c) = algebraMap k KK c)
  (hk' : ∀ (f : G') (c : k), af' f (algebraMap k KK c) = algebraMap k KK c)

theorem cm_mv_eq {f : G} {f' : G'} (h : af f = af' f') (O : Place k KK) : cm_mv hk f O = cm_mv hk' f' O :=
  place_ext_of_mem_iff fun w => by rw [cm_mv_mem, cm_mv_mem, map_inv, map_inv, h]

end

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.QuotientComparison
