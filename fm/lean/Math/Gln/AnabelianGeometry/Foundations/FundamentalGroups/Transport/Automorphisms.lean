import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.FrattiniSeries.Basic

noncomputable section

namespace PadicSections
namespace G
namespace CompatibleAutomorphismTransport

variable {F E F' E' : Type} [Field F] [Field E] [Algebra F E] [Field F'] [Field E'] [Algebra F' E']

def Compat (tF : F ≃+* F') (tE : E ≃+* E') : Prop :=
  ∀ x, tE (algebraMap F E x) = algebraMap F' E' (tF x)

theorem compat_symm {tF : F ≃+* F'} {tE : E ≃+* E'} (hc : Compat tF tE) :
    Compat tF.symm tE.symm := by
  intro y
  apply tE.injective
  rw [RingEquiv.apply_symm_apply, hc, RingEquiv.apply_symm_apply]

theorem algebraMap_comp_eq_comp_algebraMap_of_compat {tF : F ≃+* F'} {tE : E ≃+* E'} (hc : Compat tF tE) :
    (algebraMap F' E').comp tF.toRingHom = tE.toRingHom.comp (algebraMap F E) :=
  RingHom.ext fun x => (hc x).symm

def cAut (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (g : E ≃ₐ[F] E) : E' ≃ₐ[F'] E' :=
  { (tE.symm.trans g.toRingEquiv).trans tE with
    commutes' := fun x => by
      change tE (g (tE.symm (algebraMap F' E' x))) = algebraMap F' E' x
      rw [compat_symm hc x, AlgEquiv.commutes, hc, RingEquiv.apply_symm_apply] }

theorem cAut_apply (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (g : E ≃ₐ[F] E) (x : E') :
    cAut tF tE hc g x = tE (g (tE.symm x)) := rfl

def conjAutMulEquiv (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) : (E ≃ₐ[F] E) ≃* (E' ≃ₐ[F'] E') where
  toFun := cAut tF tE hc
  invFun := cAut tF.symm tE.symm (compat_symm hc)
  left_inv g := AlgEquiv.ext fun x => by simp [cAut_apply]
  right_inv g := AlgEquiv.ext fun x => by simp [cAut_apply]
  map_mul' g h := AlgEquiv.ext fun x => by simp [cAut_apply, AlgEquiv.mul_apply]

theorem conjAutMulEquiv_apply (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (g : E ≃ₐ[F] E) (x : E') :
    conjAutMulEquiv tF tE hc g x = tE (g (tE.symm x)) := rfl

theorem conjAutMulEquiv_symm_apply (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (g : E' ≃ₐ[F'] E')
    (x : E) : (conjAutMulEquiv tF tE hc).symm g x = tE.symm (g (tE x)) := by
  change tE.symm (g (tE.symm.symm x)) = _
  rfl

theorem finrank_eq (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) :
    Module.finrank F E = Module.finrank F' E' :=
  Algebra.finrank_eq_of_equiv_equiv tF tE (algebraMap_comp_eq_comp_algebraMap_of_compat hc)

theorem finite_of (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) [FiniteDimensional F E] :
    FiniteDimensional F' E' :=
  Module.Finite.of_equiv_equiv tF tE (algebraMap_comp_eq_comp_algebraMap_of_compat hc)

theorem galois_of (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) [FiniteDimensional F E]
    [IsGalois F E] : IsGalois F' E' := by
  have := finite_of tF tE hc
  apply IsGalois.of_card_aut_eq_finrank
  rw [← finrank_eq tF tE hc, ← IsGalois.card_aut_eq_finrank F E]
  exact (Nat.card_congr (conjAutMulEquiv tF tE hc).toEquiv).symm

def ifPre (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (K' : IntermediateField F' E') :
    IntermediateField F E :=
  { K'.toSubfield.comap tE.toRingHom with
    algebraMap_mem' := fun x => by
      change tE (algebraMap F E x) ∈ K'
      rw [hc]; exact K'.algebraMap_mem _ }

theorem mem_ifPre (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (K' : IntermediateField F' E')
    (x : E) : x ∈ ifPre tF tE hc K' ↔ tE x ∈ K' := Iff.rfl

def ifPreE (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) (K' : IntermediateField F' E') :
    ifPre tF tE hc K' ≃+* K' where
  toFun x := ⟨tE x, x.2⟩
  invFun y := ⟨tE.symm y, by change tE (tE.symm y) ∈ K'; rw [RingEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (tE.symm_apply_apply _)
  right_inv y := Subtype.ext (tE.apply_symm_apply _)
  map_mul' x y := Subtype.ext (map_mul tE _ _)
  map_add' x y := Subtype.ext (map_add tE _ _)

theorem compat_ifPreE (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE)
    (K' : IntermediateField F' E') : Compat tF (ifPreE tF tE hc K') :=
  fun x => Subtype.ext (hc x)

theorem continuous_conjAutMulEquiv (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) :
    Continuous (conjAutMulEquiv tF tE hc) := by
  apply continuous_of_continuousAt_one (conjAutMulEquiv tF tE hc)
  intro s hs
  rw [map_one, krullTopology_mem_nhds_one_iff] at hs
  obtain ⟨K', hK', hsub⟩ := hs
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨ifPre tF tE hc K', ?_, fun g hg => hsub ?_⟩
  · exact finite_of tF.symm (ifPreE tF tE hc K').symm (compat_symm (compat_ifPreE tF tE hc K'))
  · rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
    intro y hy
    rw [conjAutMulEquiv_apply]
    have h1 : tE.symm y ∈ ifPre tF tE hc K' := by
      rw [mem_ifPre, RingEquiv.apply_symm_apply]; exact hy
    rw [hg _ h1, RingEquiv.apply_symm_apply]

theorem coe_conjAutMulEquiv_symm (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) :
    ⇑(conjAutMulEquiv tF tE hc).symm = ⇑(conjAutMulEquiv tF.symm tE.symm (compat_symm hc)) := rfl

theorem continuous_conjAutMulEquiv_symm (tF : F ≃+* F') (tE : E ≃+* E') (hc : Compat tF tE) :
    Continuous (conjAutMulEquiv tF tE hc).symm := by
  rw [coe_conjAutMulEquiv_symm]; exact continuous_conjAutMulEquiv _ _ _

theorem frattiniSeries_map_of_homeomorphic_equiv {G G' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [TopologicalSpace G'] [IsTopologicalGroup G'] (e : G ≃* G') (he : Continuous e)
    (he' : Continuous e.symm) (l : ℕ) :
    ∀ j, (FrattiniFrame.frattiniSeries₂ G l j).map e.toMonoidHom = FrattiniFrame.frattiniSeries₂ G' l j
  | 0 => by
    simp only [FrattiniFrame.frattiniSeries₂]
    exact Subgroup.map_top_of_surjective _ e.surjective
  | j + 1 => by
    have ih := frattiniSeries_map_of_homeomorphic_equiv e he he' l j
    let h : G ≃ₜ G' := ⟨e.toEquiv, he, he'⟩
    simp only [FrattiniFrame.frattiniSeries₂]
    apply SetLike.coe_injective
    rw [Subgroup.coe_map, Subgroup.topologicalClosure_coe, Subgroup.topologicalClosure_coe]
    change h '' _ = _
    rw [h.image_closure]
    congr 1
    change ((Subgroup.normalClosure _).map e.toMonoidHom : Set G') = _
    rw [Subgroup.map_normalClosure _ _ e.surjective]
    congr 2
    rw [Set.image_union]
    congr 1
    · ext x
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        refine ⟨e y, ?_, by simp⟩
        rw [← ih]; exact ⟨y, hy, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        rw [← ih] at hy
        obtain ⟨z, hz, rfl⟩ := hy
        exact ⟨z ^ l, ⟨z, hz, rfl⟩, by simp⟩
    · ext x
      constructor
      · rintro ⟨_, ⟨a, ha, c, hc, rfl⟩, rfl⟩
        refine ⟨e a, ?_, e c, ?_, by simp⟩
        · rw [← ih]; exact ⟨a, ha, rfl⟩
        · rw [← ih]; exact ⟨c, hc, rfl⟩
      · rintro ⟨a, ha, c, hc, rfl⟩
        rw [← ih] at ha hc
        obtain ⟨a, ha, rfl⟩ := ha
        obtain ⟨c, hc, rfl⟩ := hc
        exact ⟨a * c * a⁻¹ * c⁻¹, ⟨a, ha, c, hc, rfl⟩, by simp⟩

end CompatibleAutomorphismTransport
end G
end PadicSections
