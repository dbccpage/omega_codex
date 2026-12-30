import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProLTower.ContinuityStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.LevelZeroDatum.AutomorphismGroupCompact
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace TowerRestrictionContinuous

open B HR AffineCurveCorrespondences

variable {K : Type} [Field K] (p : ℕ)

def GeometricGaloisSubgroup₆ (X : Cv K) : Subgroup (HE.GK K) where
  carrier := HE.barPart (K := K) p X.G
  one_mem' := ⟨X.G.one_mem, fun _ _ => rfl⟩
  mul_mem' := fun {g h} hg hh => ⟨X.G.mul_mem hg.1 hh.1, fun x hx => by
    change g (h x) = x
    rw [hh.2 x hx, hg.2 x hx]⟩
  inv_mem' := fun {g} hg => ⟨X.G.inv_mem hg.1, fun x hx => by
    change g.symm x = x
    rw [AlgEquiv.symm_apply_eq]; exact (hg.2 x hx).symm⟩

theorem fix_closure (X : Cv K) (g : HE.GK K) (hg : g ∈ HE.barPart (K := K) p X.G) :
    ∀ x ∈ Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p), g x = x := by
  intro x hx
  have h : Subfield.closure ((X.F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p) ≤
      RingHom.eqLocusField (g : HE.Cl K →+* HE.Cl K) (RingHom.id _) := by
    rw [Subfield.closure_le]
    rintro y (hy | hy)
    · exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg.1 y hy
    · exact hg.2 y hy
  exact h hx

theorem isClosed_geometricSubgroup₂ (X : Cv K) (hX : FiniteDimensional K X.F) : IsClosed (GeometricGaloisSubgroup₆ p X : Set (HE.GK K)) := by
  have e : (GeometricGaloisSubgroup₆ p X : Set (HE.GK K)) = (X.G : Set (HE.GK K)) ∩
      ⋂ x ∈ HE.kSet (K := K) p, ((IntermediateField.adjoin K {x}).fixingSubgroup : Set (HE.GK K)) := by
    ext g
    simp only [Set.mem_inter_iff, Set.mem_iInter, SetLike.mem_coe]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx => ?_⟩
      rw [IntermediateField.mem_fixingSubgroup_iff]
      intro y hy
      have hI : IsIntegral K x := Algebra.IsIntegral.isIntegral x
      rw [← IntermediateField.mem_toSubalgebra, IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hI.isAlgebraic] at hy
      have hle : Algebra.adjoin K {x} ≤ AlgHom.equalizer (g : HE.Cl K →ₐ[K] HE.Cl K) (AlgHom.id K _) :=
        Algebra.adjoin_le (Set.singleton_subset_iff.2 (by
          rw [SetLike.mem_coe, AlgHom.mem_equalizer]; exact h2 x hx))
      have := hle hy
      rw [AlgHom.mem_equalizer] at this
      exact this
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun x hx => (IntermediateField.mem_fixingSubgroup_iff _ _).1 (h2 x hx) x
        (IntermediateField.mem_adjoin_simple_self K x)⟩
  rw [e]
  have : FiniteDimensional K X.F := hX
  refine X.F.fixingSubgroup_isClosed.inter (isClosed_biInter fun x _ => ?_)
  have : FiniteDimensional K (IntermediateField.adjoin K {x}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  exact IntermediateField.fixingSubgroup_isClosed _

end TowerRestrictionContinuous
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerRestrictionContinuous

open B HR AffineCurveCorrespondences

theorem img_open {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H] (φ : G →* H) (hφ : Continuous φ)
    (hs : Function.Surjective φ) (U : Subgroup G) (hU : IsOpen (U : Set G)) : IsOpen (φ '' (U : Set G)) := by
  set U2 : Subgroup G := (U.map φ).comap φ
  have h2o : IsOpen (U2 : Set G) := Subgroup.isOpen_mono (fun u hu => ⟨u, hu, rfl⟩) hU
  have hcpt : IsCompact (φ '' (U2 : Set G)ᶜ) := (h2o.isClosed_compl.isCompact).image hφ
  have e : φ '' (U : Set G) = (φ '' (U2 : Set G)ᶜ)ᶜ := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      exact hv ⟨u, hu, hvu.symm⟩
    · intro hy
      obtain ⟨v, rfl⟩ := hs y
      by_contra hc
      exact hy ⟨v, fun hv => hc (by obtain ⟨u, hu, h⟩ := hv; exact ⟨u, hu, h⟩), rfl⟩
  rw [e]; exact hcpt.isClosed.isOpen_compl

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p]
variable {X : Cv K} {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}

theorem geometric_fixes_towerBase (hC : GeometricFunctionFieldClauses p l X L S rs) (g : HE.GK K) (hg : g ∈ HE.barPart (K := K) p X.G) (x : L) :
    g (algebraMap L (HE.Cl K) x) = algebraMap L (HE.Cl K) x :=
  fix_closure p X g hg _ (by rw [← hC.2.1]; exact RingHom.mem_fieldRange.2 ⟨x, rfl⟩)

def RestrictionToTowerGroup (hC : GeometricFunctionFieldClauses p l X L S rs) : GeometricGaloisSubgroup₆ p X →* towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S where
  toFun b := AlgEquiv.ofRingEquiv (f := rs ⟨b.1, b.2.1⟩) (fun x => Subtype.ext (by
    rw [hC.2.2.2.2.2.2.1]
    exact geometric_fixes_towerBase hC b.1 b.2 x))
  map_one' := AlgEquiv.ext fun t => by
    change rs ⟨1, _⟩ t = t
    rw [show (⟨(1 : HE.GK K), X.G.one_mem⟩ : X.G) = 1 from rfl, map_one]; rfl
  map_mul' a b := AlgEquiv.ext fun t => by
    change rs ⟨a.1 * b.1, _⟩ t = rs ⟨a.1, a.2.1⟩ (rs ⟨b.1, b.2.1⟩ t)
    rw [show (⟨a.1 * b.1, X.G.mul_mem a.2.1 b.2.1⟩ : X.G) = ⟨a.1, a.2.1⟩ * ⟨b.1, b.2.1⟩ from rfl, map_mul]; rfl

theorem geometricToTower_apply (hC : GeometricFunctionFieldClauses p l X L S rs) (b : GeometricGaloisSubgroup₆ p X) (t : twT (kF (K := K) p) L (HE.Cl K) l S) :
    ((RestrictionToTowerGroup hC b t : twT (kF (K := K) p) L (HE.Cl K) l S) : HE.Cl K) = b.1 t :=
  hC.2.2.2.2.2.2.1 _ _

theorem geometricToTower_surjective (hC : GeometricFunctionFieldClauses p l X L S rs) : Function.Surjective (RestrictionToTowerGroup hC) := by
  intro σ
  obtain ⟨g, hg⟩ := hC.2.2.2.2.2.2.2.2.1 σ
  have hb : g.1 ∈ HE.barPart (K := K) p X.G := ⟨g.2, fun x hx => by
    have hx' : x ∈ (algebraMap L (HE.Cl K)).fieldRange := by
      rw [hC.2.1]; exact Subfield.subset_closure (Or.inr hx)
    obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx'
    have h1 := hC.2.2.2.2.2.2.1 g (algebraMap L _ y)
    rw [hg, AlgEquiv.commutes] at h1
    exact h1.symm⟩
  exact ⟨⟨g.1, hb⟩, AlgEquiv.ext fun t => hg t⟩

end TowerRestrictionContinuous
end G
end PadicSections

namespace PadicSections
namespace G
namespace TowerRestrictionContinuous

open B HR AffineCurveCorrespondences

variable {K : Type} [Field K] {p l : ℕ} [Fact p.Prime] [Fact l.Prime] [CharP K p]
variable {X : Cv K} {L : Type} [Field L] [Algebra (kF (K := K) p) L] [Algebra L (HE.Cl K)]
  {S : Set (HPlace (kF (K := K) p) L)} {rs : X.G →* RingAut (twT (kF (K := K) p) L (HE.Cl K) l S)}

open scoped Topology in
theorem continuous_geometricToTower (hC : GeometricFunctionFieldClauses p l X L S rs) : Continuous (RestrictionToTowerGroup hC) := by
  apply continuous_of_continuousAt_one
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hE, hEs⟩ := (krullTopology_mem_nhds_one_iff L (twT (kF (K := K) p) L (HE.Cl K) l S) s).1 hs
  let bE := Module.finBasis L E
  let c : Fin (Module.finrank L E) → HE.Cl K := fun i => (((bE i : E) : twT (kF (K := K) p) L (HE.Cl K) l S) : HE.Cl K)
  let E0 : IntermediateField K (HE.Cl K) := IntermediateField.adjoin K (Set.range c)
  have : FiniteDimensional K E0 :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  have ho : IsOpen (E0.fixingSubgroup : Set (HE.GK K)) := E0.fixingSubgroup_isOpen
  rw [Filter.mem_map]
  refine Filter.mem_of_superset ((ho.preimage continuous_subtype_val).mem_nhds E0.fixingSubgroup.one_mem) ?_
  intro b hb
  apply hEs
  change RestrictionToTowerGroup hC b ∈ E.fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro y hy
  have key : ∀ i, RestrictionToTowerGroup hC b ((bE i : E) : twT (kF (K := K) p) L (HE.Cl K) l S) = ((bE i : E) : twT (kF (K := K) p) L (HE.Cl K) l S) :=
    fun i => Subtype.ext (by
      rw [geometricToTower_apply]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hb _ (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩))
  have hy' : y = ∑ i, (bE.repr ⟨y, hy⟩ i) • ((bE i : E) : twT (kF (K := K) p) L (HE.Cl K) l S) := by
    have h := congrArg E.val (bE.sum_repr ⟨y, hy⟩)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h.symm
  rw [hy', map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, key i]

end TowerRestrictionContinuous

namespace AffineCurveCorrespondences

open B HR TowerRestrictionContinuous

theorem towerComparisonWithTopology_holds : TowerComparisonWithTopology := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK X hX hS L _ _ _ S rs hC
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  have : CompactSpace (GeometricGaloisSubgroup₆ p X) := isCompact_iff_compactSpace.mp (isClosed_geometricSubgroup₂ p X hX).isCompact
  have := isGalois_proLTower (kF (K := K) p) L (HE.Cl K) l S
  refine ⟨fun U hU => ?_, fun V hV => ?_⟩
  · have e : {σ : towerGaloisGroup₂ (kF (K := K) p) L (HE.Cl K) l S | ∃ g : X.G, g.1 ∈ U ∧ g.1 ∈ HE.barPart p X.G ∧
        ∀ t, rs g t = σ t} = RestrictionToTowerGroup hC '' ((U.comap (GeometricGaloisSubgroup₆ p X).subtype : Subgroup (GeometricGaloisSubgroup₆ p X)) : Set (GeometricGaloisSubgroup₆ p X)) := by
      ext σ; constructor
      · rintro ⟨g, hU', hb, he⟩
        exact ⟨⟨g.1, hb⟩, hU', AlgEquiv.ext fun t => he t⟩
      · rintro ⟨b, hbU, rfl⟩
        exact ⟨⟨b.1, b.2.1⟩, hbU, b.2, fun t => rfl⟩
    rw [e]
    exact img_open _ (continuous_geometricToTower hC) (geometricToTower_surjective hC) _ (hU.preimage continuous_subtype_val)
  · obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (hV.preimage (continuous_geometricToTower hC))
    refine ⟨U, hU, fun g hg => ?_⟩
    have hb : RestrictionToTowerGroup hC ⟨g.1, hg⟩ ∈ V ↔ g.1 ∈ U := (Set.ext_iff.1 hUe ⟨g.1, hg⟩).symm
    rw [← hb]; constructor
    · rintro ⟨σ, hσ, he⟩
      have : RestrictionToTowerGroup hC ⟨g.1, hg⟩ = σ := AlgEquiv.ext fun t => he t
      rw [this]; exact hσ
    · intro h; exact ⟨_, h, fun t => rfl⟩

end AffineCurveCorrespondences
end G
end PadicSections
