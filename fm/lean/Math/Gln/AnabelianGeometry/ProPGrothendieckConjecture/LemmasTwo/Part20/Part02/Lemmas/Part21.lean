import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part02.Reduction.Part01

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
open Filter Topology ProPGrothendieck.IR ProPGrothendieck.CurvesOverTowers ProPGrothendieck.SenTheoryCharts AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Multiplicative
variable {p : ℕ} [Fact p.Prime] {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
def hhG (C : Subgroup (E × padicAbsGaloisGroup p)) : Prop := IsClosed (C : Set (E × padicAbsGaloisGroup p)) ∧ CurvesOverTowers.HasFewCyclicDegreePExtensions (C.map (MonoidHom.snd E (padicAbsGaloisGroup p)))
variable (sm : CurvesOverTowers.SmallGroupProperties) (p2 : p ≠ 2)
include sm p2
omit [T2Space E] in
theorem inertiaSubgroup_base {M : Subgroup (E × padicAbsGaloisGroup p)} (cM : IsClosed (M : Set (E × padicAbsGaloisGroup p))) (op : IsOpen (Prod.snd '' (M : Set (E × padicAbsGaloisGroup p)))) (U : OpenSubgroup (E × padicAbsGaloisGroup p)) : hhG (M ⊓ U.toSubgroup) := by
  refine ⟨cM.inter U.isClosed, (sm p p2).1 ⊤ _ (sm p p2).2.2.1 ?_⟩
  let f : M →* padicAbsGaloisGroup p := (MonoidHom.snd E _).comp M.subtype
  have e : (M ⊓ U.toSubgroup).map (MonoidHom.snd E (padicAbsGaloisGroup p)) = (U.toSubgroup.subgroupOf M).map f := by rw [← Subgroup.map_map, Subgroup.subgroupOf_map_subtype, inf_comm]
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  have : U.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have r : IsOpen (f.range : Set (padicAbsGaloisGroup p)) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact op
  have := Subgroup.quotient_finite_of_isOpen f.range r
  rw [Subgroup.relIndex_top_right, e, Subgroup.index_map]
  exact mul_ne_zero (ne_zero_of_dvd_ne_zero (inferInstance : (U.toSubgroup.subgroupOf M).FiniteIndex).index_ne_zero (Subgroup.index_dvd_of_le le_sup_left)) Subgroup.index_ne_zero_of_finite
theorem inertiaSubgroup_ker {C : Subgroup (E × padicAbsGaloisGroup p)} (g : hhG C) {k : ℕ} (π : C →* GL (Fin k) ℤ_[p]) (c : Continuous π) :
    hhG (π.ker.map C.subtype) ∧ hhG (((padicInertiaSubgroup p).comap ((MonoidHom.snd E _).comp C.subtype)).map C.subtype) := by
  have : CompactSpace C := isCompact_iff_compactSpace.1 g.1.isCompact
  let f : C →* padicAbsGaloisGroup p := (MonoidHom.snd E _).comp C.subtype
  have cf : Continuous f := continuous_snd.comp continuous_subtype_val
  have r : CurvesOverTowers.HasFewCyclicDegreePExtensions f.range := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    exact g.2
  obtain ⟨a, b⟩ := (sm p p2).2.2.2 C f f k π cf cf c r
  have ck : IsClosed (π.ker : Set C) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage c
  exact ⟨⟨(ck.isCompact.image continuous_subtype_val).isClosed, by rw [Subgroup.map_map]; exact a⟩,
    ⟨(((padicInertiaSubgroup_closed p).preimage cf).isCompact.image continuous_subtype_val).isClosed, by rw [Subgroup.map_map]; exact b⟩⟩
theorem exists_le_killed_by_continuous_family {I : Type} [Finite I] {C : Subgroup (E × padicAbsGaloisGroup p)} (g : hhG C) (U : I → OpenSubgroup (padicAbsGaloisGroup p)) (k : I → ℕ) (π : ∀ b, U b →* GL (Fin (k b)) ℤ_[p]) (c : ∀ b, Continuous (π b))
    (le : ∀ b, ∀ z ∈ C, z.2 ∈ U b) : ∃ C' ≤ C, hhG C' ∧ ∀ b, ∀ z ∈ C', ∀ h : z.2 ∈ U b, π b ⟨z.2, h⟩ = 1 := by
  suffices ∀ F : Set I, F.Finite → ∃ C' ≤ C, hhG C' ∧ ∀ b ∈ F, ∀ z ∈ C', ∀ h : z.2 ∈ U b, π b ⟨z.2, h⟩ = 1 from (this _ Set.finite_univ).imp fun _ a => ⟨a.1, a.2.1, fun b => a.2.2 b trivial⟩
  refine fun F f => f.induction_on _ ⟨C, le_rfl, g, by simp⟩ fun {i F} _ _ ⟨C', l, g', h⟩ => ?_
  let θ : C' →* GL (Fin (k i)) ℤ_[p] := (π i).comp (((MonoidHom.snd E _).comp C'.subtype).codRestrict (U i).toSubgroup fun z => le i z (l z.2))
  have cθ : Continuous θ := (c i).comp ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  refine ⟨_, (Subgroup.map_subtype_le _).trans l, (inertiaSubgroup_ker sm p2 g' θ cθ).1, fun b m z hz hu => ?_⟩
  obtain ⟨⟨z, zc⟩, hk, rfl⟩ := hz
  rcases m with rfl | m
  · exact hk
  · exact h b m z zc hu
theorem inertiaSubgroup_k1 {C : Subgroup (E × padicAbsGaloisGroup p)} (g : hhG C) (D : OpenSubgroup E) {k : ℕ} (ρ : D →* GL (Fin k) ℤ_[p]) (c : Continuous ρ) (le : ∀ z ∈ C, z.1 ∈ D) :
    ∃ C' ≤ C, hhG C' ∧ ∀ z ∈ C', ∀ h : z.1 ∈ D, ρ ⟨z.1, h⟩ = 1 := by
  let θ : C →* GL (Fin k) ℤ_[p] := ρ.comp (((MonoidHom.fst E _).comp C.subtype).codRestrict D.toSubgroup fun z => le z z.2)
  have cθ : Continuous θ := c.comp ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  refine ⟨_, Subgroup.map_subtype_le _, (inertiaSubgroup_ker sm p2 g θ cθ).1, fun z hz hu => ?_⟩
  obtain ⟨⟨z, zc⟩, hk, rfl⟩ := hz
  exact hk
theorem inertiaSubgroup_k2 {C : Subgroup (E × padicAbsGaloisGroup p)} (g : hhG C) : ∃ C' ≤ C, hhG C' ∧ ∀ z ∈ C', z.2 ∈ padicInertiaSubgroup p := by
  refine ⟨_, Subgroup.map_subtype_le _, (inertiaSubgroup_ker sm p2 g (1 : C →* GL (Fin 0) ℤ_[p]) continuous_const).2, fun z hz => ?_⟩
  obtain ⟨⟨z, zc⟩, hk, rfl⟩ := hz
  exact hk
end ProPGrothendieck.MotivicMarkedExtensions.CurveAtEachPlace.V
