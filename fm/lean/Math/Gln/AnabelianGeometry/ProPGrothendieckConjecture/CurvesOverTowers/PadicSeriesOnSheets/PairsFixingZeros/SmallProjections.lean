import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurvesOverTowers.Statements.Part01

noncomputable section
namespace ProPGrothendieck.CurvesOverTowers
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.PadicSimpsonCocycles AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Topology Pointwise
variable {p : ℕ} [Fact p.Prime]
def rsP (Δ : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) : Prop := IsClosed (Δ : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p)) ∧ HasFewCyclicDegreePExtensions (Δ.map (MonoidHom.fst _ _)) ∧ HasFewCyclicDegreePExtensions (Δ.map (MonoidHom.snd _ _))
theorem relIndex_map_ne_zero {G G' : Type} [Group G] [Group G'] (f : G →* G') {H K : Subgroup G} (h : H.relIndex K ≠ 0) : (H.map f).relIndex (K.map f) ≠ 0 := fun q =>
  h (Subgroup.relIndex_eq_zero_of_le_left (Subgroup.le_comap_map f H) (by rwa [Subgroup.relIndex_comap]))
theorem openSubgroup_relIndex_ne_zero (U : OpenSubgroup (padicAbsGaloisGroup p)) (B : Subgroup (padicAbsGaloisGroup p)) : U.toSubgroup.relIndex B ≠ 0 := fun h => by
  have := Subgroup.quotient_finite_of_isOpen U.toSubgroup U.isOpen
  have := Subgroup.relIndex_eq_zero_of_le_right le_top h
  rw [Subgroup.relIndex_top_right] at this
  exact Subgroup.index_ne_zero_of_finite this
variable (sm : SmallGroupProperties) (hp : p ≠ 2) {Δ : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)}
include sm hp
theorem rsP_inf_of_closed_relIndex_ne_zero (P : rsP Δ) {B : Subgroup (padicAbsGaloisGroup p × padicAbsGaloisGroup p)} (c : IsClosed (B : Set (padicAbsGaloisGroup p × padicAbsGaloisGroup p))) (i : B.relIndex Δ ≠ 0) : rsP (Δ ⊓ B) :=
  have j : (Δ ⊓ B).relIndex Δ ≠ 0 := by rwa [Subgroup.inf_relIndex_left]
  ⟨P.1.inter c, (sm p hp).1 _ _ P.2.1 (relIndex_map_ne_zero _ j), (sm p hp).1 _ _ P.2.2 (relIndex_map_ne_zero _ j)⟩
omit sm hp in
theorem smallProjections_map_subtype (P : rsP Δ) (T : Subgroup Δ) (c : IsClosed (T : Set Δ)) (a : HasFewCyclicDegreePExtensions (T.map ((MonoidHom.fst _ _).comp Δ.subtype))) (b : HasFewCyclicDegreePExtensions (T.map ((MonoidHom.snd _ _).comp Δ.subtype))) : rsP (T.map Δ.subtype) :=
  ⟨P.1.isClosedEmbedding_subtypeVal.isClosedMap _ c, by rwa [Subgroup.map_map], by rwa [Subgroup.map_map]⟩
omit sm hp in
theorem range_comp_subtype_eq_map (f : padicAbsGaloisGroup p × padicAbsGaloisGroup p →* padicAbsGaloisGroup p) : (f.comp Δ.subtype).range = Δ.map f := by rw [← MonoidHom.map_range, Subgroup.range_subtype]
theorem smallProjections_ker_map_subtype (P : rsP Δ) {k : ℕ} (π : Δ →* GL (Fin k) ℤ_[p]) (c : Continuous π) : rsP (π.ker.map Δ.subtype) := by
  have : CompactSpace Δ := isCompact_iff_compactSpace.1 P.1.isCompact
  have cl : IsClosed (π.ker : Set Δ) := by
    have : (π.ker : Set Δ) = {x | (π x).1 = 1} := Set.ext fun x => ⟨fun h => congrArg Units.val (MonoidHom.mem_ker.1 h), fun h => MonoidHom.mem_ker.2 (Units.ext h)⟩
    rw [this]; exact isClosed_eq (Units.continuous_val.comp c) continuous_const
  exact smallProjections_map_subtype P _ cl ((sm p hp).2.2.2 Δ _ 1 k π (continuous_fst.comp continuous_subtype_val) continuous_const c (by rw [range_comp_subtype_eq_map]; exact P.2.1)).1
    ((sm p hp).2.2.2 Δ _ 1 k π (continuous_snd.comp continuous_subtype_val) continuous_const c (by rw [range_comp_subtype_eq_map]; exact P.2.2)).1
theorem rsP_comap_inertia_inf (P : rsP Δ) (f : padicAbsGaloisGroup p × padicAbsGaloisGroup p →* padicAbsGaloisGroup p) (c : Continuous f) : rsP ((padicInertiaSubgroup p).comap f ⊓ Δ) := by
  have : CompactSpace Δ := isCompact_iff_compactSpace.1 P.1.isCompact
  have cf := c.comp (continuous_subtype_val (p := (· ∈ Δ)))
  rw [← Subgroup.subgroupOf_map_subtype]
  exact smallProjections_map_subtype P _ ((InfiniteGalois.fixingSubgroup_isClosed (maxUnramified p)).preimage cf)
    ((sm p hp).2.2.2 Δ _ (f.comp Δ.subtype) 0 1 (continuous_fst.comp continuous_subtype_val) cf continuous_const (by rw [range_comp_subtype_eq_map]; exact P.2.1)).2
    ((sm p hp).2.2.2 Δ _ (f.comp Δ.subtype) 0 1 (continuous_snd.comp continuous_subtype_val) cf continuous_const (by rw [range_comp_subtype_eq_map]; exact P.2.2)).2
theorem exists_rsP_kernel_of_continuous_rep (P : rsP Δ) (f : padicAbsGaloisGroup p × padicAbsGaloisGroup p →* padicAbsGaloisGroup p) (c : Continuous f) (U : OpenSubgroup (padicAbsGaloisGroup p)) {k : ℕ} (π : U →* GL (Fin k) ℤ_[p]) (cπ : Continuous π) :
    ∃ Δ', rsP Δ' ∧ ∀ x, x ∈ Δ' ↔ x ∈ Δ ∧ ∃ h : f x ∈ U, π ⟨_, h⟩ = 1 := by
  have P1 := rsP_inf_of_closed_relIndex_ne_zero sm hp P (B := U.toSubgroup.comap f) (U.isClosed.preimage c) (by rw [Subgroup.relIndex_comap]; exact openSubgroup_relIndex_ne_zero U _)
  let q : ↥(Δ ⊓ U.toSubgroup.comap f) →* U := (f.comp (Subgroup.subtype _)).codRestrict U.toSubgroup fun x => x.2.2
  refine ⟨_, smallProjections_ker_map_subtype sm hp P1 (π.comp q) (cπ.comp (Continuous.subtype_mk (c.comp continuous_subtype_val) _)), fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, y.2.2, hy⟩
  · rintro ⟨a, h, e⟩; exact ⟨⟨x, a, h⟩, e, rfl⟩
end ProPGrothendieck.CurvesOverTowers
