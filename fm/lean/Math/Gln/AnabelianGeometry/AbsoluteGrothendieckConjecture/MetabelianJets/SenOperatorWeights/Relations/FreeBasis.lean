import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MetabelianJets.SenOperatorWeights.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Assembly.Rank

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.T0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem freeSys_top_of_freeSys₂ {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {h : ℕ} {a : Fin h → V}
    (ha : FreeSys p V h a) : FreeSys p (⊤ : Subgroup V) h fun i => ⟨a i, Subgroup.mem_top _⟩ := by
  intro P _ _ hP v
  obtain ⟨t, ⟨t1, t2⟩, t3⟩ := ha P hP v
  refine ⟨t.comp (⊤ : Subgroup V).subtype, ⟨t1.comp_continuous continuous_subtype_val, t2⟩, fun s hs => ?_⟩
  have hc : Continuous (Subgroup.topEquiv (G := V)).symm := continuous_id.subtype_mk _
  rw [← t3 (s.comp (Subgroup.topEquiv (G := V)).symm.toMonoidHom) ⟨hs.1.comp_continuous hc, hs.2⟩]
  rfl

theorem isOpen_comap_pr (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    IsOpen ((V.comap X.pr : Subgroup X.Ph) : Set X.Ph) := hV.preimage X.lift.2.2.1

theorem index_comap_pr (X : SurfaceGroupLiftData p) (V : Subgroup X.F) : (V.comap X.pr).index = V.index :=
  Subgroup.index_comap_of_surjective _ X.lift.2.2.2.1

theorem two_le_genus_of_liftData (X : SurfaceGroupLiftData p) : 2 ≤ X.g := X.lift.2.2.2.2.1.1

theorem exists_isFreeProPBasis_comap_pr (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) :
    ∃ (R : ℕ) (b : Fin R → V.comap X.pr), IsFreeProPBasis p (V.comap X.pr) R b ∧
      R + V.index = 1 + V.index * (X.g * 2) := by
  obtain ⟨h, a, ha, he⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.schreier_exists_freeSys_rank p X.lift.1 _ X.lift.2.1 _ (isOpen_comap_pr X hV)
  exact ⟨h, a, ha, by rw [← index_comap_pr X V]; exact he⟩

theorem rank_of_isFreeProPBasis_comap_pr (X : SurfaceGroupLiftData p) {V : Subgroup X.F} (hV : IsOpen (V : Set X.F)) {R : ℕ}
    {b : Fin R → V.comap X.pr} (hb : IsFreeProPBasis p (V.comap X.pr) R b) :
    R = (2 * X.g - 2) * V.index + V.index + 1 := by
  obtain ⟨h, a, ha, he⟩ := exists_isFreeProPBasis_comap_pr X hV
  have e := AbsoluteGrothendieck.CurveSurfaceGroup.as_rank_eq (p := p) (freeSys_top_of_freeSys₂ (p := p) hb) (freeSys_top_of_freeSys₂ (p := p) ha)
  subst e
  have hg := two_le_genus_of_liftData X
  obtain ⟨k, hk⟩ : ∃ k, X.g = k + 2 := ⟨X.g - 2, by omega⟩
  rw [hk] at he ⊢
  rw [show 2 * (k + 2) - 2 = 2 * k + 2 by omega]
  generalize V.index = f at he ⊢
  ring_nf at he ⊢
  linarith

theorem card_eq_index_of_unique_coset_rep {G : Type} [Group G] (W : Subgroup G) {f : ℕ} (q : Fin f → G)
    (hq : ∀ y, ∃! k, y * (q k)⁻¹ ∈ W) : f = W.index := by
  let φ : Fin f → G ⧸ W := fun k => QuotientGroup.mk (q k)⁻¹
  have hb : Function.Bijective φ := by
    refine ⟨fun k l hkl => ?_, fun c => ?_⟩
    · have h1 : q k * (q l)⁻¹ ∈ W := by simpa using QuotientGroup.eq.mp hkl
      have h2 : q k * (q k)⁻¹ ∈ W := by simp
      exact ((hq (q k)).unique h2 h1)
    · induction c using QuotientGroup.induction_on with
      | H z =>
        obtain ⟨k, hk, -⟩ := hq z⁻¹
        refine ⟨k, QuotientGroup.eq.mpr ?_⟩
        have : (z⁻¹ * (q k)⁻¹)⁻¹ ∈ W := W.inv_mem hk
        simpa [mul_inv_rev] using this
  rw [Subgroup.index, ← Nat.card_eq_of_bijective φ hb, Nat.card_eq_fintype_card, Fintype.card_fin]

theorem card_eq_index_of_unique_coset_rep_comap_pr (X : SurfaceGroupLiftData p) (V : Subgroup X.F) {f : ℕ} (q : Fin f → X.Ph)
    (hq : ∀ y : X.Ph, ∃! k, y * (q k)⁻¹ ∈ V.comap X.pr) : f = V.index := by
  rw [← index_comap_pr X V]; exact card_eq_index_of_unique_coset_rep _ q hq

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.Rel
