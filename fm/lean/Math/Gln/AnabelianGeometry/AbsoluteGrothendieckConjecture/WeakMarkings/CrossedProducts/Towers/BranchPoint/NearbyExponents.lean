import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Notation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.GaussFields.GaussPointClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.FormPullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.TowersToLine.WeightOneForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.WeakMarkings.CrossedProducts.Towers.BranchPoint.ZeroLimitPlace

section
namespace AbsoluteGrothendieck.WeakMarkings.U.W82.N2
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.WeakMarkings.U.L0 AbsoluteGrothendieck.WeakMarkings.U.CrossedProductTowers AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints Filter Topology AbsoluteGrothendieck.WeakMarkings.U.TowerFormsPoints.KY
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {E : Type} [NontriviallyNormedField E] [CharZero E] [IsAlgClosed E] [Algebra k E]

end

theorem n2_lift (h : In p) {n : ℕ} (J : Set (Fin n)) (e : ℕ → Fin n → ℕ) (𝒰 : Ultrafilter ℕ)
    (hF : ∀ (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
      [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (G : GaussField₂ p n) (g : Fin n → M)
      (b : Place (Qb p) M), (∃ j ∈ J, g j ≠ 0) → (∃ l, ∀ j ∈ J, b.1.valuation (g j) < b.1.valuation (g l)) →
      letI := gaussFieldAlgebraOverPadicAlgCl G
      ∃ φ : ℕ → (M →ₐ[Qb p] G.CC), (∀ᶠ N in (𝒰 : Filter ℕ), φ N ∈ HyperplanePointSet (Qb p) (fun j => (p : Qb p) ^ e N j • g j) G.θ) ∧
        ∀ a : M, b.1.valuation a < 1 ↔ Tendsto (fun N => ‖φ N a‖) 𝒰 (𝓝 0)) : ZerosTendToPlaceWithExponents p J e 𝒰 := by
  intro X A T V G g O hV hg ⟨j0, a1, a2⟩ ⟨l, a3⟩
  letI := gaussFieldAlgebraOverPadicAlgCl G
  have := (h.h.gal X A T.toPre0 V hV).1
  obtain ⟨b, hb⟩ := exists_place_fixedField_below h.h.gal T.toPre0 hV O
  have hv := S8.valuation_lt_one_iff_of_comap₂ T.toPre0 hb
  obtain ⟨φ, h1, h2⟩ := hF (T.M V) G (fun j => ⟨g j, hg j⟩) b ⟨j0, a1, fun e => a2 (congrArg Subtype.val e)⟩
    ⟨l, fun j hj => (G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mpr ⟨fun e => ((G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mp (a3 j hj)).1 (congrArg Subtype.val e),
      (hv _).mpr ((G3.valuation_lt_iff_valuation_div_lt_one _ _ _).mp (a3 j hj)).2⟩⟩
  obtain ⟨io, h3, h4⟩ := exists_embeddings_tendsto_place h.h.gal h.lim T.toPre0 hV O G 𝒰 (fun N => (φ N : T.M V →+* G.CC))
    (fun N s => (φ N).commutes s) fun a => (hv a).symm.trans (h2 a)
  refine ⟨io, fun N => (h3 N).1, h4, h1.mono fun N hN => Eq.trans (Finset.sum_congr rfl fun l _ => ?_) hN⟩
  congr 1
  refine Eq.trans ?_ ((h3 N).2 ((p : Qb p) ^ e N l • (⟨g l, hg l⟩ : T.M V)))
  congr 1
  refine Eq.trans ?_ (Algebra.smul_def ((p : Qb p) ^ e N l) (g l)).symm
  rw [map_pow, map_natCast]

theorem n2_one (h : In p) {n : ℕ} (J J' : Set (Fin n)) (hJ : J' = J) : ZerosTendToPlaceWithExponents p J' (Cm.cm_ex J) (hyperfilter ℕ) := by
  subst hJ
  refine n2_lift h _ _ _ fun M _ _ _ _ _ G g b h0 ⟨l, hl⟩ => ?_
  letI := gaussFieldAlgebraOverPadicAlgCl G
  exact hyperplanePointsTendToPlace_of_functionField (Qb p) M G.CC n g G.θ J' b (fun N => (p : Qb p) ^ N) _ _ (algebraicIndependent_theta_over_algClosure G) h0
    ⟨l, fun e => (hl l e).false, hl⟩ (fun N => ⟨pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero),
      fun j => ⟨fun e => by simp [Cm.cm_ex, e], fun e => by simp [Cm.cm_ex, e]⟩⟩) (n2_eta G)

theorem n2_main (h : In p) {n : ℕ} (J J1 : Set (Fin n)) (hJ : J ⊆ J1) (e : ℕ → ℕ → Fin n → ℕ)
    (he : ∀ N N' j, (j ∈ J → e N N' j = 0) ∧ (j ∉ J → j ∈ J1 → e N N' j = N) ∧ (j ∉ J1 → e N N' j = N')) :
    ZerosTendToPlaceWithExponents p J (fun n => e (G3.unpairFst n) (G3.unpairSnd n)) G3.iteratedHyperfilter := by
  refine n2_lift h _ _ _ fun M _ _ _ _ _ G g b h0 hl => ?_
  letI := gaussFieldAlgebraOverPadicAlgCl G
  obtain ⟨ψ, h1, h2⟩ := exists_pole_only_at_place₂ b
  obtain ⟨φ, h3, h4⟩ := n2_two g G.θ (algebraicIndependent_theta_over_algClosure G) J J1 hJ b (fun N => (p : Qb p) ^ N)
    (fun N => pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (n2_eta G) h0 hl h1
  refine ⟨fun n => φ (G3.unpairFst n) (G3.unpairSnd n), (G3.eventually_iteratedHyperfilter_unpair_iff fun N N' _ =>
    φ N N' ∈ HyperplanePointSet (Qb p) (fun j => (p : Qb p) ^ e N N' j • g j) G.θ).mpr (h3.mono fun N a => a.mono fun N' c => ?_),
    n2_lim h2 _ _ fun B => (G3.eventually_iteratedHyperfilter_unpair_iff fun N N' _ => B < ‖φ N N' ψ‖).mpr (h4 B)⟩
  convert c using 4 with j
  split_ifs with e1 e2
  · rw [(he N N' j).1 e1, pow_zero]
  · rw [(he N N' j).2.1 e1 e2]
  · rw [(he N N' j).2.2 e2]

end
end AbsoluteGrothendieck.WeakMarkings.U.W82.N2
end
