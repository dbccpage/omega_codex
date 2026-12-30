import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.CanonicalGeneratorExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.CanonicalGeneratorUniqueness
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussImageAlgebraic
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeights.SemilinearTower.GaloisTheory.GaussDecompositionGroup

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
open AbsoluteGrothendieck.CrossedProductTowers (algClosureRootOfUnity IsPadicPower₃ LogFormPullbackAt)
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0 Polynomial

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : Pre0AtEveryPrime A) (V : Subgroup X.F)

theorem exists_eventually_decomposition_acts_via_inf_atEveryPrime (hV : IsOpen (V : Set X.F)) {n : ℕ} (G : GaussField₂ p n) (io : T.KK →+* G.CC)
    (hio : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s))
    (hx : isAlgebraicOverSubfield G.FF (io T.x)) :
    ∃ q : G.De → X.F, G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z) := by
  classical
  have := finiteDimensional_fixedField_of_isOpen₆_atEveryPrime T hV
  obtain ⟨m, b, hb⟩ := Module.Finite.exists_fin (R := RatFunc (Qb p)) (M := T.M V)
  let S : Finset G.CC := insert (io T.x) (Finset.univ.image fun i => io (b i : T.KK))
  have hS : finsetAlgebraicOver G.FF S := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact hx
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
      exact isAlgebraicOverSubfield_embedding_of_isAlgebraic₃_atEveryPrime T G io hio hx
        ((IntermediateField.isAlgebraic_iff).mp (Algebra.IsAlgebraic.isAlgebraic (b i)))
  have hfixM : ∀ σ : G.De, (∀ s ∈ S, σ.1 s = s) → ∀ c : T.M V, σ.1 (io c) = io c := by
    intro σ hσ
    have hR : ∀ r : RatFunc (Qb p), σ.1 (io (algebraMap _ T.KK r)) = io (algebraMap _ T.KK r) := fun r =>
      map_ratFunc_mem_subfield (io.comp (algebraMap (RatFunc (Qb p)) T.KK))
        (RingHom.eqLocusField (σ.1 : G.CC →+* G.CC) (RingHom.id G.CC))
        (fun c => σ.2.2 _ (embedding_const_mem_gaussField_atEveryPrime T G io hio c)) (hσ _ (Finset.mem_insert_self _ _)) r
    let P : Submodule (RatFunc (Qb p)) (T.M V) :=
      { carrier := {y | σ.1 (io y) = io y}
        add_mem' := fun {a b} ha hb => by
          simp only [Set.mem_setOf_eq, IntermediateField.coe_add, map_add] at *
          rw [ha, hb]
        zero_mem' := by simp
        smul_mem' := fun r y hy => by
          simp only [Set.mem_setOf_eq] at *
          rw [IntermediateField.coe_smul, Algebra.smul_def, map_mul, map_mul, hy, hR] }
    have hle : Submodule.span (RatFunc (Qb p)) (Set.range b) ≤ P := Submodule.span_le.mpr (by
      rintro _ ⟨i, rfl⟩
      exact hσ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
    intro c
    exact hle (hb ▸ Submodule.mem_top)
  have key := fun (σ : G.De) hσ => exists_semilinear_decomposition_action_key_atEveryPrime T V hV G io σ.1 (hfixM σ hσ)
  refine ⟨fun σ => if h : (∀ s ∈ S, σ.1 s = s) then (key σ h).choose else 1, S, hS, fun σ hσ => ?_⟩
  simp only [dif_pos hσ]
  exact (key σ hσ).choose_spec
variable (p)

theorem gal_main_atEveryPrime : GaloisTheoryStatementAtEveryPrime p := by
  intro X A T V hV
  have := finiteDimensional_fixedField_of_isOpen₆_atEveryPrime T hV
  refine ⟨finiteDimensional_fixedField_of_isOpen₆_atEveryPrime T hV, isGalois_tower_over_fixedField₃_atEveryPrime T V, existsUnique_mem_inf_eq_towerAlgEquiv_atEveryPrime T V hV, fun V' hV' h => finrank_fixedField_eq_relIndex_mul₆_atEveryPrime T hV V' hV' h, exists_isOpen_mem_fixedField₃_atEveryPrime T,
    fun O => ?_, fun O O' => places_same_trace_iff_conjugate_atEveryPrime T V hV O O', fun n G io hio hx => exists_eventually_decomposition_acts_via_inf_atEveryPrime T V hV G io hio hx⟩
  obtain ⟨t, -, ht⟩ := exists_isUnif_and_parameter₂_atEveryPrime T V hV O
  obtain ⟨d, hd, -⟩ := exists_generator_place_stabiliser_atEveryPrime T V hV O
  exact ⟨⟨_, ht⟩, ⟨d, hd, fun ν hν => canonical_generator_unique_atEveryPrime T V hV O hν hd⟩⟩

end

end AbsoluteGrothendieck.CurveHodgeTateWeights.R.TowerGaloisTheory
