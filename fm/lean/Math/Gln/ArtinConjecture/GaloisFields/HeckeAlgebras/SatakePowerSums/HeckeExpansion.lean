import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakePowerSums.DiagonalCosets
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCosetBounds
open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem prod_pow_bd {α : Type} (l : List α) (f g : α → ℝ) (e : ℕ) (h : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ g x ^ e) :
    0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ (l.map g).prod ^ e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, List.prod_cons, mul_pow]
    exact ⟨mul_nonneg ha.1 hl.1, mul_le_mul ha.2 hl.2 hl.1 (ha.1.trans ha.2)⟩

end ArtinGaloisProofs.HeckeCosetBounds

open DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.EllipticWhittakerLocal ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.SliceCentralCharacter ArtinGalois.BaseChangeLemmaOfInputs ArtinGalois.AutomorphicHeckeAnalysis.Sx in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 800000 in
theorem ArtinGalois.AutomorphicHeckeAnalysis.SatM.inertSatakeExpansionOfSplit_holds : ArtinGalois.AutomorphicHeckeAnalysis.SatM.InertSatakeExpansionOfSplit := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.SatM.InertSatakeExpansionOfSplit ArtinGalois.AutomorphicHeckeAnalysis.SatM.SatakeExpansionSymmetricMonomial ArtinGalois.AutomorphicHeckeAnalysis.SatM.InertMonomialSatakeExpansion
  intro hK hS n
  obtain ⟨O₁, hO⟩ := hK hS n
  refine ⟨O₁ + (2 * n + 1) * (2 * n + 1), fun k _ _ w sp _ ν _ => ?_⟩
  obtain ⟨ϖ, hϖ⟩ := ArtinGaloisProofs.WeakTransferDataEquality.exists_unif w
  obtain ⟨J, c, l, ⟨hB, m, hm⟩, heq⟩ := hO k w ϖ hϖ sp ν
  refine ⟨J, c, fun j => (l j).map Prod.snd, fun a ha => ?_, ?_, ?_, ?_⟩
  · rw [← heq a a ha ha]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [List.map_map, Function.comp_def, ite_self]
  · intro j h hh
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hh
    obtain ⟨-, h0, hd⟩ := (hm j).1 p hp
    have := ArtinGaloisProofs.HeckeCosetBounds.dpow_data w hϖ _ h0 _ hd
    exact ⟨this.1, this.2.1⟩
  · intro j
    refine le_trans (le_of_eq ?_) (hm j).2
    rw [List.map_map]
    refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    obtain ⟨-, h0, hd⟩ := (hm j).1 p hp
    exact (ArtinGaloisProofs.HeckeCosetBounds.dpow_data w hϖ _ h0 _ hd).2.2.1
  · have hL : (0 : ℝ) ≤ (locLen (LocalCorrespondence.lf w).q ν : ℝ) := Nat.cast_nonneg _
    have key : ∀ j, ((((l j).map Prod.snd).map fun h => (ArtinGalois.AutomorphicHeckeAnalysis.SatM.cosetCountInDoubleCoset w h : ℝ)).prod) ≤
        (locLen (LocalCorrespondence.lf w).q ν : ℝ) ^ ((2 * n + 1) * (2 * n + 1)) := by
      intro j
      rw [List.map_map]
      refine le_trans (ArtinGaloisProofs.HeckeCosetBounds.prod_pow_bd _ _ (fun p => ((LocalCorrespondence.lf w).q : ℝ) ^ (∑ i, m p.2 i)) _ fun p hp => ?_).2
        (pow_le_pow_left₀ (List.prod_nonneg fun x hx => ?_) (hm j).2 _)
      · obtain ⟨-, h0, hd⟩ := (hm j).1 p hp
        exact ⟨Nat.cast_nonneg _, (ArtinGaloisProofs.HeckeCosetBounds.dpow_data w hϖ _ h0 _ hd).2.2.2⟩
      · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
        exact zpow_nonneg (Nat.cast_nonneg _) _
    calc _ ≤ ∑ j, ‖c j‖ * (locLen (LocalCorrespondence.lf w).q ν : ℝ) ^ ((2 * n + 1) * (2 * n + 1)) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (key j) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hB (pow_nonneg hL _)
