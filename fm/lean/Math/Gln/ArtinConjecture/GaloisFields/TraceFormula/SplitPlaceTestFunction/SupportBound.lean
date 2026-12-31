import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitPlaceTestFunction.PlacesAbove
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain ArtinGalois.PW ArtinGalois.AutomorphicHeckeAnalysis.Sx
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitSupportComparison
variable {k : DworkFamily.St.Fld} [NumberField k] [IsCMField k]

theorem corner_core (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (n : ℕ) (v : (places k).V)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ) (r b : ℕ)
    (hC : CornerLoc (x := LocalCorrespondence.lf v.1) Φ r b) : CornerInv n g (fun s => Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val) v r b := by
  have hq' : Ideal.absNorm (conjOf v.1).asIdeal = (places k).q v := ArtinGaloisProofs.g1true.absNorm_conjOf v.1
  intro s u _ hu
  obtain ⟨hK1, hb1⟩ := hu v.1 (Finset.mem_insert_self _ _)
  obtain ⟨hK2, hb2⟩ := hu (conjOf v.1) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have c1 := congruent_one_of_placeCongruenceCondition (placeCongruenceCondition_of_valued_sub_one_le v.1 rfl (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 u) hK1 hb1)
  have c2 := congruent_one_of_placeCongruenceCondition (cg_bar g.c g.hc v.1 u _ b (placeCongruenceCondition_of_valued_sub_one_le (conjOf v.1) hq' (ArtinGalois.AutomorphicAnalyticInputs.cpt (conjOf v.1) u) hK2 hb2))
  set M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (RamanujanSelberg.Ad k) := Matrix.of fun a c =>
    if h : a.val < r ∧ c.val < r then u.val ⟨a, h.1⟩ ⟨c, h.2⟩ else if a = c then 1 else 0 with hMdef
  show Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (g.act s (ArtinGalois.SliceCentralCharacter.GlobalChoices.un M))).val = Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val
  by_cases hM : IsUnit M
  · have hu1 : ArtinGalois.SliceCentralCharacter.GlobalChoices.un M = hM.unit := by unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.un; rw [dif_pos hM]
    rw [hu1]
    have e1 : (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 hM.unit).val = ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed (x := LocalCorrespondence.lf v.1) (2 * n + 1) (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 u).val := by
      refine Matrix.ext fun i j => ?_
      show (M i j).2 v.1 = _
      unfold ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed
      rw [hMdef]
      simp only [Matrix.of_apply]
      split_ifs <;> rfl
    have e2 : (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (Matrix.GeneralLinearGroup.map g.c.toRingHom hM.unit)).val =
        ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed (x := LocalCorrespondence.lf v.1) (2 * n + 1)
          (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (Matrix.GeneralLinearGroup.map g.c.toRingHom u)).val := by
      refine Matrix.ext fun i j => ?_
      show (g.c (M i j)).2 v.1 = _
      unfold ArtinGalois.EllipticWhittakerLocal.upperLeftBlockEmbed
      rw [hMdef]
      simp only [Matrix.of_apply]
      split_ifs
      · rfl
      · rw [map_one]; rfl
      · rw [map_zero]; rfl
    have e : (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (g.act s hM.unit)).val = (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 hM.unit).val⁻¹ *
        (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val * (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 (Matrix.GeneralLinearGroup.map g.c.toRingHom hM.unit)).val := by
      rw [← cpt_inv_val, ← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul]; rfl
    rw [e, e1, e2]
    exact hC _ _ _ c1 c2
  · have hu1 : ArtinGalois.SliceCentralCharacter.GlobalChoices.un M = 1 := by unfold ArtinGalois.SliceCentralCharacter.GlobalChoices.un; rw [dif_neg hM]
    rw [hu1]
    congr 3
    show 1⁻¹ * s * Matrix.GeneralLinearGroup.map g.c.toRingHom 1 = s
    rw [map_one, inv_one, one_mul, mul_one]

theorem supp_core (g : ArtinGalois.SliceCentralCharacter.GlobalChoices k) (n : ℕ) (v : (places k).V) (hsp : conjOf v.1 ≠ v.1)
    (Φ : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (v.1.adicCompletion k) → ℂ) (C : ℝ) (e : ℕ)
    (hS : ∀ s, Φ s ≠ 0 → ∃ z : (v.1.adicCompletion k)ˣ, ∀ a b : Fin (2 * n + 1),
        ‖((z : v.1.adicCompletion k) • s) a b‖ ≤ ((LocalCorrespondence.lf v.1).q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) ∧
        ‖((z : v.1.adicCompletion k)⁻¹ • s⁻¹) a b‖ ≤ ((LocalCorrespondence.lf v.1).q : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)))
    (s : RamanujanSelberg.G k (2 * n + 1)) (hs : g.InAdelicSymmetricSpace s) (hne : Φ (ArtinGalois.AutomorphicAnalyticInputs.cpt v.1 s).val ≠ 0) :
    ∃ z : (RamanujanSelberg.Ad k)ˣ, z.val * g.c z.val = 1 ∧
        (∀ w ∉ above v, z.val.2 w = 1) ∧ z.val.1 = 1 ∧ ∀ w ∈ above v, ∀ a b : Fin (2 * n + 1),
          ‖(ArtinGalois.AutomorphicAnalyticInputs.cpt w (RamanujanSelberg.blockScalarDiagonal (2 * n + 1) z * s)).val a b‖ ≤
            (((places k).q v : ℕ) : ℝ) ^ (C + (e : ℝ) * ((b.val : ℝ) - a.val)) := by
  obtain ⟨z0, h⟩ := hS _ hne
  obtain ⟨z, hz1, hz2, hz3, hz4, hz5⟩ := supp g v.1 hsp s hs z0
  refine ⟨z, hz1, fun w hw => hz2 w (not_above hw).1 (not_above hw).2, hz3, fun w hw i j => ?_⟩
  rcases mem_above hw with rfl | rfl
  · rw [hz4]; exact (h i j).1
  · rw [hz5]; exact (h i j).2
end ArtinGaloisProofs.SplitSupportComparison
