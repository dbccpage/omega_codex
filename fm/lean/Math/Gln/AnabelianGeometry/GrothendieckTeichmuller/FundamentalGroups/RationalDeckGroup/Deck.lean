import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalDeckGroup.Defs
noncomputable section
open Classical Matrix UpperHalfPlane MatrixGroups
namespace PadicSections.GrothendieckTeichmullerTheory.R

private theorem continuous_modular_smul (g : SL(2, ℤ)) : Continuous fun τ : ℍ => g • τ := by
  have h := continuous_const_smul (T := ℍ) (SpecialLinearGroup.toGL ((SpecialLinearGroup.map (Int.castRingHom ℝ)) g))
  exact h

private theorem lattice_vecMul_int (n : ℤ) (u : V) (M : Matrix (Fin 2) (Fin 2) ℤ) (h : Lat n u) :
    Lat n (u ᵥ* M.map (Int.cast : ℤ → ℝ)) := by
  choose m hm using h
  intro k
  refine ⟨∑ j, m j * M j k, ?_⟩
  simp only [vecMul, dotProduct, Fin.sum_univ_two, hm, Matrix.map_apply]
  push_cast
  ring

private theorem lattice_of_lattice_rm (n : ℤ) (u : V) (g : SL(2, ℤ)) (h : Lat n (rm u g)) : Lat n u := by
  have h2 := lattice_vecMul_int n _ ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) h
  have e : rm u g ᵥ* (((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)) = u := by
    have e1 : (g : Matrix (Fin 2) (Fin 2) ℤ) * ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
      exact congrArg Subtype.val (mul_inv_cancel g)
    have hm : (g : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) *
        ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
      have := Matrix.map_mul (L := (g : Matrix (Fin 2) (Fin 2) ℤ))
        (M := ((g⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) (f := Int.castRingHom ℝ)
      rw [e1, Matrix.map_one _ (map_zero _) (map_one _)] at this
      exact this.symm
    unfold rm
    rw [vecMul_vecMul, hm, vecMul_one]
  rwa [e] at h2

private theorem RaDeck_key (n : ℤ) (u c : V) (s : ℤˣ) (g : SL(2, ℤ)) (hc : Lat n c)
    (h : Lat n (((s : ℤ) : ℝ) • rm u g + c)) : Lat n u := by
  apply lattice_of_lattice_rm n u g
  choose m hm using h
  choose a ha using hc
  intro k
  refine ⟨(s : ℤ) * (m k - a k), ?_⟩
  have hk := hm k
  have hs : ((s : ℤ) : ℝ) * ((s : ℤ) : ℝ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hk
  have : rm u g k = ((s : ℤ) : ℝ) * (((s : ℤ) : ℝ) * rm u g k) := by rw [← mul_assoc, hs, one_mul]
  rw [this, show ((s : ℤ) : ℝ) * rm u g k = ((n * m k : ℤ) : ℝ) - c k by linarith, ha k]
  push_cast
  ring

private theorem lattice_sub_and_add (n : ℤ) (c d : V) (hc : Lat n c) (hd : Lat n d) : Lat n (c - d) ∧ Lat n (c + d) := by
  choose a ha using hc
  choose b hb using hd
  refine ⟨fun k => ⟨a k - b k, ?_⟩, fun k => ⟨a k + b k, ?_⟩⟩ <;>
    simp only [Pi.sub_apply, Pi.add_apply, ha, hb] <;> push_cast <;> ring

private theorem not_lattice_two_affine_pair (g : SL(2, ℤ)) (v w c d : V) (a b : ℤˣ) (hc : Lat 2 c) (hd : Lat 2 d)
    (hvw : ¬ Lat 2 (v - w) ∧ ¬ Lat 2 (v + w)) :
    ¬ Lat 2 ((((a : ℤ) : ℝ) • rm v g + c) - (((b : ℤ) : ℝ) • rm w g + d)) ∧
      ¬ Lat 2 ((((a : ℤ) : ℝ) • rm v g + c) + (((b : ℤ) : ℝ) • rm w g + d)) := by
  obtain ⟨h1, h2⟩ := lattice_sub_and_add 2 c d hc hd
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hvw.1 (RaDeck_key 2 (v - w) (c - d) (1) g h1 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.2 (RaDeck_key 2 (v + w) (c + d) (1) g h2 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.2 (RaDeck_key 2 (v + w) (c - d) (1) g h1 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.1 (RaDeck_key 2 (v - w) (c + d) (1) g h2 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.2 (RaDeck_key 2 (v + w) (c - d) (-1) g h1 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.1 (RaDeck_key 2 (v - w) (c + d) (-1) g h2 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.1 (RaDeck_key 2 (v - w) (c - d) (-1) g h1 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))
  · exact hvw.2 (RaDeck_key 2 (v + w) (c + d) (-1) g h2 (by convert h using 1; ext k; simp [rm, vecMul, dotProduct, Fin.sum_univ_two]; ring))

private theorem admissible_deck_action {K : Type} (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) (z : X K) :
    IsAdmissibleTuple (fun i => ((s i : ℤ) : ℝ) • rm (z.1.2 i) g + fun k => ((2 * t i k : ℤ) : ℝ)) := by
  have hc : ∀ i, Lat 2 (fun k => ((2 * t i k : ℤ) : ℝ)) := fun i k => ⟨t i k, rfl⟩
  have hc1 : ∀ i, Lat 1 (fun k => ((2 * t i k : ℤ) : ℝ)) := fun i k => ⟨2 * t i k, by simp⟩
  refine ⟨fun i h => z.2.1 i (RaDeck_key 1 _ _ (s i) g (hc1 i) h), fun i j hij => ?_⟩
  exact not_lattice_two_affine_pair g _ _ _ _ (s i) (s j) (hc i) (hc j) (z.2.2 i j hij)

private def DeckTransformation {K : Type} (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) (z : X K) : X K :=
  ⟨(g⁻¹ • z.1.1, fun i => ((s i : ℤ) : ℝ) • rm (z.1.2 i) g + fun k => ((2 * t i k : ℤ) : ℝ)),
    admissible_deck_action g s t z⟩

private theorem continuous_deckTransformation {K : Type} (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) :
    Continuous (DeckTransformation g s t) := by
  apply Continuous.subtype_mk
  refine Continuous.prodMk ((continuous_modular_smul g⁻¹).comp (continuous_fst.comp continuous_subtype_val)) ?_
  refine continuous_pi fun i => ?_
  simp only [rm]
  fun_prop

theorem exists_deckMap_of_gammaTwo (K : Type) (g : SL(2, ℤ)) (s : K → ℤˣ) (t : K → Fin 2 → ℤ) (hg : G2 g) :
    ∃ h : C(X K, X K), ∀ z, IsDeckRelated z (h z) g s t :=
  ⟨⟨DeckTransformation g s t, continuous_deckTransformation g s t⟩, fun z => ⟨hg, (smul_inv_smul g z.1.1).symm, fun _ => rfl⟩⟩

end PadicSections.GrothendieckTeichmullerTheory.R
