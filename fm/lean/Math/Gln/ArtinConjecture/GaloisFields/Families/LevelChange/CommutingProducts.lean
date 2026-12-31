import Gln.ArtinConjecture.GaloisFields.Families.LevelChange.UOperatorEquivariance
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelInclusion
open ArtinGalois.Fam ArtinGaloisProofs.PositiveMonoidSymmetry ArtinGaloisProofs.OperatorSupportExpansion

variable {B : Base} {D : Datum B} {c : Coef B} {W0 : BasicWeightData D} {n : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {cc : ℕ}

theorem U_comm (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {w : RamanujanSelberg.Pl D.K} (hP : D.LiesAbovePlaceSet₂ D.P w)
    {π : w.adicCompletion D.K} {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc} {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (h : IsUpOperator D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ)
    (h' : IsUpOperator D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w π (normalizedActionOnCoefficients D c W0 n 𝔞 w π) ψ') :
    ψ ≫ incl hop hop' = incl hop hop' ≫ ψ' := by
  have ht := isLocAt_diagonal_loc w (ArtinGaloisProofs.UOperatorCommutation.zd w π) (ArtinGaloisProofs.UOperatorCommutation.zd_ne (ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne h.1))
  obtain ⟨Rs, hR, hR', hRt⟩ := reps_on (n := n) hop.2.1 hP h.1 ht
  exact doubleCosetOp_comm₂ hop hop' hR hR' hRt (h.2 _ ht) (h'.2 _ ht)

theorem T_comm (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) (k : ℕ) {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc}
    {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (h : IsTop D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w k ψ)
    (h' : IsTop D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w k ψ') :
    ψ ≫ incl hop hop' = incl hop hop' ≫ ψ' := by
  obtain ⟨π, hπ⟩ := ArtinGaloisProofs.DoubleCosetLeftReps.exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < k then π else 1) ≠ 0 := fun j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  have ht := isLocAt_diagonal_loc w _ he
  obtain ⟨Rs, hR, hR', hRt⟩ := reps_off (n := n) hop.2.1 (notP_of_G hw) ht.2
  exact doubleCosetOp_comm₂ hop hop' hR hR' hRt (h π hπ _ ht) (h' π hπ _ ht)

theorem K_comm (hop : OpHyp D c W0 n 𝔞 cc) (hop' : OpHyp D c W0 n 𝔞 (cc + 1)) {w : RamanujanSelberg.Pl D.K}
    (hw : D.LiesAbovePlaceSet₂ (D.AuxiliaryPlaceSet₂ n) w) (k : ℕ) {ψ : CoefficientModuleCochains W0 n 𝔞 cc ⟶ CoefficientModuleCochains W0 n 𝔞 cc}
    {ψ' : CoefficientModuleCochains W0 n 𝔞 (cc + 1) ⟶ CoefficientModuleCochains W0 n 𝔞 (cc + 1)}
    (h : IsPosK D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) w k (positiveMonoidAction D c W0 n 𝔞) ψ)
    (h' : IsPosK D (LevelSubgroup D n (cc + 1)) (coefficientModuleRep D c W0 n 𝔞 (cc + 1)) w k (positiveMonoidAction D c W0 n 𝔞) ψ') :
    ψ ≫ incl hop hop' = incl hop hop' ≫ ψ' := by
  have hnP := notP_of_R hw
  obtain ⟨v, hv, hov⟩ := hw
  unfold Datum.AuxiliaryPlaceSet₂ at hv
  split_ifs at hv with hn
  · exact absurd hv (Set.notMem_empty v)
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨e, he⟩ := (ArtinGalois.Fam.eUnif_holds B D j n w hov).1
  have hu0 : D.unif j n ≠ 0 := fun h0 => by
    have := D.hunif j n
    rw [h0, map_zero] at this
    exact WithZero.exp_ne_zero this.symm
  have heu : e (D.unif j n) ≠ 0 := fun h0 => hu0 (e.injective (h0.trans (map_zero e).symm))
  have hd : ∀ j' : Fin D.N, (if j'.val < k then (if Str D w then e (D.unif j n) else (e (D.unif j n))⁻¹) else 1) ≠ 0 :=
    fun j' => by
      split_ifs
      · exact heu
      · exact inv_ne_zero heu
      · exact one_ne_zero
  have ht := isLocAt_diagonal_loc w _ hd
  obtain ⟨Rs, hR, hR', -⟩ := reps_off (n := n) hop.2.1 hnP ht.2
  exact doubleCoset_comp_incl hop hop' hR hR' (h n j hov e he _ ht) (h' n j hov e he _ ht)

section fold
variable {C : Type*} [Category C] {α : Type*}

lemma fold_comm {X : C} (ψ : α → (X ⟶ X)) (Y : X ⟶ X) (l : List α) (h : ∀ a ∈ l, Y ≫ ψ a = ψ a ≫ Y) :
    Y ≫ l.foldr (fun w g => ψ w ≫ g) (𝟙 X) = l.foldr (fun w g => ψ w ≫ g) (𝟙 X) ≫ Y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [← Category.assoc, h a List.mem_cons_self, Category.assoc,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), Category.assoc]

lemma fold_incl {X Y : C} (ψ : α → (X ⟶ X)) (ψ' : α → (Y ⟶ Y)) (ι : X ⟶ Y)
    (h : ∀ a, ψ a ≫ ι = ι ≫ ψ' a) (l : List α) :
    l.foldr (fun w g => ψ w ≫ g) (𝟙 X) ≫ ι = ι ≫ l.foldr (fun w g => ψ' w ≫ g) (𝟙 Y) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons]
    rw [Category.assoc, ih, ← Category.assoc, h a, Category.assoc]

lemma fold_last {X : C} (ψ : α → (X ⟶ X)) (hc : ∀ a b, ψ a ≫ ψ b = ψ b ≫ ψ a) (l : List α) (a : α)
    (ha : a ∈ l) : ∃ G : X ⟶ X, l.foldr (fun w g => ψ w ≫ g) (𝟙 X) = G ≫ ψ a := by
  induction l with
  | nil => exact absurd ha List.not_mem_nil
  | cons b l ih =>
    simp only [List.foldr_cons]
    by_cases hab : a = b
    · subst hab
      exact ⟨_, fold_comm ψ (ψ a) l (fun c _ => hc a c)⟩
    · obtain ⟨G, hG⟩ := ih (List.mem_of_ne_of_mem hab ha)
      exact ⟨ψ b ≫ G, by rw [hG, Category.assoc]⟩

end fold

end ArtinGaloisProofs.LevelInclusion
