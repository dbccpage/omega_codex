import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenSubgroups.SurfaceNormalForm.Moves

namespace AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm

section
variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G]

def pairMoveRelated (l l' : List (G × G)) : Prop := ∃ M : pairListMove, M.f l = l'

lemma pairMoveRelated_refl (l : List (G × G)) : pairMoveRelated l l := ⟨identityPairMove, rfl⟩

lemma pairMoveRelated_trans {l l' l'' : List (G × G)} (h : pairMoveRelated l l') (h' : pairMoveRelated l' l'') : pairMoveRelated l l'' := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨N, hN⟩ := h'
  exact ⟨compPairMove M N, show N.f (M.f l) = l'' by rw [hM, hN]⟩

lemma pairMoveRelated_cons (x : G × G) {l l' : List (G × G)} (h : pairMoveRelated l l') : pairMoveRelated (x :: l) (x :: l') := by
  obtain ⟨M, hM⟩ := h
  exact ⟨tailPairMove M, show mapPairListTail M.f (x :: l) = x :: l' by simp [mapPairListTail, hM]⟩

lemma pairMoveRelated_snd_mul_fst_zpow (k : ℤ) (x : G × G) (l : List (G × G)) :
    pairMoveRelated (x :: l) ((x.1, x.2 * x.1 ^ k) :: l) := ⟨mulFstZpowMove k, rfl⟩

lemma pairMoveRelated_fst_mul_snd_zpow (k : ℤ) (x : G × G) (l : List (G × G)) :
    pairMoveRelated (x :: l) ((x.1 * x.2 ^ k, x.2) :: l) := ⟨mulSndZpowMove k, rfl⟩

lemma moveRel_swap (x y : G × G) (l : List (G × G)) :
    pairMoveRelated (x :: y :: l) ((pairCommutator x * y.1 * (pairCommutator x)⁻¹, pairCommutator x * y.2 * (pairCommutator x)⁻¹) :: x :: l) :=
  ⟨swapPairMove, rfl⟩

lemma moveRel_mixingMove (x y : G × G) (l : List (G × G)) :
    pairMoveRelated (x :: y :: l) ((x.1, mixingElement x y * x.2) ::
      (mixingElement x y * y.1 * (mixingElement x y)⁻¹, y.2 * (mixingElement x y)⁻¹) :: l) := ⟨mixPairMove, rfl⟩

def zmodCharacterValue (ch : G →* Multiplicative (ZMod p)) (x : G) : ZMod p := Multiplicative.toAdd (ch x)

variable (ch : G →* Multiplicative (ZMod p))

@[simp] lemma zmodCharacterValue_mul (x y : G) : zmodCharacterValue ch (x * y) = zmodCharacterValue ch x + zmodCharacterValue ch y := by
  simp [zmodCharacterValue]

@[simp] lemma zmodCharacterValue_inv (x : G) : zmodCharacterValue ch x⁻¹ = - zmodCharacterValue ch x := by
  simp [zmodCharacterValue]

@[simp] lemma zmodCharacterValue_zpow (x : G) (k : ℤ) : zmodCharacterValue ch (x ^ k) = (k : ZMod p) * zmodCharacterValue ch x := by
  simp [zmodCharacterValue, zsmul_eq_mul]

@[simp] lemma zmodCharacterValue_conj (x y : G) : zmodCharacterValue ch (x * y * x⁻¹) = zmodCharacterValue ch y := by
  simp only [zmodCharacterValue_mul, zmodCharacterValue_inv]; ring

lemma zmod_intCast_natCast_val (z : ZMod p) : (((z.val : ℕ) : ℤ) : ZMod p) = z := by simp

lemma exists_pairMoveRelated_value_one_zero (x : G × G) (l : List (G × G)) (hx : ¬ (zmodCharacterValue ch x.1 = 0 ∧ zmodCharacterValue ch x.2 = 0)) :
    ∃ y : G × G, pairMoveRelated (x :: l) (y :: l) ∧ zmodCharacterValue ch y.1 = 1 ∧ zmodCharacterValue ch y.2 = 0 := by
  obtain ⟨x1, h1, hx1⟩ : ∃ x1 : G × G, pairMoveRelated (x :: l) (x1 :: l) ∧ zmodCharacterValue ch x1.2 ≠ 0 := by
    by_cases h : zmodCharacterValue ch x.2 = 0
    · refine ⟨(x.1, x.2 * x.1 ^ (1 : ℤ)), pairMoveRelated_snd_mul_fst_zpow 1 x l, ?_⟩
      have : zmodCharacterValue ch x.1 ≠ 0 := fun h' => hx ⟨h', h⟩
      simpa [h] using this
    · exact ⟨x, pairMoveRelated_refl _, h⟩
  have h2 := pairMoveRelated_fst_mul_snd_zpow (((1 - zmodCharacterValue ch x1.1) / zmodCharacterValue ch x1.2).val : ℤ) x1 l
  have e2 : zmodCharacterValue ch (x1.1 * x1.2 ^ ((((1 - zmodCharacterValue ch x1.1) / zmodCharacterValue ch x1.2).val : ℕ) : ℤ)) = 1 := by
    rw [zmodCharacterValue_mul, zmodCharacterValue_zpow, zmod_intCast_natCast_val, div_mul_cancel₀ _ hx1]; ring
  have h3 := pairMoveRelated_snd_mul_fst_zpow (((- zmodCharacterValue ch x1.2).val : ℕ) : ℤ)
    (x1.1 * x1.2 ^ ((((1 - zmodCharacterValue ch x1.1) / zmodCharacterValue ch x1.2).val : ℕ) : ℤ), x1.2) l
  refine ⟨_, pairMoveRelated_trans h1 (pairMoveRelated_trans h2 h3), e2, ?_⟩
  simp only [zmodCharacterValue_mul, zmodCharacterValue_zpow, zmod_intCast_natCast_val, e2]; ring

lemma exists_pairMoveRelated_value_zero_neg_one (x : G × G) (l : List (G × G)) (h1 : zmodCharacterValue ch x.1 = 1) (h2 : zmodCharacterValue ch x.2 = 0) :
    ∃ y : G × G, pairMoveRelated (x :: l) (y :: l) ∧ zmodCharacterValue ch y.1 = 0 ∧ zmodCharacterValue ch y.2 = -1 := by
  have r1 := pairMoveRelated_snd_mul_fst_zpow (-1) x l
  have r2 := pairMoveRelated_fst_mul_snd_zpow 1 (x.1, x.2 * x.1 ^ (-1 : ℤ)) l
  refine ⟨_, pairMoveRelated_trans r1 r2, ?_, ?_⟩
  · simp [h1, h2]
  · simp [h1, h2]

end

end AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.SurfaceNormalForm
