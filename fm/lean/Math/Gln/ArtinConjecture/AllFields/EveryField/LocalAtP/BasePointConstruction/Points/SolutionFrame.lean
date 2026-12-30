import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BasePointConstruction.Induction.FirstDefs
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem dmul_disc_apply {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (y z : Mat n R) (i k : Fin (n + 1)) :
    scaledMul (disc n) t (fun _ => 0) y z i k = if i = k then y i i * z i i else y i i * z i k + y i k * z k k := by
  simp only [scaledMul, disc, Matrix.of_apply, Finset.univ_unique, Finset.prod_singleton]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i]
    · simp
    · intro m _ hm; simp [hm, Ne.symm hm]
    · simp
  · rw [Fintype.sum_eq_add i k h]
    · simp [h]
    · rintro m ⟨hi, hk⟩; simp [hk, Ne.symm hi]

theorem mem_inf_subgroups (g : D.K.G) : (g : 𝔾 p) ∈ D.F ⊓ D.E.E := D.K_le_k (by simp [Fld.G] at g ⊢)

theorem isCont_zero {R T : Type} [CommRing R] [TopologicalSpace T] : IsCont R fun _ : T => (0 : R) :=
  ⟨⊥, Submodule.fg_bot, fun _ => by simp, fun _ _ => Filter.Eventually.of_forall fun _ => by simp⟩

theorem mkPt_loc {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (t : Fin n → R) (one : ∀ x, χ x 1 = 1)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (contD : ∀ (v : WildPrime D.K) x, IsCont R fun g : Dec v.1 => χ x g.1.1)
    (tors : ∀ (v : WildPrime D.K) (g : Dec v.1) x, ↑g ∈ Tors v.1 → χ x g.1.1 = 1)
    (link : ∀ v, carry D v ∈ D.F → ∀ (g : Dec v.1) (h : Dec (base D v).1), g.1.1 * carry D v = carry D v * h.1.1 →
      ((mkPt D χ E η z t).c v g).y = star D (disc n) t (fun _ => 0) (carry D v) ((mkPt D χ E η z t).c _ h).y ∧
      (mkPt D χ E η z t).δ v g = (mkPt D χ E η z t).δ _ (if up v.1 then h else h⁻¹)) :
    IsPlainLocalData (disc n) D.F R (mkPt D χ E η z t).toLoc (mkPt D χ E η z t).l where
  δ_mul v g h i := mul i _ (mem_inf_subgroups g.1) _ (mem_inf_subgroups h.1)
  δ_cont v i := contD v i
  δ_tors v g i hg := tors v g i hg
  c_e v g := rfl
  c_one v := by ext i k; simp [mkPt, Matrix.diagonal_apply, one]
  c_mul v g h := by
    ext i k
    by_cases hik : i = k
    · subst hik; simp [mkPt, dmul_disc_apply, mul i _ (mem_inf_subgroups g.1) _ (mem_inf_subgroups h.1)]
    · simp [mkPt, dmul_disc_apply, Matrix.diagonal_apply, hik]
  c_cont v i k := by
    by_cases h : i = k
    · subst h; simpa [mkPt] using contD v i
    · simpa [mkPt, Matrix.diagonal_apply, h] using (isCont_zero (R := R) (T := Dec v.1))
  link v hv g h e := link v hv g h e

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem complexConjugation_mem_F : complexConjugation p ∈ D.F := by simpa using D.real 1
theorem complexConjugation_notMem_E : complexConjugation p ∉ D.E.E := fun h => (by simpa using D.complex_k 1 : complexConjugation p ∉ D.k) ⟨complexConjugation_mem_F, h⟩

theorem rE_one {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0) : rE χ E 1 = 1 := by
  ext x y
  by_cases h : x = y
  · subst h; simp [rE, one]
  · simp [rE, h, e1, Matrix.one_apply]

theorem mkR_eq_one_of_notMem_or_eq {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0) :
    ∀ g, g ∉ D.F ∨ g = 1 ∨ g = complexConjugation p → mkR D χ E g = 1 := by
  rintro g (h | rfl | rfl)
  · simp [mkR, h]
  · simp [mkR, rE_one χ E one e1, D.F.one_mem, D.E.E.one_mem]
  · simp [mkR, complexConjugation_mem_F, complexConjugation_notMem_E, rE_one χ E one e1]

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem mul_mem_E_iff {a b : 𝔾 p} : a * b ∈ D.E.E ↔ (a ∈ D.E.E ↔ b ∈ D.E.E) := Subgroup.mul_mem_iff_of_index_two D.E.index_eq

theorem c_inv' : (complexConjugation p)⁻¹ = complexConjugation p := inv_eq_of_mul_eq_one_left complexConjugation_sq₂

theorem k_conj {g : 𝔾 p} (m : g ∈ D.F ⊓ D.E.E) : complexConjugation p * g * (complexConjugation p)⁻¹ ∈ D.F ⊓ D.E.E :=
  ⟨D.F.mul_mem (D.F.mul_mem complexConjugation_mem_F m.1) (D.F.inv_mem complexConjugation_mem_F), mul_mem_E_iff.2 (by have m2 : g ∈ D.E.E := m.2; simp [mul_mem_E_iff, complexConjugation_notMem_E, m2])⟩

theorem rE_mul {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (t : Fin n → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1)
    (coc : ∀ x y, x < y → ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, E x y (g * h) = χ x g * E x y h + E x y g * χ y h)
    {g h : 𝔾 p} (mg : g ∈ D.F ⊓ D.E.E) (mh : h ∈ D.F ⊓ D.E.E) :
    rE χ E (g * h) = scaledMul (disc n) t (fun _ => 0) (rE χ E g) (rE χ E h) := by
  ext x y
  rw [dmul_disc_apply]
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · simp only [rE, Matrix.of_apply, hxy.ne, hxy, if_true, if_false]
    rw [coc x y hxy g mg h mh]
  · simp [rE, mul x g mg h mh]
  · have e : complexConjugation p * (g * h) * (complexConjugation p)⁻¹ = (complexConjugation p * g * (complexConjugation p)⁻¹) * (complexConjugation p * h * (complexConjugation p)⁻¹) := by group
    have ag := anti y g mg
    have ah := anti x h mh
    simp only [rE, Matrix.of_apply, hxy.ne', not_lt.2 hxy.le, if_true, if_false]
    rw [e, coc y x hxy _ (k_conj mg) _ (k_conj mh), mul x g mg h mh, mul y g mg h mh]
    linear_combination (-(E y x (complexConjugation p * h * (complexConjugation p)⁻¹) * χ x g * χ x h * χ y h)) * ag +
      (-(E y x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g * χ y g * χ y h)) * ah

theorem c_c_conj (h : 𝔾 p) : complexConjugation p * (complexConjugation p * h * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹ = h := by
  have hc : complexConjugation p * complexConjugation p = 1 := complexConjugation_sq₂
  calc complexConjugation p * (complexConjugation p * h * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹ = (complexConjugation p * complexConjugation p) * h * ((complexConjugation p)⁻¹ * (complexConjugation p)⁻¹) := by group
    _ = h := by rw [hc, ← mul_inv_rev, hc]; simp

theorem dmul_transpose_rE_conj_eq_one {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (t : Fin n → R)
    (anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1)
    {h : 𝔾 p} (mh : h ∈ D.F ⊓ D.E.E) :
    scaledMul (disc n) t (fun _ => 0) (rE χ E h)ᵀ (rE χ E (complexConjugation p * h * (complexConjugation p)⁻¹)) = 1 := by
  ext i k
  rw [dmul_disc_apply]
  rcases lt_trichotomy i k with hik | rfl | hik
  · simp only [rE, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, hik.ne, hik.ne', hik, not_lt.2 hik.le,
      if_true, if_false]
    linear_combination (-(E i k (complexConjugation p * h * (complexConjugation p)⁻¹) * χ i h)) * (anti k h mh)
  · simp only [rE, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, if_true]
    linear_combination anti i h mh
  · simp only [rE, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, hik.ne, hik.ne', hik, not_lt.2 hik.le,
      if_true, if_false, c_c_conj]
    linear_combination (-(E k i h * χ k (complexConjugation p * h * (complexConjugation p)⁻¹))) * (anti i h mh)

theorem star_eq {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) {g : 𝔾 p} (hg : g ∉ D.E.E) (y w : Mat n R)
    (hw : scaledMul (disc n) t (fun _ => 0) yᵀ w = 1) (hu : ∀ i, IsUnit (y i i)) :
    star D (disc n) t (fun _ => 0) g y = w := by
  unfold LocalAtP.star
  rw [if_neg hg]
  have hz := Classical.epsilon_spec (p := fun z => scaledMul (disc n) t (fun _ => 0) yᵀ z = 1) ⟨w, hw⟩
  set z := Classical.epsilon fun z => scaledMul (disc n) t (fun _ => 0) yᵀ z = 1
  have hz' := fun i k => congrFun (congrFun hz i) k
  have hw' := fun i k => congrFun (congrFun hw i) k
  have dg : ∀ i, z i i = w i i := fun i => (hu i).mul_left_cancel (by
    have a := hz' i i; have b := hw' i i
    simp only [dmul_disc_apply, if_true, Matrix.transpose_apply, Matrix.one_apply] at a b
    rw [a, b])
  ext i k
  by_cases h : i = k
  · subst h; exact dg i
  · refine (hu i).mul_left_cancel ?_
    have a := hz' i k; have b := hw' i k
    simp only [dmul_disc_apply, h, if_false, Matrix.transpose_apply, Matrix.one_apply] at a b
    rw [dg k] at a
    linear_combination a - b

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem mul_complexConjugation_inv_mem_inf {h : 𝔾 p} (hh : h ∈ D.F) (hE : h ∉ D.E.E) : h * (complexConjugation p)⁻¹ ∈ D.F ⊓ D.E.E :=
  ⟨D.F.mul_mem hh (D.F.inv_mem complexConjugation_mem_F), mul_mem_E_iff.2 (by simp [hE, complexConjugation_notMem_E])⟩

theorem mkR_mul {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (t : Fin n → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1)
    (coc : ∀ x y, x < y → ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, E x y (g * h) = χ x g * E x y h + E x y g * χ y h) :
    ∀ g ∈ D.F, ∀ h ∈ D.F, mkR D χ E (g * h) =
      scaledMul (disc n) t (fun _ => 0) (mkR D χ E g) (star D (disc n) t (fun _ => 0) g (mkR D χ E h)) := by
  intro g hg h hh
  have units : ∀ {h : 𝔾 p}, h ∈ D.F ⊓ D.E.E → ∀ i, IsUnit (rE χ E h i i) := fun {h} mh i =>
    IsUnit.of_mul_eq_one (χ i (complexConjugation p * h * (complexConjugation p)⁻¹)) (by simp only [rE, Matrix.of_apply, if_true]; rw [mul_comm]; exact anti i h mh)
  have ghF : g * h ∈ D.F := D.F.mul_mem hg hh
  by_cases gE : g ∈ D.E.E <;> by_cases hE : h ∈ D.E.E
  · have ghE : g * h ∈ D.E.E := mul_mem_E_iff.2 (iff_of_true gE hE)
    simp only [mkR, hg, hh, ghF, gE, hE, ghE, if_true, LocalAtP.star]
    exact rE_mul χ E t one e1 mul anti coc ⟨hg, gE⟩ ⟨hh, hE⟩
  · have ghE : g * h ∉ D.E.E := by rw [mul_mem_E_iff]; simp [gE, hE]
    simp only [mkR, hg, hh, ghF, gE, hE, ghE, if_true, if_false, LocalAtP.star]
    rw [mul_assoc]
    exact rE_mul χ E t one e1 mul anti coc ⟨hg, gE⟩ (mul_complexConjugation_inv_mem_inf hh hE)
  · have ghE : g * h ∉ D.E.E := by rw [mul_mem_E_iff]; simp [gE, hE]
    simp only [mkR, hg, hh, ghF, gE, hE, ghE, if_true, if_false]
    rw [star_eq t gE _ _ (dmul_transpose_rE_conj_eq_one χ E t anti ⟨hh, hE⟩) (units ⟨hh, hE⟩)]
    have e : g * h * (complexConjugation p)⁻¹ = g * (complexConjugation p)⁻¹ * (complexConjugation p * h * (complexConjugation p)⁻¹) := by group
    rw [e]
    exact rE_mul χ E t one e1 mul anti coc (mul_complexConjugation_inv_mem_inf hg gE) (k_conj ⟨hh, hE⟩)
  · have ghE : g * h ∈ D.E.E := by rw [mul_mem_E_iff]; simp [gE, hE]
    simp only [mkR, hg, hh, ghF, gE, hE, ghE, if_true, if_false]
    rw [star_eq t gE _ _ (dmul_transpose_rE_conj_eq_one χ E t anti (mul_complexConjugation_inv_mem_inf hh hE)) (units (mul_complexConjugation_inv_mem_inf hh hE))]
    have e : g * (complexConjugation p)⁻¹ * (complexConjugation p * (h * (complexConjugation p)⁻¹) * (complexConjugation p)⁻¹) = g * h * ((complexConjugation p)⁻¹ * (complexConjugation p)⁻¹) := by group
    rw [← mul_inv_rev, complexConjugation_sq₂, inv_one, mul_one] at e
    rw [← e]
    exact rE_mul χ E t one e1 mul anti coc (mul_complexConjugation_inv_mem_inf hg gE) (k_conj (mul_complexConjugation_inv_mem_inf hh hE))

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem chi_conj {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R) (one : ∀ x, χ x 1 = 1)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    {a g h : 𝔾 p} (ma : a ∈ D.F ⊓ D.E.E) (mg : g ∈ D.F ⊓ D.E.E) (mh : h ∈ D.F ⊓ D.E.E) (e : g * a = a * h) (i) :
    χ i g = χ i h := by
  have ua : IsUnit (χ i a) := IsUnit.of_mul_eq_one (χ i a⁻¹) (by rw [← mul i _ ma _ (inv_mem ma), mul_inv_cancel, one])
  have := congrArg (χ i) e
  rw [mul i _ mg _ ma, mul i _ ma _ mh, mul_comm] at this
  exact ua.mul_left_cancel this

theorem mkPt_link {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (t : Fin n → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1)
    (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R) :
    ∀ v, carry D v ∈ D.F → ∀ (g : Dec v.1) (h : Dec (base D v).1), g.1.1 * carry D v = carry D v * h.1.1 →
      ((mkPt D χ E η z t).c v g).y = star D (disc n) t (fun _ => 0) (carry D v) ((mkPt D χ E η z t).c _ h).y ∧
      (mkPt D χ E η z t).δ v g = (mkPt D χ E η z t).δ _ (if up v.1 then h else h⁻¹) := by
  intro v hv g h e
  have mg := mem_inf_subgroups g.1
  have mh := mem_inf_subgroups h.1
  by_cases cE : carry D v ∈ D.E.E
  · have up' : up v.1 = true := (Lo.carry_E v).1 cE
    have eq := chi_conj χ one mul ⟨hv, cE⟩ mg mh e
    refine ⟨?_, ?_⟩
    · simp only [mkPt, LocalAtP.star, cE, if_true]; ext a b; simp [Matrix.diagonal_apply, eq]
    · funext i; simp only [mkPt, up', if_true]; exact eq i
  · have up' : up v.1 = false := by simpa using (Lo.carry_E v).not.1 cE
    have mk := mul_complexConjugation_inv_mem_inf hv cE
    have e2 : g.1.1 * (carry D v * (complexConjugation p)⁻¹) = (carry D v * (complexConjugation p)⁻¹) * (complexConjugation p * h.1.1 * (complexConjugation p)⁻¹) := by
      calc g.1.1 * (carry D v * (complexConjugation p)⁻¹) = (g.1.1 * carry D v) * (complexConjugation p)⁻¹ := by group
        _ = (carry D v * h.1.1) * (complexConjugation p)⁻¹ := by rw [e]
        _ = _ := by group
    have eq := chi_conj χ one mul mk mg (k_conj mh) e2
    have inv : ∀ i, χ i g.1.1 * χ i h.1.1 = 1 := fun i => by rw [eq i]; exact anti i _ mh
    have hinv : ∀ i, χ i g.1.1 = χ i (h.1.1)⁻¹ := fun i => by
      have uh : IsUnit (χ i h.1.1) := IsUnit.of_mul_eq_one (χ i g.1.1) (by rw [mul_comm]; exact inv i)
      refine uh.mul_right_cancel ?_
      rw [inv i, ← mul i _ (inv_mem mh) _ mh, inv_mul_cancel, one]
    refine ⟨?_, ?_⟩
    · simp only [mkPt]
      refine (star_eq t cE _ _ ?_ ?_).symm
      · ext a b
        by_cases hab : a = b
        · subst hab; simp [dmul_disc_apply, mul_comm, inv]
        · simp [dmul_disc_apply, Matrix.diagonal_apply, hab, Matrix.one_apply]
      · intro i; simpa using IsUnit.of_mul_eq_one (χ i g.1.1) (by rw [mul_comm]; exact inv i)
    · funext i; simp only [mkPt, up', Bool.false_eq_true, if_false]; exact hinv i

end ArtinAllFieldsProofs.GrowthAtP
end
end

section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GrowthAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.LocalAtP ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal ArtinAllFields.EF.RankInduction₂ Filter IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem one_dmul_disc {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (y : Mat n R) :
    scaledMul (disc n) t (fun _ => 0) 1 y = y := by
  ext i k; by_cases h : i = k
  · subst h; simp [dmul_disc_apply]
  · simp [dmul_disc_apply, h]

theorem dmul_disc_assoc {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (a b c : Mat n R) :
    scaledMul (disc n) t (fun _ => 0) (scaledMul (disc n) t (fun _ => 0) a b) c =
      scaledMul (disc n) t (fun _ => 0) a (scaledMul (disc n) t (fun _ => 0) b c) := by
  ext i k; by_cases h : i = k
  · subst h; simp only [dmul_disc_apply, if_true]; ring
  · simp only [dmul_disc_apply, h, if_false, if_true]; ring

def ity {R : Type} [CommRing R] {n : ℕ} (y : Mat n R) : Mat n R :=
  .of fun i k => if i = k then Ring.inverse (y i i) else -(y k i * Ring.inverse (y i i) * Ring.inverse (y k k))

theorem star_disc_eq_ity_of_notMem {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) {c : 𝔾 p} (hc : c ∉ D.E.E) (y : Mat n R)
    (hu : ∀ i, IsUnit (y i i)) : star D (disc n) t (fun _ => 0) c y = ity y := by
  refine star_eq t hc y (ity y) ?_ hu
  ext i k; by_cases h : i = k
  · subst h; simp [dmul_disc_apply, ity, Ring.mul_inverse_cancel _ (hu i)]
  · simp only [dmul_disc_apply, ity, Matrix.of_apply, Matrix.transpose_apply, Matrix.one_apply, h, Ne.symm h, if_true, if_false]
    linear_combination (-(y k i * Ring.inverse (y k k))) * (Ring.mul_inverse_cancel _ (hu i))

theorem star_mul' {R : Type} [CommRing R] {n : ℕ} (t : Fin n → R) (c : 𝔾 p) (a b : Mat n R)
    (ha : ∀ i, IsUnit (a i i)) (hb : ∀ i, IsUnit (b i i)) :
    star D (disc n) t (fun _ => 0) c (scaledMul (disc n) t (fun _ => 0) a b) =
      scaledMul (disc n) t (fun _ => 0) (star D (disc n) t (fun _ => 0) c a) (star D (disc n) t (fun _ => 0) c b) := by
  by_cases hc : c ∈ D.E.E
  · simp [LocalAtP.star, hc]
  have hab : ∀ i, IsUnit (scaledMul (disc n) t (fun _ => 0) a b i i) := fun i => by rw [dmul_disc_apply, if_pos rfl]; exact (ha i).mul (hb i)
  rw [star_disc_eq_ity_of_notMem t hc _ hab, star_disc_eq_ity_of_notMem t hc _ ha, star_disc_eq_ity_of_notMem t hc _ hb]
  ext i k; by_cases h : i = k
  · subst h; simp [dmul_disc_apply, ity, Ring.mul_inverse_rev, mul_comm]
  · simp only [dmul_disc_apply, ity, Matrix.of_apply, h, Ne.symm h, if_true, if_false, Ring.mul_inverse_rev]
    linear_combination (-(b k i * Ring.inverse (b i i) * Ring.inverse (a i i) * Ring.inverse (b k k))) * (Ring.mul_inverse_cancel _ (ha k)) +
      (-(a k i * Ring.inverse (a i i) * Ring.inverse (a k k) * Ring.inverse (b k k))) * (Ring.mul_inverse_cancel _ (hb i))

theorem mkR_diag {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R) (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R)
    {g : 𝔾 p} (m : g ∈ D.F ⊓ D.E.E) (x) : mkR D χ E g x x = χ x g := by
  have m1 : g ∈ D.F := m.1
  have m2 : g ∈ D.E.E := m.2
  simp [mkR, rE, m1, m2]

theorem mkPt_j_link {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (t : Fin n → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0) :
    ∀ v, carry D v ∈ D.F → ((mkPt D χ E η z t).j v).y = scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v))
      (star D (disc n) t (fun _ => 0) (carry D v) ((mkPt D χ E η z t).j (base D v)).y) := by
  intro v _
  have hb : base D (base D v) = base D v := (base_spec v).2.2.2.1
  have hc : carry D (base D v) = 1 := by simp [carry, hb]
  simp only [mkPt, hc, hb, mkR_eq_one_of_notMem_or_eq χ E one e1 1 (.inr (.inl rfl)), one_dmul_disc]
  simp [LocalAtP.star]

theorem mkPt_frame {R : Type} [CommRing R] {n : ℕ} (χ : Fin (n + 1) → 𝔾 p → R)
    (E : Fin (n + 1) → Fin (n + 1) → 𝔾 p → R) (t : Fin n → R) (one : ∀ x, χ x 1 = 1) (e1 : ∀ x y, E x y 1 = 0)
    (mul : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, χ x (g * h) = χ x g * χ x h)
    (anti : ∀ x, ∀ g ∈ D.F ⊓ D.E.E, χ x (complexConjugation p * g * (complexConjugation p)⁻¹) * χ x g = 1)
    (coc : ∀ x y, x < y → ∀ g ∈ D.F ⊓ D.E.E, ∀ h ∈ D.F ⊓ D.E.E, E x y (g * h) = χ x g * E x y h + E x y g * χ y h)
    (η : TamePrime D.K → Fin (n + 1) → R) (z : WildPrime D.K → Fin (n + 1) → Fin (n + 1) → R)
    (triv : ∀ v : WildPrime D.K, base D v = v → ∀ (g : Dec v.1) x y, x ≠ y → mkR D χ E g.1.1 x y = z v x y * (χ y g.1.1 - χ x g.1.1)) :
    ∀ (v : WildPrime D.K) (g : Dec v.1), scaledMul (disc n) t (fun _ => 0) (mkR D χ E g.1) ((mkPt D χ E η z t).j v).y =
      scaledMul (disc n) t (fun _ => 0) ((mkPt D χ E η z t).j v).y ((mkPt D χ E η z t).c v g).y := by
  intro v g
  obtain ⟨cF, -⟩ := Lo.carry_spec v
  have hmem := Lo.pull_mem (v := v) (g := g.1.1) ⟨g.2, g.1.2⟩
  let h : Dec (base D v).1 := ⟨⟨_, hmem.2⟩, hmem.1⟩
  have e : g.1.1 * carry D v = carry D v * h.1.1 := by simp only [h]; group
  have link' := (mkPt_link χ E t one e1 mul anti η z v cF g h e).1
  have mg := mem_inf_subgroups g.1
  have mh := mem_inf_subgroups h.1
  have ux : ∀ {x : 𝔾 p}, x ∈ D.F ⊓ D.E.E → ∀ i, IsUnit (χ i x) := fun {x} mx i =>
    IsUnit.of_mul_eq_one (χ i (complexConjugation p * x * (complexConjugation p)⁻¹)) (by rw [mul_comm]; exact anti i x mx)
  set F := frm (z (base D v))
  have uF : ∀ i, IsUnit (F i i) := fun i => by simp [F, frm]
  have uh : ∀ i, IsUnit (mkR D χ E h.1.1 i i) := fun i => by rw [mkR_diag χ E mh]; exact ux mh i
  have ud : ∀ i, IsUnit ((Matrix.diagonal fun i => χ i h.1.1) i i) := fun i => by simpa using ux mh i
  have hbb : base D (base D v) = base D v := (base_spec v).2.2.2.1
  have bf : scaledMul (disc n) t (fun _ => 0) (mkR D χ E h.1.1) F = scaledMul (disc n) t (fun _ => 0) F (Matrix.diagonal fun i => χ i h.1.1) := by
    have tv := triv (base D v) hbb h
    ext x y; by_cases hxy : x = y
    · subst hxy; simp [dmul_disc_apply, F, frm, mkR_diag χ E mh]
    · simp only [dmul_disc_apply, hxy, if_false, F, frm, Matrix.of_apply, if_true, Matrix.diagonal_apply, mkR_diag χ E mh, tv x y hxy]
      ring
  have gE : g.1.1 ∈ D.E.E := mg.2
  have m1 := mkR_mul χ E t one e1 mul anti coc g.1.1 mg.1 (carry D v) cF
  have m2 := mkR_mul χ E t one e1 mul anti coc (carry D v) cF h.1.1 mh.1
  simp only [LocalAtP.star, gE, if_true] at m1
  simp only [mkPt]
  set S := star D (disc n) t (fun _ => 0) (carry D v) F
  calc scaledMul (disc n) t (fun _ => 0) (mkR D χ E g.1) (scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v)) S)
      = scaledMul (disc n) t (fun _ => 0) (mkR D χ E (g.1.1 * carry D v)) S := by rw [m1, dmul_disc_assoc]
    _ = scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v * h.1.1)) S := by rw [e]
    _ = scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v))
          (star D (disc n) t (fun _ => 0) (carry D v) (scaledMul (disc n) t (fun _ => 0) (mkR D χ E h.1.1) F)) := by
        rw [m2, dmul_disc_assoc, star_mul' t _ _ _ uh uF]
    _ = scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v))
          (star D (disc n) t (fun _ => 0) (carry D v) (scaledMul (disc n) t (fun _ => 0) F (Matrix.diagonal fun i => χ i h.1.1))) := by
        rw [bf]
    _ = scaledMul (disc n) t (fun _ => 0) (scaledMul (disc n) t (fun _ => 0) (mkR D χ E (carry D v)) S) (Matrix.diagonal fun i => χ i g.1.1) := by
        rw [star_mul' t _ _ _ uF ud, ← dmul_disc_assoc]
        congr 1
        simpa [mkPt] using link'.symm

end ArtinAllFieldsProofs.GrowthAtP
end
end
