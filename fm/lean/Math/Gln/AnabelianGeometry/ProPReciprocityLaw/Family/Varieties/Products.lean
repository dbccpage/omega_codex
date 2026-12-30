import Gln.AnabelianGeometry.TeichmullerForms.Siegel.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Count.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix ProP.Count

variable {a b : ℕ} {A A' : Mat a ℂ} {B B' : Mat b ℂ} {σ : ℂ ≃+* ℂ}

def prod (A : Mat a ℂ) (B : Mat b ℂ) : Mat (a + b) ℂ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)

def prodIndex (a b : ℕ) : Fin (a + a) ⊕ Fin (b + b) ≃ Fin (a + b + (a + b)) :=
  ((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans (Equiv.sumSumSumComm _ _ _ _)).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv)

def prodMatrix {R : Type} [Zero R] (γ : Mat (a + a) R) (δ : Mat (b + b) R) : Mat (a + b + (a + b)) R :=
  reindex (prodIndex a b) (prodIndex a b) (fromBlocks γ 0 0 δ)

section index
open Fin
variable (i : Fin a) (j : Fin b)

theorem prodIndex_inl_castAdd : prodIndex a b (.inl (castAdd a i)) = castAdd _ (castAdd b i) := by
  simp [prodIndex]

theorem prodIndex_inl_natAdd : prodIndex a b (.inl (natAdd a i)) = natAdd _ (castAdd b i) := by
  simp [prodIndex, -natAdd_eq_addNat]

theorem prodIndex_inr_castAdd : prodIndex a b (.inr (castAdd b j)) = castAdd _ (natAdd a j) := by
  simp [prodIndex]

theorem prodIndex_inr_natAdd : prodIndex a b (.inr (natAdd b j)) = natAdd _ (natAdd a j) := by
  simp [prodIndex, -natAdd_eq_addNat]

theorem castAdd_ne_natAdd : castAdd b i ≠ natAdd a j :=
  finSumFinEquiv.injective.ne (Sum.inl_ne_inr (a := i) (b := j))

end index

attribute [local simp] prodIndex_inl_castAdd prodIndex_inl_natAdd prodIndex_inr_castAdd
  prodIndex_inr_natAdd

theorem exists_components {R : Type} (x : Fin (a + a) → R) (y : Fin (b + b) → R) :
    ∃ z : Fin (a + b + (a + b)) → R, z ∘ prodIndex a b ∘ .inl = x ∧ z ∘ prodIndex a b ∘ .inr = y :=
  ⟨Sum.elim x y ∘ (prodIndex a b).symm, by ext; simp, by ext; simp⟩

section matrices
variable {R : Type} [CommRing R] (γ γ' : Mat (a + a) R) (δ δ' : Mat (b + b) R)
  (x : Fin (a + b + (a + b)) → R)

theorem prodMatrix_apply (s t) :
    prodMatrix γ δ (prodIndex a b s) (prodIndex a b t) = fromBlocks γ 0 0 δ s t := by
  simp [prodMatrix]

theorem prodMatrix_one : prodMatrix (1 : Mat (a + a) R) (1 : Mat (b + b) R) = 1 := by simp [prodMatrix]

theorem prodMatrix_mul : prodMatrix γ δ * prodMatrix γ' δ' = prodMatrix (γ * γ') (δ * δ') := by
  simp [prodMatrix, fromBlocks_multiply]

theorem prodMatrix_map {R' : Type} [CommRing R'] (f : R →+* R') :
    (prodMatrix γ δ).map f = prodMatrix (γ.map f) (δ.map f) := by
  simp [prodMatrix, ← submatrix_map, fromBlocks_map]

theorem prodMatrix_mulVec (s) : (prodMatrix γ δ *ᵥ x) (prodIndex a b s) =
    Sum.elim (γ *ᵥ x ∘ prodIndex a b ∘ .inl) (δ *ᵥ x ∘ prodIndex a b ∘ .inr) s := by
  cases s <;> simp [mulVec, dotProduct, ← (prodIndex a b).sum_comp, prodMatrix_apply]

end matrices

theorem periods_prod (A : Mat a ℂ) (B : Mat b ℂ) (i s) :
    periods (prod A B) (finSumFinEquiv i) (prodIndex a b s) =
      fromBlocks (periods A) 0 0 (periods B) i s := by
  rcases i with i | i <;> rcases s with s | s <;> induction s using Fin.addCases <;>
    simp [periods, prod, Pi.single_apply, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm,
      -Fin.natAdd_eq_addNat]

def product (A : Mat a ℂ) (B : Mat b ℂ) : Product (prod A B) A B where
  inl := (1 : Mat _ ℤ).submatrix id (prodIndex a b ∘ .inl)
  inr := (1 : Mat _ ℤ).submatrix id (prodIndex a b ∘ .inr)
  fst := (1 : Mat _ ℤ).submatrix (prodIndex a b ∘ .inl) id
  snd := (1 : Mat _ ℤ).submatrix (prodIndex a b ∘ .inr) id
  isHom_inl := ⟨(1 : Mat _ ℂ).submatrix id (finSumFinEquiv ∘ .inl), by
    ext i s
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [mul_apply, one_apply, periods_prod, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]⟩
  isHom_inr := ⟨(1 : Mat _ ℂ).submatrix id (finSumFinEquiv ∘ .inr), by
    ext i s
    obtain ⟨i | i, rfl⟩ := finSumFinEquiv.surjective i <;>
      simp [mul_apply, one_apply, periods_prod, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]⟩
  isHom_fst := ⟨(1 : Mat _ ℂ).submatrix (finSumFinEquiv ∘ .inl) id, by
    ext i s
    obtain ⟨s | s, rfl⟩ := (prodIndex a b).surjective s <;>
      simp [mul_apply, one_apply, periods_prod, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]⟩
  isHom_snd := ⟨(1 : Mat _ ℂ).submatrix (finSumFinEquiv ∘ .inr) id, by
    ext i s
    obtain ⟨s | s, rfl⟩ := (prodIndex a b).surjective s <;>
      simp [mul_apply, one_apply, periods_prod, -finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]⟩
  fst_mul_inl := by ext; simp [mul_apply, one_apply]
  snd_mul_inr := by ext; simp [mul_apply, one_apply]
  total := by
    ext s t
    obtain ⟨s | s, rfl⟩ := (prodIndex a b).surjective s <;>
      obtain ⟨t | t, rfl⟩ := (prodIndex a b).surjective t <;> simp [mul_apply, one_apply]

section blocks
variable {R : Type} [CommRing R] (A B) (γ : Mat (a + a) R) (δ : Mat (b + b) R)

theorem prodMatrix_mul_inl : prodMatrix γ δ * (product A B).inl.map (Int.cast : ℤ → R) =
    (product A B).inl.map (Int.cast : ℤ → R) * γ := by
  ext s t
  obtain ⟨s | s, rfl⟩ := (prodIndex a b).surjective s <;>
    simp [product, mul_apply, one_apply, prodMatrix_apply]

theorem prodMatrix_mul_inr : prodMatrix γ δ * (product A B).inr.map (Int.cast : ℤ → R) =
    (product A B).inr.map (Int.cast : ℤ → R) * δ := by
  ext s t
  obtain ⟨s | s, rfl⟩ := (prodIndex a b).surjective s <;>
    simp [product, mul_apply, one_apply, prodMatrix_apply]

theorem fst_mul_prodMatrix : (product A B).fst.map (Int.cast : ℤ → R) * prodMatrix γ δ =
    γ * (product A B).fst.map (Int.cast : ℤ → R) := by
  ext s t
  obtain ⟨t | t, rfl⟩ := (prodIndex a b).surjective t <;>
    simp [product, mul_apply, one_apply, prodMatrix_apply]

theorem snd_mul_prodMatrix : (product A B).snd.map (Int.cast : ℤ → R) * prodMatrix γ δ =
    δ * (product A B).snd.map (Int.cast : ℤ → R) := by
  ext s t
  obtain ⟨t | t, rfl⟩ := (prodIndex a b).surjective t <;>
    simp [product, mul_apply, one_apply, prodMatrix_apply]

end blocks

theorem riemannForm_prod (R : Type) [CommRing R] (a b : ℕ) :
    riemannForm R (a + b) = prodMatrix (riemannForm R a) (riemannForm R b) := by
  ext s t
  obtain ⟨s, rfl⟩ := (prodIndex a b).surjective s
  obtain ⟨t, rfl⟩ := (prodIndex a b).surjective t
  rw [prodMatrix_apply]
  rcases s with s | s <;> rcases t with t | t <;> induction s using Fin.addCases <;>
    induction t using Fin.addCases <;>
    simp [riemannForm, one_apply, castAdd_ne_natAdd, (castAdd_ne_natAdd _ _).symm, -Fin.natAdd_eq_addNat]

theorem isPeriodMatrix_prod (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) :
    IsPeriodMatrix (prod A B) := by
  refine ⟨(hA.1.fromBlocks (by simp) hB.1).submatrix _, ?_⟩
  refine PosDef.submatrix (M := (fromBlocks A 0 0 B).map Complex.im) ?_ finSumFinEquiv.symm.injective
  have := hA.2.isUnit.invertible
  have h := (hA.2.fromBlocks₁₁ 0 (B.map Complex.im)).2 (by simpa using hB.2.posSemidef)
  simpa [fromBlocks_map] using
    h.posDef_iff_isUnit.2 (isUnit_fromBlocks_zero₁₂.2 ⟨hA.2.isUnit, hB.2.isUnit⟩)

open Complex in
theorem summable_norm_theta (hA : IsPeriodMatrix A) (u v : Fin a → ℝ) :
    Summable fun m : Fin a → ℤ => letI k : Fin a → ℂ := fun i => m i
      ‖exp (Real.pi * I * ((k + fun i => (u i : ℂ)) ⬝ᵥ A *ᵥ (k + fun i => (u i : ℂ)) +
        ((2 : ℂ) • k + fun i => (u i : ℂ)) ⬝ᵥ fun i => (v i : ℂ)))‖ := by
  refine (Forms.Siegel.summable_gaussian hA u).congr fun m => ?_
  simp only [Forms.Siegel.e, norm_exp, Pi.add_def]
  generalize _ ⬝ᵥ A *ᵥ _ = q
  simp [dotProduct]
  ring

theorem theta_prod (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (x) :
    theta (prod A B) x = theta A (x ∘ prodIndex a b ∘ .inl) * theta B (x ∘ prodIndex a b ∘ .inr) := by
  unfold theta
  rw [tsum_mul_tsum_of_summable_norm (summable_norm_theta hA _ _) (summable_norm_theta hB _ _),
    ← (Fin.appendEquiv a b).tsum_eq]
  refine tsum_congr fun m => ?_
  rw [← Complex.exp_add, ← mul_add, add_add_add_comm]
  congr 3 <;> simp [dotProduct, mulVec, Fin.sum_univ_add, prod, -Fin.natAdd_eq_addNat]

theorem coord_prod (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (x β) :
    coord (prod A B) x β = coord A (x ∘ prodIndex a b ∘ .inl) (β ∘ prodIndex a b ∘ .inl) *
      coord B (x ∘ prodIndex a b ∘ .inr) (β ∘ prodIndex a b ∘ .inr) := by
  unfold coord
  rw [theta_prod hA hB, mul_mul_mul_comm, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  refine congrArg₂ (fun (t : ℝ) (z : ℂ) => Complex.exp (Real.pi * Complex.I * t) * z) ?_ rfl
  simp [riemannForm_prod, dotProduct, ← (prodIndex a b).sum_comp, prodMatrix_mulVec]

theorem null_prod (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (β) :
    null (prod A B) β = null A (β ∘ prodIndex a b ∘ .inl) * null B (β ∘ prodIndex a b ∘ .inr) :=
  coord_prod hA hB 0 β

theorem ratios_prod_iff (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) (Q : ℂ → Prop)
    (hQ : ∀ {x y}, Q x → Q y → Q (x * y)) : (∀ β β', Q (null (prod A B) β / null (prod A B) β')) ↔
      (∀ β β', Q (null A β / null A β')) ∧ ∀ β β', Q (null B β / null B β') := by
  simp only [null_prod hA hB, mul_div_mul_comm]
  refine ⟨fun H => ?_, fun H _ _ => hQ (H.1 _ _) (H.2 _ _)⟩
  have key (α α' β β') : Q (null A α / null A α' * (null B β / null B β')) := by
    obtain ⟨δ, rfl, rfl⟩ := exists_components α β
    obtain ⟨δ', rfl, rfl⟩ := exists_components α' β'
    exact H δ δ'
  obtain ⟨α, hα⟩ := Function.ne_iff.1 (null_ne_zero hA)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (null_ne_zero hB)
  exact ⟨fun δ δ' => by simpa [div_self hβ] using key δ δ' β β,
    fun δ δ' => by simpa [div_self hα] using key α α δ δ'⟩

theorem moduliField_prod (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) :
    moduliField (prod A B) = moduliField A ⊔ moduliField B := by
  have key := ratios_prod_iff hA hB
  refine le_antisymm (IntermediateField.adjoin_le_iff.2 ?_) ?_
  · rintro x (hx | ⟨β, β', rfl⟩)
    · exact le_sup_left (a := moduliField A) (IntermediateField.subset_adjoin _ _ (.inl hx))
    · exact (key (· ∈ moduliField A ⊔ moduliField B) mul_mem).2
        ⟨fun _ _ => le_sup_left (a := moduliField A) (ratio_mem_moduliField _ _ _),
          fun _ _ => le_sup_right (a := moduliField A) (ratio_mem_moduliField _ _ _)⟩ β β'
  obtain ⟨kA, kB⟩ := (key (· ∈ moduliField (prod A B)) mul_mem).1 (ratio_mem_moduliField _)
  refine sup_le (IntermediateField.adjoin_le_iff.2 ?_) (IntermediateField.adjoin_le_iff.2 ?_) <;>
    rintro x (hx | ⟨β, β', rfl⟩)
  exacts [IntermediateField.subset_adjoin _ _ (.inl hx), kA β β',
    IntermediateField.subset_adjoin _ _ (.inl hx), kB β β']

theorem isVarietyOver_prod_iff {S : Set ℂ} (hA : IsPeriodMatrix A) (hB : IsPeriodMatrix B) :
    IsVarietyOver S (prod A B) ↔ IsVarietyOver S A ∧ IsVarietyOver S B := by
  simp only [IsVarietyOver, hA, hB, isPeriodMatrix_prod hA hB, true_and]
  exact ratios_prod_iff hA hB (· ∈ algebraicOver S) IsAlgebraic.mul

theorem hasGoodReduction_prod {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} (hA : IsPeriodMatrix A)
    (hB : IsPeriodMatrix B) (kA : HasGoodReduction ι A) (kB : HasGoodReduction ι B) :
    HasGoodReduction ι (prod A B) := fun β β' => by
  obtain ⟨δ₁, h₁⟩ := kA (β ∘ prodIndex a b ∘ .inl) (β' ∘ prodIndex a b ∘ .inl)
  obtain ⟨δ₂, h₂⟩ := kB (β ∘ prodIndex a b ∘ .inr) (β' ∘ prodIndex a b ∘ .inr)
  obtain ⟨δ, rfl, rfl⟩ := exists_components δ₁ δ₂
  simp only [null_prod hA hB, map_mul, norm_mul]
  exact ⟨δ, mul_le_mul h₁ h₂ (norm_nonneg _) (norm_nonneg _)⟩

theorem carries_prod_iff (hA : IsPeriodMatrix A) (hA' : IsPeriodMatrix A') (hB : IsPeriodMatrix B)
    (hB' : IsPeriodMatrix B') (x x') : Carries σ (prod A B) (prod A' B') x x' ↔
      Carries σ A A' (x ∘ prodIndex a b ∘ .inl) (x' ∘ prodIndex a b ∘ .inl) ∧
        Carries σ B B' (x ∘ prodIndex a b ∘ .inr) (x' ∘ prodIndex a b ∘ .inr) := by
  simp only [Carries, funext_iff, Function.comp_apply, Pi.smul_apply, smul_eq_mul, coord_prod hA hB,
    coord_prod hA' hB', map_mul]
  generalize x ∘ prodIndex a b ∘ .inl = y, x ∘ prodIndex a b ∘ .inr = z,
    x' ∘ prodIndex a b ∘ .inl = y', x' ∘ prodIndex a b ∘ .inr = z'
  refine ⟨fun ⟨c, H⟩ => ?_, fun ⟨⟨c, hc⟩, d, hd⟩ => ⟨c * d, fun β => by rw [hc, hd]; ring⟩⟩
  have key (α β) : σ (coord A y α) * σ (coord B z β) = c * (coord A' y' α * coord B' z' β) := by
    obtain ⟨δ, rfl, rfl⟩ := exists_components α β
    exact H δ
  obtain ⟨α, hα⟩ := Function.ne_iff.1 (coord_ne_zero hA y)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (coord_ne_zero hB z)
  refine ⟨⟨c * coord B' z' β / σ (coord B z β), fun δ => ?_⟩,
    c * coord A' y' α / σ (coord A y α), fun δ => ?_⟩ <;> rw [div_mul_eq_mul_div]
  · exact eq_div_of_mul_eq ((map_ne_zero σ).2 hβ) (by linear_combination key δ β)
  · exact eq_div_of_mul_eq ((map_ne_zero σ).2 hα) (by linear_combination key α δ)

theorem isConjugate_prod_iff (hA : IsPeriodMatrix A) (hA' : IsPeriodMatrix A') (hB : IsPeriodMatrix B)
    (hB' : IsPeriodMatrix B') :
    IsConjugate σ (prod A B) (prod A' B') ↔ IsConjugate σ A A' ∧ IsConjugate σ B B' :=
  (and_congr_right' (carries_prod_iff hA hA' hB hB' 0 0)).trans and_and_left

theorem isTateMatrix_prod {l : ℕ} [Fact l.Prime] (hA : IsPeriodMatrix A) (hA' : IsPeriodMatrix A')
    (hB : IsPeriodMatrix B) (hB' : IsPeriodMatrix B') {γ δ} (hγ : IsTateMatrix (l := l) σ A A' γ)
    (hδ : IsTateMatrix σ B B' δ) : IsTateMatrix σ (prod A B) (prod A' B') (prodMatrix γ δ) := by
  intro n m m' e
  rw [prodMatrix_map] at e
  have H (s) := (congrFun e (prodIndex a b s)).trans (prodMatrix_mulVec _ _ _ s)
  exact (carries_prod_iff hA hA' hB hB' _ _).2
    ⟨hγ n (m ∘ prodIndex a b ∘ .inl) (m' ∘ prodIndex a b ∘ .inl) (funext fun i => H (.inl i)),
      hδ n (m ∘ prodIndex a b ∘ .inr) (m' ∘ prodIndex a b ∘ .inr) (funext fun i => H (.inr i))⟩

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
