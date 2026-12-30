import Gln.ArtinConjecture.GaloisFields.Statements.SpectralDecomposition.EigenfunctionModule
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RightTranslatePreservesGood
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

theorem ad_fst_mul (a b : RamanujanSelberg.Ad k) : (a * b).1 = a.1 * b.1 := rfl
theorem ad_fst_add (a b : RamanujanSelberg.Ad k) : (a + b).1 = a.1 + b.1 := rfl
theorem ad_fst_zero : (0 : RamanujanSelberg.Ad k).1 = 0 := rfl

theorem emb_val {A : Type} [CommRing A] (ι : A →ₙ+* RamanujanSelberg.Ad k) (g : GL (Fin r) A) :
    (RamanujanSelberg.emb ι g : RamanujanSelberg.G k r).val = 1 + (g.val - 1).map ι := rfl

theorem emb_comm {A B : Type} [CommRing A] [CommRing B] (ι₁ : A →ₙ+* RamanujanSelberg.Ad k) (ι₂ : B →ₙ+* RamanujanSelberg.Ad k)
    (h₁ : ∀ x y, ι₁ x * ι₂ y = 0) (h₂ : ∀ x y, ι₂ y * ι₁ x = 0) (g : GL (Fin r) A) (g' : GL (Fin r) B) :
    (RamanujanSelberg.emb ι₁ g : RamanujanSelberg.G k r) * RamanujanSelberg.emb ι₂ g' = RamanujanSelberg.emb ι₂ g' * RamanujanSelberg.emb ι₁ g := by
  have z₁ : (g.val - 1).map ι₁ * (g'.val - 1).map ι₂ = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, h₁, Finset.sum_const_zero, Matrix.zero_apply]
  have z₂ : (g'.val - 1).map ι₂ * (g.val - 1).map ι₁ = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, h₂, Finset.sum_const_zero, Matrix.zero_apply]
  ext1
  simp only [Units.val_mul, emb_val]
  calc (1 + (g.val - 1).map ι₁) * (1 + (g'.val - 1).map ι₂)
      = 1 + (g.val - 1).map ι₁ + (g'.val - 1).map ι₂ + (g.val - 1).map ι₁ * (g'.val - 1).map ι₂ := by noncomm_ring
    _ = 1 + (g'.val - 1).map ι₂ + (g.val - 1).map ι₁ + (g'.val - 1).map ι₂ * (g.val - 1).map ι₁ := by
        rw [z₁, z₂]; abel
    _ = (1 + (g'.val - 1).map ι₂) * (1 + (g.val - 1).map ι₁) := by noncomm_ring

theorem emb_add {A : Type} [CommRing A] (ι ι₁ ι₂ : A →ₙ+* RamanujanSelberg.Ad k) (hs : ∀ x, ι x = ι₁ x + ι₂ x)
    (h₁ : ∀ x y, ι₁ x * ι₂ y = 0) (g : GL (Fin r) A) :
    (RamanujanSelberg.emb ι g : RamanujanSelberg.G k r) = RamanujanSelberg.emb ι₁ g * RamanujanSelberg.emb ι₂ g := by
  have z₁ : (g.val - 1).map ι₁ * (g.val - 1).map ι₂ = 0 := by
    ext i j; simp only [Matrix.mul_apply, Matrix.map_apply, h₁, Finset.sum_const_zero, Matrix.zero_apply]
  ext1
  simp only [Units.val_mul, emb_val]
  have e2 : (1 + (g.val - 1).map ι₁) * (1 + (g.val - 1).map ι₂)
      = 1 + (g.val - 1).map ι₁ + (g.val - 1).map ι₂ + (g.val - 1).map ι₁ * (g.val - 1).map ι₂ := by noncomm_ring
  rw [e2, z₁, add_zero]
  have : (g.val - 1).map ι = (g.val - 1).map ι₁ + (g.val - 1).map ι₂ := by
    ext i j; simp [hs]
  rw [this, add_assoc]

variable (k) in
def pS (s : Finset (InfinitePlace k)) : RamanujanSelberg.Ad k →ₙ+* RamanujanSelberg.Ad k where
  toFun a := (fun w => if w ∈ s then a.1 w else 0, 0)
  map_mul' a b := Prod.ext (funext fun w => by
    show (if w ∈ s then (a * b).1 w else 0) = (if w ∈ s then a.1 w else 0) * (if w ∈ s then b.1 w else 0)
    by_cases h : w ∈ s <;> simp only [h, ad_fst_mul, if_true, if_false, mul_zero] <;> rfl) (mul_zero _).symm
  map_zero' := Prod.ext (funext fun w => by
    show (if w ∈ s then (0 : RamanujanSelberg.Ad k).1 w else 0) = 0
    split_ifs <;> rfl) rfl
  map_add' a b := Prod.ext (funext fun w => by
    show (if w ∈ s then (a + b).1 w else 0) = (if w ∈ s then a.1 w else 0) + (if w ∈ s then b.1 w else 0)
    by_cases h : w ∈ s <;> simp only [h, ad_fst_add, if_true, if_false, add_zero] <;> rfl) (add_zero _).symm

theorem pS_apply (s : Finset (InfinitePlace k)) (a : RamanujanSelberg.Ad k) :
    pS k s a = (fun w => if w ∈ s then a.1 w else 0, 0) := rfl

theorem emb_pS_empty (g : RamanujanSelberg.G k r) : RamanujanSelberg.emb (pS k ∅) g = 1 := by
  ext1
  rw [emb_val]
  have : (g.val - 1).map (pS k ∅) = 0 := by
    ext i j; simp only [Matrix.map_apply, pS_apply]; rfl
  rw [this, add_zero]; rfl


section tc
variable [IsTotallyComplex k]

def eW (w : InfinitePlace k) : w.Completion ≃+* ℂ :=
  InfinitePlace.Completion.ringEquivComplexOfIsComplex (IsTotallyComplex.isComplex w)

def ρW (w : InfinitePlace k) : RamanujanSelberg.Ad k →+* ℂ :=
  (eW w).toRingHom.comp ((Pi.evalRingHom (fun v : InfinitePlace k => v.Completion) w).comp
    (RingHom.fst (InfiniteAdeleRing k) (IsDedekindDomain.FiniteAdeleRing (𝓞 k) k)))

theorem ρW_apply (w : InfinitePlace k) (a : RamanujanSelberg.Ad k) : ρW w a = eW w (a.1 w) := rfl

def ιW (w : InfinitePlace k) : ℂ →ₙ+* RamanujanSelberg.Ad k where
  toFun x := (Pi.single w ((eW w).symm x), 0)
  map_mul' x y := Prod.ext (by rw [map_mul]; exact Pi.single_mul ..) (mul_zero _).symm
  map_zero' := Prod.ext (by rw [map_zero]; exact Pi.single_zero _) rfl
  map_add' x y := Prod.ext (by rw [map_add]; exact Pi.single_add ..) (add_zero _).symm

theorem ιW_apply (w : InfinitePlace k) (x : ℂ) : ιW w x = (Pi.single w ((eW w).symm x), 0) := rfl

theorem complexPlaceEmbedding_eq_emb (w : InfinitePlace k) (M : GL (Fin r) ℂ) : (complexPlaceInclusion₂ w M : RamanujanSelberg.G k r) = RamanujanSelberg.emb (ιW w) M := rfl

theorem ιW_orth {w w' : InfinitePlace k} (h : w ≠ w') (x y : ℂ) : ιW w x * ιW w' y = 0 := by
  rw [ιW_apply, ιW_apply]
  refine Prod.ext ?_ (mul_zero _)
  show (Pi.single w ((eW w).symm x) : InfiniteAdeleRing k) * Pi.single w' ((eW w').symm y) = 0
  funext v
  show (Pi.single w ((eW w).symm x) : ∀ v : InfinitePlace k, v.Completion) v * Pi.single w' ((eW w').symm y) v = 0
  by_cases hv : v = w
  · subst hv; rw [Pi.single_eq_of_ne h, mul_zero]
  · rw [Pi.single_eq_of_ne hv, zero_mul]

theorem complexPlaceEmbedding_comm {w w' : InfinitePlace k} (h : w ≠ w') (M N : GL (Fin r) ℂ) :
    (complexPlaceInclusion₂ w M : RamanujanSelberg.G k r) * complexPlaceInclusion₂ w' N = complexPlaceInclusion₂ w' N * complexPlaceInclusion₂ w M := by
  rw [complexPlaceEmbedding_eq_emb, complexPlaceEmbedding_eq_emb]
  exact emb_comm _ _ (ιW_orth h) (fun x y => by rw [mul_comm]; exact ιW_orth h x y) M N

theorem jC_mul_jC_eq_mul_conj (w : InfinitePlace k) (U N : GL (Fin r) ℂ) :
    (complexPlaceInclusion₂ w U : RamanujanSelberg.G k r) * complexPlaceInclusion₂ w N = complexPlaceInclusion₂ w N * complexPlaceInclusion₂ w (N⁻¹ * U * N) := by
  rw [← map_mul, ← map_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]

theorem exp_conj (N : GL (Fin r) ℂ) (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    N⁻¹ * (Matrix.isUnit_exp ((t : ℂ) • X)).unit * N =
      (Matrix.isUnit_exp ((t : ℂ) • (((N⁻¹ : GL (Fin r) ℂ) : Matrix (Fin r) (Fin r) ℂ) * X * (N : Matrix (Fin r) (Fin r) ℂ)))).unit := by
  ext1
  simp only [Units.val_mul, IsUnit.unit_spec]
  rw [← Matrix.exp_units_conj', Matrix.mul_smul, Matrix.smul_mul]

theorem pS_single (w : InfinitePlace k) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.emb (pS k {w}) g = complexPlaceInclusion₂ w (Matrix.GeneralLinearGroup.map (ρW w) g) := by
  rw [complexPlaceEmbedding_eq_emb]
  ext i j : 2
  simp only [emb_val, Matrix.add_apply, Matrix.map_apply, Matrix.sub_apply]
  congr 1
  rw [pS_apply, ιW_apply]
  refine Prod.ext ?_ rfl
  funext v
  show (if v ∈ ({w} : Finset (InfinitePlace k)) then ((g : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j - (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j).1 v else 0) =
    (Pi.single w ((eW w).symm ((Matrix.GeneralLinearGroup.map (ρW w) g : Matrix (Fin r) (Fin r) ℂ) i j - (1 : Matrix (Fin r) (Fin r) ℂ) i j)) : ∀ v : InfinitePlace k, v.Completion) v
  by_cases hv : v = w
  · subst hv
    rw [if_pos (Finset.mem_singleton_self _), Pi.single_eq_same]
    rw [Matrix.GeneralLinearGroup.map_apply, ρW_apply, map_sub, RingEquiv.symm_apply_apply]
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp [eW] <;> rfl
  · rw [if_neg (by simpa using hv), Pi.single_eq_of_ne hv]

theorem pS_orth (w : InfinitePlace k) (s : Finset (InfinitePlace k)) (hw : w ∉ s) (a b : RamanujanSelberg.Ad k) :
    pS k s a * pS k {w} b = 0 := by
  refine Prod.ext (funext fun v => ?_) (mul_zero _)
  show (if v ∈ s then a.1 v else 0) * (if v ∈ ({w} : Finset _) then b.1 v else 0) = 0
  by_cases h1 : v = w
  · subst h1; simp [hw]
  · simp [h1]

theorem pS_insert (w : InfinitePlace k) (s : Finset (InfinitePlace k)) (hw : w ∉ s) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.emb (pS k (insert w s)) g = RamanujanSelberg.emb (pS k s) g * RamanujanSelberg.emb (pS k {w}) g := by
  refine emb_add _ _ _ (fun a => ?_) (fun a b => ?_) g
  · refine Prod.ext (funext fun v => ?_) (add_zero _).symm
    show (if v ∈ insert w s then a.1 v else 0) = (if v ∈ s then a.1 v else 0) + (if v ∈ ({w} : Finset _) then a.1 v else 0)
    by_cases h1 : v = w
    · subst h1; simp [hw]
    · by_cases h2 : v ∈ s <;> simp [h1, h2]
  · refine Prod.ext (funext fun v => ?_) (mul_zero _)
    show (if v ∈ s then a.1 v else 0) * (if v ∈ ({w} : Finset _) then b.1 v else 0) = 0
    by_cases h1 : v = w
    · subst h1; simp [hw]
    · simp [h1]

theorem pS_insert' (w : InfinitePlace k) (s : Finset (InfinitePlace k)) (hw : w ∉ s) (g : RamanujanSelberg.G k r) :
    RamanujanSelberg.emb (pS k (insert w s)) g = RamanujanSelberg.emb (pS k {w}) g * RamanujanSelberg.emb (pS k s) g := by
  rw [pS_insert w s hw, emb_comm _ _ (pS_orth w s hw) (fun a b => by rw [mul_comm]; exact pS_orth w s hw a b)]

end tc

end ArtinGaloisProofs.RightTranslatePreservesGood
