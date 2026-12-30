import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RetractDataReduction
open ArtinGalois.Fam

section gen
variable {A A' : Type} [CommRing A] [CommRing A'] (φ : A →+* A')
variable {rk sk tk : ℕ → ℕ}
variable {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {dd : ∀ i, d (i + 1) * d i = 0}
variable {d' : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A'} {dd' : ∀ i, d' (i + 1) * d' i = 0}
variable {e : ∀ i, Matrix (Fin (sk (i + 1))) (Fin (sk i)) A} {ee : ∀ i, e (i + 1) * e i = 0}
variable {e' : ∀ i, Matrix (Fin (sk (i + 1))) (Fin (sk i)) A'} {ee' : ∀ i, e' (i + 1) * e' i = 0}
variable {g : ∀ i, Matrix (Fin (tk (i + 1))) (Fin (tk i)) A} {gg : ∀ i, g (i + 1) * g i = 0}
variable {g' : ∀ i, Matrix (Fin (tk (i + 1))) (Fin (tk i)) A'} {gg' : ∀ i, g' (i + 1) * g' i = 0}

def IsReductionAlong {q q' : ℕ} (u' : (toCC rk d' dd').X q ⟶ (toCC sk e' ee').X q')
    (u : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q') : Prop :=
  ∀ (x' : (toCC rk d' dd').X q) (x : (toCC rk d dd).X q),
    (∀ i, (x' : Fin (rk q) → A') i = φ ((x : Fin (rk q) → A) i)) →
      ∀ i, (u'.hom x' : Fin (sk q') → A') i = φ ((u.hom x : Fin (sk q') → A) i)

def reduceMatrixMap (d' : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A') (dd' : ∀ i, d' (i + 1) * d' i = 0)
    (e' : ∀ i, Matrix (Fin (sk (i + 1))) (Fin (sk i)) A') (ee' : ∀ i, e' (i + 1) * e' i = 0)
    {q q' : ℕ} (u : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q') :
    (toCC rk d' dd').X q ⟶ (toCC sk e' ee').X q' :=
  ModuleCat.ofHom ((LinearMap.toMatrix'
    (show (Fin (rk q) → A) →ₗ[A] (Fin (sk q') → A) from u.hom)).map φ).mulVecLin

theorem isReductionAlong_reduceMatrixMap {q q' : ℕ} (u : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q') :
    IsReductionAlong φ (reduceMatrixMap φ d' dd' e' ee' u) u := by
  intro x' x hx i
  have hx' : (x' : Fin (rk q) → A') = φ ∘ (x : Fin (rk q) → A) := funext hx
  show (((LinearMap.toMatrix' (show (Fin (rk q) → A) →ₗ[A] (Fin (sk q') → A) from u.hom)).map φ) *ᵥ
    (x' : Fin (rk q) → A')) i = _
  rw [hx']
  exact (RingHom.map_mulVec φ _ _ i).symm.trans
    (congrArg φ (congrFun (LinearMap.toMatrix'_mulVec _ _) i))

theorem isReductionAlong_d (hd : ∀ i, d' i = (d i).map φ) (q : ℕ) :
    IsReductionAlong φ ((toCC rk d' dd').d q (q + 1)) ((toCC rk d dd).d q (q + 1)) := by
  intro x' x hx i
  have hx' : (x' : Fin (rk q) → A') = φ ∘ (x : Fin (rk q) → A) := funext hx
  simp only [toCC, CochainComplex.of_d]
  show (d' q *ᵥ (x' : Fin (rk q) → A')) i = φ ((d q *ᵥ (x : Fin (rk q) → A)) i)
  rw [hx', hd q]
  exact (RingHom.map_mulVec φ _ _ i).symm

theorem IsReductionAlong.comp {q q' q'' : ℕ} {u' : (toCC rk d' dd').X q ⟶ (toCC sk e' ee').X q'}
    {u : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q'}
    {v' : (toCC sk e' ee').X q' ⟶ (toCC tk g' gg').X q''}
    {v : (toCC sk e ee).X q' ⟶ (toCC tk g gg).X q''}
    (hu : IsReductionAlong φ u' u) (hv : IsReductionAlong φ v' v) : IsReductionAlong φ (u' ≫ v') (u ≫ v) := by
  intro x' x hx i
  exact hv _ _ (hu x' x hx) i

theorem IsReductionAlong.add {q q' : ℕ} {u' v' : (toCC rk d' dd').X q ⟶ (toCC sk e' ee').X q'}
    {u v : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q'}
    (hu : IsReductionAlong φ u' u) (hv : IsReductionAlong φ v' v) : IsReductionAlong φ (u' + v') (u + v) := by
  intro x' x hx i
  show (u'.hom x' : Fin (sk q') → A') i + (v'.hom x' : Fin (sk q') → A') i =
    φ ((u.hom x : Fin (sk q') → A) i + (v.hom x : Fin (sk q') → A) i)
  rw [map_add, hu x' x hx i, hv x' x hx i]

theorem isReductionAlong_zero (q q' : ℕ) : IsReductionAlong φ (0 : (toCC rk d' dd').X q ⟶ (toCC sk e' ee').X q')
    (0 : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q') := by
  intro x' x _ i
  exact (map_zero φ).symm

theorem IsReductionAlong.uniq (hφ : Function.Surjective φ) {q q' : ℕ}
    {u' v' : (toCC rk d' dd').X q ⟶ (toCC sk e' ee').X q'}
    {u : (toCC rk d dd).X q ⟶ (toCC sk e ee).X q'}
    (hu : IsReductionAlong φ u' u) (hv : IsReductionAlong φ v' u) : u' = v' := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x' => ?_)
  obtain ⟨x, hx⟩ := hφ.comp_left (x' : Fin (rk q) → A')
  have hx' : ∀ i, (x' : Fin (rk q) → A') i = φ (x i) := fun i => (congrFun hx i).symm
  exact funext fun i => (hu x' x hx' i).trans (hv x' x hx' i).symm

theorem isReductionAlong_id (q : ℕ) : IsReductionAlong φ ((𝟙 (toCC rk d' dd') : toCC rk d' dd' ⟶ toCC rk d' dd').f q)
    ((𝟙 (toCC rk d dd) : toCC rk d dd ⟶ toCC rk d dd).f q) := by
  intro x' x hx i
  exact hx i

def redHom (hφ : Function.Surjective φ) (hd : ∀ i, d' i = (d i).map φ) (he : ∀ i, e' i = (e i).map φ)
    (f : toCC rk d dd ⟶ toCC sk e ee) : toCC rk d' dd' ⟶ toCC sk e' ee' where
  f q := reduceMatrixMap φ d' dd' e' ee' (f.f q)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    refine IsReductionAlong.uniq φ hφ (u := f.f i ≫ (toCC sk e ee).d i (i + 1))
      (IsReductionAlong.comp φ (isReductionAlong_reduceMatrixMap φ _) (isReductionAlong_d φ he i)) ?_
    rw [f.comm]
    exact IsReductionAlong.comp φ (isReductionAlong_d φ hd i) (isReductionAlong_reduceMatrixMap φ _)

def redHtpy (hφ : Function.Surjective φ) (hd : ∀ i, d' i = (d i).map φ) (he : ∀ i, e' i = (e i).map φ)
    {f g : toCC rk d dd ⟶ toCC sk e ee} {f' g' : toCC rk d' dd' ⟶ toCC sk e' ee'}
    (hf : ∀ q, IsReductionAlong φ (f'.f q) (f.f q)) (hg : ∀ q, IsReductionAlong φ (g'.f q) (g.f q)) (H : Homotopy f g) :
    Homotopy f' g' where
  hom q q' := reduceMatrixMap φ d' dd' e' ee' (H.hom q q')
  zero q q' hq := by
    refine IsReductionAlong.uniq φ hφ (u := H.hom q q') (isReductionAlong_reduceMatrixMap φ _) ?_
    rw [H.zero q q' hq]
    exact isReductionAlong_zero φ q q'
  comm i := by
    refine IsReductionAlong.uniq φ hφ (u := f.f i) (hf i) ?_
    rw [H.comm i, Homotopy.dNext_cochainComplex, Homotopy.dNext_cochainComplex]
    refine IsReductionAlong.add φ (IsReductionAlong.add φ (IsReductionAlong.comp φ (isReductionAlong_d φ hd i) (isReductionAlong_reduceMatrixMap φ _)) ?_) (hg i)
    cases i with
    | zero =>
      rw [Homotopy.prevD_zero_cochainComplex, Homotopy.prevD_zero_cochainComplex]
      exact isReductionAlong_zero φ 0 0
    | succ k =>
      rw [Homotopy.prevD_succ_cochainComplex, Homotopy.prevD_succ_cochainComplex]
      exact IsReductionAlong.comp φ (isReductionAlong_reduceMatrixMap φ _) (isReductionAlong_d φ he k)

end gen
end ArtinGaloisProofs.RetractDataReduction

open ArtinGaloisProofs.RetractDataReduction in
theorem ArtinGalois.Fam.retFRed_holds : ArtinGalois.Fam.RetFRed := by
  unfold ArtinGalois.Fam.RetFRed
  intro B D c W0 C n j cc F 𝔞 𝔟 h𝔞 h e'
  have hφ : Function.Surjective (levelQuotientReduction₂ h) := Ideal.Quotient.factor_surjective h
  have hd : ∀ i, (C.d n i).map (Ideal.Quotient.mk 𝔟) =
      ((C.d n i).map (Ideal.Quotient.mk 𝔞)).map (levelQuotientReduction₂ h) := fun i => by
    rw [Matrix.map_map]; rfl
  have he : ∀ i, (F.d i).map (Ideal.Quotient.factor (h𝔞.trans h)) =
      ((F.d i).map (Ideal.Quotient.factor h𝔞)).map (levelQuotientReduction₂ h) := fun i => by
    rw [Matrix.map_map]
    ext a b
    exact (Ideal.Quotient.factor_comp_apply h𝔞 h _).symm
  let i' : C.base n (Ideal.Quotient.mk 𝔟) ⟶ F.cx 𝔟 (h𝔞.trans h) := redHom (levelQuotientReduction₂ h) hφ hd he e'.i
  let r' : F.cx 𝔟 (h𝔞.trans h) ⟶ C.base n (Ideal.Quotient.mk 𝔟) := redHom (levelQuotientReduction₂ h) hφ he hd e'.r
  let H' : Homotopy (i' ≫ r') (𝟙 _) := redHtpy (levelQuotientReduction₂ h) hφ hd hd
    (fun q => IsReductionAlong.comp _ (isReductionAlong_reduceMatrixMap _ (e'.i.f q)) (isReductionAlong_reduceMatrixMap _ (e'.r.f q)))
    (fun q => isReductionAlong_id (levelQuotientReduction₂ h) q) e'.h
  refine ⟨⟨i', r', H'⟩, ?_, ?_, ?_⟩
  · intro q x' x hx k
    exact isReductionAlong_reduceMatrixMap (levelQuotientReduction₂ h) (e'.i.f q) x' x hx k
  · intro q y' y hy k
    exact isReductionAlong_reduceMatrixMap (levelQuotientReduction₂ h) (e'.r.f q) y' y hy k
  · intro q q' x' x hx k
    exact isReductionAlong_reduceMatrixMap (levelQuotientReduction₂ h) (e'.h.hom q q') x' x hx k
