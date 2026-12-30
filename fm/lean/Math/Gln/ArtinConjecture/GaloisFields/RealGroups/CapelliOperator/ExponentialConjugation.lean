import Gln.ArtinConjecture.GaloisFields.RealGroups.CapelliOperator.SobolevBounds
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open NumberField MeasureTheory Matrix Complex IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ArchCapelliSobolev
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}

theorem exp_map_conj (A : Matrix (Fin r) (Fin r) ℂ) :
    (NormedSpace.exp A).map (starRingEnd ℂ) = NormedSpace.exp (A.map (starRingEnd ℂ)) := by
  have h1 : A.map (starRingEnd ℂ) = Aᴴᵀ := by ext i j; simp
  have h2 : (NormedSpace.exp A).map (starRingEnd ℂ) = (NormedSpace.exp A)ᴴᵀ := by ext i j; simp
  rw [h1, h2, Matrix.exp_transpose, Matrix.exp_conjTranspose]

def pI' : RamanujanSelberg.Ad k →+* InfiniteAdeleRing k where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def pF' : RamanujanSelberg.Ad k →+* FiniteAdeleRing (𝓞 k) k where
  toFun x := x.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ad_ext (x y : RamanujanSelberg.Ad k) (h1 : pI' x = pI' y) (h2 : pF' x = pF' y) : x = y := Prod.ext h1 h2

theorem comm_ad {n : Type} [Fintype n] [DecidableEq n] (U V : Matrix n n (RamanujanSelberg.Ad k))
    (hU : U.map pI' = 1) (hV : V.map pF' = 1) : U * V = V * U := by
  have h1 : (U * V).map pI' = (V * U).map pI' := by
    rw [Matrix.map_mul, Matrix.map_mul, hU, one_mul, mul_one]
  have h2 : (U * V).map pF' = (V * U).map pF' := by
    rw [Matrix.map_mul, Matrix.map_mul, hV, one_mul, mul_one]
  exact Matrix.ext fun i j => ad_ext _ _ (congrArg (fun M => M i j) h1) (congrArg (fun M => M i j) h2)

theorem emb_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] {n : ℕ} (ι : A →ₙ+* B) (π : B →+* C)
    (h : ∀ a, π (ι a) = 0) (x : GL (Fin n) A) : (RamanujanSelberg.emb ι x).val.map π = 1 := by
  have e : (RamanujanSelberg.emb ι x).val = 1 + (x.val - 1).map ι := rfl
  rw [e, Matrix.map_add _ (map_add π), Matrix.map_one _ (map_zero π) (map_one π)]
  have : ((x.val - 1).map ι).map π = 0 := by
    refine Matrix.ext fun i j => ?_
    simp [h]
  rw [this, add_zero]

theorem commute_infinite_embedding (p : InfinitePlace k) (u : RamanujanSelberg.G k r) (hu : ∀ i j, (u.val i j).1 = if i = j then 1 else 0)
    (x : GL (Fin r) ℂ) : u * complexPlaceInclusion₂ p x = complexPlaceInclusion₂ p x * u := by
  apply Units.ext
  refine comm_ad _ _ ?_ ?_
  · refine Matrix.ext fun i j => ?_
    rw [Matrix.map_apply]
    show (u.val i j).1 = _
    rw [hu]
    simp [Matrix.one_apply]
  · unfold complexPlaceInclusion₂ RamanujanSelberg.infinitePlaceEmbedding
    exact emb_map _ pF' (fun a => rfl) x

theorem lev_lie (a : LieAlgebraBasisIndex k r) {L : ℕ} {F : RamanujanSelberg.G k r → ℂ} (h : Lev L F) : Lev L (RamanujanSelberg.lie (complexPlaceInclusion₂ a.1) a.X F) := by
  intro u h1 h2 g
  show deriv (fun t : ℝ => F (g * u * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0 =
    deriv (fun t : ℝ => F (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0
  congr 1
  funext t
  rw [mul_assoc, commute_infinite_embedding a.1 u h1, ← mul_assoc, h u h1 h2]

theorem lev_der {L : ℕ} {f : RamanujanSelberg.G k r → ℂ} (h : Lev L f) : ∀ l : List (LieAlgebraBasisIndex k r), Lev L (der l f)
  | [] => h
  | a :: l => by rw [der_cons]; exact lev_lie a (lev_der h l)

theorem lev_ev {L : ℕ} {f : RamanujanSelberg.G k r → ℂ} (h : Lev L f) (O : List (ℂ × List (LieAlgebraBasisIndex k r))) : Lev L (ev O f) := by
  intro u h1 h2 g
  unfold ev
  congr 1
  apply List.map_congr_left
  intro p _
  rw [lev_der h p.2 u h1 h2 g]

def Jof (p : InfinitePlace k) (cj : Bool) : GL (Fin r) ℂ →* RamanujanSelberg.G k r :=
  if cj then (complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p

theorem unit_congr {A B : Matrix (Fin r) (Fin r) ℂ} (h : A = B) :
    (Matrix.isUnit_exp A).unit = (Matrix.isUnit_exp B).unit := by subst h; rfl

theorem map_conj_exp (X : Matrix (Fin r) (Fin r) ℂ) (t : ℝ) :
    GeneralLinearGroup.map (starRingEnd ℂ) (Matrix.isUnit_exp ((t : ℂ) • X)).unit =
      (Matrix.isUnit_exp ((t : ℂ) • X.map (starRingEnd ℂ))).unit := by
  apply Units.ext
  show (NormedSpace.exp ((t : ℂ) • X)).map (starRingEnd ℂ) = NormedSpace.exp ((t : ℂ) • X.map (starRingEnd ℂ))
  rw [exp_map_conj]
  congr 1
  ext i j
  simp

end ArtinGaloisProofs.ArchCapelliSobolev
