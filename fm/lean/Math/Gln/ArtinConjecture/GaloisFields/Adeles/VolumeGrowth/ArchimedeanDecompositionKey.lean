import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.PoincareSeries.GeneralisedEigenfunctions
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
noncomputable section
namespace ArtinGaloisProofs.ArchimedeanDecompositionKey
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicAnalyticInputs
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

abbrev InfiniteAdeles (k : Type) [Field k] [NumberField k] := InfiniteAdeleRing k
abbrev FiniteAdelesOfField₂ (k : Type) [Field k] [NumberField k] := IsDedekindDomain.FiniteAdeleRing (𝓞 k) k

def adeleInfiniteProjection : RamanujanSelberg.Ad k →+* InfiniteAdeles k where
  toFun a := a.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def adeleFiniteProjection : RamanujanSelberg.Ad k →+* FiniteAdelesOfField₂ k where
  toFun a := a.2
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem mat_ext (X Y : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) (h1 : X.map adeleInfiniteProjection = Y.map adeleInfiniteProjection)
    (h2 : X.map adeleFiniteProjection = Y.map adeleFiniteProjection) : X = Y :=
  Matrix.ext fun i j => Prod.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem one_pair : (Matrix.of fun i j => (((1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j,
    (1 : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) = 1 :=
  Matrix.ext fun i j => by
    show (((1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j, (1 : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k) =
      (1 : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)) i j
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, Matrix.one_apply_eq]; rfl
    · rw [Matrix.one_apply_ne h, Matrix.one_apply_ne h, Matrix.one_apply_ne h]; rfl

def eI : Matrix (Fin r) (Fin r) (InfiniteAdeles k) →* Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) where
  toFun M := Matrix.of fun i j => ((M i j, (1 : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k)
  map_one' := one_pair
  map_mul' M N := by
    apply mat_ext
    · rw [Matrix.map_mul]; exact Matrix.ext fun i j => rfl
    · rw [Matrix.map_mul]
      have : ∀ X : Matrix (Fin r) (Fin r) (InfiniteAdeles k), (Matrix.of fun i j =>
          ((X i j, (1 : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).map adeleFiniteProjection = 1 :=
        fun X => Matrix.ext fun i j => rfl
      rw [this, this, this, one_mul]

def eF : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k) →* Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k) where
  toFun M := Matrix.of fun i j => (((1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j, M i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k)
  map_one' := one_pair
  map_mul' M N := by
    apply mat_ext
    · rw [Matrix.map_mul]
      have : ∀ X : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k), (Matrix.of fun i j =>
          (((1 : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) i j, X i j) : InfiniteAdeles k × FiniteAdelesOfField₂ k) : Matrix (Fin r) (Fin r) (RamanujanSelberg.Ad k)).map adeleInfiniteProjection = 1 :=
        fun X => Matrix.ext fun i j => rfl
      rw [this, this, this, one_mul]
    · rw [Matrix.map_mul]; exact Matrix.ext fun i j => rfl

theorem infiniteMatrixEmbed_map_infinite (M : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) : (eI M).map adeleInfiniteProjection = M := Matrix.ext fun i j => rfl
theorem infiniteMatrixEmbed_map_finite (M : Matrix (Fin r) (Fin r) (InfiniteAdeles k)) : (eI M).map adeleFiniteProjection = 1 := Matrix.ext fun i j => rfl
theorem eF_map_fstA (M : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) : (eF M).map adeleInfiniteProjection = 1 := Matrix.ext fun i j => rfl
theorem eF_map_sndA (M : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) : (eF M).map adeleFiniteProjection = M := Matrix.ext fun i j => rfl

def pI : RamanujanSelberg.G k r →* GL (Fin r) (InfiniteAdeles k) := GeneralLinearGroup.map adeleInfiniteProjection
def pF : RamanujanSelberg.G k r →* GL (Fin r) (FiniteAdelesOfField₂ k) := GeneralLinearGroup.map adeleFiniteProjection
def gI : GL (Fin r) (InfiniteAdeles k) →* RamanujanSelberg.G k r := Units.map eI
def gF : GL (Fin r) (FiniteAdelesOfField₂ k) →* RamanujanSelberg.G k r := Units.map eF

theorem infinitePart_val (g : RamanujanSelberg.G k r) : (pI g).val = g.val.map adeleInfiniteProjection := rfl
theorem finitePart_val (g : RamanujanSelberg.G k r) : (pF g).val = g.val.map adeleFiniteProjection := rfl

theorem infinitePart_infiniteEmbed (x : GL (Fin r) (InfiniteAdeles k)) : pI (gI x) = x := Units.ext (infiniteMatrixEmbed_map_infinite _)
theorem pF_gI_eq_one (x : GL (Fin r) (InfiniteAdeles k)) : pF (gI x) = 1 := Units.ext (infiniteMatrixEmbed_map_finite _)

theorem decomp (g : RamanujanSelberg.G k r) : g = gI (pI g) * gF (pF g) := by
  apply Units.ext
  apply mat_ext
  · rw [Units.val_mul, Matrix.map_mul]
    change _ = (eI _).map adeleInfiniteProjection * (eF _).map adeleInfiniteProjection
    rw [infiniteMatrixEmbed_map_infinite, eF_map_fstA, mul_one]; rfl
  · rw [Units.val_mul, Matrix.map_mul]
    change _ = (eI _).map adeleFiniteProjection * (eF _).map adeleFiniteProjection
    rw [infiniteMatrixEmbed_map_finite, eF_map_sndA, one_mul]; rfl

theorem pF_eq_one_of_archG (s : RamanujanSelberg.G k r) (hs : IsArchimedeanElement s) : pF s = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  refine RestrictedProduct.ext _ _ fun v => ?_
  have h' : (s.val i j).2 v = (1 : Matrix (Fin r) (Fin r) (v.adicCompletion k)) i j :=
    congrArg (fun x : GL (Fin r) (v.adicCompletion k) => x.val i j) (hs v)
  change (s.val i j).2 v = ((1 : Matrix (Fin r) (Fin r) (FiniteAdelesOfField₂ k)) i j) v
  rw [h', Matrix.one_apply, Matrix.one_apply]; split_ifs <;> rfl

end ArtinGaloisProofs.ArchimedeanDecompositionKey
