import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.CircleEstimates
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂
open ArtinGaloisProofs.HeckeCharacterOfForm

variable {F : Type} [Field F] [NumberField F]

def pF (v : RamanujanSelberg.Pl F) : (RamanujanSelberg.Ad F)ˣ →* (v.adicCompletion F)ˣ :=
  Units.map { toFun := fun y => y.2 v, map_one' := rfl, map_mul' := fun _ _ => rfl }

def pI (w : InfinitePlace F) : (RamanujanSelberg.Ad F)ˣ →* (w.Completion)ˣ :=
  Units.map { toFun := fun y => y.1 w, map_one' := rfl, map_mul' := fun _ _ => rfl }

theorem continuous_finiteComponent₄ (v : RamanujanSelberg.Pl F) : Continuous (pF v) :=
  Continuous.units_map _ ((RestrictedProduct.continuous_eval v).comp continuous_snd)

theorem continuous_infiniteComponent (w : InfinitePlace F) : Continuous (pI (F := F) w) :=
  Continuous.units_map _ ((continuous_apply w).comp continuous_fst)

def uI {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) : 𝕜ˣ →* (RamanujanSelberg.Ad F)ˣ :=
  GeneralLinearGroup.det.comp ((RamanujanSelberg.infinitePlaceEmbedding (n := 1) w e).comp
    { toFun := fun x => RamanujanSelberg.blockScalarDiagonal 1 x, map_one' := diagonalUnit_one₃, map_mul' := diagonalUnit_mul₄ })

theorem finiteLocalIdele_snd_eq_one_add_single (v u : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) :
    ((uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 u =
      1 + RestrictedProduct.single (fun w : RamanujanSelberg.Pl F => w.adicCompletionIntegers F) v ((x : v.adicCompletion F) - 1) u := by
  rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]; rfl

theorem finiteLocalIdele_fst_apply (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) (w : InfinitePlace F) :
    ((uF v x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 w = 1 := by
  rw [uF, RamanujanSelberg.finitePlaceEmbedding, ← uu, nonUnitalUnitsMap_val]; exact add_zero (1 : w.Completion)

theorem uI_infinite_component {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) (w' : InfinitePlace F) :
    ((uI w e x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 w' = 1 + Pi.single (M := fun w : InfinitePlace F => w.Completion) w (e.symm ((x : 𝕜) - 1)) w' := by
  show ((uu _ x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 w' = _
  rw [nonUnitalUnitsMap_val]; rfl

theorem infiniteLocalIdele_snd_apply {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) (u : RamanujanSelberg.Pl F) :
    ((uI w e x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 u = 1 := by
  show ((uu _ x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 u = _
  rw [nonUnitalUnitsMap_val]; exact add_zero (1 : u.adicCompletion F)

theorem pF_uF_of_ne (u v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) (h : u ≠ v) : pF u (uF v x) = 1 :=
  Units.ext ((finiteLocalIdele_snd_eq_one_add_single v u x).trans (by rw [RestrictedProduct.single_eq_of_ne' _ _ h.symm, add_zero]; rfl))

theorem pF_uF_eq_self (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : pF v (uF v x) = x :=
  Units.ext ((finiteLocalIdele_snd_eq_one_add_single v v x).trans (by rw [RestrictedProduct.single_eq_same]; ring))

theorem infiniteComponent_finiteLocalIdele (w : InfinitePlace F) (v : RamanujanSelberg.Pl F) (x : (v.adicCompletion F)ˣ) : pI w (uF v x) = 1 :=
  Units.ext (finiteLocalIdele_fst_apply v x w)

theorem pF_uI_eq_one {𝕜 : Type} [RCLike 𝕜] (u : RamanujanSelberg.Pl F) (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    pF u (uI w e x) = 1 := Units.ext (infiniteLocalIdele_snd_apply w e x u)

theorem infiniteComponent_infiniteLocalIdele_of_ne {𝕜 : Type} [RCLike 𝕜] (w' w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) (h : w' ≠ w) :
    pI w' (uI w e x) = 1 :=
  Units.ext ((uI_infinite_component w e x w').trans (by rw [Pi.single_eq_of_ne h, add_zero]; rfl))

theorem infiniteComponent_infiniteLocalIdele_self {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (e : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    e (pI w (uI w e x) : w.Completion) = x := by
  show e (((uI w e x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).1 w) = x
  rw [uI_infinite_component, Pi.single_eq_same, map_add, RingEquiv.apply_symm_apply, map_one]; ring

end ArtinGaloisProofs.HeckeCharacterApproximation₂
