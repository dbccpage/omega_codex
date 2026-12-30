import Gln.ArtinConjecture.GaloisFields.Adeles.HeckeCharacterApproximation.ArchimedeanCharacters
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.Families.LevelSubgroups.ClosedSubmonoid
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HeckeCharacterApproximation₂
open ArtinGaloisProofs.HeckeCharacterOfForm
set_option linter.unusedSectionVars false

variable {F : Type} [Field F] [NumberField F]

def LocalProductSubgroup (T : Finset (RamanujanSelberg.Pl F)) : Subgroup (RamanujanSelberg.Ad F)ˣ where
  carrier := ArtinGalois.LocalGlobalCompatibilityInputs.IdelesSupportedOn T
  mul_mem' {a b} ha hb v hv := by
    have h : ((a * b : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 v = (a : RamanujanSelberg.Ad F).2 v * (b : RamanujanSelberg.Ad F).2 v := rfl
    show ((a * b : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 v = 1
    rw [h, ha v hv, hb v hv, one_mul]
  one_mem' v _ := rfl
  inv_mem' {a} ha v hv := by
    have h : (a : RamanujanSelberg.Ad F).2 v * ((a⁻¹ : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F).2 v = 1 :=
      congrArg (fun y : RamanujanSelberg.Ad F => y.2 v) a.mul_inv
    rw [ha v hv, one_mul] at h
    exact h

theorem finiteLocalIdele_mem_localProductSubgroup {T : Finset (RamanujanSelberg.Pl F)} {v : RamanujanSelberg.Pl F} (hv : v ∈ T) (x : (v.adicCompletion F)ˣ) : uF v x ∈ LocalProductSubgroup T :=
  fun u hu => congrArg Units.val (pF_uF_of_ne u v x fun h => hu (h ▸ hv))

theorem infiniteLocalIdele_mem_localProductSubgroup {𝕜 : Type} [RCLike 𝕜] (T : Finset (RamanujanSelberg.Pl F)) (w : InfinitePlace F) (ε : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    uI w ε x ∈ LocalProductSubgroup T := fun u _ => infiniteLocalIdele_snd_apply w ε x u

def ιI {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (ε : w.Completion ≃+* 𝕜) (y : 𝕜) : RamanujanSelberg.Ad F :=
  (Pi.single (M := fun w : InfinitePlace F => w.Completion) w (ε.symm y), 0)

theorem infiniteLocalIdele_val {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (ε : w.Completion ≃+* 𝕜) (x : 𝕜ˣ) :
    ((uI w ε x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F) = 1 + ιI w ε ((x : 𝕜) - 1) := by
  show ((uu _ x : (RamanujanSelberg.Ad F)ˣ) : RamanujanSelberg.Ad F) = _
  rw [nonUnitalUnitsMap_val]; rfl

theorem continuous_infiniteLocalIdele {𝕜 : Type} [RCLike 𝕜] (w : InfinitePlace F) (ε : w.Completion ≃+* 𝕜) (hε : Continuous ε.symm) :
    Continuous (uI (F := F) w ε) := by
  have hc : Continuous (Units.val ∘ uI (F := F) w ε) := by
    have e : (Units.val ∘ uI (F := F) w ε) = fun x : 𝕜ˣ => (1 : RamanujanSelberg.Ad F) + ιI w ε ((x : 𝕜) - 1) :=
      funext (infiniteLocalIdele_val w ε)
    have hι : Continuous (ιI (F := F) w ε) := ((continuous_single w).comp hε).prodMk continuous_const
    rw [e]
    exact continuous_const.add (hι.comp (Units.continuous_val.sub continuous_const))
  refine Units.continuous_iff.2 ⟨hc, ?_⟩
  convert hc.comp continuous_inv using 1
  funext x
  simp [map_inv]

theorem cont_mk0 {X 𝕜 : Type} [TopologicalSpace X] [RCLike 𝕜] {f : X → 𝕜} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    Continuous (fun x => Units.mk0 (f x) (h0 x)) :=
  Units.continuous_iff.2 ⟨hf, by simp only [Units.val_inv_eq_inv_val, Units.val_mk0]; exact hf.inv₀ h0⟩

def uO (v : RamanujanSelberg.Pl F) (k : (v.adicCompletionIntegers F)ˣ) : (RamanujanSelberg.Ad F)ˣ :=
  uF v (Units.map ((v.adicCompletionIntegers F).subtype : _ →* _) k)

theorem continuous_uO (v : RamanujanSelberg.Pl F) : Continuous (uO v) := by
  have e : uO v = fun k => Units.map inR (one_at v k) := funext fun k => (one_at_eq v k).symm
  rw [e]
  exact (Continuous.units_map _ inR_cont).comp (Continuous.units_map _ (by first | exact ((continuous_mulSingle v)) | apply ((continuous_mulSingle v)) | (unfold MvPolynomial.coeff at *; exact ((continuous_mulSingle v)))))

instance instCompactSpaceSubtypeAdicCompletionRingOfIntegersMemValuationSubringAdicCompletionIntegers_artinConjecture (v : RamanujanSelberg.Pl F) : CompactSpace (v.adicCompletionIntegers F) :=
  isCompact_iff_compactSpace.1 (ArtinGaloisProofs.LevelSubgroupCompactOpen.int_compact v)

end ArtinGaloisProofs.HeckeCharacterApproximation₂
