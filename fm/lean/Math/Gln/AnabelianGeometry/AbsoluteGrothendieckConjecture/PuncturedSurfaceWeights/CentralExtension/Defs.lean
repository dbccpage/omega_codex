import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.GenusBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceWeights.OrthogonalProcyclicFiniteness.EdgeCount.VertexExtension

namespace AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.ProcyclicUniformWeights.OrthogonalProcyclicFiniteness₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section E
variable {F : Type} [Group F] [TopologicalSpace F]

theorem contHomZMod_map_mul (l : locallyConstantHomsZMod p F) (x y : F) :
    (l : F → ZMod p) (x * y) = (l : F → ZMod p) x + (l : F → ZMod p) y := l.2.2 x y

theorem contHomZMod_map_one (l : locallyConstantHomsZMod p F) : (l : F → ZMod p) 1 = 0 := by
  have e := contHomZMod_map_mul p l 1 1
  rw [mul_one] at e
  linear_combination -e

theorem contHomZMod_map_inv (l : locallyConstantHomsZMod p F) (x : F) : (l : F → ZMod p) x⁻¹ = - (l : F → ZMod p) x := by
  have e := contHomZMod_map_mul p l x x⁻¹
  rw [mul_inv_cancel, contHomZMod_map_one] at e
  linear_combination -e

def cupExtension (l l' : locallyConstantHomsZMod p F) : Type := F × ZMod p

variable {p}
variable (l l' : locallyConstantHomsZMod p F)

def cupExtensionMk (x : F) (c : ZMod p) : cupExtension p l l' := (x, c)
def cupExtensionFst (e : cupExtension p l l') : F := Prod.fst (β := ZMod p) e
def cupExtensionSnd (e : cupExtension p l l') : ZMod p := Prod.snd (α := F) e

@[simp] theorem cupExtensionFst_mk (x : F) (c : ZMod p) : cupExtensionFst l l' (cupExtensionMk l l' x c) = x := rfl
@[simp] theorem cupExtensionSnd_mk (x : F) (c : ZMod p) : cupExtensionSnd l l' (cupExtensionMk l l' x c) = c := rfl

theorem cupExtension_ext_iff (e e' : cupExtension p l l') : e = e' ↔ cupExtensionFst l l' e = cupExtensionFst l l' e' ∧ cupExtensionSnd l l' e = cupExtensionSnd l l' e' :=
  Prod.ext_iff

theorem cupExtensionMk_fst_snd (e : cupExtension p l l') : cupExtensionMk l l' (cupExtensionFst l l' e) (cupExtensionSnd l l' e) = e := rfl

instance instMulCupExtension : Mul (cupExtension p l l') :=
  ⟨fun a b => cupExtensionMk l l' (cupExtensionFst l l' a * cupExtensionFst l l' b)
    (cupExtensionSnd l l' a + cupExtensionSnd l l' b + (l : F → ZMod p) (cupExtensionFst l l' a) * (l' : F → ZMod p) (cupExtensionFst l l' b))⟩
instance instOneCupExtension : One (cupExtension p l l') := ⟨cupExtensionMk l l' 1 0⟩
instance instInvCupExtension : Inv (cupExtension p l l') :=
  ⟨fun a => cupExtensionMk l l' (cupExtensionFst l l' a)⁻¹
    (- cupExtensionSnd l l' a + (l : F → ZMod p) (cupExtensionFst l l' a) * (l' : F → ZMod p) (cupExtensionFst l l' a))⟩

@[simp] theorem cupExtensionFst_mul (a b : cupExtension p l l') : cupExtensionFst l l' (a * b) = cupExtensionFst l l' a * cupExtensionFst l l' b := rfl
@[simp] theorem cupExtensionSnd_mul (a b : cupExtension p l l') : cupExtensionSnd l l' (a * b) =
    cupExtensionSnd l l' a + cupExtensionSnd l l' b + (l : F → ZMod p) (cupExtensionFst l l' a) * (l' : F → ZMod p) (cupExtensionFst l l' b) := rfl
@[simp] theorem cupExtensionFst_one : cupExtensionFst l l' (1 : cupExtension p l l') = 1 := rfl
@[simp] theorem cupExtensionSnd_one : cupExtensionSnd l l' (1 : cupExtension p l l') = 0 := rfl
@[simp] theorem cupExtensionFst_inv (a : cupExtension p l l') : cupExtensionFst l l' a⁻¹ = (cupExtensionFst l l' a)⁻¹ := rfl
@[simp] theorem cupExtensionSnd_inv (a : cupExtension p l l') : cupExtensionSnd l l' a⁻¹ =
    - cupExtensionSnd l l' a + (l : F → ZMod p) (cupExtensionFst l l' a) * (l' : F → ZMod p) (cupExtensionFst l l' a) := rfl

instance instGroupCupExtension : Group (cupExtension p l l') :=
  Group.ofLeftAxioms
    (fun a b c => by
      rw [cupExtension_ext_iff]
      refine ⟨by simp [mul_assoc], ?_⟩
      simp only [cupExtensionSnd_mul, cupExtensionFst_mul, contHomZMod_map_mul]
      ring)
    (fun a => by
      rw [cupExtension_ext_iff]
      refine ⟨by simp, ?_⟩
      simp [contHomZMod_map_one])
    (fun a => by
      rw [cupExtension_ext_iff]
      refine ⟨by simp, ?_⟩
      simp only [cupExtensionSnd_mul, cupExtensionSnd_inv, cupExtensionFst_inv, contHomZMod_map_inv, cupExtensionSnd_one]
      ring)

instance instTopologicalSpaceCupExtension : TopologicalSpace (cupExtension p l l') := inferInstanceAs (TopologicalSpace (F × ZMod p))

theorem continuous_cupExtensionFst : Continuous (cupExtensionFst l l') := continuous_fst
theorem continuous_cupExtensionSnd : Continuous (cupExtensionSnd l l') := continuous_snd

instance instIsTopologicalGroupCupExtension [IsTopologicalGroup F] : IsTopologicalGroup (cupExtension p l l') := by
  have hl : Continuous (l : F → ZMod p) := l.2.1.continuous
  have hl' : Continuous (l' : F → ZMod p) := l'.2.1.continuous
  refine { continuous_mul := ?_, continuous_inv := ?_ }
  · show Continuous (fun ab : (F × ZMod p) × (F × ZMod p) =>
      ((ab.1.1 * ab.2.1 : F), ab.1.2 + ab.2.2 + (l : F → ZMod p) ab.1.1 * (l' : F → ZMod p) ab.2.1))
    refine (continuous_fst.fst.mul continuous_snd.fst).prodMk ?_
    exact (continuous_of_discreteTopology (f := fun q : (ZMod p × ZMod p) × (ZMod p × ZMod p) =>
      q.1.1 + q.1.2 + q.2.1 * q.2.2)).comp ((continuous_fst.snd.prodMk continuous_snd.snd).prodMk
        ((hl.comp continuous_fst.fst).prodMk (hl'.comp continuous_snd.fst)))
  · show Continuous (fun a : F × ZMod p =>
      ((a.1)⁻¹, - a.2 + (l : F → ZMod p) a.1 * (l' : F → ZMod p) a.1))
    refine continuous_fst.inv.prodMk ?_
    exact (continuous_of_discreteTopology (f := fun q : ZMod p × (ZMod p × ZMod p) =>
      - q.1 + q.2.1 * q.2.2)).comp (continuous_snd.prodMk
        ((hl.comp continuous_fst).prodMk (hl'.comp continuous_fst)))

instance instCompactSpaceCupExtension [CompactSpace F] : CompactSpace (cupExtension p l l') :=
  inferInstanceAs (CompactSpace (F × ZMod p))
instance instT2SpaceCupExtension [T2Space F] : T2Space (cupExtension p l l') := inferInstanceAs (T2Space (F × ZMod p))
instance instTotallyDisconnectedCentralExtension [TotallyDisconnectedSpace F] : TotallyDisconnectedSpace (cupExtension p l l') :=
  inferInstanceAs (TotallyDisconnectedSpace (F × ZMod p))

def cupExtensionProj : cupExtension p l l' →* F where
  toFun := cupExtensionFst l l'
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem cupExtensionProj_apply (e : cupExtension p l l') : cupExtensionProj l l' e = cupExtensionFst l l' e := rfl
theorem continuous_cupExtensionProj : Continuous (cupExtensionProj l l') := continuous_cupExtensionFst l l'
theorem cupExtensionProj_surjective : Function.Surjective (cupExtensionProj l l') := fun x => ⟨cupExtensionMk l l' x 0, rfl⟩
end E


def intersectionFormModP {F : Type} [Group F] {g : ℕ} (a b : Fin g → (⊤ : Subgroup F)) (l l' : F → ZMod p) :
    ZMod p :=
  ∑ j, (l (a j) * l' (b j) - l (b j) * l' (a j))

def vertexPreimageHomsExtend : Prop :=
  ∀ (F Gt : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] [Group Gt] [TopologicalSpace Gt] [IsTopologicalGroup Gt]
    [CompactSpace Gt] [T2Space Gt] [TotallyDisconnectedSpace Gt] (π : Gt →* F), Continuous π →
    Function.Surjective π → ∀ (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V]
    [CompactSpace V] [T2Space V] [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V),
    isProfiniteTreeModP p c V o t → ∀ (Ω : Type) (r : Ω → V), (∀ w, ∃ ω, ∃ x : F, x • r ω = w) →
    (∀ ω ω' (x : F), x • r ω = r ω' → ω = ω') → ∀ h : Ω → Gt → ZMod p,
    (∀ ω, isLocallyConstantHomZMod p ((MulAction.stabilizer F (r ω)).comap π) (h ω)) →
    (∀ i ω ω' (x x' : Gt), π x • r ω = t (baseEdge c i) → π x' • r ω' = o (baseEdge c i) →
      ∀ y ∈ (Cyc (c i)).comap π, h ω (x⁻¹ * y * x) = h ω' (x'⁻¹ * y * x')) →
    ∃ χ : Gt → ZMod p, IsLocallyConstant χ ∧ (∀ x y, χ (x * y) = χ x + χ y) ∧
      ∀ ω, ∀ y ∈ (MulAction.stabilizer F (r ω)).comap π, χ y = h ω y

def centralRetractionKillsForm : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)),
    SurfSys p ⊤ g a b → ∀ (l l' : locallyConstantHomsZMod p F) (ch : cupExtension p l l' → ZMod p),
    (∀ e e', ch (e * e') = ch e + ch e') → (∀ s, ch (cupExtensionMk l l' 1 s) = s) →
    intersectionFormModP p a b l l' = 0

def vertexVanishingHomsIsotropic : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfSys p ⊤ g a b →
    ∀ (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t → Nonempty V →
    ∀ l ∈ homsVanishingOnStabilizers p F V, ∀ l' ∈ homsVanishingOnStabilizers p F V, intersectionFormModP p a b l l' = 0

def vertexVanishingHomsDimLeGenus : Prop :=
  ∀ (F : Type) [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [CompactSpace F] [T2Space F]
    [TotallyDisconnectedSpace F] (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)), SurfSys p ⊤ g a b →
    ∀ (k : ℕ) (c : Fin k → F) (V : Type) [TopologicalSpace V] [CompactSpace V] [T2Space V]
    [MulAction F V] [ContinuousSMul F V] (o t : procyclicCosetSpace c → V), isProfiniteTreeModP p c V o t → Nonempty V →
    Module.finrank (ZMod p) (homsVanishingOnStabilizers p F V) ≤ g
end
end AbsoluteGrothendieck.CuspedSurfaceGroupWeights.KX
