import Gln.ArtinConjecture.GaloisFields.Statements.CohomologyComparison.FiniteModelGalois
import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Boundaries
import Mathlib.RingTheory.Congruence.Defs
set_option autoImplicit false
set_option maxHeartbeats 800000
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainEndomorphismSymmetrisation
open ArtinGalois.Fam

variable {A : Type} [CommRing A] {rk : ℕ → ℕ} (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A)

def ChainEndomorphismSubring : Subring (∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A) where
  carrier := {F | IsCM d d F}
  mul_mem' := fun {F G} hF hG i => by
    simp only [Pi.mul_apply]
    rw [← Matrix.mul_assoc, hF i, Matrix.mul_assoc, hG i, ← Matrix.mul_assoc]
  one_mem' := fun i => by simp
  add_mem' := fun {F G} hF hG i => by simp only [Pi.add_apply, Matrix.mul_add, Matrix.add_mul, hF i, hG i]
  zero_mem' := fun i => by simp
  neg_mem' := fun {F} hF i => by simp only [Pi.neg_apply, Matrix.mul_neg, Matrix.neg_mul, hF i]

def hCon : RingCon (ChainEndomorphismSubring d) where
  r F G := ChainHomotopic d F.1 G.1
  iseqv := {
    refl := fun F => ⟨fun _ => 0, by simp, fun i => by simp⟩
    symm := fun {F G} ⟨h, h0, hs⟩ => ⟨fun i => -h i, by rw [Matrix.neg_mul, ← h0, neg_sub],
      fun i => by rw [Matrix.mul_neg, Matrix.neg_mul, ← neg_add, ← hs i, neg_sub]⟩
    trans := fun {F G H} ⟨h, h0, hs⟩ ⟨k, k0, ks⟩ => ⟨fun i => h i + k i,
      by rw [Matrix.add_mul, ← h0, ← k0, sub_add_sub_cancel],
      fun i => by rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, ← hs i, ← ks i, sub_add_sub_cancel]⟩ }
  add' := by
    rintro F F' G G' ⟨h, h0, hs⟩ ⟨k, k0, ks⟩
    refine ⟨fun i => h i + k i, ?_, fun i => ?_⟩
    · show (F.1 0 + G.1 0) - (F'.1 0 + G'.1 0) = _
      rw [Matrix.add_mul, ← h0, ← k0, add_sub_add_comm]
    · show (F.1 (i + 1) + G.1 (i + 1)) - (F'.1 (i + 1) + G'.1 (i + 1)) = _
      rw [Matrix.mul_add, Matrix.add_mul, add_add_add_comm, ← hs i, ← ks i, add_sub_add_comm]
  mul' := by
    rintro F F' G G' ⟨h, h0, hs⟩ ⟨k, k0, ks⟩
    have hG : ∀ i, d i * G.1 i = G.1 (i + 1) * d i := fun i => G.2 i
    have hF : ∀ i, d i * F'.1 i = F'.1 (i + 1) * d i := fun i => F'.2 i
    refine ⟨fun i => h i * G.1 (i + 1) + F'.1 i * k i, ?_, fun i => ?_⟩
    · show F.1 0 * G.1 0 - F'.1 0 * G'.1 0 = _
      rw [Matrix.add_mul, Matrix.mul_assoc (h 0), ← hG 0, ← Matrix.mul_assoc, ← h0, Matrix.mul_assoc, ← k0,
        Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    · show F.1 (i + 1) * G.1 (i + 1) - F'.1 (i + 1) * G'.1 (i + 1) = _
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc (h (i + 1)), ← hG (i + 1), ← Matrix.mul_assoc (d i),
        ← Matrix.mul_assoc (h (i + 1)), ← Matrix.mul_assoc (d i) (F'.1 i), hF i, Matrix.mul_assoc (F'.1 (i + 1)) (d i),
        Matrix.mul_assoc (F'.1 (i + 1)) (k (i + 1)), add_add_add_comm, ← Matrix.add_mul, ← Matrix.mul_add, ← hs i,
        ← ks i, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]

abbrev HomotopyEndomorphismRing : Type := (hCon d).Quotient

def cls {F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hF : IsCM d d F) : HomotopyEndomorphismRing d := (hCon d).mk' ⟨F, hF⟩

theorem cls_eq {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hF : IsCM d d F) (hG : IsCM d d G) :
    cls d hF = cls d hG ↔ ChainHomotopic d F G := (hCon d).eq

variable {R : Type} [CommRing R] (φ : A →+* R)

theorem matrixFamiliesHomotopic_map {F G : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (h : ChainHomotopic d F G) :
    MatrixFamiliesHomotopic (fun i => (d i).map φ) (fun i => (d i).map φ) (fun i => (F i).map φ) (fun i => (G i).map φ) := by
  obtain ⟨h, h0, hs⟩ := h
  refine ⟨fun i => (h i).map φ, ?_, fun i => ?_⟩
  · simp only
    rw [← Matrix.map_sub φ (map_sub φ), ← Matrix.map_mul, h0]
  · simp only
    rw [← Matrix.map_sub φ (map_sub φ), ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add φ (map_add φ), hs i]

def fibreCohomologyAction (i : ℕ) (F : ChainEndomorphismSubring d) : Module.End R (MatrixComplexCohomology (fun i => (d i).map φ) i) := cohomologyMapOfChainMap (IsCM.map F.2 φ) i

theorem fibreCohomologyAction_mk (i : ℕ) (F : ChainEndomorphismSubring d) (x : Fin (rk i) → R) (hx : x ∈ Cy (fun i => (d i).map φ) i) :
    fibreCohomologyAction d φ i F (Submodule.Quotient.mk ⟨x, hx⟩) =
      Submodule.Quotient.mk ⟨(F.1 i).map φ *ᵥ x, mulVec_mem_matrixComplexCycles (IsCM.map F.2 φ) i x hx⟩ :=
  ArtinGaloisProofs.IdempotentComplexCone.cohomologyMap_mk_eq_mk_mulVec _ i x hx

def act (i : ℕ) : HomotopyEndomorphismRing d →+* Module.End R (MatrixComplexCohomology (fun i => (d i).map φ) i) where
  toFun := Quotient.lift (fibreCohomologyAction d φ i) fun F G h => ArtinGaloisProofs.IdempotentComplexCone.hmapF_eq_of_homotopic₂ _ _ (matrixFamiliesHomotopic_map d φ h) i
  map_one' := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (fibreCohomologyAction_mk d φ i 1 x hx).trans (congrArg _ (Subtype.ext ?_))
    show ((1 : Matrix (Fin (rk i)) (Fin (rk i)) A).map φ) *ᵥ x = x
    rw [Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec]
  map_mul' := by
    rintro ⟨F⟩ ⟨G⟩
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (fibreCohomologyAction_mk d φ i (F * G) x hx).trans ?_
    rw [Module.End.mul_apply]
    show _ = fibreCohomologyAction d φ i F (fibreCohomologyAction d φ i G (Submodule.Quotient.mk ⟨x, hx⟩))
    rw [fibreCohomologyAction_mk, fibreCohomologyAction_mk]
    refine congrArg _ (Subtype.ext ?_)
    show (F.1 i * G.1 i).map φ *ᵥ x = _
    rw [Matrix.map_mul]
    exact (Matrix.mulVec_mulVec _ _ _).symm
  map_zero' := by
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (fibreCohomologyAction_mk d φ i 0 x hx).trans ?_
    rw [LinearMap.zero_apply, ← Submodule.Quotient.mk_zero]
    refine congrArg _ (Subtype.ext ?_)
    show ((0 : Matrix (Fin (rk i)) (Fin (rk i)) A).map φ) *ᵥ x = 0
    rw [Matrix.map_zero φ (map_zero φ), Matrix.zero_mulVec]
  map_add' := by
    rintro ⟨F⟩ ⟨G⟩
    refine LinearMap.ext fun z => ?_
    obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine (fibreCohomologyAction_mk d φ i (F + G) x hx).trans ?_
    show _ = fibreCohomologyAction d φ i F _ + fibreCohomologyAction d φ i G _
    rw [fibreCohomologyAction_mk, fibreCohomologyAction_mk, ← Submodule.Quotient.mk_add]
    refine congrArg _ (Subtype.ext ?_)
    show (F.1 i + G.1 i).map φ *ᵥ x = _
    rw [Matrix.map_add φ (map_add φ), Matrix.add_mulVec]
    rfl

theorem act_cls (i : ℕ) {F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hF : IsCM d d F) :
    act d φ i (cls d hF) = cohomologyMapOfChainMap (IsCM.map hF φ) i := rfl

theorem act_smul (i : ℕ) (a : A) {F : ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A} (hF : IsCM d d F)
    (haF : IsCM d d fun i => a • F i) : act d φ i (cls d haF) = φ a • act d φ i (cls d hF) := by
  refine LinearMap.ext fun z => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  refine (fibreCohomologyAction_mk d φ i ⟨_, haF⟩ x hx).trans ?_
  show _ = φ a • fibreCohomologyAction d φ i ⟨_, hF⟩ _
  rw [fibreCohomologyAction_mk, ← Submodule.Quotient.mk_smul]
  refine congrArg _ (Subtype.ext ?_)
  show (a • F i).map φ *ᵥ x = φ a • ((F i).map φ *ᵥ x)
  rw [← Matrix.smul_mulVec]
  congr 1
  ext r s
  simp

end ArtinGaloisProofs.ChainEndomorphismSymmetrisation
