import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Induction.Main
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.BlockStrata.Shapiro
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.ParabolicInduction.ParabolicGroup
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Strata.Main
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.StrataBlockAnnihilation
open Function CategoryTheory ArtinAllFields.Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.FlagStrata ArtinAllFields.EF.Sh ArtinAllFields.EF.Sh.Par

variable {p N M : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K]

section levi
variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite)

include fin in
theorem exists_levi' : ∃ ι : GA K M →* GA K N, Continuous ι ∧ ∀ v g, (evG v (ι g)).val =
    if v ∈ B.V then 1 + (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)).submatrix id (B.idx v) * ((evG v g).val - 1) *
      (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)).submatrix (B.idx v) id else 1 := by
  let L (A : Type) [CommRing A] (v) := (1 : Matrix (Fin N) (Fin N) A).submatrix id (B.idx v)
  let L' (A : Type) [CommRing A] (v) := (1 : Matrix (Fin N) (Fin N) A).submatrix (B.idx v) id
  have key (v : Pl K) : ∃ φ : GA K M →* Matrix (Fin N) (Fin N) (v.adicCompletion K),
      ∀ g, φ g = 1 + L (v.adicCompletion K) v * ((evG v g).val - 1) * L' (v.adicCompletion K) v := by
    refine ⟨⟨⟨fun g => 1 + L (v.adicCompletion K) v * ((evG v g).val - 1) * L' (v.adicCompletion K) v, ?_⟩, fun a b => ?_⟩, fun _ => rfl⟩
    · simp
    have e (m : Matrix (Fin M) (Fin N) (v.adicCompletion K)) : L' (v.adicCompletion K) v * (L (v.adicCompletion K) v * m) = m := by
      rw [← Matrix.mul_assoc, ← Matrix.submatrix_mul _ _ _ _ _ bijective_id, mul_one, Matrix.submatrix_one _ (idx_mono B v).injective, Matrix.one_mul]
    simp only [map_mul, Units.val_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.one_mul, Matrix.mul_one, e]
    abel
  choose φ hφ using key
  obtain ⟨ι, c, e⟩ := glue fin (fun v (g : GA K M) => 1 + L (Af K) v * (g.val - 1) * L' (Af K) v)
    (fun _ => continuous_const.add ((continuous_const.matrix_mul (Units.continuous_val.sub continuous_const)).matrix_mul continuous_const))
    (fun v => if v ∈ B.V then φ v else 1) fun v g => by
      split_ifs <;> simp [hφ, Matrix.map_add, Matrix.map_sub, L, L', ← Matrix.submatrix_map, val_evalGL]
  exact ⟨ι, c, fun v g => by rw [e]; split_ifs <;> simp [hφ, L, L']⟩

def blockLeviEmbedding : GA K M →* GA K N := Classical.choose (exists_levi' B fin)

def blockProjection₃ : Par.blockParabolicSubgroup₃ B →* GA K M := Classical.choose (Par.exists_proj X fin)
def offBlockDiagonal : Par.blockParabolicSubgroup₃ B →* Fin N → (Af K)ˣ := Classical.choose (Classical.choose_spec (Par.exists_proj X fin))

theorem isTri_blockProjection (b : Par.blockParabolicSubgroup₃ B) : B.IsTri X b (blockProjection₃ X B fin b) (offBlockDiagonal X B fin b) :=
  (Classical.choose_spec (Classical.choose_spec (Par.exists_proj X fin))).2.2 b

theorem blockLeviEmbedding_spec : Continuous (blockLeviEmbedding B fin) ∧ ∀ v g, (evG v (blockLeviEmbedding B fin g)).val =
    if v ∈ B.V then 1 + (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)).submatrix id (B.idx v) * ((evG v g).val - 1) *
      (1 : Matrix (Fin N) (Fin N) (v.adicCompletion K)).submatrix (B.idx v) id else 1 :=
  Classical.choose_spec (exists_levi' B fin)

end levi

section stab
variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite) (S : Set (Pl K))

def stabAt (J : Subgroup (GA K M)) : Subgroup (GA K N) :=
  StratumShapiroLemma.stab p S B ⊓ ((J.comap (blockProjection₃ X B fin)).map (Par.blockParabolicSubgroup₃ B).subtype).comap (part S)

def stabToParabolic (J : Subgroup (GA K M)) : stabAt X B fin S J →* Par.blockParabolicSubgroup₃ B :=
  ((part S).comp (stabAt X B fin S J).subtype).codRestrict (Par.blockParabolicSubgroup₃ B) fun b =>
    (Subgroup.mem_inf.1 (Subgroup.mem_inf.1 b.2).1).1

variable (R : Type) [CommRing R] [Algebra ℤ_[p] R] (δ : Fin N → (Af K)ˣ →* Rˣ)

def chiAt (J : Subgroup (GA K M)) : stabAt X B fin S J →* Rˣ :=
  (X.wt S δ).comp ((offBlockDiagonal X B fin).comp (stabToParabolic X B fin S J)) *
    ((Par.nu R X B).comp ((blockProjection₃ X B fin).comp (stabToParabolic X B fin S J)))⁻¹

end stab

section cell
variable (X : Side p K) (S : Set (Pl K)) (B : Blk N M K) (T : Fin N → Set (Pl K))

def blockCoordinatePlaces (z : Fin N × Fin N) : Set (Pl K) :=
  {v | (v ∈ T z.1 ∧ v ∉ T z.2) ∧ (v ∈ S → Low X v z.1 z.2 ∨ (B.Has v z.1 ∧ B.Has v z.2))}

def cell' : Submodule (Af K) (Fin N × Fin N → Af K) where
  carrier := {x | ∀ z, idem (blockCoordinatePlaces X S B T z) * x z = x z}
  zero_mem' := by simp
  add_mem' a b z := by simp [mul_add, a z, b z]
  smul_mem' r _ a z := by simp [mul_left_comm _ r, a z]

def toCell' (x : parab (prj_sq T)) : cell' X S B T :=
  ⟨fun z => idem (blockCoordinatePlaces X S B T z) * x.1.1 z.1 z.2, fun z => by rw [← mul_assoc, idem_sq]⟩

def ofCell' : AddChar (cell' X S B T) (parab (prj_sq T)) :=
  (un _).compAddMonoidHom (.mk' (fun q => .of fun i j => q.1 (i, j)) fun _ _ => rfl)

def RadicalEntryCondition (m : ℕ) (v : Pl K) (i j : Fin N) (x : v.adicCompletion K) : Prop :=
  if v ∈ S then (if B.Has v i ∧ B.Has v j then Valued.v x ≤ Valued.v ((m : ℕ) : v.adicCompletion K) else (Low X v i j → x = 0))
  else Valued.v x ≤ 1

def cellLattice (m : ℕ) : AddSubgroup (cell' X S B T) where
  carrier := {q | ∀ z, ∀ v ∈ blockCoordinatePlaces X S B T z, RadicalEntryCondition X S B m v z.1 z.2 (ev v (q.1 z))}
  zero_mem' z v _ := by
    simp only [RadicalEntryCondition, ZeroMemClass.coe_zero, Pi.zero_apply, map_zero, Valuation.map_zero, zero_le', implies_true]
    split_ifs <;> trivial
  add_mem' {a b} ha hb z v hv := by
    have h1 := ha z v hv
    have h2 := hb z v hv
    simp only [RadicalEntryCondition, Submodule.coe_add, Pi.add_apply, map_add] at h1 h2 ⊢
    split_ifs at h1 h2 ⊢
    · exact (Valuation.map_add _ _ _).trans (max_le h1 h2)
    · intro l; rw [h1 l, h2 l, add_zero]
    · exact (Valuation.map_add _ _ _).trans (max_le h1 h2)
  neg_mem' {a} ha z v hv := by
    have h1 := ha z v hv
    simp only [RadicalEntryCondition, NegMemClass.coe_neg, Pi.neg_apply, map_neg, Valuation.map_neg] at h1 ⊢
    split_ifs at h1 ⊢
    · exact h1
    · intro l; rw [h1 l, neg_zero]
    · exact h1

end cell

variable (X : Side p K) (B : Blk N M K) (fin : B.V.Finite)

def nuK (T : Fin N → Set (Pl K)) (k : GA K M) : parab (prj_sq T) →* GA K N :=
  (MulAut.conj (blockLeviEmbedding B fin k)⁻¹).toMonoidHom.comp (X.nat.comp (parab (prj_sq T)).subtype)

def stratumCosets (A₁ A : Set (Pos K)) (k : ℕ) (H : Subgroup (GA K N)) : Set (GA K N ⧸ H) :=
  QuotientGroup.mk '' (allowSet X A (EndAndLeviPositions.stp N K k) \ allowSet X A₁ (EndAndLeviPositions.stp N K k))

def orb (T : Fin N → Set (Pl K)) (b : GA K N) (κ : GA K M) (H : Subgroup (GA K N)) : Set (GA K N ⧸ H) :=
  Set.range fun x : parab (prj_sq T) => (↑(X.nat b * blockLeviEmbedding B fin κ * nuK X B fin T κ x) : GA K N ⧸ H)

end ArtinAllFieldsProofs.StrataBlockAnnihilation
