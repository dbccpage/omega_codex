import Gln.AbelianVarieties.UniformBounds.TorsionCoordinates
import Gln.AbelianVarieties.UniformBounds.Torsion.TateMatrixModN

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.TateGaloisTorsionMatrix
open AbelianTheorem CategoryTheory AlgebraicGeometry MonObj AbelianUniformBounds Matrix

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ}

theorem tate_for_varieties_of_dual (Φ : Fr A g) (Φ' : Fr B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : HasTatePropertyBound Φ.L Φ'.L X) :
    Tate X A B := by
  obtain ⟨N, hN0, hNX, hN⟩ := hT
  refine ⟨N, hN0, hNX, fun n hn φ hφ hgal => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have htor : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.tors m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := exists_matrix_zmod_of_mul_on_torsion (Φ.t m) (Φ'.t m) (Φ.tors m).2 (Φ'.tors m).1 (Φ'.tors m).2 hφ
  have hc : ∀ s, M * rd m (Φ.L.ρ s) = rd m (Φ'.L.ρ s) * M := by
    intro s
    refine matrix_zmod_ext_of_injective (Φ'.t m) (Φ'.tors m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact hgal s _ (htor p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.tors m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem image_for_varieties_of_dual (Φ : Fr A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : Img Φ.L X) :
    Image X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, hN0, hNX, hN⟩ := hI m
  refine ⟨N, hN0, hNX, fun φ hφ hcom => ?_⟩
  have htor : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.tors m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := exists_matrix_zmod_of_mul_on_torsion (Φ.t m) (Φ.t m) (Φ.tors m).2 (Φ.tors m).1 (Φ.tors m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * zc (ZMod m) u = zc (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine matrix_zmod_ext_of_injective (Φ.t m) (Φ.tors m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := hcom f (Φ.t m (Multiplicative.ofAdd p)) (htor p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.tors m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end AbelianUniformBounds.P.TateGaloisTorsionMatrix

theorem AbelianUniformBounds.P.tateTorsionTransfer_holds₂ : AbelianUniformBounds.TateTorsionTransfer := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨AbelianUniformBounds.P.TateGaloisTorsionMatrix.tate_for_varieties_of_dual Φ Φ' X, AbelianUniformBounds.P.TateGaloisTorsionMatrix.image_for_varieties_of_dual Φ X⟩
