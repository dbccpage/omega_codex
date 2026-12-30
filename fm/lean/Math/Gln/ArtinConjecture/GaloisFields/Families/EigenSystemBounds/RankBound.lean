import Gln.ArtinConjecture.GaloisFields.Statements.FamilyComplexes.FiniteLevelAndLimit
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ComplexRankBound
open ArtinGalois.Fam
open DworkFamily.St (Ql)
variable {B : Base} {D : Datum B} {c : Coef B}

theorem rk_le_of_retract {R : Type} [CommRing R] [Nontrivial R] {rk rk' : ℕ → ℕ}
    {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R} {dd : ∀ i, d (i + 1) * d i = 0}
    {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) R} {dd' : ∀ i, d' (i + 1) * d' i = 0}
    (h0 : ∀ i, d i = 0) (ι : toCC rk d dd ⟶ toCC rk' d' dd') (π : toCC rk' d' dd' ⟶ toCC rk d dd)
    (h : Homotopy (ι ≫ π) (𝟙 _)) (i : ℕ) : rk i ≤ rk' i := by
  have hz : ∀ a b, (toCC rk d dd).d a b = 0 := by
    intro a b
    by_cases hab : a + 1 = b
    · subst hab
      simp [toCC, CochainComplex.of_d, h0]
      rfl
    · exact (toCC rk d dd).shape a b (by simpa using hab)
  have e := h.comm i
  have e1 : dNext i h.hom = 0 := by simp [dNext, hz]
  have e2 : prevD i h.hom = 0 := by simp [prevD, hz]
  rw [e1, e2, zero_add, zero_add] at e
  have hinj : Function.Injective (ι.f i).hom := by
    intro x y hxy
    have := fun z => congrArg (fun φ => φ.hom z) e
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at this
    have hx := this x
    have hy := this y
    simp at hx hy
    rw [← hx, ← hy, hxy]
  have := le_of_fin_injective (R := R) (n := rk i) (m := rk' i) (ι.f i).hom hinj
  exact this

theorem residueMap_algebraMap₂ (x : WeightIwasawaAlgebra D c) :
    levelAlgebraAugmentation D c 0 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) x) =
      (MonoidAlgebra.liftNCRingHom (RingHom.id c.O) (1 : (WeightGroup D ⧸ (⊤ : OpenSubgroup (WeightGroup D)).toSubgroup) →* c.O)
        fun _ _ => Commute.one_right _) (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightGroup D)) x) := by
  simp only [levelAlgebraAugmentation]
  have key : MonoidAlgebra.liftNCRingHom (RingHom.id (WeightIwasawaAlgebra D c)) (1 : DiamondGroupModPow D 0 →* WeightIwasawaAlgebra D c) (fun _ _ => Commute.one_right _)
      (algebraMap (WeightIwasawaAlgebra D c) (MonoidAlgebra (WeightIwasawaAlgebra D c) (DiamondGroupModPow D 0)) x) = x := by
    simp [MonoidAlgebra.liftNCRingHom, MonoidAlgebra.liftNC_single]
  exact congrArg (fun y => MonoidAlgebra.liftNCRingHom (RingHom.id c.O)
    (1 : (WeightGroup D ⧸ (⊤ : OpenSubgroup (WeightGroup D)).toSubgroup) →* c.O) (fun _ _ => Commute.one_right _)
    (ArtinSoluble.Iwasawa.proj (⊤ : OpenSubgroup (WeightGroup D)) y)) key

theorem residueMap_toLevelZero (n : ℕ) (x : LevelWeightDiamondAlgebra D c n) : levelAlgebraAugmentation D c 0 (sn0 n x) = levelAlgebraAugmentation D c n x := by
  show levelAlgebraAugmentation D c 0 (algebraMap (WeightIwasawaAlgebra D c) (LevelWeightDiamondAlgebra D c 0) _) = _
  rw [residueMap_algebraMap₂]
  rfl

def maxI (D : Datum B) (c : Coef B) : Ideal (LevelWeightDiamondAlgebra D c 0) where
  carrier := {x | InMax D c 0 x}
  zero_mem' := by simp [InMax]
  add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, InMax, map_add, Subring.coe_add] at hx hy ⊢
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  smul_mem' := by
    intro x y hy
    simp only [Set.mem_ofPred_eq, InMax, smul_eq_mul, map_mul, Subring.coe_mul, norm_mul] at hy ⊢
    have hx : ‖((levelAlgebraAugmentation D c 0 x : c.O) : Ql B.p)‖ ≤ 1 := by
      have := (levelAlgebraAugmentation D c 0 x).2.2
      exact_mod_cast this
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx) hy

theorem rk_le (h52 : LevelZeroDirectSummand) (W0 : BasicWeightData D) (hN : D.Neat) (hS : D.LevelSupportedAwayFromP) (C : Cx D c (RamifiedHeckeFunction D c W0)) (hC : C.Spec2 W0)
    (n i : ℕ) : C.rk n i ≤ C.rk 0 i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact le_rfl
  have hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ maxI D c := by
    show InMax D c 0 _
    have hlt : ‖(B.p : Ql B.p)‖ < 1 := by
      rw [show (B.p : Ql B.p) = algebraMap ℚ_[B.p] (Ql B.p) (B.p : ℚ_[B.p]) from (map_natCast _ _).symm, norm_algebraMap']
      exact Padic.norm_p_lt_one
    simp only [InMax, map_pow, map_natCast, SubringClass.coe_natCast, SubmonoidClass.coe_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hlt (by omega)
  have hk : ∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ maxI D c :=
    ⟨1, fun x hx => by rw [pow_one, RingHom.mem_ker] at hx; show InMax D c 0 x; simp [InMax, hx]⟩
  have : Nontrivial (LevelWeightDiamondAlgebra D c 0 ⧸ maxI D c) := by
    refine Ideal.Quotient.nontrivial_iff.2 fun h => ?_
    have h1 : InMax D c 0 1 := show (1 : LevelWeightDiamondAlgebra D c 0) ∈ maxI D c by rw [h]; trivial
    simp [InMax] at h1
  obtain ⟨ι, π, ⟨h⟩, -⟩ := h52 B D c W0 hN hS C hC n (maxI D c) hp hk
  refine rk_le_of_retract (fun j => ?_) ι π h i
  ext a b
  simp only [Matrix.map_apply, Matrix.zero_apply]
  have := C.minimal n j a b
  show Ideal.Quotient.mk (maxI D c) (sn0 n (C.d n j a b)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  show InMax D c 0 _
  simpa [InMax, residueMap_toLevelZero] using this

end ArtinGaloisProofs.ComplexRankBound
