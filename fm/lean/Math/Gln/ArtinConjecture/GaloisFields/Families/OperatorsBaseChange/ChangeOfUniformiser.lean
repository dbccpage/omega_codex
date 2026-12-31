import Gln.ArtinConjecture.GaloisFields.Families.OperatorsBaseChange.Lifting
import Gln.ArtinConjecture.GaloisFields.Families.GaloisAction.LocalOperators
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory Matrix NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.OperatorsCoefficientChange
open ArtinGalois.Fam
open DworkFamily.St (Ql AbsGaloisRat)

variable {B : Base} {D : Datum B} {c : Coef B} {n : ℕ} {W0 : BasicWeightData D} {f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p} {cc : ℕ}

def dE (w : RamanujanSelberg.Pl D.K) (x : w.adicCompletion D.K) : FiniteAdelicGL₁₁ D :=
  Classical.epsilon (IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.GaloisPOperator.dd w (fun j => j ≠ lastIndex₂ D) x)))

theorem uniformiser_diagonal_entry_ne_zero {w : RamanujanSelberg.Pl D.K} (S : Fin D.N → Prop) {x : w.adicCompletion D.K} (hx : x ≠ 0) (j : Fin D.N) :
    ArtinGaloisProofs.GaloisPOperator.dd w S x j ≠ 0 := by
  unfold ArtinGaloisProofs.GaloisPOperator.dd; split_ifs <;> simp [hx]

theorem isLocAt_diagonalElement {w : RamanujanSelberg.Pl D.K} {x : w.adicCompletion D.K} (hx : x ≠ 0) :
    IsLocAt D w (Matrix.diagonal (ArtinGaloisProofs.GaloisPOperator.dd w (fun j => j ≠ lastIndex₂ D) x)) (dE w x) :=
  Classical.epsilon_spec (ArtinGaloisProofs.GaloisPOperator.loc_diag w _ (uniformiser_diagonal_entry_ne_zero _ hx))

theorem loc_unique {w : RamanujanSelberg.Pl D.K} {M : Matrix (Fin D.N) (Fin D.N) (w.adicCompletion D.K)} {s t : FiniteAdelicGL₁₁ D}
    (hs : IsLocAt D w M s) (ht : IsLocAt D w M t) : s = t := by
  refine ArtinGaloisProofs.LocalLevelHeckeOperator.adelicGroup_eq_of_localComponent_eq (D := D) fun v => ?_
  by_cases hv : v = w
  · subst hv; exact Units.ext (hs.1.trans ht.1.symm)
  · rw [hs.2 v hv, ht.2 v hv]

theorem diagonalElement_mul₂ {w : RamanujanSelberg.Pl D.K} {x y : w.adicCompletion D.K} (hx : x ≠ 0) (hy : y ≠ 0) :
    dE w (x * y) = dE w x * dE w y := by
  refine loc_unique (isLocAt_diagonalElement (mul_ne_zero hx hy)) ?_
  have h := ArtinGaloisProofs.GaloisPOperator.loc_mul (isLocAt_diagonalElement hx) (isLocAt_diagonalElement hy)
  convert h using 3 with j
  unfold ArtinGaloisProofs.GaloisPOperator.dd; split_ifs <;> simp [mul_comm]

theorem v1_ne {w : RamanujanSelberg.Pl D.K} {x : w.adicCompletion D.K} (h : Valued.v x = 1) : x ≠ 0 := fun e => by simp [e] at h

theorem diagonalElement_mem_levelSubgroup {w : RamanujanSelberg.Pl D.K} (hw : D.LiesAbovePlaceSet₂ D.P w) {x : w.adicCompletion D.K} (hx : Valued.v x = 1) :
    dE w x ∈ LevelSubgroup D n cc := by
  refine ArtinGaloisProofs.GaloisPOperator.u0_mem hw (fun j => ?_) (isLocAt_diagonalElement (v1_ne hx))
  unfold ArtinGaloisProofs.GaloisPOperator.dd; split_ifs <;> simp [map_inv₀, hx]

def rE (c : Coef B) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (x : w.1.adicCompletion D.K) : c.Oˣ :=
  Classical.epsilon (fun r : c.Oˣ => ((r : c.O) : Ql B.p) = ArtinGaloisProofs.GaloisPOperator.NmQ ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩ x) ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D

theorem normPowerScalar_spec (c : Coef B) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) {x : w.1.adicCompletion D.K} (hx : Valued.v x = 1) :
    ((rE c w x : c.O) : Ql B.p) = ArtinGaloisProofs.GaloisPOperator.NmQ ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩ x ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D := by
  have h := Classical.epsilon_spec (ArtinGaloisProofs.GaloisPOperator.exists_unit_eq_NmQ c ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩ hx)
  refine Eq.trans ?_ (congrArg (fun z => z ^ ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D) h)
  exact (congrArg Units.val (map_zpow (Units.map (Subring.subtype (Oof B c.Ep)).toMonoidHom)
    (Classical.epsilon (fun r : c.Oˣ => ((r : c.O) : Ql B.p) = ArtinGaloisProofs.GaloisPOperator.NmQ ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩ x))
    (ArtinGaloisProofs.NormalizedDiagonalPreservesLattice.ex D))).trans (Units.val_zpow_eq_zpow_val _ _)

theorem normPowerScalar_mul (c : Coef B) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) {x y : w.1.adicCompletion D.K}
    (hx : Valued.v x = 1) (hy : Valued.v y = 1) : rE c w (x * y) = rE c w x * rE c w y := by
  refine Units.ext (Subtype.ext ?_)
  show ((rE c w (x * y) : c.O) : Ql B.p) = ((rE c w x : c.O) : Ql B.p) * ((rE c w y : c.O) : Ql B.p)
  rw [normPowerScalar_spec c w (by rw [map_mul, hx, hy, one_mul]), normPowerScalar_spec c w hx, normPowerScalar_spec c w hy, ArtinGaloisProofs.GaloisPOperator.NmQ_mul, mul_zpow]

def mu (f : AbstractLevelHeckeAlgebra D c n →+* Ql B.p) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) (x : w.1.adicCompletion D.K) : ((chS f).range)ˣ :=
  letI := imageRingAlgebra f
  epsA f (dE w.1 x) * Units.map (algebraMap c.O (chS f).range).toMonoidHom (rE c w x)

theorem mu_mul (L : Lev W0 f cc) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) {x y : w.1.adicCompletion D.K}
    (hx : Valued.v x = 1) (hy : Valued.v y = 1) : mu f w (x * y) = mu f w x * mu f w y := by
  letI := imageRingAlgebra f
  unfold mu
  rw [diagonalElement_mul₂ (v1_ne hx) (v1_ne hy), L.pointNebentypusUnit_mul _ _ (diagonalElement_mem_levelSubgroup w.2 hx) (diagonalElement_mem_levelSubgroup w.2 hy), normPowerScalar_mul c w hx hy, map_mul,
    mul_mul_mul_comm]

theorem mu_pow (L : Lev W0 f cc) (w : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}) {x : w.1.adicCompletion D.K}
    (hx : Valued.v x = 1) : ∀ k : ℕ, mu f w (x ^ k) = mu f w x ^ k
  | 0 => by
    have h := mu_mul L w (map_one Valued.v) (map_one Valued.v)
    rw [one_mul] at h
    rw [pow_zero, pow_zero]
    exact mul_eq_left.1 h.symm
  | k + 1 => by
    rw [pow_succ, pow_succ, mu_mul L w (by rw [map_pow, hx, one_pow]) hx, mu_pow L w hx k]

theorem mu_gal (hneb : ∀ (γ : AbsGaloisRat) (hγ : GalK D γ) a, AdExt D γ hγ a → (∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) →
      ∀ v ∈ LevelSubgroup D n cc, invNebentypusAtPoint f (gA D a γ v) = invNebentypusAtPoint f v)
    {γ : AbsGaloisRat} {hγ : GalK D γ} {a : FiniteAdeleRing (𝓞 D.K) D.K ≃+* FiniteAdeleRing (𝓞 D.K) D.K} (ha : AdExt D γ hγ a)
    (hsub : ∀ u ∈ LevelSubgroup D n cc, gA D a γ u ∈ LevelSubgroup D n cc) {w w' : {w : RamanujanSelberg.Pl D.K // D.LiesAbovePlaceSet₂ D.P w}}
    {ψw : w.1.adicCompletion D.K ≃+* w'.1.adicCompletion D.K} (hm : ArtinGaloisProofs.GaloisPOperator.Move a γ hγ w.1 w'.1 ψw)
    {x : w.1.adicCompletion D.K} (hx : Valued.v x = 1) (hx' : Valued.v (ψw x) = 1) : mu f w' (ψw x) = mu f w x := by
  letI := imageRingAlgebra f
  have h1 : gA D a γ (dE w.1 x) = dE w'.1 (ψw x) :=
    loc_unique (ArtinGaloisProofs.GaloisPOperator.isLocAt_gA_diagonal hm (n := n) (Or.inl w.2) _ (v1_ne hx) (isLocAt_diagonalElement (v1_ne hx))) (isLocAt_diagonalElement (v1_ne hx'))
  have h2 : invNebentypusAtPoint f (dE w'.1 (ψw x)) = invNebentypusAtPoint f (dE w.1 x) := by
    rw [← h1]; exact hneb γ hγ a ha hsub _ (diagonalElement_mem_levelSubgroup w.2 hx)
  have h3 : rE c w' (ψw x) = rE c w x := by
    refine Units.ext (Subtype.ext ?_)
    rw [normPowerScalar_spec c w' hx', normPowerScalar_spec c w hx,
      ArtinGaloisProofs.GaloisPOperator.NmQ_ringEquiv (w := ⟨w.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w.2⟩) (w' := ⟨w'.1, ArtinGaloisProofs.LevelGaloisStability.p_mem w'.2⟩) ψw]
  unfold mu
  rw [h3, show epsA f (dE w'.1 (ψw x)) = epsA f (dE w.1 x) from Units.ext (Subtype.ext (congrArg Units.val h2))]

end ArtinGaloisProofs.OperatorsCoefficientChange
