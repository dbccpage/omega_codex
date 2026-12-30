import Gln.ArtinConjecture.AllFieldsProofs.CrystallineLifting.DeterminantAtPoint.CyclotomicCharacter
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFieldsProofs.DeterminantAtPoint
open ArtinSoluble ArtinSoluble.L ArtinSoluble.L.Blk ArtinAllFieldsProofs.CrystallinePath ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinAllFields.Gal
open Classical
variable {p : ℕ} [Fact p.Prime] {E : PField p} {B : Dom E} (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦]

theorem isUnit_det {n : ℕ} {M : Mat n B.R} (h : IsResiduallyTrivial M) : IsUnit M.det := by
  refine isUnit_of_map_unit (IsLocalRing.residue B.R) _ ?_
  have : M.map (IsLocalRing.residue B.R) = 1 := Matrix.ext fun i k => by
    have := (IsLocalRing.residue_eq_zero_iff _).2 (h i k)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this]
    rcases eq_or_ne i k with rfl | e <;> simp [*]
  rw [RingHom.map_det, RingHom.mapMatrix_apply, this, Matrix.det_one]
  exact isUnit_one

theorem roots_prod {C : Const p} (w : ℕ) (z : Fin C.N → PadicAlgCl p) :
    ∏ i, psiRoots C 𝒦 w z i = (∏ i, (p : PadicAlgCl p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h i) * z i) *
      (p : PadicAlgCl p) ^ (-((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * ((w / 2 : ℕ) : ℤ))) := by
  have p0 : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc (f := fun i => (p : PadicAlgCl p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h i) * z i)]
  have h0 : psiRoots C 𝒦 w z 0 = (p : PadicAlgCl p) ^ (-((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h (Fin.last _))) *
      (p : PadicAlgCl p) ^ (-((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * ((w / 2 : ℕ) : ℤ))) * z (Fin.last _) := by
    rw [psiRoots, if_pos (by simp), ← zpow_add₀ p0, mul_add, neg_add]
  have hs : ∀ j : Fin (2 * C.b), psiRoots C 𝒦 w z j.succ =
      (p : PadicAlgCl p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h j.castSucc) * z j.castSucc := fun j => by
    rw [psiRoots, if_neg (by simp), neg_mul]; rfl
  simp only [h0, hs, neg_mul]
  ring

theorem hodge_sum {C : Const p} (w : ℕ) (γ : PadicAbsoluteGaloisGroup₂ p) :
    ∑ i, hodge C w γ i = (∑ i, -C.h i) - if γ (C.B.j C.B.root) = C.B.j C.B.root then (w : ℤ) else 0 := by
  simp only [hodge, Finset.sum_sub_distrib]
  by_cases h : γ (C.B.j C.B.root) = C.B.j C.B.root <;> simp [h]

theorem exists_det {C : Const p} {w : B.R} {I : Type} {ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B.R} {z : I → Fin C.N → B.R}
    (hl : ∀ u, IsLift (ρ u)) (b : B.Pt) (hc : CrysPt w ρ z b) :
    ∃ w' : ℕ, b.f w = w' ∧ p ^ 2 - 1 ∣ w' ∧ ∀ u, ∃ χ : (baseK 𝒦).H →ₜ* (PadicHodge.Qp p)ˣ,
      (∀ g, (χ g : PadicAlgCl p) = b.f (ρ u g).det) ∧
      (baseK 𝒦).IsCrysChar χ (fun γ => (∑ i, -C.h i) - if γ (C.B.j C.B.root) = C.B.j C.B.root then (w' : ℤ) else 0)
        ((∏ i, (p : PadicAlgCl p) ^ (-(ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * C.h i) * b.f (z u i)) *
          (p : PadicAlgCl p) ^ (-((ArtinAllFields.EF.EveryFieldAutomorphy.resDeg 𝒦 : ℤ) * ((w' / 2 : ℕ) : ℤ)))) := by
  obtain ⟨w', hw, hd, -, hu⟩ := hc
  refine ⟨w', hw, hd, fun u => ?_⟩
  obtain ⟨⟨crysV, htV⟩, A, hA, hpoly⟩ := hu u
  let d : 𝒦.fixingSubgroup →* B.R :=
    { toFun := fun g => (ρ u g).det
      map_one' := by
        have h := congrArg Matrix.det ((hl u).mul 1 1)
        rw [one_mul, Matrix.det_mul] at h
        exact (isUnit_det ((hl u).res 1)).mul_right_cancel ((one_mul _).trans h).symm
      map_mul' := fun g h => by rw [(hl u).mul, Matrix.det_mul] }
  have detpt : ∀ g, (pt (ρ u) b g).det = b.f (ρ u g).det := fun g => (RingHom.map_det b.f (ρ u g)).symm
  have cont : Continuous fun g : 𝒦.fixingSubgroup => b.f (d g) := by
    show Continuous fun g : 𝒦.fixingSubgroup => b.f (ρ u g).det
    simp only [← detpt]
    exact Continuous.matrix_det (continuous_pi fun i => continuous_pi fun k => continuous_pt
      (x := fun g => ρ u g i k) ((hl u).cont.map (Matrix.entryLinearMap B.R B.R i k)) b)
  let χ := ArtinAllFields.SL.Loc.Ch.mkChar (F := baseK 𝒦) ((b.f.toMonoidHom.comp d).toHomUnits) cont
  refine ⟨χ, fun g => rfl, ?_⟩
  have e : ∀ g ∈ (baseK 𝒦).H, ((baseK 𝒦).charRep χ g).val 0 0 = (toL (pt (ρ u) b) g).val.det := fun g hg => by
    rw [show g = (⟨g, hg⟩ : (baseK 𝒦).H).1 from rfl, ArtinAllFields.SL.Loc.Ch.charRep_apply, toL, dif_pos (show g ∈ 𝒦.fixingSubgroup from hg),
      dif_pos (by rw [detpt]; exact (isUnit_det ((hl u).res _)).map b.f)]
    exact (detpt _).symm
  have hF : EichlerShimuraIwahori.HasFrobeniusMatrix (baseK 𝒦).H ((baseK 𝒦).charRep χ) (baseK 𝒦).f (Matrix.scalar (Fin 1) A.det) :=
    (EichlerShimuraIwahori.laws_holds p).det _ _ _ _ _ _ e hA
  have crys : PadicHodge.Crys (baseK 𝒦).H ((baseK 𝒦).charRep χ) := ⟨ArtinAllFields.SL.Loc.Ch.isRepL_charRep χ, hF.imp fun _ => And.left⟩
  have hdet : A.det = ∏ i, psiRoots C 𝒦 w' (fun i => b.f (z u i)) i := by
    rw [Matrix.det_eq_sign_charpoly_coeff, hpoly, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    simp [Finset.prod_neg, ← mul_assoc, ← pow_add]
  refine ⟨?_, fun γ => ?_⟩
  · rw [← roots_prod, ← hdet]; exact hF
  · obtain ⟨a, -, h, h'⟩ := ArtinAllFields.SL.Loc.Ch.exists_weight crys γ
    rw [ArtinAllFields.SL.Loc.Base.weight_eq h', eq_of_hasHodgeTateWeights_singleton h (LocalCoefficients.Det.ht_det crys.1 e (isHodgeTateLocal_of_crystalline crysV) (htV γ)), ← hodge_sum]
    rfl

end ArtinAllFieldsProofs.DeterminantAtPoint
