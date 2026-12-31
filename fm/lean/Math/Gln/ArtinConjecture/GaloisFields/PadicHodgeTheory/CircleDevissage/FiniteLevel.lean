import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDevissage.QuotientAlgebra
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CircleDescent.Cocycles
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.CircleQuotientDevissage
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R]

theorem act_red {d : ℕ} (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (n : ℕ)
    (hρ : ∀ i j, ρ g i j - (1 : Matrix (Fin d) (Fin d) R) i j ∈ Ideal.span {PolynomialVariableImage p R} ^ n)
    (hth : th g - thetaTr p (PolynomialVariableImage p R) g n ∈ Ideal.span {PolynomialVariableImage p R} ^ n) (v : Fin d → AnnulusBaseChange p R) (j : Fin d) :
    tensorAnnulusAction p R ρ th g v j - ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (v j) ∈ Ideal.span {AnnulusBaseChangeX p R} ^ n := by
  rw [← Ideal.Quotient.eq]
  have hT : Ideal.Quotient.mk (Ideal.span {AnnulusBaseChangeX p R} ^ n) (ιQ p R (th g)) =
      Ideal.Quotient.mk _ (ιQ p R (thetaTr p (PolynomialVariableImage p R) g n)) := by
    rw [Ideal.Quotient.eq, ← map_sub]; exact ArtinGaloisProofs.thm4.ιQ_mem n hth
  have hR : ∀ k, Ideal.Quotient.mk (Ideal.span {AnnulusBaseChangeX p R} ^ n) (ιQ p R (ρ g j k)) =
      Ideal.Quotient.mk _ (ιQ p R ((1 : Matrix (Fin d) (Fin d) R) j k)) := fun k => by
    rw [Ideal.Quotient.eq, ← map_sub]; exact ArtinGaloisProofs.thm4.ιQ_mem n (hρ j k)
  simp only [tensorAnnulusAction, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, map_sum, hT, hR]
  simp [Matrix.one_apply]

section Fin
variable {z : Fl p} {n : ℕ} {ι : Type} {E : AnnulusBaseChange p R → ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p}
  (hE1 : ∀ (y y' : AnnulusBaseChange p R) (i : ι), ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (y + y') i) (E y i + E y' i))
  (hE3 : ∀ m ≤ n, ∀ y : AnnulusBaseChange p R, (∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z m (E y i) 0) ↔ MemBaseAddPowIdeal m y)
  (hE4 : ∀ (y : AnnulusBaseChange p R) (i : ι), ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (AnnulusBaseChangeX p R * y) i) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z 1 (E y i)))

include hE1 in
theorem E_sub (y y' : AnnulusBaseChange p R) (i : ι) : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (y - y') i) (E y i - E y' i) := by
  have h := hE1 (y - y') y' i
  rw [sub_add_cancel] at h
  have := ArtinGaloisProofs.CircleCohomologyDescent.cong_sub h (ArtinGaloisProofs.CircleCohomologyDescent.cong_refl z n (E y' i))
  rw [add_sub_cancel_right] at this
  exact ArtinGaloisProofs.CircleCohomologyDescent.cong_symm this

include hE3 in
theorem E_zero {y : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal n y) (i : ι) : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E y i) 0 := (hE3 n le_rfl y).2 h i

include hE1 hE3 in
theorem E_congr {y y' : AnnulusBaseChange p R} (h : MemBaseAddPowIdeal n (y - y')) (i : ι) : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E y i) (E y' i) := by
  have h3 := ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (ArtinGaloisProofs.CircleCohomologyDescent.cong_symm (E_sub hE1 y y' i)) (E_zero hE3 h i)
  have h4 := ArtinGaloisProofs.CircleCohomologyDescent.cong_add h3 (ArtinGaloisProofs.CircleCohomologyDescent.cong_refl z n (E y' i))
  rwa [sub_add_cancel, zero_add] at h4

include hE4 in
theorem E_X_pow_mul_cong_mulX (a : ℕ) (y : AnnulusBaseChange p R) (i : ι) :
    ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (AnnulusBaseChangeX p R ^ a * y) i) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a (E y i)) := by
  induction a with
  | zero => rw [pow_zero, one_mul, ArtinGaloisProofs.CircleCohomologyDescent.mulX_zero_left]; exact ArtinGaloisProofs.CircleCohomologyDescent.cong_refl z n _
  | succ a ih =>
    rw [pow_succ', mul_assoc]
    refine ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (hE4 _ i) ?_
    have := ArtinGaloisProofs.CircleCohomologyDescent.cong_mulX 1 ih
    rwa [ArtinGaloisProofs.CircleCohomologyDescent.mulX_mulX, Nat.add_comm 1 a] at this

variable {d : ℕ} {ρ : Γ p → Matrix (Fin d) (Fin d) R} {th : Γ p → R} (G'' : Subgroup (Γ p)) (a : ℕ)
  (hE5 : ∀ (g : Γ p) (y : AnnulusBaseChange p R) (i : ι),
    ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g y) i) (ArtinGalois.FrobeniusAnnulusCircle.act z n g (E y i)))
  (hA : ∀ g ∈ G'', ∀ (v : Fin d → AnnulusBaseChange p R) (j : Fin d),
    tensorAnnulusAction p R ρ th g v j - ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (v j) ∈ Ideal.span {AnnulusBaseChangeX p R} ^ n)

include hE1 hE3 hE4 hE5 hA in
theorem fin0 (hC0 : ∀ x, (∀ g ∈ G'', ArtinGalois.FrobeniusAnnulusCircle.Cong z n (ArtinGalois.FrobeniusAnnulusCircle.act z n g x) x) → ArtinGalois.FrobeniusAnnulusCircle.Cong z n (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a x) 0)
    (w : Fin d → AnnulusBaseChange p R) (hw : ∀ g ∈ G'', ∀ j, MemBaseAddPowIdeal n (tensorAnnulusAction p R ρ th g w j - w j)) (j : Fin d) :
    MemBaseAddPowIdeal n (AnnulusBaseChangeX p R ^ a * w j) := by
  apply (hE3 n le_rfl _).1
  intro i
  refine ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (E_X_pow_mul_cong_mulX hE4 a (w j) i) (hC0 _ fun g hg => ?_)
  refine ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (ArtinGaloisProofs.CircleCohomologyDescent.cong_symm (hE5 g (w j) i)) (E_congr hE1 hE3 ?_ i)
  have e : ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (w j) - w j =
      (tensorAnnulusAction p R ρ th g w j - w j) -
        (tensorAnnulusAction p R ρ th g w j - ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (w j)) := by ring
  rw [e]
  exact memBaseAddPowIdeal_sub (hw g hg j) (memBaseAddPowIdeal_of_mem_pow (hA g hg w j))

include hE1 hE3 hE4 hE5 hA in
theorem fin1 (hE2 : ∀ x : ι →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p, ∃ y : AnnulusBaseChange p R, ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E y i) (x i))
    (hsum : ∀ Y : Γ p → (Fin d × ι) →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p,
      (∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z n (Y g i) (Y g₀ i)) →
      (∀ g ∈ G'', ∀ h ∈ G'', ∀ i, ArtinGalois.FrobeniusAnnulusCircle.Cong z n (Y (g * h) i) (Y g i + ArtinGalois.FrobeniusAnnulusCircle.act z n g (Y h i))) →
        ∃ W : (Fin d × ι) →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p, ∀ g ∈ G'', ∀ i,
          ArtinGalois.FrobeniusAnnulusCircle.Cong z n (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a (Y g i)) (ArtinGalois.FrobeniusAnnulusCircle.act z n g (W i) - W i))
    (y : Γ p → Fin d → AnnulusBaseChange p R)
    (hyc : ∀ g₀ ∈ G'', ∀ᶠ g in 𝓝[(G'' : Set (Γ p))] g₀, ∀ j, MemBaseAddPowIdeal n (y g j - y g₀ j))
    (hyco : ∀ g ∈ G'', ∀ h ∈ G'', ∀ j, MemBaseAddPowIdeal n (y (g * h) j - (y g j + tensorAnnulusAction p R ρ th g (y h) j))) :
    ∃ w : Fin d → AnnulusBaseChange p R, ∀ g ∈ G'', ∀ j, MemBaseAddPowIdeal n (AnnulusBaseChangeX p R ^ a * y g j - (tensorAnnulusAction p R ρ th g w j - w j)) := by
  set Y : Γ p → (Fin d × ι) →₀ ArtinGalois.FrobeniusAnnulusCircle.Circ p :=
    fun g => (Finsupp.equivFunOnFinite.symm fun j => E (y g j)).uncurry with hYdef
  have hY : ∀ g j i, Y g (j, i) = E (y g j) i := by
    intro g j i; simp [hYdef, Finsupp.uncurry_apply_pair]
  obtain ⟨W, hW⟩ := hsum Y (fun g₀ hg₀ => by
      filter_upwards [hyc g₀ hg₀] with g hg
      rintro ⟨j, i⟩
      rw [hY, hY]; exact E_congr hE1 hE3 (hg j) i)
    (fun g hg h hh => by
      rintro ⟨j, i⟩
      rw [hY, hY, hY]
      have h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (y (g * h) j) i)
          (E (y g j + ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (y h j)) i) := by
        apply E_congr hE1 hE3 _ i
        have e : y (g * h) j - (y g j + ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (y h j)) =
            (y (g * h) j - (y g j + tensorAnnulusAction p R ρ th g (y h) j)) +
              (tensorAnnulusAction p R ρ th g (y h) j - ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (y h j)) := by ring
        rw [e]; exact memBaseAddPowIdeal_add (hyco g hg h hh j) (memBaseAddPowIdeal_of_mem_pow (hA g hg _ j))
      exact ArtinGaloisProofs.CircleCohomologyDescent.cong_trans h1 (ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (hE1 _ _ i)
        (ArtinGaloisProofs.CircleCohomologyDescent.cong_add (ArtinGaloisProofs.CircleCohomologyDescent.cong_refl z n _) (hE5 g (y h j) i))))
  choose wj hwj using fun j => hE2 (W.curry j)
  refine ⟨wj, fun g hg j => (hE3 n le_rfl _).1 fun i => ?_⟩
  have hB : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (tensorAnnulusAction p R ρ th g wj j) i) (ArtinGalois.FrobeniusAnnulusCircle.act z n g (W (j, i))) := by
    have h1 : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (tensorAnnulusAction p R ρ th g wj j) i)
        (E (ιQ p R (thetaTr p (PolynomialVariableImage p R) g n) * annulusBaseChangeAction p R g (wj j)) i) :=
      E_congr hE1 hE3 (memBaseAddPowIdeal_of_mem_pow (hA g hg wj j)) i
    refine ArtinGaloisProofs.CircleCohomologyDescent.cong_trans h1 (ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (hE5 g (wj j) i) (ArtinGaloisProofs.CircleCohomologyDescent.cong_act g ?_))
    have := hwj j i; rwa [Finsupp.curry_apply] at this
  have hC : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (wj j) i) (W (j, i)) := by
    have := hwj j i; rwa [Finsupp.curry_apply] at this
  have hAa : ArtinGalois.FrobeniusAnnulusCircle.Cong z n (E (AnnulusBaseChangeX p R ^ a * y g j) i) (ArtinGalois.FrobeniusAnnulusCircle.circleMulXPow z a (Y g (j, i))) := by
    rw [hY]; exact E_X_pow_mul_cong_mulX hE4 a (y g j) i
  have key := ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (E_sub hE1 _ _ i)
    (ArtinGaloisProofs.CircleCohomologyDescent.cong_sub hAa (ArtinGaloisProofs.CircleCohomologyDescent.cong_trans (E_sub hE1 _ _ i) (ArtinGaloisProofs.CircleCohomologyDescent.cong_sub hB hC)))
  have fin := ArtinGaloisProofs.CircleCohomologyDescent.cong_sub (hW g hg (j, i))
    (ArtinGaloisProofs.CircleCohomologyDescent.cong_refl z n (ArtinGalois.FrobeniusAnnulusCircle.act z n g (W (j, i)) - W (j, i)))
  rw [sub_self] at fin
  exact ArtinGaloisProofs.CircleCohomologyDescent.cong_trans key fin
end Fin

end
end ArtinGaloisProofs.CircleQuotientDevissage
