import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.Strictness
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.InflationRestriction
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open ArtinGalois.AinfAnnulus
namespace ArtinGaloisProofs.thm4
noncomputable section
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Algebra (Polynomial ℤ_[p]) R] {d : ℕ}

def coefficientInclusionAddHom : (Fin d → R) →+ (Fin d → AnnulusBaseChange p R) := (ιQ p R).toAddMonoidHom.compLeft (Fin d)

theorem jT_eq_toTensorAnnulus (v : Fin d → R) : coefficientInclusionAddHom v = toTensorAnnulus p R v := rfl

theorem tensorAnnulusAction_add (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (v w : Fin d → AnnulusBaseChange p R) :
    tensorAnnulusAction p R ρ th g (v + w) = tensorAnnulusAction p R ρ th g v + tensorAnnulusAction p R ρ th g w := by
  have e : (fun i => annulusBaseChangeAction p R g ((v + w) i)) = (fun i => annulusBaseChangeAction p R g (v i)) + fun i => annulusBaseChangeAction p R g (w i) := by
    funext i; simp
  simp only [tensorAnnulusAction]
  rw [e, Matrix.mulVec_add, smul_add]

def ρV (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) :
    (Fin d → AnnulusBaseChange p R) →+ (Fin d → AnnulusBaseChange p R) :=
  AddMonoidHom.mk' (tensorAnnulusAction p R ρ th g) (tensorAnnulusAction_add ρ th g)

theorem ρV_apply (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (v : Fin d → AnnulusBaseChange p R) :
    ρV ρ th g v = tensorAnnulusAction p R ρ th g v := rfl

section Fix
variable (hfix : ∀ (g : Γ p) (r : R), annulusBaseChangeAction p R g (ιQ p R r) = ιQ p R r)
include hfix

theorem tensorAnnulusAction_toTensorAnnulus (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (v : Fin d → R) :
    tensorAnnulusAction p R ρ th g (toTensorAnnulus p R v) = toTensorAnnulus p R (twistedMatrixAction p R ρ th g v) := by
  funext i
  simp only [tensorAnnulusAction, toTensorAnnulus, twistedMatrixAction, hfix, Pi.smul_apply, smul_eq_mul, map_mul]
  congr 1
  rw [RingHom.map_mulVec]; rfl

theorem tensorAnnulusAction_smulX (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g : Γ p) (a : ℕ)
    (v : Fin d → AnnulusBaseChange p R) : tensorAnnulusAction p R ρ th g (AnnulusBaseChangeX p R ^ a • v) = AnnulusBaseChangeX p R ^ a • tensorAnnulusAction p R ρ th g v := by
  have e : (fun i => annulusBaseChangeAction p R g ((AnnulusBaseChangeX p R ^ a • v) i)) = AnnulusBaseChangeX p R ^ a • fun i => annulusBaseChangeAction p R g (v i) := by
    funext i; simp [AnnulusBaseChangeX, hfix]
  simp only [tensorAnnulusAction]
  rw [e, Matrix.mulVec_smul, smul_comm]

theorem tensorAnnulusAction_mul (hmul : ∀ (g h : Γ p) (y : AnnulusBaseChange p R), annulusBaseChangeAction p R (g * h) y = annulusBaseChangeAction p R g (annulusBaseChangeAction p R h y))
    (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R) (g h : Γ p) (hρ : ρ (g * h) = ρ g * ρ h)
    (hth : th (g * h) = th g * th h) (v : Fin d → AnnulusBaseChange p R) :
    tensorAnnulusAction p R ρ th (g * h) v = tensorAnnulusAction p R ρ th g (tensorAnnulusAction p R ρ th h v) := by
  have e1 : (fun i => annulusBaseChangeAction p R g ((ιQ p R (th h) • ((ρ h).map (ιQ p R)).mulVec fun i => annulusBaseChangeAction p R h (v i)) i)) =
      ιQ p R (th h) • ((ρ h).map (ιQ p R)).mulVec fun i => annulusBaseChangeAction p R g (annulusBaseChangeAction p R h (v i)) := by
    funext i
    have hc : (⇑(annulusBaseChangeAction p R g) ∘ ⇑(ιQ p R)) = ⇑(ιQ p R) := funext fun r => hfix g r
    rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, hfix, RingHom.map_mulVec, Matrix.map_map, hc]
    rfl
  have e2 : (fun i => annulusBaseChangeAction p R (g * h) (v i)) = fun i => annulusBaseChangeAction p R g (annulusBaseChangeAction p R h (v i)) :=
    funext fun i => hmul g h (v i)
  unfold tensorAnnulusAction
  rw [e2, hρ, hth, map_mul, Matrix.map_mul, e1, Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul]
end Fix

theorem ιQ_mem (k : ℕ) {r : R} (hr : r ∈ Ideal.span {PolynomialVariableImage p R} ^ k) : ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k := by
  have := Ideal.mem_map_of_mem (ιQ p R) hr
  rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton] at this

theorem tensorAnnulusAction_cont
    (hcont : ∀ (y : AnnulusBaseChange p R) (k : ℕ) (g₀ : Γ p), ∀ᶠ g in 𝓝 g₀,
      annulusBaseChangeAction p R g y - annulusBaseChangeAction p R g₀ y ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k)
    (H : Subgroup (Γ p)) (ρ : Γ p → Matrix (Fin d) (Fin d) R) (th : Γ p → R)
    (hρc : ∀ k, ∀ g₀ ∈ H, ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j, ρ g i j - ρ g₀ i j ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
    (hthc : ∀ (k : ℕ) (g₀ : Γ p), ∀ᶠ g in 𝓝 g₀, th g - th g₀ ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
    (w : Fin d → AnnulusBaseChange p R) (k : ℕ) (g₀ : Γ p) (hg₀ : g₀ ∈ H) :
    ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, tensorAnnulusAction p R ρ th g w - tensorAnnulusAction p R ρ th g₀ w ∈
      (Ideal.span {AnnulusBaseChangeX p R} ^ k) • (⊤ : Submodule (AnnulusBaseChange p R) (Fin d → AnnulusBaseChange p R)) := by
  set I := Ideal.span {AnnulusBaseChangeX p R} ^ k
  have hT : ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, Ideal.Quotient.mk I (ιQ p R (th g)) = Ideal.Quotient.mk I (ιQ p R (th g₀)) :=
    ((hthc k g₀).filter_mono nhdsWithin_le_nhds).mono fun g hg => by
      rw [Ideal.Quotient.eq, ← map_sub]; exact ιQ_mem k hg
  have hR : ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ i j,
      Ideal.Quotient.mk I (ιQ p R (ρ g i j)) = Ideal.Quotient.mk I (ιQ p R (ρ g₀ i j)) :=
    (hρc k g₀ hg₀).mono fun g hg i j => by
      rw [Ideal.Quotient.eq, ← map_sub]; exact ιQ_mem k (hg i j)
  have hA : ∀ᶠ g in 𝓝[(H : Set (Γ p))] g₀, ∀ j,
      Ideal.Quotient.mk I (annulusBaseChangeAction p R g (w j)) = Ideal.Quotient.mk I (annulusBaseChangeAction p R g₀ (w j)) :=
    Filter.eventually_all.2 fun j => ((hcont (w j) k g₀).filter_mono nhdsWithin_le_nhds).mono fun g hg => by
      rw [Ideal.Quotient.eq]; exact hg
  filter_upwards [hT, hR, hA] with g h1 h2 h3
  rw [mem_smul_top_pi]
  intro i
  rw [Pi.sub_apply, ← Ideal.Quotient.eq]
  simp only [tensorAnnulusAction, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.map_apply, map_mul, map_sum, h1,
    h2, h3]

section Strict
variable (hS : ∀ (r : R) (k : ℕ), ιQ p R r ∈ Ideal.span {AnnulusBaseChangeX p R} ^ k → r ∈ Ideal.span {PolynomialVariableImage p R} ^ k)
include hS

theorem toTensorAnnulus_strict (u : Fin d → R) (k : ℕ)
    (h : toTensorAnnulus p R u ∈ (Ideal.span {AnnulusBaseChangeX p R} ^ k) • (⊤ : Submodule (AnnulusBaseChange p R) (Fin d → AnnulusBaseChange p R))) :
    u ∈ (Ideal.span {PolynomialVariableImage p R} ^ k) • (⊤ : Submodule R (Fin d → R)) := by
  rw [mem_smul_top_pi] at h ⊢
  exact fun i => hS _ _ (h i)

theorem ιQ_inj [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R] : Function.Injective (ιQ p R) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  refine IsHausdorff.haus' (I := Ideal.span {PolynomialVariableImage p R}) r fun n => ?_
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
  exact hS r n (by rw [hr]; exact zero_mem _)

theorem toTensorAnnulus_inj [IsAdicComplete (Ideal.span {PolynomialVariableImage p R}) R] : Function.Injective (toTensorAnnulus p R (d := d)) := by
  intro u v h
  funext i
  exact ιQ_inj hS (congrFun h i)
end Strict

end
end ArtinGaloisProofs.thm4
