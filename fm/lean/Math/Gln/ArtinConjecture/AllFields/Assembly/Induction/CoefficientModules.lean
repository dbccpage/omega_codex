import Gln.ArtinConjecture.AllFields.Assembly.Induction.Descent
import Gln.ArtinConjecture.AllFields.Assembly.NullHomotopy.CayleyHamilton
noncomputable section
open CategoryTheory MonoidalCategory NumberField IsLocalRing
open scoped Classical
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL)
namespace ArtinAllFields.Top
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {S : Finset (Pl K)} {A : ∀ v : Pl K, Subgroup (Fv K v)ˣ}
  {Λ : Type} [CommRing Λ] (c : Chr K N Λ) (M : Type) [AddCommGroup M] [Module Λ M]

theorem Chr.exists_op : ∃ a : MvPolynomial (Pl K × Fin N) Λ →ₐ[Λ] End (c.rep M), ∀ v i (f : c.ind M),
    (show c.ind M from (a (.X (v, i))).hom f).1 = if v ∈ c.S then 0 else hecke v i f.1 := InductionDescent₂.exists_op c M

theorem Chr.op_eq : c.op M = (c.exists_op M).choose := funext fun _ => dif_pos (c.exists_op M)

theorem Chr.op_X {v : Pl K} (hv : v ∉ c.S) (i : Fin N) (f : c.ind M) :
    (show c.ind M from (c.op M (.X (v, i))).hom f).1 = hecke v i f.1 := by
  rw [c.op_eq]; exact ((c.exists_op M).choose_spec v i f).trans (if_neg hv)

theorem isLocallyConstant_chr [Finite Λ] {v : Pl K} (χ : (Fv K v)ˣ →* Λ) : IsLocallyConstant χ := InductionDescent₂.locallyConstant_chr χ

variable [Finite Λ] (χ : Chars K N Λ)

theorem flat_ind (hA : ∀ v ∈ S, IsOpen (A v : Set (Fv K v)ˣ)) : Module.Flat Λ ((χ.on S A).ind Λ) := InductionDescent₂.flat

theorem exists_tensor_iso (hA : ∀ v ∈ S, IsOpen (A v : Set (Fv K v)ˣ)) :
    ∃ e : (χ.on S A).rep Λ ⊗ Rep.trivial Λ (GLq K N) M ≅ (χ.on S A).rep M,
      (∀ (f : (χ.on S A).ind Λ) (m : M) g, (show (χ.on S A).ind M from e.hom.hom (f ⊗ₜ[Λ] m)).1 g = f.1 g • m) ∧
      ∀ T, ((χ.on S A).op Λ T ▷ Rep.trivial Λ (GLq K N) M) ≫ e.hom = e.hom ≫ (χ.on S A).op M T := InductionDescent₂.tensor_iso S A M χ

theorem Chr.Absent.descend {R O : Type} [CommRing R] [CommRing O] [IsDomain O] [IsLocalRing O] [Finite (ResidueField O)]
    {r : R →+* O} (fin : r.Finite) {c : Chr K N O} {χ : Chars K N R} (hχ : ∀ v ∈ c.S, ∀ i, ∀ u ∈ c.A v, c.χ v i u = r (χ v i u))
    {θ : Pl K × Fin N → O} {θ₀ : Pl K × Fin N → R} (hθ : ∀ x, x.1 ∉ c.S → θ x = r (θ₀ x)) {D : Finset ℕ} (h : ∀ k ∈ D, c.Absent θ k) :
    ∃ (g : ℕ) (T : MvPolynomial (Pl K × Fin N) R), (∀ x ∈ T.vars, x.1 ∉ c.S) ∧ r (MvPolynomial.eval θ₀ T) ≠ 0 ∧
      ∀ (Λ : Type) [CommRing Λ] [Finite Λ] [IsLocalRing Λ] (π : R →+* Λ), Function.Surjective π → (RingHom.ker r).map π ≠ ⊤ →
        ∀ k ∈ D, Small ((RingHom.ker r).map π) _
          ((Chars.on (fun v i => π.toMonoidHom.comp (χ v i)) c.S c.A).op Λ (MvPolynomial.map π T)) k g :=
  InductionDescent₂.descend hχ fin hθ h
end ArtinAllFields.Top
