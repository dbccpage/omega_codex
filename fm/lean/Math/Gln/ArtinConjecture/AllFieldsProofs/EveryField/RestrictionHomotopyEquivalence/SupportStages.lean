import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RestrictionHomotopyEquivalence.SplitSurjection
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
open scoped Classical
namespace ArtinAllFieldsProofs.RestrictionHomotopyEquivalence
open CategoryTheory ArtinAllFields ArtinAllFields.Cx ArtinAllFields.Ch Function

theorem isog_res {p N : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R]
    (X : Side p K) {S : Set (Pl K)} {δ : Fin N → (Af K)ˣ →* Rˣ} (h : IsChar p S δ) {A₀ A : Set (Pos K)}
    (hA₀ : X.IsSupp S A₀) (le : A₀ ⊆ A) (c : R)
    (z : Htpy R 0 (fun x : (X.rel (X.ps R S δ) A₀ A).Ch => c • x) 0) :
    EF.Sh.Isog c ((X.valid_sys (S := S) (U := cong p K N) (π := X.principalSeriesAt R S δ) (A := A)).isDifferentialGraded₂.toHom
      (X.valid_sys (S := S) (U := cong p K N) (π := X.principalSeriesAt R S δ) (A := A₀)).isDifferentialGraded₂
      (Ch.Sys.map _ _ id id)) := by
  obtain ⟨hi, hr, inj, ex, surj⟩ := X.exact_rel (S := S) (U := cong p K N) (π := X.principalSeriesAt R S δ) le
  have : Module.Projective R (X.sys (coef S (cong p K N) (X.principalSeriesAt R S δ)) A₀).Ch :=
    X.valid_sys.projective fun s _ => by
      have : Module.Free R ((X.ord S δ A₀ R).Stalk s) := (X.free_stalk h hA₀ hA₀ s).1
      exact Module.Projective.of_free (R := R) (P := (X.ord S δ A₀ R).Stalk s)
  exact isog X.valid_rel.isDifferentialGraded₂ _ _ _ _ hi hr inj ex surj c z

end ArtinAllFieldsProofs.RestrictionHomotopyEquivalence
