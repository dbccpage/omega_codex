import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.FamilyDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Thin.Main
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
open LocalAtP
variable {p n : ℕ} [Fact p.Prime] {O R : Type} [CommRing O] [IsScal p O] [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {D : Setting p} {A : D.Cls}
  {X : Set (WildPrime D.K)} {𝔭 : Ideal (PlainUniversalRing O D Empty n)}

theorem exists_zForm (h : IsPBase 0 A 𝔭 X) : ∀ᶠ S in far A, ∃ (R : Type) (_ : CommRing R) (_ : IsCNL R) (_ : IsDomain R) (_ : Algebra ℤ_[p] R)
    (P : Pl D Empty n R) (Z : _), IsZForm S (parallelLocus 0 𝔭 {} S) P Z := (Lo.eventually_far_un h).mono fun _ U => ThinLocus.zForm (ThinLocus.isLocus U).min

theorem parallelLocus_le (h : IsPBase 0 A 𝔭 X) : ∀ᶠ S in far A, ∀ 𝔠, IsPar 𝔠 n → 𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭 → parallelLocus 0 𝔭 {} S ≤ parallelLocus 0 𝔭 𝔠 S :=
  (Lo.eventually_far_un h).mono fun _ U _ c l => U.mono c l ThinLocus.par_free (ThinLocus.cut_le fun _ => Set.empty_subset _)

theorem thin_dense (h : IsPBase 0 A 𝔭 X) (w : HasWitness 𝔭) : ∀ᶠ S in far A, ∀ (R : Type) [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] P (Z : Rep p n R),
    IsZForm S (parallelLocus 0 𝔭 {} S) P Z → ∀ r : R, (∀ 𝔞 (e : ℕ), maximalIdeal R ^ e ≤ 𝔞 → Thin Z 𝔞 D.K → r ∈ 𝔞) → r = 0 :=
  (Lo.eventually_far_un h).mono fun _ U _ _ _ _ _ _ => ThinLocus.eq_zero_of_forall_thin_mem U w

end ArtinAllFields.EF.MC
