import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence.PrincipalSeriesQuotient
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence.AbstractSequence
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open CategoryTheory NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL)

theorem CuspidalRegularSequence.main {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℂ R] {N : ℕ} [NeZero N] {S : Finset (Pl K)} {ξ : Top.Chars K N ℂ} {r : Pl K → ℕ}
    (lev : ∀ v, 0 < r v ↔ v ∈ S) (ne : S.Nonempty) (one : ∀ v ∈ S, ∀ t, Loc.diag t ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N (r v) → ∏ i, ξ v i (t i) = 1)
    (a : (ArithmeticGroupCohomology.Level.triv ℂ (lv N r)).Act R) (p : (Σ v : S, {t : Fin N → (Fv K v)ˣ // Antitone fun i => ‖(t i).1‖}) → R)
    (dom : ∀ (v : S) t, a.op (p ⟨v, t⟩) - ArithmeticGroupCohomology.dbl ℂ (localToAdelicGL v.1) (UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v.1 N (r v)) (Loc.diag t.1) ∈ (ArithmeticGroupCohomology.Level.triv ℂ (lv N r)).ideal)
    (I : Ideal R) (span : I = .span (.range fun x => p x - algebraMap ℂ R (∏ i, ξ x.1 i (x.2.1 i)))) :
    ∃ hξ : (cell N lev).Inv (chr S ξ), Function.Surjective (toInd hξ) ∧ (∀ x, toInd hξ x = 0 ↔ x ∈ rl a I) ∧
      ∃ u : Fin (N * S.card) → R, (∀ i, u i ∈ I) ∧ (∀ i x, x * a.op (u i) ∈ rl a (u '' .Iio i) → x ∈ rl a (u '' .Iio i)) ∧
        ∃ e, 1 - e ∈ I ∧ ∀ t ∈ I, a.op (e * t) ∈ rl a (.range u) := by
  have hξ : (cell N lev).Inv (chr S ξ) := fun t s m => by
    rw [map_mul, show chr S ξ s = 1 from Finset.prod_eq_one fun (v : S) _ => one v v.2 (s v) ((tor_mem (t := s) lev).1 m v), mul_one]
  have T (v : S) (t : {t : Fin N → (Fv K v)ˣ // Antitone fun i => ‖(t i).1‖}) := isCellTranslationOperator_mulSingle lev v t.2 (P := a.toEnd ℂ (p ⟨v, t⟩)) fun F => ArithmeticGroupCohomology.Level.Act.congr ℂ (dom v t) F.2
  have has (t : CuspidalRegularSequence.Tor N S) (dom : ∀ v, Antitone fun i => ‖(t v i).1‖) : t ∈ (cell N lev).has a (chr S ξ) I :=
    Submonoid.pi_mem_of_mulSingle_mem t fun v => ⟨p ⟨v, t v, dom v⟩, T v ⟨t v, dom v⟩, by rw [chr_single, span]; exact Ideal.subset_span ⟨⟨v, t v, dom v⟩, rfl⟩⟩
  have hτ := has (cell N lev).τ fun v i j => (tau_le (v := v.1) (i := j) (j := i)).2
  have cof (t : CuspidalRegularSequence.Tor N S) : ∃ n : ℕ, t * (cell N lev).τ ^ n ∈ (cell N lev).has a (chr S ξ) I := (cofinal t).imp fun n => has (t * (cell N lev).τ ^ n)
  have hI : ∀ p ∈ I, a.toEnd ℂ p ((cell N lev).fn (chr S ξ)) = 0 := by
    rw [span]
    exact Cell.kills_span (a := a) hξ (Set.forall_mem_range.2 fun x => ⟨p x, _, T x.1 x.2, by rw [chr_single]⟩)
  obtain ⟨v, hv⟩ := ne
  have val (t : CuspidalRegularSequence.Tor N S) (v i) : vals (.ofMul t) (v, i) = ord (t v i) := rfl
  have B := exists_basis (ι := S × Fin N) (H := (lv N r).comap tor) (D := (cell N lev).has a (chr S ξ) I) (o := (⟨v, hv⟩, 0)) hτ cof vals vals_onto
    (by simpa only [Subgroup.mem_comap] using vals_ker (N := N) lev) (by simp [val, cell, ord_tau]) (by simpa only [Subgroup.mem_comap] using vals_fin (N := N) lev)
  exact ⟨hξ, toInd_onto hξ hτ.choose_spec.1, fun x => (toInd_zero hξ x).trans (Cell.ker_eq hξ hτ cof hI x),
    Cell.exists_reg hξ cof hI (ι := S × Fin N) (by simp [mul_comm]) B⟩

variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} [NeZero N] {S V : Finset (Pl K)} {ξ : Top.Chars K N ℂ} {r : Pl K → ℕ}

open CuspidalRegularSequence in
theorem IsAct.presents {a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ)} (h : IsAct a) (ne : S.Nonempty)
    (one : ∀ v ∈ S, ∀ t, Loc.diag t ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v N (r v) → ∏ i, ξ v i (t i) = 1) : Presents ξ a := by
  obtain ⟨hξ, onto, ker, reg⟩ := CuspidalRegularSequence.main h.lev ne one a (fun x => .X (.inr x)) h.dom (ideal S V ξ) rfl
  refine ⟨⟨toInd hξ, onto, ker, toInd_left hξ, fun x b => ?_⟩, reg⟩
  have n : b.1.1 ∉ S := fun m => b.1.2 (h.le m)
  refine Subtype.ext ((toInd_hecke hξ n b.2 (h.sph b) x).trans ?_)
  rw [onSeries, MvPolynomial.rename_X]
  exact ((series S ξ).op_X ℂ n b.2 _).symm

end ArtinAllFields.EF.Sh.PatchedCuspForms
