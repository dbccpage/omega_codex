import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.PrincipalSeriesHomology.PrincipalLevel
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.IwahoriFactorization
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.RegularSequence
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.EigenspaceBound
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open CategoryTheory NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localToAdelicGL)
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {N : ℕ} [NeZero N] {S V : Finset (Pl K)} {ξ : Top.Chars K N ℂ} {r : Pl K → ℕ}
  [IsTotallyComplex K] {W : Type} [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ (GLq K N) W} {wt : (K →+* ℂ) → Fin N → ℤ} {Q : Pl K → ℂ[X]}

variable (S V ξ ρ wt) in
structure Ok : Prop where
  wt : ArtinGalois.RCt.IsWt wt ρ
  ne : S.Nonempty
  le : S ⊆ V
  smooth : ∀ v ∈ S, ∀ i, ∀ᶠ u in nhds 1, ξ v i u = 1

lemma PrincipalSeriesHomology.sum_le {c : ℕ → ℕ} {l} (h : ∀ s, ∑ k ∈ s, c k ≤ 2 ^ l) (n : ℕ) (s : Finset ℕ) : ∑ k ∈ s, ∑ j ∈ Finset.HasAntidiagonal.antidiagonal k, n.choose j.1 * c j.2 ≤ 2 ^ (l + n) := by
  obtain ⟨m, le⟩ := s.exists_nat_subset_range
  rw [pow_add, mul_comm, ← Nat.sum_range_choose n]
  refine le_trans ?_ (Nat.mul_le_mul_left _ (h (.range m)))
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine le_trans ?_ (Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg (t := s) (g := fun j : ℕ × ℕ => j.1 + j.2) fun _ _ => Nat.zero_le _)
  refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum_of_ne_zero fun j hj ne => ?_
  have := Finset.mem_range.1 (le hk)
  simp [Nat.choose_eq_zero_iff] at hj ne ⊢; omega

lemma PrincipalSeriesHomology.finite_wt (h : ArtinGalois.RCt.IsWt wt ρ) : FiniteDimensional ℂ W := let ⟨_, e, _⟩ := h; e.symm.finiteDimensional

lemma PrincipalSeriesHomology.exists_presents (ok : Ok S V ξ ρ wt) : ∃ (r : Pl K → ℕ) (a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ)), IsAct a ∧ Presents ξ a := by
  choose! r pos one using fun v hv => PrincipalSeriesHomology.exists_level (ok.smooth v hv)
  obtain ⟨a, h⟩ := exists_act (N := N) (r := fun v => if v ∈ S then r v else 0) ok.le fun v => by
    split_ifs with m
    exacts [iff_of_true (pos v m) m, iff_of_false (lt_irrefl _) m]
  exact ⟨_, a, h, h.presents ok.ne fun v m => by rw [if_pos m]; exact one v m⟩

theorem Ok.inner (ok : Ok S V ξ ρ wt) {π : AutomorphicRepresentationsGL.Cusp K (Fin N)} (sat : ∀ v ∉ V, Sat (π.loc v) (Q v)) : Inner S V ξ Q ρ := by
  have := PrincipalSeriesHomology.finite_wt ok.wt
  obtain ⟨r, a, h, P⟩ := PrincipalSeriesHomology.exists_presents ok
  exact fun σ hσ => P.gone _ _ Q (PrincipalSeriesHomology.boundary_vanishes_at_eigensystem ξ h ok.wt sat hσ)

theorem Ok.occurs (ok : Ok S S ξ ρ wt) {π : AutomorphicRepresentationsGL.Cusp K (Fin N)} (w : π.Wt wt) (sat : ∀ v ∉ S, Sat (π.loc v) (Q v)) (chr : ∀ v ∈ S, HasChr (π.loc v).π (ξ v)) :
    ∃ k ≤ AutomorphicCohomology.cohomologyBottomDegree K N + AutomorphicCohomology.lz K N, dim S S ξ ρ (.id _) Q k ≠ 0 := by
  have := PrincipalSeriesHomology.finite_wt ok.wt
  choose r y lev hy using fun v => PrincipalSeriesHomology.exists_vec (fun n => (sat v n).1) (chr v)
  obtain ⟨a, h⟩ := exists_act (N := N) ok.le lev
  obtain ⟨k, le, ne⟩ := PrincipalSeriesHomology.occurs h ok.wt w sat hy
  have P : Presents ξ a := h.presents ok.ne fun v => (hy v).one
  obtain ⟨j, l, ne⟩ := P.dim_ne ρ (.id _) Q (PrincipalSeriesHomology.finite h ok.wt) (k := k) ne
  exact ⟨j, l.trans le, ne⟩

variable (ok : Ok S V ξ ρ wt) (bal : ∃ w, ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w N fun v => heckeEigenvalue₂ v (Q v)) (top : ∃ k ≥ AutomorphicCohomology.cohomologyBottomDegree K N + AutomorphicCohomology.lz K N + N * S.card, dim S V ξ ρ (.id _) Q k ≠ 0)
include ok bal top

lemma PrincipalSeriesHomology.exists_form {a : (AutomorphicCohomology.principalLevel₂ N r).Act (MvPolynomial (HeckeLetter N S V) ℂ)} (h : IsAct a) (P : Presents ξ a) :
    ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin N), π.Wt wt ∧ ArtinGalois.RCt.LocEig a (MvPolynomial.aeval (value S V ξ Q)) π := by
  have := PrincipalSeriesHomology.finite_wt ok.wt
  obtain ⟨k, le, ne⟩ := top
  obtain ⟨j, m, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Nat.pos_of_ne_zero ne).trans_le (P.dim_le ρ (.id _) Q (PrincipalSeriesHomology.finite h ok.wt) k)).ne'
  refine PrincipalSeriesHomology.cusp h ok.wt bal (k := j.2) ?_ (right_ne_zero_of_mul ne)
  linarith only [le, Finset.HasAntidiagonal.mem_antidiagonal.1 m, Nat.choose_ne_zero_iff.1 (left_ne_zero_of_mul ne)]

theorem Ok.cusp : ∃ π : AutomorphicRepresentationsGL.Cusp K (Fin N), π.Wt wt ∧ (∀ v ∉ V, Sat (π.loc v) (Q v)) ∧ ∀ v ∈ S, HasChr (π.loc v).π (ξ v) := by
  obtain ⟨r, a, h, P⟩ := PrincipalSeriesHomology.exists_presents ok
  obtain ⟨π, w, l⟩ := PrincipalSeriesHomology.exists_form ok bal top h P
  exact ⟨π, w, PrincipalSeriesHomology.sat h l, PrincipalSeriesHomology.hasChr h l⟩

theorem Ok.bound {p : ℕ} [Fact p.Prime] (ι : PadicAlgCl p ≃+* ℂ) (wild : ∀ v, v ∈ S ↔ (p : 𝓞 K) ∈ v.asIdeal)
    (slope : ∀ v ∈ S, ∃ m : Fin N → ℤ, StrictMono m ∧ ∀ i u, ∃ c, ‖c‖ = 1 ∧ ξ v i u = ι c * (‖u.1‖ : ℂ) ^ m i) (s : Finset ℕ) :
    ∑ k ∈ s, dim S V ξ ρ (.id _) Q k ≤ 2 ^ (AutomorphicCohomology.lz K N + N * S.card) := by
  have := PrincipalSeriesHomology.finite_wt ok.wt
  obtain ⟨r, a, h, P⟩ := PrincipalSeriesHomology.exists_presents ok
  obtain ⟨π, w, l⟩ := PrincipalSeriesHomology.exists_form ok bal top h P
  exact le_trans (Finset.sum_le_sum fun k _ => P.dim_le ρ (.id _) Q (PrincipalSeriesHomology.finite h ok.wt) k) (PrincipalSeriesHomology.sum_le (PrincipalSeriesHomology.bound h ok.wt w l ι wild slope) _ s)

end ArtinAllFields.EF.Sh.PatchedCuspForms
