import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.Defs
import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms
open CategoryTheory NumberField Polynomial
variable {K : CharactersWithLocalConditions.Fld} [NumberField K] {n : ℕ}

theorem coeff_roots (c : ℂ) (A : Multiset ℂ) (j) : (A.map fun a => 1 - C (c * a) * X).prod.coeff j = (-1) ^ j * c ^ j * A.esymm j := by
  induction A using Multiset.induction generalizing j with
  | empty => cases j <;> simp [Multiset.esymm, coeff_one, Multiset.powersetCard_zero_right]
  | cons a A ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, sub_mul, one_mul, coeff_sub, mul_assoc, coeff_C_mul, ih]
    cases j with
    | zero => simp [Multiset.esymm]
    | succ j =>
      rw [coeff_X_mul, ih]
      simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]; ring

theorem eigv_prod_roots_eq_ev (v : AdelicSymplecticBasics.Pl K) (A : Multiset ℂ) {j} (le : j ≤ n + 1) :
    heckeEigenvalue₂ v (A.map fun a => 1 - C ((SymplecticTransfer.qv v : ℂ) ^ ((n : ℂ) / 2) * a) * X).prod j = UnitaryTraceFormula.ev v (n + 1) j A := by
  have q : (Ideal.absNorm v.asIdeal : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (mt Ideal.absNorm_eq_zero_iff.1 v.ne_bot)
  have e : (j : ℂ) * (n / 2) = (j * (n + 1 - j) : ℕ) / 2 + j.choose 2 := by rw [Nat.cast_choose_two]; push_cast [le]; ring
  rw [heckeEigenvalue₂, coeff_roots, UnitaryTraceFormula.ev, show (SymplecticTransfer.qv v : ℂ) = Ideal.absNorm v.asIdeal by simp [SymplecticTransfer.qv], ← Complex.cpow_nat_mul, e, Complex.cpow_add _ _ q, Complex.cpow_natCast,
    div_eq_iff (mul_ne_zero (by simp) (pow_ne_zero _ q))]
  ring

theorem balW_eigv_of_roots {w c} {Q : AdelicSymplecticBasics.Pl K → ℂ[X]} (bal : ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w (n + 1) c) (h : ∀ᶠ v in Filter.cofinite, ∃ A : Multiset ℂ, A.card = n + 1 ∧
    (∀ j ∈ Finset.Icc 1 (n + 1), c v j = UnitaryTraceFormula.ev v (n + 1) j A) ∧ Q v = (A.map fun a => 1 - C ((SymplecticTransfer.qv v : ℂ) ^ ((n : ℂ) / 2) * a) * X).prod) :
    ArtinAllFieldsProofs.P3_11.IsBalancedOfWeight w (n + 1) fun v => heckeEigenvalue₂ v (Q v) := fun a ω pos rk ra k => bal a ω pos rk ra <| by
  filter_upwards [h, k] with v ⟨A, _, e, q⟩ ⟨s, B, b, f, r⟩
  exact ⟨s, B, b, fun j m => by rw [← f j m, e j m, q, eigv_prod_roots_eq_ev v A (Finset.mem_Icc.1 m).2], r⟩

instance (priority := high) topRing {p : ℕ} [Fact p.Prime] : IsTopologicalRing (PadicAlgCl p) := NonUnitalSeminormedRing.toIsTopologicalRing
instance (priority := high) unifGroup {p : ℕ} [Fact p.Prime] : IsUniformAddGroup (PadicAlgCl p) := SeminormedAddCommGroup.to_isUniformAddGroup

end ArtinAllFields.EF.Sh.PatchedCuspForms
