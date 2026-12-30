import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.LangTheorem.Statements

noncomputable section

namespace PadicSections
namespace G

theorem dvdOfFiniteSubfieldLe_holds : DvdOfFiniteSubfieldLe := by
  classical
  intro p _ K _ _ d i hd h
  have hp : p.Prime := Fact.out
  have hc : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  set r := i % d with hr
  have hrd : r < d := Nat.mod_lt _ (by omega)
  have hroot : ∀ y : HE.Cl K, y ^ (p ^ d) = y → y ^ (p ^ r) = y := by
    intro y hy
    have e1 : i = d * (i / d) + r := (Nat.div_add_mod i d).symm
    have := h y hy
    rw [e1, pow_add, pow_mul, ScalingByConstants.iter hy (i / d)] at this
    exact this
  by_contra hndvd
  have hr0 : r ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have h1d : 1 < p ^ d := Nat.one_lt_pow (by omega) hp.one_lt
  have h1r : 1 < p ^ r := Nat.one_lt_pow hr0 hp.one_lt
  set f : Polynomial (HE.Cl K) := Polynomial.X ^ (p ^ d) - Polynomial.X with hf
  set f' : Polynomial (HE.Cl K) := Polynomial.X ^ (p ^ r) - Polynomial.X with hf'
  have hf0 : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) h1d
  have hf'0 : f' ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (HE.Cl K) h1r
  have hsep : f.Separable := galois_poly_separable p (p ^ d) (dvd_pow_self p (by omega))
  have hcard : Multiset.card f.roots = p ^ d := by
    rw [← FiniteField.X_pow_card_sub_X_natDegree_eq (HE.Cl K) h1d]
    exact (IsAlgClosed.splits f).natDegree_eq_card_roots.symm
  have hsub : f.roots.toFinset ⊆ f'.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf0] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf'0]
    have hy' : y ^ (p ^ d) = y := by
      simpa [f, Polynomial.IsRoot, sub_eq_zero] using hy
    simp [f', Polynomial.IsRoot, hroot y hy']
  have c1 : f.roots.toFinset.card = p ^ d := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep), hcard]
  have c2 : f'.roots.toFinset.card ≤ p ^ r := by
    calc f'.roots.toFinset.card ≤ Multiset.card f'.roots := Multiset.toFinset_card_le _
      _ ≤ f'.natDegree := Polynomial.card_roots' _
      _ = p ^ r := FiniteField.X_pow_card_sub_X_natDegree_eq (HE.Cl K) h1r
  have := Finset.card_le_card hsub
  have hlt : p ^ r < p ^ d := Nat.pow_lt_pow_right hp.one_lt hrd
  omega

theorem stabilizerContainsFiniteFixer_holds : StabilizerContainsFiniteFixer := by
  intro K' E _ _ th hth w
  classical
  let Ew : IntermediateField E (HE.Cl E) := IntermediateField.adjoin E {w}
  have : FiniteDimensional E Ew :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral w)
  have hU : IsOpen ((Ew.fixingSubgroup : Subgroup (HE.GK E)) : Set (HE.GK E)) :=
    IntermediateField.fixingSubgroup_isOpen Ew
  have hN : th ⁻¹' ((Ew.fixingSubgroup : Subgroup (HE.GK E)) : Set (HE.GK E)) ∈ nhds (1 : HE.GK K') :=
    (hU.preimage hth).mem_nhds (by simp [map_one])
  obtain ⟨M, hM, hMU⟩ := (krullTopology_mem_nhds_one_iff K' (HE.Cl K') _).1 hN
  obtain ⟨S, hS⟩ := IntermediateField.fg_of_fg_toSubalgebra M
    (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 (by exact hM)))
  refine ⟨S, fun g hg => ?_⟩
  have hle : M ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [← hS, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hf
    have hst : g ∈ MulAction.stabilizer (HE.GK K') x := hg x (Finset.mem_coe.1 hx)
    exact (MulAction.stabilizer (HE.GK K') x).zpow_mem hst k
  have hgM : g ∈ M.fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    exact (IntermediateField.mem_fixedField_iff _ _).1 (hle hx) g (Subgroup.mem_zpowers g)
  have h2 := hMU hgM
  simp only [Set.mem_preimage, SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at h2
  exact h2 w (IntermediateField.mem_adjoin_simple_self E w)

end G
end PadicSections
