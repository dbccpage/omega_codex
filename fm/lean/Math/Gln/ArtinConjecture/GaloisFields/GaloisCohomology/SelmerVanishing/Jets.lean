import Gln.ArtinConjecture.GaloisFields.Statements.Selmer.CountingLemmas
set_option autoImplicit false
open scoped Matrix Classical
noncomputable section
namespace ArtinGaloisProofs.AdjointSelmerVanishing

section jet
variable (K : Type) [Field K] {ι : Type} (i : ι)

open Finset in
theorem anti_single : antidiagonal (Finsupp.single i 1 : ι →₀ ℕ) =
    {(Finsupp.single i 1, 0), (0, Finsupp.single i 1)} := by
  rw [Finsupp.antidiagonal_single]
  ext ⟨a, b⟩
  simp [Finset.Nat.antidiagonal_succ]
  tauto

def psi : MvPowerSeries ι K →ₐ[K] DualNumber K where
  toFun f := TrivSqZeroExt.inl (MvPowerSeries.constantCoeff f) +
    TrivSqZeroExt.inr (MvPowerSeries.coeff (Finsupp.single i 1) f)
  map_one' := by
    ext <;> simp [MvPowerSeries.coeff_one]
  map_mul' f g := by
    ext
    · simp
    · simp [MvPowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, MvPowerSeries.coeff_zero_eq_constantCoeff]
  map_zero' := by ext <;> simp
  map_add' f g := by ext <;> simp
  commutes' c := by
    ext <;> simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C, TrivSqZeroExt.algebraMap_eq_inl]

theorem psi_surj : Function.Surjective (psi K i) := fun x =>
  ⟨MvPowerSeries.C x.fst + x.snd • MvPowerSeries.X i, by ext <;> simp [psi, MvPowerSeries.coeff_X, MvPowerSeries.coeff_C]⟩

theorem psi_one_add_X (j : ι) : psi K i (1 + MvPowerSeries.X j) = if j = i then 1 + DualNumber.eps else 1 := by
  by_cases h : j = i
  · subst h; ext <;> simp [psi, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one]
  · rw [if_neg h]
    have h' : ¬ i = j := fun e => h e.symm
    ext <;> simp [psi, MvPowerSeries.coeff_X, MvPowerSeries.coeff_one, Finsupp.single_left_inj, h']

end jet

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.BImp ArtinGalois.B8
variable {p : ℕ} [Fact p.Prime]

theorem jet_exists (E : Cf p) {ι : Type} (Gm : Germ E ι) (i : ι) : ∃ π : Gm.O →ₐ[E] DualNumber E,
    Function.Surjective π ∧ ∀ j, π (Gm.δ j) = if j = i then 1 + DualNumber.eps else 1 :=
  ⟨(psi E i).comp Gm.e.toAlgHom, (psi_surj E i).comp Gm.e.surjective, fun j => by
    simp [Gm.hδ j, psi_one_add_X]⟩

instance instIsLocalRingDualNumberSubtypeQlMemRestrictToSubgroupOfT (E : Cf p) : IsLocalRing (DualNumber E) := inferInstance

theorem jet_dual (E : Cf p) : Jet E (DualNumber E) := by
  refine ⟨inferInstanceAs (FiniteDimensional E (E × E)), fun a => ⟨a.fst, ?_⟩⟩
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst]
  simp [TrivSqZeroExt.algebraMap_eq_inl]
end ArtinGaloisProofs.AdjointSelmerVanishing
