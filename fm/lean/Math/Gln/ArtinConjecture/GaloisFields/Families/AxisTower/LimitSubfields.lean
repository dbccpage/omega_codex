import Gln.ArtinConjecture.GaloisFields.Families.AxisTower.Statements
import Gln.ArtinConjecture.GaloisFields.Families.DihedralFamily.QuadraticDatum
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Filter
noncomputable section
namespace ArtinGaloisProofs.F10_three
open ArtinGalois.Fam
open DworkFamily.St (Fld Qb Zb Ql AbsGaloisRat Gal Ine IsFrob)

theorem baseChange_self {K : Fld} [NumberField K] {n : ℕ} {φ : RamanujanSelberg.G K n → ℂ} (hC : IsAlmostSphericalCuspForm φ) : IsCuspidalBaseChange₃ φ φ := by
  refine ⟨hC.1, hC.1, hC.2, hC.2, Filter.Eventually.of_forall fun w' w f a ho ha => ?_⟩
  obtain rfl := ArtinGaloisProofs.DescentQuadraticField.eq_of_over_self (F := K) ho.1
  have h1 : 1 < Ideal.absNorm w'.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm w'
  have hf : f = 1 := (Nat.pow_eq_self_iff h1).1 ho.2.symm
  subst hf
  simpa using ha

theorem limField_mono {p : ℕ} {L L' : ℕ → Fld} (h : IsLimField p L) (hle : ∀ᶠ n in NatHyperfilter₂, L' n ≤ L n) :
    IsLimField p L' := by
  obtain ⟨N, b, hN, hev⟩ := h
  refine ⟨N, b, hN, ?_⟩
  filter_upwards [hev, hle] with n hn hl
  obtain ⟨M, k, h1, h2, rest⟩ := hn
  exact ⟨M, k, h1, hl.trans h2, rest⟩

section chain
variable {M : ℕ → Fld} {l : ℕ → ℕ} {k : ℕ} (h : ∀ j < k, ArtinGalois.Data.CycExt (l j) (M j) (M (j + 1)))
include h

theorem chain_le : ∀ i j, i ≤ j → j ≤ k → M i ≤ M j := by
  intro i j hij hjk
  induction j with
  | zero => obtain rfl := Nat.le_zero.1 hij; exact le_rfl
  | succ j ih =>
    rcases Nat.of_le_succ hij with hij | rfl
    · exact (ih hij (by omega)).trans (h j (by omega)).1
    · exact le_rfl

theorem chain_reach : ∀ i ≤ k, Reach (M 0) (M i) := by
  intro i hi
  induction i with
  | zero => exact Relation.ReflTransGen.refl
  | succ i ih => exact Relation.ReflTransGen.tail (ih (by omega)) ⟨l i, h i (by omega)⟩
end chain

end ArtinGaloisProofs.F10_three
