import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphisms.LiftStatements
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CentralLifting.DatumAxioms
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.Separation
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.StableSubgroups.Main
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumProL
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.ProLGroups.DatumTopology

namespace PadicSections
namespace G

theorem datumQuotient_eq_one_of_pow_coprime {l : ℕ} (hl : l.Prime) (D : SdDatum l) (hrk : characterLiftRankFormula D)
    (h : DatumQuotientGroup D) (m : ℕ) (hm : Nat.Coprime l m) (hh : h ^ m = 1) : h = 1 := by
  have := quotientTotallyDisconnected_holds l D
  obtain ⟨-, ⟨k, -, hd⟩, -, -⟩ := hrk
  by_contra h1
  obtain ⟨W, hW, -, hhW⟩ := cgSep_holds (DatumQuotientGroup D) h h1 ⊤ isOpen_univ
  obtain ⟨N, hNn, hNo, hNW, -, -⟩ :=
    cgStab_holds l (DatumQuotientGroup D) _ hl (cgSdProL_holds D) (hd ⊤ isOpen_univ) (MulEquiv.refl _)
      continuous_id W hW
  obtain ⟨e, he⟩ := cgSdProL_holds D N hNn hNo
  have hhN : h ∉ N := fun hx => hhW (hNW hx)
  apply hhN
  rw [← QuotientGroup.eq_one_iff]
  have h2 : orderOf (h : DatumQuotientGroup D ⧸ N) ∣ m := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← QuotientGroup.mk_pow, hh, QuotientGroup.mk_one]
  have h3 : orderOf (h : DatumQuotientGroup D ⧸ N) ∣ l ^ e := by
    rw [← he, Subgroup.index]
    exact orderOf_dvd_natCard _
  have h4 : Nat.Coprime (l ^ e) m := Nat.Coprime.pow_left e hm
  have h5 : orderOf (h : DatumQuotientGroup D ⧸ N) = 1 :=
    Nat.eq_one_of_dvd_coprimes h4 h3 h2
  exact orderOf_eq_one_iff.mp h5

theorem datumQuotient_torsion_free {l : ℕ} (hl : l.Prime) (D : SdDatum l) (hrk : characterLiftRankFormula D)
    (g : DatumQuotientGroup D) (n : ℕ) (hn : 0 < n) (hg : g ^ n = 1) : g = 1 := by
  obtain ⟨a, m, hm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.pos_iff_ne_zero.mp hn) l
    hl.one_lt.ne'
  have hc : Nat.Coprime l m := (Nat.Prime.coprime_iff_not_dvd hl).2 hm
  have h1 : (g ^ (l ^ a)) ^ m = 1 := by rw [← pow_mul, ← hnm, hg]
  have h2 := datumQuotient_eq_one_of_pow_coprime hl D hrk _ m hc h1
  exact cgBlockA_tors D hl hrk g a h2

theorem infinite_datumQuotientGroup {l : ℕ} (hl : l.Prime) (D : SdDatum l) (hrk : characterLiftRankFormula D) :
    Infinite (DatumQuotientGroup D) := by
  by_contra hinf
  rw [not_infinite_iff_finite] at hinf
  have hall : ∀ g : DatumQuotientGroup D, g = 1 := fun g =>
    datumQuotient_torsion_free hl D hrk g (Nat.card (DatumQuotientGroup D)) Nat.card_pos (pow_card_eq_one')
  obtain ⟨-, ⟨k, hk, hd⟩, -, -⟩ := hrk
  have hD := hd ⊤ isOpen_univ
  have hsub : Subsingleton (CgChar l (⊤ : Subgroup (DatumQuotientGroup D))) := by
    constructor
    intro χ₁ χ₂
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    have hx : x = 1 := Subtype.ext (hall x.1)
    rw [hx, map_one, map_one]
  have h1 : Nat.card (CgChar l (⊤ : Subgroup (DatumQuotientGroup D))) = 1 :=
    Nat.card_of_subsingleton (⟨1, by rw [MonoidHom.ker_one]; exact isOpen_univ⟩ :
      CgChar l (⊤ : Subgroup (DatumQuotientGroup D)))
  unfold CgD at hD
  rw [h1] at hD
  have hpos : (if D.r = 0 then 2 else 1) + (⊤ : Subgroup (DatumQuotientGroup D)).index * k ≠ 0 := by
    split_ifs <;> omega
  exact absurd hD.symm (Nat.one_lt_pow hpos hl.one_lt).ne'

theorem quotientInfiniteTorsionFree_holds : ∀ l : ℕ, QuotientInfiniteTorsionFree l := by
  intro l hl D hA
  have hrk : characterLiftRankFormula D := hA.2.2.2
  exact ⟨infinite_datumQuotientGroup hl D hrk, datumQuotient_torsion_free hl D hrk, fun i => hrk.2.2.1 i⟩

end G
end PadicSections
