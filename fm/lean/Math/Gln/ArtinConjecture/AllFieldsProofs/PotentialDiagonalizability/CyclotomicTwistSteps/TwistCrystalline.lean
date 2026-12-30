import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Unbroken.CyclotomicPower
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Twist
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.CyclotomicTwistNorm
open ArtinAllFieldsProofs.PotentialDiagonalisability
variable {p : ℕ} [Fact p.Prime]

theorem epsPow_inv_eq (k : ℕ) (g : PadicHodge.Γ p) : (epsPow k g)⁻¹ = PadicHodge.epsL g ^ (-(k : ℤ)) := by
  rw [zpow_neg, zpow_natCast]
  rfl

theorem twist_crys {n : ℕ} (H : Subgroup (PadicHodge.Γ p)) (U : PadicHodge.LRep p n) (k : ℕ) (hU : PadicHodge.Crys H U) :
    PadicHodge.Crys H (twistL (fun g => (epsPow k g)⁻¹) U) := by
  refine ((PadicHodge.local_admissibility_laws p).twist n H U _ (-(k : ℤ)) (fun g _ => ?_)).1 hU
  show Matrix.scalar (Fin n) (((epsPow k g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) * (U g).val = _
  rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, epsPow_inv_eq]

theorem char_crys (H : Subgroup (PadicHodge.Γ p)) (hH : IsOpen (H : Set (PadicHodge.Γ p))) (k : ℕ) :
    PadicHodge.Crys H (fun g => (Units.map (Matrix.scalar (Fin 1)).toMonoidHom ((epsPow k g)⁻¹)) : PadicHodge.LRep p 1) := by
  refine ((PadicHodge.local_admissibility_laws p).twist 1 H 1 _ (-(k : ℤ)) (fun g _ => ?_)).1 ((PadicHodge.local_admissibility_laws p).triv 1 H hH).1
  show Matrix.scalar (Fin 1) (((epsPow k g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) = _
  rw [Matrix.scalar_apply, epsPow_inv_eq, Pi.one_apply, Units.val_one, Matrix.smul_one_eq_diagonal]

theorem crys_restr {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hH' : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H)
    (U : PadicHodge.LRep p n) (h : PadicHodge.Crys H U) : PadicHodge.Crys H' U :=
  ((PadicHodge.local_admissibility_laws p).res n H H' U U 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)).1 h

theorem cont_of_crys {n : ℕ} {H : Subgroup (PadicHodge.Γ p)} {U : PadicHodge.LRep p n} (h : PadicHodge.Crys H U) :
    Continuous fun s : H => ((U s : GL (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) :=
  h.1.2.2.domRestrict

theorem ht_restr_twist {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hH' : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H)
    (U : PadicHodge.LRep p n) (hc : PadicHodge.Crys H U) (k : ℕ) (γ : PadicHodge.Γ p) (M : Multiset ℤ) (hM : PadicHodge.HasHT H U γ M) :
    PadicHodge.HasHT H' (twistL (fun g => (epsPow k g)⁻¹) U) γ (M.map (· + (k : ℤ))) := by
  have L := PadicHodge.local_admissibility_laws p
  have hHTL : PadicHodge.IsHodgeTateLocal H U := L.hodgeTateOfDeRham n H U (L.cris_dR n H U hc)
  have hR := ((L.res n H H' U U 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)).2.2.2.1 hHTL).2
  have hM' : PadicHodge.HasHT H' U γ M := (hR γ M).1 (by simpa using hM)
  have htw := (L.twist n H' U (twistL (fun g => (epsPow k g)⁻¹) U) (-(k : ℤ)) (fun g _ => by
    show Matrix.scalar (Fin n) (((epsPow k g)⁻¹ : (PadicHodge.Qp p)ˣ) : PadicHodge.Qp p) * (U g).val = _
    rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, epsPow_inv_eq])).2.2.2
  intro i
  rw [htw γ i, ← hM' (i + -(k : ℤ))]
  have e : i = (i + -(k : ℤ)) + (k : ℤ) := by ring
  conv_lhs => rw [e]
  exact Multiset.count_map_eq_count' (· + (k : ℤ)) M (add_left_injective _) _

theorem ht_restr {n : ℕ} {H H' : Subgroup (PadicHodge.Γ p)} (hH' : IsOpen (H' : Set (PadicHodge.Γ p))) (hle : H' ≤ H)
    (U : PadicHodge.LRep p n) (hc : PadicHodge.Crys H U) (γ : PadicHodge.Γ p) (M : Multiset ℤ) (hM : PadicHodge.HasHT H U γ M) :
    PadicHodge.HasHT H' U γ M := by
  have L := PadicHodge.local_admissibility_laws p
  have hHTL : PadicHodge.IsHodgeTateLocal H U := L.hodgeTateOfDeRham n H U (L.cris_dR n H U hc)
  have hR := ((L.res n H H' U U 1 1 hH' (fun g hg => by simpa using hle hg) (fun g _ => by simp)).2.2.2.1 hHTL).2
  exact (hR γ M).1 (by simpa using hM)

end ArtinAllFieldsProofs.CyclotomicTwistNorm
