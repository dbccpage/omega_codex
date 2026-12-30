import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CharacterSums.Defs

noncomputable section

open Polynomial

namespace PadicSections
namespace G
namespace MonicPolyFactorBijection

variable {F : Type} [Field F]

def Phi (D : MonicIrreduciblePoly F →₀ ℕ) : F[X] := D.prod fun P e => P.1 ^ e

lemma Phi_add (D E : MonicIrreduciblePoly F →₀ ℕ) : Phi (D + E) = Phi D * Phi E :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma Phi_single (P : MonicIrreduciblePoly F) (k : ℕ) : Phi (Finsupp.single P k) = P.1 ^ k :=
  Finsupp.prod_single_index (pow_zero _)

lemma Phi_zero : Phi (0 : MonicIrreduciblePoly F →₀ ℕ) = 1 := Finsupp.prod_zero_index

lemma Phi_monic (D : MonicIrreduciblePoly F →₀ ℕ) : (Phi D).Monic := by
  induction D using Finsupp.induction with
  | zero => rw [Phi_zero]; exact monic_one
  | single_add a b f _ _ ih => rw [Phi_add, Phi_single]; exact (a.2.1.pow b).mul ih

lemma Phi_natDegree (D : MonicIrreduciblePoly F →₀ ℕ) :
    (Phi D).natDegree = D.sum fun P e => e * P.1.natDegree := by
  induction D using Finsupp.induction with
  | zero => rw [Phi_zero, Finsupp.sum_zero_index, natDegree_one]
  | single_add a b f _ _ ih =>
    rw [Phi_add, Phi_single, (a.2.1.pow b).natDegree_mul (Phi_monic f), a.2.1.natDegree_pow, ih,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _)]

lemma lam_pow {R : Type} [CommRing R] (lam : F[X] → R) (h1 : lam 1 = 1)
    (hmul : ∀ f g : F[X], f.Monic → g.Monic → lam (f * g) = lam f * lam g) (f : F[X])
    (hf : f.Monic) (k : ℕ) : lam (f ^ k) = lam f ^ k := by
  induction k with
  | zero => simp [h1]
  | succ k ih => rw [pow_succ, hmul _ _ (hf.pow k) hf, ih, pow_succ]

lemma lam_Phi {R : Type} [CommRing R] (lam : F[X] → R) (h1 : lam 1 = 1)
    (hmul : ∀ f g : F[X], f.Monic → g.Monic → lam (f * g) = lam f * lam g)
    (D : MonicIrreduciblePoly F →₀ ℕ) : lam (Phi D) = D.prod fun P e => lam P.1 ^ e := by
  induction D using Finsupp.induction with
  | zero => rw [Phi_zero, Finsupp.prod_zero_index, h1]
  | single_add a b f _ _ ih =>
    rw [Phi_add, Phi_single, hmul _ _ (a.2.1.pow b) (Phi_monic f), ih,
      lam_pow lam h1 hmul _ a.2.1 b,
      Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    congr 1
    exact (Finsupp.prod_single_index (h := fun (x : MonicIrreduciblePoly F) (e : ℕ) => lam x.1 ^ e) (pow_zero _)).symm

open UniqueFactorizationMonoid in
lemma count_Phi [DecidableEq F] (D : MonicIrreduciblePoly F →₀ ℕ) (Q : MonicIrreduciblePoly F) :
    (normalizedFactors (Phi D)).count Q.1 = D Q := by
  induction D using Finsupp.induction with
  | zero => rw [Phi_zero, normalizedFactors_one]; simp
  | single_add a b f _ _ ih =>
    rw [Phi_add, Phi_single, normalizedFactors_mul ((a.2.1.pow b).ne_zero) (Phi_monic f).ne_zero,
      normalizedFactors_pow, normalizedFactors_irreducible a.2.2, a.2.1.normalize_eq_self,
      Multiset.count_add, Multiset.count_nsmul, ih, Finsupp.add_apply, Finsupp.single_apply,
      Multiset.count_singleton]
    congr 1
    by_cases h : a = Q
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (Subtype.ext h'.symm)), mul_zero]

lemma Phi_inj : Function.Injective (Phi (F := F)) := by
  classical
  intro D E h
  ext Q
  rw [← count_Phi D Q, ← count_Phi E Q, h]

lemma Phi_surj : ∀ n : ℕ, ∀ f : F[X], f.Monic → f.natDegree = n → ∃ D, Phi D = f := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf hn
    by_cases h0 : n = 0
    · refine ⟨0, ?_⟩
      rw [Phi_zero]
      exact (Polynomial.eq_one_of_monic_natDegree_zero hf (hn.trans h0)).symm
    · have hu : ¬ IsUnit f := fun hu => h0 (hn ▸ natDegree_eq_zero_of_isUnit hu)
      obtain ⟨g, hg, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hu hf.ne_zero
      classical
      have hQm : (normalize g).Monic := monic_normalize hg.ne_zero
      have hQi : Irreducible (normalize g) := (normalize_associated g).symm.irreducible hg
      obtain ⟨h, rfl⟩ := (normalize_dvd_iff.mpr hgf)
      have hhm : h.Monic := hQm.of_mul_monic_left hf
      have hdeg := hQm.natDegree_mul hhm
      have hpos : 0 < (normalize g).natDegree :=
        natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hQi)
      obtain ⟨D, hD⟩ := ih h.natDegree (by omega) h hhm rfl
      refine ⟨Finsupp.single ⟨normalize g, hQm, hQi⟩ 1 + D, ?_⟩
      rw [Phi_add, Phi_single, pow_one, hD]

end MonicPolyFactorBijection

theorem monicPolyEulerProduct_holds : MonicPolyEulerProduct := by
  intro F _ _ R _ lam h1 hmul n
  unfold EffectiveDivisorNewtonIdentity.effSum
  refine finsum_mem_eq_of_bijOn MonicPolyFactorBijection.Phi ⟨?_, ?_, ?_⟩ ?_
  · intro D hD
    exact ⟨MonicPolyFactorBijection.Phi_monic D, (MonicPolyFactorBijection.Phi_natDegree D).trans hD⟩
  · exact MonicPolyFactorBijection.Phi_inj.injOn
  · rintro f ⟨hf, hn⟩
    obtain ⟨D, hD⟩ := MonicPolyFactorBijection.Phi_surj n f hf hn
    refine ⟨D, ?_, hD⟩
    show (D.sum fun x e => e * x.1.natDegree) = n
    rw [← MonicPolyFactorBijection.Phi_natDegree, hD, hn]
  · intro D _
    exact (MonicPolyFactorBijection.lam_Phi lam h1 hmul D).symm

end G
end PadicSections
