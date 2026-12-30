import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.CyclotomicPrimeDivisors.RootsFieldCard
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.DegenerateKummerCase.FieldSizes
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FrobeniusCharacters.Evaluation
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldHomomorphisms.GlobalStatements

noncomputable section

namespace PadicSections
namespace G
namespace ConstantAutomorphismAgreement

open HE Polynomial

theorem fix_finite_ncard {F : Type} [Field F] (N : ℕ) (hN : 1 < N) :
    {x : F | x ^ N = x}.Finite ∧ {x : F | x ^ N = x}.ncard ≤ N := by
  classical
  have hP : (X ^ N - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hN
  have hsub : {x : F | x ^ N = x} ⊆ ((X ^ N - X : F[X]).roots.toFinset : Set F) := by
    intro x hx
    have hx' : x ^ N = x := hx
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot, eval_sub, eval_pow, eval_X, hx',
      sub_self]
  refine ⟨(Finset.finite_toSet _).subset hsub, ?_⟩
  calc {x : F | x ^ N = x}.ncard ≤ ((X ^ N - X : F[X]).roots.toFinset : Set F).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (X ^ N - X : F[X]).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ Multiset.card (X ^ N - X : F[X]).roots := Multiset.toFinset_card_le _
    _ ≤ (X ^ N - X : F[X]).natDegree := card_roots' _
    _ = N := FiniteField.X_pow_card_sub_X_natDegree_eq F hN

def frobSub (F : Type) [Field F] (p c : ℕ) [Fact p.Prime] [CharP F p] : Subfield F :=
  RingHom.eqLocusField (iterateFrobenius F p c) (RingHom.id F)

theorem mem_frobSub {F : Type} [Field F] {p : ℕ} (c : ℕ) [Fact p.Prime] [CharP F p] (x : F) :
    x ∈ frobSub F p c ↔ x ^ (p ^ c) = x := by
  show iterateFrobenius F p c x = x ↔ _
  rw [iterateFrobenius_def]

theorem unity_pow (p l b : ℕ) (hp : p.Prime) (hl : l.Prime) (hpl : p ≠ l)
    {M : Type} [Monoid M] (x : M) (hx : x ^ (l ^ b) = 1) :
    1 ≤ Nat.totient (l ^ b) ∧ x ^ (p ^ Nat.totient (l ^ b)) = x := by
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    simp only [pow_zero, pow_one] at hx
    subst hx
    simp
  · exact pow_pow_totient_prime_pow_eq_self p l b hp hl hpl hb x hx

theorem roots_finite {F : Type} [Field F] (p l b : ℕ) [hp : Fact p.Prime] [CharP F p]
    (hl : l.Prime) (hpl : p ≠ l) : Finite (rootsField F l b) := by
  have h1 := (unity_pow p l b hp.out hl hpl (1 : F) (one_pow _)).1
  have hle : rootsField F l b ≤ frobSub F p (Nat.totient (l ^ b)) := by
    refine Subfield.closure_le.mpr ?_
    intro x hx
    exact (mem_frobSub _ x).mpr (unity_pow p l b hp.out hl hpl x hx).2
  have hN : 1 < p ^ Nat.totient (l ^ b) := Nat.one_lt_pow (by omega) hp.out.one_lt
  have hfin := (fix_finite_ncard (F := F) _ hN).1
  have hsub : (rootsField F l b : Set F) ⊆ {x : F | x ^ (p ^ Nat.totient (l ^ b)) = x} :=
    fun x hx ↦ (mem_frobSub _ x).mp (hle hx)
  exact (hfin.subset hsub).to_subtype

end ConstantAutomorphismAgreement

namespace ConstantAutomorphismAgreement

open HE

theorem card_le {A C : Type} [Field A] [Field C] (p l b : ℕ) [Fact p.Prime] [CharP A p]
    [CharP C p] (hl : l.Prime) (hpl : p ≠ l) (ω : C) (hω : IsPrimitiveRoot ω (l ^ b)) :
    Nat.card (rootsField A l b) ≤ Nat.card (rootsField C l b) := by
  haveI hC := roots_finite (F := C) p l b hl hpl
  haveI hA := roots_finite (F := A) p l b hl hpl
  obtain ⟨c, hc, -⟩ := card_rootsField_eq_ringChar_pow C l b hC
  rw [ringChar.eq C p] at hc
  have hdvd := pow_dvd_card_rootsField_sub_one C l b hC ω hω hl.pos
  set q := Nat.card (rootsField C l b) with hqdef
  have hq1 : 1 < q := Finite.one_lt_card
  have hsub : (rootsField A l b : Set A) ⊆ {x : A | x ^ q = x} := by
    have hle : rootsField A l b ≤ frobSub A p c := by
      refine Subfield.closure_le.mpr ?_
      intro x hx
      have hx' : x ^ (l ^ b) = 1 := hx
      rw [SetLike.mem_coe, mem_frobSub, ← hc]
      obtain ⟨k, hk⟩ := hdvd
      have : x ^ (q - 1) = 1 := by rw [hk, pow_mul, hx', one_pow]
      calc x ^ q = x ^ (q - 1 + 1) := by congr 1; omega
        _ = x := by rw [pow_succ, this, one_mul]
    intro x hx
    have := (mem_frobSub c x).mp (hle hx)
    rw [← hc] at this
    exact this
  have hfc := fix_finite_ncard (F := A) q hq1
  calc Nat.card (rootsField A l b) = (rootsField A l b : Set A).ncard := (Nat.card_coe_set_eq _)
    _ ≤ {x : A | x ^ q = x}.ncard := Set.ncard_le_ncard hsub hfc.1
    _ ≤ q := hfc.2

theorem autK_zero {K : Type} [Field K] {p : ℕ} [hp : Fact p.Prime] {si si' : Cl K → Cl K}
    (h : IsInverseConstantAutPair (K := K) p si si') : si 0 = 0 := by
  have h0 : (0 : Cl K) ∈ kSet (K := K) p :=
    ⟨1, le_rfl, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩
  have := (h.2.2.2.2 0 h0 0 h0).1
  rw [add_zero] at this
  exact left_eq_add.mp this

theorem autK_neg {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {si si' : Cl K → Cl K}
    (h : IsInverseConstantAutPair (K := K) p si si') {x : Cl K} (hx : x ∈ kSet (K := K) p)
    (hnx : -x ∈ kSet (K := K) p) : si (-x) = - si x := by
  have := (h.2.2.2.2 x hx (-x) hnx).1
  rw [add_neg_cancel, autK_zero h] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm

theorem autK_inv {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {si si' : Cl K → Cl K}
    (h : IsInverseConstantAutPair (K := K) p si si') {x : Cl K} (hx : x ∈ kSet (K := K) p)
    (hix : x⁻¹ ∈ kSet (K := K) p) (hx0 : x ≠ 0) : si x⁻¹ = (si x)⁻¹ := by
  have := (h.2.2.2.2 x hx x⁻¹ hix).2
  rw [mul_inv_cancel₀ hx0, h.2.2.2.1] at this
  exact eq_inv_of_mul_eq_one_right this.symm

end ConstantAutomorphismAgreement

def RootsOfUnityAgreementExtends : Prop :=
  ∀ (p l : ℕ) [Fact p.Prime], l.Prime → p ≠ l →
  ∀ (ka K : Type) [Field ka] [Finite ka] [CharP ka p] [Field K] [Algebra ka K],
    B.IsFunField ka K → ∀ D : HE.Datum K, HE.DensityEvaluationRootConditions p l D →
    ∀ si si' si0 si0' : HE.Cl K → HE.Cl K, HE.IsInverseConstantAutPair (K := K) p si si' →
      HE.IsInverseConstantAutPair (K := K) p si0 si0' →
      (∀ (z : HE.Cl K) (c : ℕ), z ^ (l ^ c) = 1 → si z = si0 z) →
      ∀ b : ℕ, ∀ z : HE.Cl K, z ^ (HE.Qb l D b - 1) = 1 → si z = si0 z

theorem rootsOfUnityAgreementExtends_holds : RootsOfUnityAgreementExtends := by
  intro p l _ hl hpl ka K _ _ _ _ _ _hK D hR si si' si0 si0' hA hA0 hroot b z hz
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP D.Om p := HE.charP_of_evaluation (p := p) Fact.out hR.1 hR.2.2.1
  obtain ⟨ω, hω⟩ := hR.2.1.1 b
  haveI : NeZero ((l ^ b : ℕ) : HE.Cl K) := ⟨by
    rw [Ne, CharP.cast_eq_zero_iff (HE.Cl K) p]
    intro h
    exact hpl ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp ((Fact.out : p.Prime).dvd_of_dvd_pow h))⟩
  obtain ⟨η, hη⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (l ^ b) (HE.Cl K))
    (Polynomial.degree_cyclotomic_pos (l ^ b) (HE.Cl K) (pow_pos hl.pos b)).ne'
  have hηp : IsPrimitiveRoot η (l ^ b) := Polynomial.isRoot_cyclotomic_iff.mp hη
  have hQ : HE.Qb l D b = Nat.card (HE.rootsField (HE.Cl K) l b) :=
    le_antisymm (ConstantAutomorphismAgreement.card_le p l b hl hpl η hηp) (ConstantAutomorphismAgreement.card_le p l b hl hpl ω hω)
  haveI hfin := ConstantAutomorphismAgreement.roots_finite (F := HE.Cl K) p l b hl hpl
  obtain ⟨c, hc, -⟩ := card_rootsField_eq_ringChar_pow (HE.Cl K) l b hfin
  rw [ringChar.eq (HE.Cl K) p] at hc
  rw [hQ] at hz
  set q := Nat.card (HE.rootsField (HE.Cl K) l b) with hqd
  have hq1 : 1 < q := Finite.one_lt_card
  have hc1 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, pow_zero] at hc; omega
    · exact h
  have hEsub : (HE.rootsField (HE.Cl K) l b : Set (HE.Cl K)) ⊆ {x | x ^ q = x} := by
    intro x hx
    haveI := Fintype.ofFinite (HE.rootsField (HE.Cl K) l b)
    have h1 := FiniteField.pow_card (⟨x, hx⟩ : HE.rootsField (HE.Cl K) l b)
    have h2 := congrArg Subtype.val h1
    show x ^ q = x
    rw [hqd, Nat.card_eq_fintype_card]
    simpa using h2
  have hfq := ConstantAutomorphismAgreement.fix_finite_ncard (F := HE.Cl K) q hq1
  have hEeq : (HE.rootsField (HE.Cl K) l b : Set (HE.Cl K)) = {x | x ^ q = x} :=
    have hEn : (HE.rootsField (HE.Cl K) l b : Set (HE.Cl K)).ncard = q :=
      (Nat.card_coe_set_eq _).symm
    Set.eq_of_subset_of_ncard_le hEsub (by rw [hEn]; exact hfq.2) hfq.1
  have hkE : ∀ x ∈ Subfield.closure {x : HE.Cl K | x ^ (l ^ b) = 1}, x ∈ HE.kSet (K := K) p := by
    intro x hx
    have hx' : x ∈ (HE.rootsField (HE.Cl K) l b : Set (HE.Cl K)) := hx
    rw [hEeq] at hx'
    refine ⟨c, hc1, ?_⟩
    rw [← hc]
    exact hx'
  have hzE : z ∈ Subfield.closure {x : HE.Cl K | x ^ (l ^ b) = 1} := by
    have : z ∈ (HE.rootsField (HE.Cl K) l b : Set (HE.Cl K)) := by
      rw [hEeq]
      show z ^ q = z
      calc z ^ q = z ^ (q - 1 + 1) := by congr 1; omega
        _ = z := by rw [pow_succ, hz, one_mul]
    exact this
  clear hz
  induction hzE using Subfield.closure_induction with
  | mem x hx => exact hroot x b hx
  | one => rw [hA.2.2.2.1, hA0.2.2.2.1]
  | add x y hx hy ihx ihy =>
    rw [(hA.2.2.2.2 x (hkE x hx) y (hkE y hy)).1, (hA0.2.2.2.2 x (hkE x hx) y (hkE y hy)).1,
      ihx, ihy]
  | neg x hx ih =>
    rw [ConstantAutomorphismAgreement.autK_neg hA (hkE x hx) (hkE _ (neg_mem hx)),
      ConstantAutomorphismAgreement.autK_neg hA0 (hkE x hx) (hkE _ (neg_mem hx)), ih]
  | inv x hx ih =>
    by_cases hx0 : x = 0
    · subst hx0
      rw [inv_zero, ConstantAutomorphismAgreement.autK_zero hA, ConstantAutomorphismAgreement.autK_zero hA0]
    · rw [ConstantAutomorphismAgreement.autK_inv hA (hkE x hx) (hkE _ (inv_mem hx)) hx0,
        ConstantAutomorphismAgreement.autK_inv hA0 (hkE x hx) (hkE _ (inv_mem hx)) hx0, ih]
  | mul x y hx hy ihx ihy =>
    rw [(hA.2.2.2.2 x (hkE x hx) y (hkE y hy)).2, (hA0.2.2.2.2 x (hkE x hx) y (hkE y hy)).2,
      ihx, ihy]

end G
end PadicSections


