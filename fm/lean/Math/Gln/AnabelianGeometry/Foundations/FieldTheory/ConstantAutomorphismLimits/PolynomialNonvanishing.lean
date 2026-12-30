import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantAutomorphismLimits.Statements

noncomputable section

namespace PadicSections
namespace G

theorem monoid_pow_pow_mul_eq_self₂ {M : Type} [Monoid M] {x : M} {p n : ℕ} (h : x ^ (p ^ n) = x) (k : ℕ) :
    x ^ (p ^ (n * k)) = x := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

theorem charP_of_two_le_qb {p l : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP (HE.Cl K) p]
    (D : HE.Datum K) (hR : HE.DensityEvaluationRootConditions p l D) (hQ : 2 ≤ HE.Qb l D 1) : CharP D.Om p := by
  have hfin : Finite (HE.rootsField D.Om l 1) :=
    Nat.finite_of_card_ne_zero (by unfold HE.Qb at hQ; omega)
  set F := HE.rootsField D.Om l 1
  set q := ringChar F with hq
  have hqp : q.Prime := CharP.prime_ringChar F
  have hcast : ∀ n : ℕ, ((n : F) = 0 ↔ (n : D.Om) = 0) := by
    intro n
    rw [← Subtype.coe_inj]
    simp
  haveI : CharP D.Om q := ⟨fun n => by rw [← hcast]; exact ringChar.spec F n⟩
  obtain ⟨S, hSf, hS⟩ := hR.2.2.1.2.2.2.2 0
  obtain ⟨u, hu, hub, -⟩ := hR.1.2.2 ⊤ isOpen_univ inferInstance 1 S hSf
  obtain ⟨he1, hadd, -⟩ := hS u hu hub
  have hev : ∀ n : ℕ, D.ev 0 u (n : D.Om) = (n : HE.Cl K) := by
    intro n
    induction n with
    | zero =>
      have h := (hadd 0 (zero_mem _) 0 (zero_mem _)).1
      rw [add_zero] at h
      simpa using (add_eq_left.mp h.symm)
    | succ n ih =>
      push_cast
      rw [(hadd _ (natCast_mem _ n) 1 (one_mem _)).1, ih, he1]
  have h0 : (q : HE.Cl K) = 0 := by
    rw [← hev, CharP.cast_eq_zero D.Om q]
    simpa using hev 0
  have hpq : p = q :=
    (Nat.prime_dvd_prime_iff_eq hp.out hqp).mp ((CharP.cast_eq_zero_iff (HE.Cl K) p q).mp h0)
  rw [hpq]
  infer_instance


theorem eval_ne_zero_of_coeff_frobenius_fixed {p : ℕ} [hp : Fact p.Prime] {F : Type} [Field F] [CharP F p] {t : F}
    (ht : ¬ ∃ n, 1 ≤ n ∧ t ^ (p ^ n) = t) {P : Polynomial F} (hP : P ≠ 0)
    (hc : ∀ n, ∃ e, 1 ≤ e ∧ (P.coeff n) ^ (p ^ e) = P.coeff n) : P.eval t ≠ 0 := by
  choose e he1 he using hc
  set N := ∏ n ∈ P.support, e n with hNdef
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr
    (Finset.prod_ne_zero_iff.mpr fun n _ => by have := he1 n; omega)
  have hNc : ∀ n, (P.coeff n) ^ (p ^ N) = P.coeff n := by
    intro n
    by_cases hn : n ∈ P.support
    · obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem e hn
      rw [hNdef, hk]; exact monoid_pow_pow_mul_eq_self₂ (he n) k
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact zero_pow (pow_ne_zero _ hp.out.ne_zero)
  let φ : F →+* F := iterateFrobenius F p N
  have hφ : ∀ x, φ x = x ^ (p ^ N) := fun x => iterateFrobenius_def p N x
  have hmap : P.map φ = P := by
    ext n; rw [Polynomial.coeff_map, hφ, hNc]
  have key : ∀ x, P.eval (φ x) = φ (P.eval x) := fun x => by
    rw [← Polynomial.eval₂_hom, ← Polynomial.eval_map, hmap]
  intro h0
  have hroot : ∀ k, P.eval (φ^[k] t) = 0 := by
    intro k
    induction k with
    | zero => simpa using h0
    | succ k ih => rw [Function.iterate_succ_apply', key, ih, map_zero]
  have hni : ¬ Function.Injective (fun k => φ^[k] t) := fun hi =>
    (Set.infinite_of_injective_forall_mem (s := {x | P.IsRoot x}) hi (fun k => hroot k))
      (Polynomial.finite_setOfPred_isRoot hP)
  obtain ⟨a, b, hab, hne⟩ := Function.not_injective_iff.mp hni
  have hpow : ∀ j, φ^[j] t = t ^ (p ^ (N * j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply', ih, hφ, ← pow_mul, ← pow_add, Nat.mul_succ]
  have hinj : Function.Injective φ := φ.injective
  have fin : ∀ a b, a < b → φ^[a] t = φ^[b] t → False := by
    intro a b hlt hab
    have h1 : φ^[a] (φ^[b - a] t) = φ^[a] t := by
      rw [← Function.iterate_add_apply, show a + (b - a) = b by omega]; exact hab.symm
    have h2 : φ^[b - a] t = t := (hinj.iterate a) h1
    rw [hpow] at h2
    exact ht ⟨N * (b - a), Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), h2⟩
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact fin a b h hab
  · exact fin b a h hab.symm


theorem near_one_equality_descends : NearOneEqualityDescends := by
  intro p l _ hl hpl ka K _ _ _ _ _ hK D hR io ch hKo m t htm htk y hF hQ si si' hA m' m'' hm'
    hm'' U hU h1 hE
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap ka K).injective p
  haveI : CharP (HE.Cl K) p :=
    charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  haveI : CharP D.Om p := charP_of_two_le_qb D hR (hQ 1 le_rfl)
  have hO := hR.2.1
  have hmonoO : Monotone D.Omm := hO.2.1
  haveI : FiniteDimensional K (D.Km m'') := (hO.2.2.2.2.2.2.2.1 m'').1
  refine ⟨U ∩ ((D.Km m'').fixingSubgroup : Set (HE.GK K)),
    hU.inter (IntermediateField.fixingSubgroup_isOpen _), ⟨h1, Subgroup.one_mem _⟩, ?_⟩
  rintro g ⟨hgU, hgK⟩ ⟨hbar, -⟩ P Q hk hm hP hQ0 hh b hb hgb w hw
  have hg'' : g ∈ HE.GLa l D m'' b := by
    unfold HE.GLa at hgb ⊢
    have hr : g ∈ (HE.adjRoots (K := K) l b).fixingSubgroup :=
      IntermediateField.fixingSubgroup_antitone le_sup_right hgb
    have hle : (D.Km m'').fixingSubgroup ⊓ (HE.adjRoots (K := K) l b).fixingSubgroup ≤
        (D.Km m'' ⊔ HE.adjRoots (K := K) l b).fixingSubgroup := by
      rw [← IntermediateField.le_iff_le]
      exact sup_le ((IntermediateField.le_iff_le _ _).mpr inf_le_left)
        ((IntermediateField.le_iff_le _ _).mpr inf_le_right)
    exact hle ⟨hgK, hr⟩
  have hDom'' : IsGeometricOfLevel p l D m'' g := ⟨hbar, b, hb, hg''⟩
  have hcm'' : ∀ n, P.coeff n ∈ D.Omm m'' ∧ Q.coeff n ∈ D.Omm m'' :=
    fun n => ⟨hmonoO hm'' (hm n).1, hmonoO hm'' (hm n).2⟩
  have E'' := hE g hgU hDom'' P Q hk hcm'' hP hQ0 (hmonoO hm'' hh) b hb hg'' w hw
  have hPt : P.eval t ≠ 0 := eval_ne_zero_of_coeff_frobenius_fixed (fun h => htk h) hP (fun n => (hk n).1)
  have hQt : Q.eval t ≠ 0 := eval_ne_zero_of_coeff_frobenius_fixed (fun h => htk h) hQ0 (fun n => (hk n).2)
  have hlev := hKo.2.2.2.2.1 m' b m'' b hb hm'' le_rfl (P.eval t / Q.eval t)
    ((show D.Omm m' ≤ HE.LevelCompositumField l D m' b from le_sup_left) hh) (div_ne_zero hPt hQt) g hg''
  have hq1 : (HE.Qb l D b - 1) / (HE.Qb l D b - 1) = 1 :=
    Nat.div_self (by have := hQ b hb; omega)
  rw [hq1, pow_one] at hlev
  rw [← hlev]
  exact E''

end G
end PadicSections
