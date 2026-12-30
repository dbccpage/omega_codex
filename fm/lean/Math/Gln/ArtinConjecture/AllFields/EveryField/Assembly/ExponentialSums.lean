import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.WeilTraceFamilies
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Eigenvalues
noncomputable section
namespace ArtinAllFields.EF.Top.Vary
open NumberField Filter
open ArtinSoluble.X.Fr.WeilTraceSum (Tr IsUnramifiedTraceAt Good twistMultiset unr sum_twistMultiset)
open scoped Classical

theorem exists_prime {l s : ℕ} (h : 0 < l) (hs : s.Prime) : ∃ p ≥ s, p.Prime ∧ orderOf (l : ZMod p) ∣ s := by
  obtain ⟨p, hp, d⟩ := Nat.exists_prime_and_dvd (n := ∑ i ∈ .range s, l ^ i) (hs.one_lt.trans_le
    (by simpa using Finset.card_nsmul_le_sum (.range s) (l ^ ·) 1 fun i _ => Nat.one_le_pow i l h)).ne'
  have := Fact.mk hp
  rw [← ZMod.natCast_eq_zero_iff] at d
  push_cast at d
  have o : orderOf (l : ZMod p) ∣ s := orderOf_dvd_of_pow_eq_one (by rw [← sub_eq_zero, ← geom_sum_mul, d, zero_mul])
  refine ⟨p, ?_, hp, o⟩
  obtain e | e := (Nat.dvd_prime hs).1 o
  · exact ((Nat.prime_dvd_prime_iff_eq hp hs).1 (by simpa [orderOf_eq_one_iff.1 e, ZMod.natCast_eq_zero_iff] using d)).ge
  · simpa [e] using orderOf_le_card_univ (x := (l : ZMod p))

def exps : Submodule ℂ (ℕ → ℂ) := .span ℂ (.range fun (a : ℂ) n => a ^ n)

theorem tr_mem {x m} (V : LocalCorrespondence.WD x m) (w) : (fun n => V.tr (w ^ n)) ∈ exps := by
  simp only [LocalCorrespondence.WD.tr, map_pow, ArtinGaloisProofs.SpecialUnitaryWeylMoments.trace_pow']
  induction (V.ρ w).charpoly.roots using Multiset.induction with
  | empty => exact exps.zero_mem
  | cons a s h => simp only [Multiset.map_cons, Multiset.sum_cons]; exact exps.add_mem (Submodule.subset_span ⟨a, rfl⟩) h

theorem exps_zero {f} (m : f ∈ exps) (h : ∀ᶠ s : ℕ in atTop, s.Prime → ∀ n, f (s * n) = 0) : f = 0 := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 m
  have k (a b : ℂ) : ∀ᶠ s : ℕ in atTop, s.Prime → a ^ s = b ^ s → a = b := (eventually_gt_atTop (orderOf (a / b))).mono fun s l p e => by
    obtain rfl | z := eq_or_ne b 0
    · simpa [p.ne_zero] using e
    exact eq_of_div_eq_one (orderOf_eq_one_iff.1 (((Nat.dvd_prime p).1 (orderOf_dvd_of_pow_eq_one (by simp [div_pow, e, z]))).resolve_right l.ne))
  obtain ⟨s, p, h, k⟩ := ((frequently_atTop.2 Nat.exists_infinite_primes).and_eventually
    (h.and (eventually_all.2 fun a : c.support × c.support => k a.1 a.2))).exists
  have z := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp
    (fun a : c.support => powersHom ℂ (a.1 ^ s)) fun a b e => Subtype.ext (k (a, b) p ((powersHom ℂ).injective e))) (fun a => c a) (funext fun n => by
      have := h p n.toAdd
      rw [Finsupp.sum, ← Finset.sum_coe_sort] at this
      simpa [pow_mul] using this)
  exact Finset.sum_eq_zero fun a m => smul_eq_zero_of_left (z ⟨a, m⟩) _

variable {R : Type} [CommRing R] (D : Tr ℚ →+* R) (C : Tr ℚ → Prop) (t : Tr ℚ) (S : Set (RamanujanSelberg.Pl ℚ))

structure Sol (P : Set (RamanujanSelberg.Pl ℚ)) (A X : Multiset (Tr ℚ)) : Prop where
  cuspCondition₂ : ∀ c ∈ A, C c
  chr : ∀ χ ∈ X, C χ ∧ (∀ c, C c → C (c * χ)) ∧ ((∀ v, IsUnramifiedTraceAt χ v) → χ = 1) ∧ ∀ v ∈ P, IsUnramifiedTraceAt χ v
  one : 1 ∈ X
  nodup : X.Nodup
  ae : D A.sum = D (t * X.sum)
  loc : ∀ v ∉ S, A.sum v = (t * X.sum) v

variable {D C t S} (good : ∀ c, C c → Good c)
include good

theorem Sol.unramified_tensor₄ {P Q A X} {U : Multiset (Tr ℚ)} (s : Sol D C t S P A X) (le : Q ⊆ P) (h : ∀ c ∈ U, C c ∧ ∀ v ∉ Q, IsUnramifiedTraceAt c v) : unr Q (twistMultiset U X) = U := by
  obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem s.one
  simp only [unr, twistMultiset, Multiset.cons_bind, mul_one, Multiset.map_id', Multiset.filter_add]
  rw [Multiset.filter_eq_self.2 fun c m => (h c m).2, add_eq_left, Multiset.filter_eq_nil]
  simp only [Multiset.mem_bind, Multiset.mem_map]
  rintro _ ⟨χ, m, c, k, rfl⟩ u
  obtain ⟨-, -, mk, sp⟩ := s.chr χ (Multiset.mem_cons_of_mem m)
  obtain rfl := mk fun v w d => (em (v ∈ Q)).elim (fun l => sp v (le l) w d) fun n => by
    simpa [(h c k).2 v n w d, ((good c (h c k).1).2 v).1] using u v n w d
  exact s.nodup.notMem m

theorem core (indep : ∀ A A' : Multiset (Tr ℚ), (∀ c ∈ A + A', C c) → D A.sum = D A'.sum → A = A') (fin : S.Finite) (ut : ∀ v ∉ S, IsUnramifiedTraceAt t v)
    (ex : ∀ P : Set _, P.Finite → ∃ A X, Sol D C t S P A X) : ∃ U : Multiset (Tr ℚ), (∀ c ∈ U, C c) ∧ 
    ∀ v ∉ S, ∀ A X, Sol D C t S (insert v S) A X → ∀ w, (∀ χ ∈ X, χ v w = 1) → U.sum v w = t v w := by
  have key : ∀ {P A X}, Sol D C t S P A X → S ⊆ P → ∃ Q : Set _, Q.Finite ∧ ∀ {P' A' X'}, Sol D C t S P' A' X' → Q ⊆ P' →
      A = twistMultiset (unr S A') X ∧ unr S A = unr S A' := fun {P A X} s le => by
    obtain ⟨Q, f, hQ⟩ := hasBasis_cofinite.eventually_iff.1 (fin.eventually_cofinite_notMem.and
      ((A.finite_toSet.eventually_all.2 fun c m => (good c (s.cuspCondition₂ c m)).1).and (X.finite_toSet.eventually_all.2 fun c m => (good c (s.chr c m).1).1)))
    refine ⟨Q, f, fun {P' A' X'} s' le' => ?_⟩
    suffices e : A = twistMultiset (unr S A') X from ⟨e, (congrArg _ e).trans (s.unramified_tensor₄ good le fun c m => (Multiset.mem_filter.1 m).imp_left (s'.cuspCondition₂ c))⟩
    rw [← s'.unramified_tensor₄ good le' (U := A) fun c m => ⟨s.cuspCondition₂ c m, fun v n => (hQ n).2.1 c m⟩, indep (twistMultiset A X') (twistMultiset A' X) (by
      simp only [twistMultiset, Multiset.mem_add, Multiset.mem_bind, Multiset.mem_map]
      rintro _ (⟨χ, m, c, k, rfl⟩ | ⟨χ, m, c, k, rfl⟩)
      exacts [(s'.chr χ m).2.1 c (s.cuspCondition₂ c k), (s.chr χ m).2.1 c (s'.cuspCondition₂ c k)]) (by simp only [sum_twistMultiset, map_mul, s.ae, s'.ae]; ring), unr, twistMultiset, Multiset.filter_bind]
    refine Multiset.bind_congr fun χ m => (Multiset.filter_map ..).trans (congrArg _ (Multiset.filter_congr fun c k => ?_))
    refine Iff.trans (b := ∀ v ∉ Q, IsUnramifiedTraceAt c v) (forall₄_congr fun v n w d => by simp [(hQ n).2.2 χ m w d, ((good χ (s.chr χ m).1).2 v).1])
      ⟨fun h v n => (em' _).elim (h v) fun l w d => ?_, fun h v n => h v (hQ n).1⟩
    have pos := fun c m => ((good c (s'.cuspCondition₂ c m)).2 v).2 w d
    refine (pos c k).resolve_right fun lt => (Multiset.sum_lt_sum (fun c m => (pos c m).elim (fun e => (congrArg Complex.re e).le) le_of_lt) ⟨c, k, lt⟩).ne ?_
    have : A'.sum v w = A'.sum v 1 := by
      rw [s'.loc v n]
      exact congrArg₂ (· * ·) (ut v n w d) (Multiset.sum_induction (fun c : Tr ℚ => c v w = c v 1) _ (fun _ _ => congrArg₂ (· + ·)) rfl
        fun χ m => (s'.chr χ m).2.2.2 v (le' l) w d)
    have := congrArg Complex.reAddGroupHom this
    simp only [Pi.multiset_sum_apply, map_multiset_sum, Multiset.map_map] at this
    exact this
  obtain ⟨A, X, s⟩ := ex S fin
  refine ⟨unr S A, fun c m => s.cuspCondition₂ c (Multiset.mem_of_mem_filter m), fun v n A' X' s' w o => ?_⟩
  obtain ⟨Q, f, h⟩ := key s le_rfl
  obtain ⟨Q', f', h'⟩ := key s' (Set.subset_insert ..)
  obtain ⟨_, _, u⟩ := ex _ (f.union f')
  have e := s'.loc v n
  rw [(h' u Set.subset_union_right).1, ← (h u Set.subset_union_left).2, sum_twistMultiset] at e
  refine mul_right_cancel₀ (b := X'.sum v w) ?_ (congrFun e w)
  simp only [Pi.multiset_sum_apply, Multiset.map_map, Function.comp_def]
  rw [Multiset.map_congr rfl o]
  simpa using fun e : X' = 0 => Multiset.notMem_zero _ (e ▸ s'.one)

end ArtinAllFields.EF.Top.Vary
