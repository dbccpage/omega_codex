import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorCompletion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.FFinite

namespace ArthurParameters.Carrier.Germs
open RamanujanBound Algebra
variable {k S : Type} [Field k] [CommRing S] [Algebra k S] {p d : ℕ} {y : Fin d → S} {B C : Subalgebra k S} {f : S}

variable (p y) in
def powers (B : Subalgebra k S) : Subalgebra k S := adjoin k (.range y ∪ (· ^ p) '' B)

theorem pow_mem_powers (h : f ∈ B) : f ^ p ∈ powers p y B := subset_adjoin (.inr ⟨f, h, rfl⟩)
theorem adjoin_le_powers : adjoin k (.range y) ≤ powers p y B := adjoin_mono Set.subset_union_left
theorem powers_mono (l : B ≤ C) : powers p y B ≤ powers p y C := adjoin_mono (Set.union_subset_union_right _ (Set.image_mono l))

variable (k y) in
def Related {n : ℕ} (f : Fin n → S) : Prop := ∃ c : Fin n → S, (∀ i, c i ∈ adjoin k (.range y)) ∧ c ≠ 0 ∧ ∑ i, c i * f i = 0

variable [hp : Fact p.Prime] [CharP k p] [PerfectField k] (D : FrobDual p (smallMonomial (Q := p) y) 1)

theorem mem_powers (hy : ∀ i, y i ∈ B) : f ∈ powers p y B ↔ ∀ α, D.θ α f ∈ B := by
  refine ⟨fun h α => ?_, fun h => ?_⟩
  · replace h := (adjoin_eq_span k _).le h
    induction h using Submodule.span_induction with
    | mem f h =>
      have : Submonoid.closure (.range y ∪ (· ^ p) '' B) ≤ .closure (.range y) ⊔ B.toSubmonoid.map (powMonoidHom p) :=
        Submonoid.closure_le.2 (Set.union_subset (fun _ h => Submonoid.mem_sup_left (Submonoid.subset_closure h)) fun _ h => Submonoid.mem_sup_right h)
      obtain ⟨_, m, _, ⟨b, hb, rfl⟩, rfl⟩ := Submonoid.mem_sup.1 (this h)
      obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 m
      have : (∏ i, y i ^ e i) * powMonoidHom p b = (b * ∏ i, y i ^ (e i / p)) ^ p * smallMonomial y fun i => Fin.ofNat p (e i) := by
        simp only [mul_pow, smallMonomial, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add, Fin.val_ofNat, Nat.div_add_mod']
        exact mul_comm ..
      rw [this, D.θ_mul]
      refine mul_mem (B.mul_mem hb (prod_mem fun i _ => pow_mem (hy i) _)) ?_
      obtain rfl | n := eq_or_ne α fun i => Fin.ofNat p (e i)
      · rw [D.θ_self]; exact one_mem _
      · rw [D.θ_ne n]; exact zero_mem _
    | zero => simp
    | add _ _ _ _ a b => simpa using add_mem a b
    | smul c f _ h =>
      obtain ⟨c, rfl⟩ := surjective_frobenius k p c
      rw [smul_def, frobenius_def, map_pow, D.θ_mul]
      exact mul_mem (B.algebraMap_mem c) h
  · simpa [D.sum_θ] using sum_mem (t := .univ) fun α _ => mul_mem (pow_mem_powers (p := p) (y := y) (h α))
      (show smallMonomial y α ∈ _ from prod_mem fun i _ => pow_mem (subset_adjoin (.inl ⟨i, rfl⟩)) _)

include D in
theorem exists_mul_mem_powers (h : f ∈ C) {n : ℕ} (rel : Related k y fun i : Fin n => f ^ p ^ i.1) :
    ∃ c ∈ adjoin k (.range y), c ≠ 0 ∧ c * f ∈ powers p y C := by
  induction n with
  | zero => exact rel.elim fun c h => (h.2.1 (Subsingleton.elim ..)).elim
  | succ n ih =>
    obtain ⟨c, m, ne, e⟩ := rel
    simp only [Fin.sum_univ_succ, Fin.val_zero, pow_zero, pow_one, Fin.val_succ, pow_succ p, pow_mul] at e
    by_cases z : c 0 = 0
    · obtain ⟨i, ne⟩ := (Fin.exists_fin_succ.1 (Function.ne_iff.1 ne)).resolve_left (not_not.2 z)
      obtain ⟨α, ne⟩ : ∃ α, D.θ α (c i.succ) ≠ 0 := by
        by_contra! z
        exact ne (by simpa [z, hp.out.ne_zero] using (D.sum_θ (c i.succ)).symm)
      refine ih ⟨fun i => D.θ α (c i.succ), fun i => (mem_powers D fun i => subset_adjoin (Set.mem_range_self i)).1 (adjoin_le_powers (m _)) α,
        Function.ne_iff.2 ⟨i, ne⟩, ?_⟩
      simpa [z, mul_comm (c _), D.θ_mul, mul_comm (D.θ _ _)] using congrArg (D.θ α) e
    · exact ⟨_, m 0, z, eq_neg_of_add_eq_zero_left e ▸ neg_mem (sum_mem fun i _ => mul_mem (adjoin_le_powers (m _)) (pow_mem_powers (pow_mem h _)))⟩

variable [IsDomain S] [FiniteType k C] (hy : ∀ i, y i ∈ C) {n : ℕ} (rel : ∀ f : Fin n → S, (∀ i, f i ∈ C) → Related k y f)
include hy rel

theorem exists_stable : ∃ B : Subalgebra C S, B.FG ∧ ∀ f ∈ B, (∃ c ∈ C, c ≠ 0 ∧ c * f ∈ C) ∧ ∀ α, D.θ α f ∈ B := by
  obtain ⟨r, e, span⟩ := (FFinite.of_finiteType k C p).out
  choose c m ne h using fun i => exists_mul_mem_powers D (e i).2 (rel _ fun _ => pow_mem (e i).2 _)
  obtain ⟨c, m, ne, h⟩ : ∃ c ∈ C, c ≠ 0 ∧ ∀ f ∈ C, c * f ∈ powers p y C := by
    refine ⟨∏ i, c i, adjoin_le (Set.range_subset_iff.2 hy) (prod_mem fun i _ => m i), Finset.prod_ne_zero_iff.2 fun i _ => ne i, fun f hf => ?_⟩
    obtain ⟨a, z⟩ := span ⟨f, hf⟩
    obtain rfl : ∑ i, (a i).1 ^ p * e i = f := by simpa using congrArg C.val z
    rw [Finset.mul_sum]
    refine sum_mem fun i _ => ?_
    rw [mul_left_comm, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact mul_mem (pow_mem_powers (a i).2) (mul_mem (adjoin_le_powers (prod_mem fun i _ => m i)) (h i))
  let M : Submodule C S := (Algebra.linearMap C S).range.comap (LinearMap.mulLeft C c)
  have hM {f} : f ∈ M ↔ c * f ∈ C := ⟨fun ⟨a, e⟩ => (show a.1 = c * f from e) ▸ a.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  have := FiniteType.isNoetherianRing k C
  obtain ⟨t, ht⟩ : M.FG := Submodule.fg_of_fg_map_injective (LinearMap.mulLeft C c) (mul_right_injective₀ ne)
    ((Submodule.fg_range (Algebra.linearMap C S)).of_le (Submodule.map_comap_le ..))
  let B := adjoin C (M : Set S)
  have hB {f} := mem_powers D (f := f) (B := B.restrictScalars k) fun i => B.algebraMap_mem ⟨_, hy i⟩
  have key {f} (hf : c * f ∈ C) : (∃ c ∈ C, c ≠ 0 ∧ c * f ∈ C) ∧ f ∈ powers p y (B.restrictScalars k) := by
    refine ⟨⟨c, m, ne, hf⟩, hB.2 fun α => subset_adjoin (R := C) (hM.2 ?_)⟩
    rw [← D.θ_mul, ← pow_sub_mul_pow c hp.out.two_le]
    exact (mem_powers D hy).1 (by convert h _ (mul_mem (pow_mem m (p - 2)) hf) using 1; ring) α
  refine ⟨B, ⟨t, by rw [← adjoin_span, ht]⟩, fun f hf => And.imp_right hB.1 ?_⟩
  induction hf using adjoin_induction with
  | mem f h => exact key (hM.1 h)
  | algebraMap a => exact key (mul_mem m a.2)
  | add f g _ _ u v =>
    obtain ⟨⟨a, ha, na, e⟩, b, hb, nb, e'⟩ := And.intro u.1 v.1
    exact ⟨⟨_, mul_mem ha hb, mul_ne_zero na nb, by convert add_mem (mul_mem hb e) (mul_mem ha e') using 1; ring⟩, add_mem u.2 v.2⟩
  | mul f g _ _ u v =>
    obtain ⟨⟨a, ha, na, e⟩, b, hb, nb, e'⟩ := And.intro u.1 v.1
    exact ⟨⟨_, mul_mem ha hb, mul_ne_zero na nb, by convert mul_mem e e' using 1; ring⟩, mul_mem u.2 v.2⟩

theorem exists_pBasis (b : Formal.IsPBasis p y) (normal : ∀ f : S, IsIntegral C f → ∀ c ∈ C, c ≠ 0 → c * f ∈ C → f ∈ C) (q : Ideal S) [q.IsPrime] :
    ∃ r ∈ C, r ∉ q ∧ ∀ B : Subalgebra k S, (∀ f, f ∈ B ↔ ∃ m : ℕ, r ^ m * f ∈ C) → ∃ y : Fin d → B, Formal.IsPBasis p y := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap k S).injective p
  obtain ⟨D⟩ := IsFrobBasis.dual (Q := p) (e := smallMonomial (Q := p) y) b
  obtain ⟨A, fg, h⟩ := exists_stable D hy rel
  have : FiniteType C A := (Subalgebra.fg_iff_finiteType _).1 fg
  have small (α : Fin d → Fin p) : smallMonomial y α ∈ C := prod_mem fun i _ => pow_mem (hy i) _
  have : FormallyUnramified C A := by
    refine ⟨(Submodule.subsingleton_iff A).1 (subsingleton_of_top_le_bot ?_)⟩
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    have e : f = ∑ α, (⟨_, small α⟩ : C) • (⟨_, (h _ f.2).2 α⟩ : A) ^ p := Subtype.ext <| by
      simpa [Subalgebra.smul_def, mul_comm] using (D.sum_θ f).symm
    rw [e, map_sum]
    refine sum_mem fun α _ => ?_
    rw [Derivation.map_smul, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul A p, show (p : A) = 0 from Subtype.ext (by simp)]
    exact Submodule.smul_of_tower_mem _ _ ((Submodule.mem_bot A).2 (zero_smul A (A := Ω[A⁄C]) _))
  obtain ⟨r, ne, int, z⟩ := zariskisMainProperty_iff.1 (ZariskisMainProperty.of_finiteType (R := C) (q.comap A.val))
  have mem (f : A) (i : IsIntegral C f) : f.1 ∈ C := (h _ f.2).1.elim fun c h => normal _ (i.map A.val) c h.1 h.2.1 h.2.2
  refine ⟨r, mem r int, ne, fun B hB => ⟨fun i => ⟨y i, (hB _).2 ⟨0, by simp [hy]⟩⟩, fun u v e => ?_, fun f => ?_⟩⟩
  · exact funext fun α => Subtype.ext (congrFun (b.1 (a₁ := fun α => u α) (a₂ := fun α => v α) (by simpa using congrArg B.val e)) α)
  obtain ⟨m, hm⟩ := (hB _).1 f.2
  refine ⟨fun α => ⟨D.θ α f, (hB _).2 ?_⟩, Subtype.ext (by simpa [smallMonomial] using D.sum_θ f)⟩
  have : (r.1 ^ m) ^ p * f ∈ C := by
    rw [← pow_sub_one_mul hp.out.ne_zero, mul_assoc]; exact mul_mem (pow_mem (pow_mem (mem r int) _) _) hm
  obtain ⟨l, i⟩ := z ⟨D.θ α ((r.1 ^ m) ^ p * f), (h _ (A.algebraMap_mem ⟨_, this⟩)).2 α⟩
  exact ⟨l + m, by simpa [D.θ_mul, pow_add, mul_assoc] using mem _ i⟩

end ArthurParameters.Carrier.Germs
