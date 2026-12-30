import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.FormalSections
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Algebraization.ChristolZariski

noncomputable section
namespace ArthurParameters.Carrier.Germs
open RamanujanBound Variety MvPowerSeries Filter
variable {k Z : Type} [Field k] {P : Variety k} {d : ℕ} {T : Z → Germ P d} {z : Z} {s : P.Form}

def jets (S : Finset Z) (n : ℕ) : (Z → MvPowerSeries (Fin d) k) →ₗ[k] S × (Fin d → Fin n) → k :=
  .pi fun i => coeff (Finsupp.equivFunOnFinite.symm fun j => i.2 j) ∘ₗ .proj i.1.1

theorem exists_denominator {ι : Type} {g : P.G} {f : ι → Z → MvPowerSeries (Fin d) k} (hf : ∀ i, f i ∈ rational T g) (t : Finset ι) (z : Z) :
    ∃ l, ∃ u ∈ formal T l, u z ≠ 0 ∧ ∀ i ∈ t, u * f i ∈ formal T (l + g) := by
  classical
  induction t using Finset.induction with
  | empty => exact ⟨0, _, evals_mem T P.one_mem, by simp⟩
  | insert i t _ ih =>
    obtain ⟨⟨l, u, hu, nu, e⟩, l', v, hv, nv, e'⟩ := And.intro ih (hf i)
    exact ⟨l + l', u * v, formal_mul hu hv rfl, mul_ne_zero nu (nv z), (Finset.forall_mem_insert ..).2
      ⟨by rw [mul_assoc]; exact formal_mul hu e' (add_assoc ..).symm, fun j m => by rw [mul_right_comm]; exact formal_mul (e j m) hv (add_right_comm ..)⟩⟩

theorem exists_zero_jets {ι : Type} [Fintype ι] {S : Finset Z} {n : ℕ} (f : ι → Z → MvPowerSeries (Fin d) k) (lt : S.card * n ^ d < Fintype.card ι) :
    ∃ c : ι → k, jets S n (∑ i, c i • f i) = 0 ∧ ∃ i, c i ≠ 0 := by
  simp only [map_sum, map_smul]
  exact Fintype.not_linearIndependent_iff.1 fun ind => lt.not_ge (by simpa using ind.fintype_card_le_finrank)

theorem monomials_independent {S : Type} [CommRing S] [Nontrivial S] [Algebra k S] {p m : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectField k] {y : Fin d → S}
    (b : Formal.IsPBasis p y) {c : (Fin d → Fin (p ^ m)) → k} (z : ∑ α, c α • ∏ j, y j ^ (α j : ℕ) = 0) (α) : c α = 0 := by
  choose a ea using fun α => (bijective_iterateFrobenius k p m).2 (c α)
  have : algebraMap k S (a α) = 0 := congrFun ((b.pow k m).1 (a₁ := fun α => algebraMap k S (a α)) (a₂ := 0)
    (by simpa [← ea, iterateFrobenius_def, Algebra.smul_def, hp.out.ne_zero] using z)) α
  rw [← ea, (map_eq_zero (algebraMap k S)).1 this, map_zero]

namespace IsTube
variable (H : IsTube T)
include H

theorem exists_jets : ∃ S : Finset Z, ∀ g, ∃ C : ℕ, ∀ m : ℕ, ∀ f ∈ formal T (m • g), jets S (C * m + 1) f = 0 → f = 0 :=
  H.siegel.imp fun S h g => (h g).imp fun C h m f hf e => h m f hf fun z hz => (Nat.cast_lt.2 (Nat.lt_succ_self _)).trans_le <|
    nat_le_order fun α l => by simpa [jets] using congrFun e (⟨z, hz⟩, fun j => ⟨α j, (α.le_degree j).trans_lt l⟩)

theorem finite (g : P.G) : Module.Finite k (formal T g) := by
  obtain ⟨S, h⟩ := H.exists_jets
  obtain ⟨C, h⟩ := h g
  exact .of_injective (jets S (C * 1 + 1) ∘ₗ (formal T g).subtype) ((injective_iff_map_eq_zero _).2 fun f e => Subtype.ext (h 1 f (by simp) e))

variable [P.Projective] {p : ℕ} [hp : Fact p.Prime] [CharP k p] [PerfectField k]

theorem related (irr : s.val ∈ P.irr) (h : s.val ∉ (T z).pt.ideal) {y : Fin d → MvPowerSeries (Fin d) k} (hy : ∀ i, y i ∈ (T z).chart s)
    (b : Formal.IsPBasis p y) : ∃ r, ∀ g (f : Fin r → _), (∀ i, f i ∈ rational T g) → Related k y (f · z) := by
  obtain ⟨S, jet⟩ := H.exists_jets
  obtain ⟨C, jet⟩ := jet s.deg
  obtain ⟨e, hy⟩ := (eventually_all.2 fun i => Germ.eventually_chart (hy i)).exists
  choose Y hY eY using hy
  obtain ⟨r, hr⟩ := exists_gt (S.card * (C * (d * e + 1) + 1) ^ d)
  refine ⟨r, fun g f hf => ?_⟩
  obtain ⟨m, u, nu, hu⟩ : ∃ (m : ℕ) (u : Z → MvPowerSeries (Fin d) k), u z ≠ 0 ∧ ∀ i, u * f i ∈ formal T (m • s.deg) := by
    obtain ⟨l, u, -, nu, hu⟩ := exists_denominator hf .univ z
    obtain ⟨m, a, ha, na⟩ := (T z).pt.exists_nsmul_mem_cone (Ideal.le_radical irr) h (-(l + g))
    exact ⟨m, evals T a * u, mul_ne_zero (((T z).isUnit_iff ha).2 na).ne_zero nu, fun i => by
      rw [mul_assoc]; exact formal_mul (evals_mem T ha) (hu i (by simp)) (by abel)⟩
  have lt := Nat.lt_pow_self hp.out.one_lt (n := m)
  let mon (α : Fin d → Fin (p ^ m)) := ∏ i, Y i ^ (α i : ℕ) * (s.val ^ e) ^ (p ^ m - α i)
  have mem (α) : mon α ∈ P.deg (∑ _ : Fin d, p ^ m • e • s.deg) := SetLike.prod_mem_graded _ _ _ fun i _ =>
    P.mul_mem (P.pow_mem (hY i) _) (P.pow_mem (P.pow_mem s.mem e) _) (by rw [← add_smul, Nat.add_sub_cancel' (α i).2.le])
  have val (α) : (T z).eval (mon α) = (∏ _ : Fin d, ((T z).eval s.val ^ e) ^ p ^ m) * ∏ i, y i ^ (α i : ℕ) := by
    simp only [mon, map_prod, ← Finset.prod_mul_distrib, map_mul, map_pow, ← eY]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_sub_mul_pow _ (α i).2.le]; ring
  clear_value mon
  obtain ⟨c, zero, i, ne⟩ := exists_zero_jets (S := S) (n := C * (d * (p ^ m * e) + m) + 1)
    (fun i : Fin r × (Fin d → Fin (p ^ m)) => evals T (mon i.2) * (u * f i.1)) <| by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right hr (Nat.pow_pos (Nat.zero_lt_of_lt lt)))
      rw [mul_assoc, ← mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by linarith [Nat.mul_le_mul_left C lt.le]) _)
  replace zero := congrFun (jet _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ (c i)
    (formal_mul (evals_mem T (mem i.2)) (hu i.1) (by simp [add_smul, mul_smul]))) zero) z
  refine ⟨fun i => ∑ α, c (i, α) • ∏ j, y j ^ (α j : ℕ), fun i => Subalgebra.sum_mem _ fun α _ => Subalgebra.smul_mem _
    (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self j)) _) _, 
    Function.ne_iff.2 ⟨i.1, fun z => ne (monomials_independent b (c := fun α => c (i.1, α)) z i.2)⟩, ?_⟩
  refine (mul_eq_zero.1 (Eq.trans ?_ zero)).resolve_left (mul_ne_zero nu ((((Germ.isUnit h).pow e).pow (p ^ m)).pow d).ne_zero)
  simp only [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, Pi.smul_apply, Pi.mul_apply, evals_apply, val, Fin.prod_const]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => by simp only [Algebra.smul_def]; ring

variable (p) in
include p in
theorem relation : ∃ r, ∀ (g : Fin r → P.G) (f : Fin r → _), (∀ i, f i ∈ rational T (g i)) →
    ∃ (l : P.G) (a : Fin r → P.A), (∀ i, a i ∈ P.deg (l - g i)) ∧ (∃ i, evals T (a i) ≠ 0) ∧ ∑ i, evals T (a i) * f i = 0 := by
  obtain ⟨z⟩ := H.nonempty
  obtain ⟨s, irr, h⟩ := (T z).pt.exists_form
  obtain ⟨y, hy, b⟩ := Germ.exists_coordinates h p irr
  refine (H.related irr h hy b).imp fun r rel g f hf => ?_
  obtain ⟨l, amp⟩ := P.exists_ample
  obtain ⟨n, cone⟩ := (eventually_all.2 fun i => amp (T z).pt (-g i)).exists
  choose v hv nv using cone
  obtain ⟨c, hc, ne, zero⟩ := rel (n • l) _ fun i => rational_mul (formal_le (evals_mem T (hv i))) (hf i)
  obtain ⟨m, hc⟩ := (eventually_all.2 fun i => Germ.eventually_chart (Algebra.adjoin_le (S := (T z).chart s) (Set.range_subset_iff.2 hy) (hc i))).exists
  choose a ha e using hc
  have mem (i) : a i * v i ∈ P.deg (m • s.deg + n • l - g i) := P.mul_mem (ha i) (hv i)
  refine ⟨_, _, mem, (Function.ne_iff.1 ne).imp fun i ne => Function.ne_iff.2 ⟨z, ?_⟩, H.eq_zero (y := z) (g := m • s.deg + n • l)
    (sum_mem fun i _ => rational_mul (formal_le (evals_mem T (mem i))) (hf i)) ?_⟩
  · simpa [← e, (Germ.isUnit h).ne_zero, (((T z).isUnit_iff (hv i)).2 (nv i)).ne_zero] using ne
  · simpa [← e, mul_assoc, ← Finset.mul_sum] using Or.inr zero

end IsTube
end ArthurParameters.Carrier.Germs
