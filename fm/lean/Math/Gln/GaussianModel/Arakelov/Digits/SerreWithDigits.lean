import Gln.GaussianModel.Arakelov.Digits.Basic
import Gln.GaussianModel.Arakelov.Digits.AdmissibleDivision
import Gln.GaussianModel.Arakelov.Digits.CechLocalCohomology

attribute [local instance high] Pi.smul' Pi.module'
noncomputable section
namespace Arakelov.Digit
open Finset MvPolynomial Filter RamanujanBound RamanujanBound.Variety
variable {k σ τ ι κ I M : Type} [CommRing k] [Fintype σ] [DecidableEq ι] (b : σ → ι) {u : I → ℕ}
local notation "𝐏" => MvPolynomial σ k
variable [AddCommGroup M] [Module (MvPolynomial σ k) M]

variable (k) in
abbrev homog (g : ι → ℤ) := weightedHomogeneousSubmodule k (fun s => Pi.single (b s) 1) g

variable (k) in
abbrev part (g : ι → ℤ) := weightedHomogeneousComponent (R := k) (fun s => Pi.single (b s) 1) g

variable {b} in
theorem homog_mul {f f' : 𝐏} {g g' e} (h : f ∈ homog k b g) (h' : f' ∈ homog k b g') (eq : g + g' = e) : f * f' ∈ homog k b e := eq ▸ h.mul h'

variable {b} in
theorem part_mul [Fintype ι] {f : 𝐏} {e} (h : f ∈ homog k b e) (g c) : part k b g (c * f) = part k b (g - e) c * f := by
  induction c using MvPolynomial.induction_on' with
  | add _ _ p q => simp only [add_mul, map_add, p, q]
  | monomial m c =>
    have := isWeightedHomogeneous_monomial (fun s => (Pi.single (b s) 1 : ι → ℤ)) m c rfl
    simp [weightedHomogeneousComponent_of_mem this, weightedHomogeneousComponent_of_mem (this.mul h), sub_eq_iff_eq_add]

variable (u) in
def family (w : κ → ι → ℤ) (N : Submodule 𝐏 (κ → 𝐏)) (g : I → ι → ℤ) : AddSubgroup (I → κ → 𝐏) where
  carrier := {v | (∀ l, Digits u (v · l) ∧ ∀ i, v i l ∈ homog k b (g i - w l)) ∧ ∀ i, v i ∈ N}
  zero_mem' := ⟨fun _ => ⟨.const 0, fun _ => zero_mem _⟩, fun _ => zero_mem _⟩
  add_mem' p q := ⟨fun l => ⟨(p.1 l).1.add (q.1 l).1, fun i => add_mem ((p.1 l).2 i) ((q.1 l).2 i)⟩, fun i => add_mem (p.2 i) (q.2 i)⟩
  neg_mem' p := ⟨fun l => ⟨(p.1 l).1.neg, fun i => neg_mem ((p.1 l).2 i)⟩, fun i => neg_mem (p.2 i)⟩

variable {b} {w : κ → ι → ℤ} {g e : I → ι → ℤ} {n : I → ℕ} {r : I → MvPolynomial σ k}

theorem acts_family {N} (h : Digits u r) (m : ∀ i, r i ∈ homog k b (e i)) : Acts (family b u w (N : Submodule 𝐏 _)) r e :=
  fun _ _ p => ⟨fun l => ⟨h.mul (p.1 l).1, fun i => homog_mul (m i) ((p.1 l).2 i) (by rw [Pi.add_apply]; abel)⟩, fun i => N.smul_mem _ (p.2 i)⟩

theorem X_pow_homog {a} (j : {j // b j = a}) (n : ℕ) : (X j.1 ^ n : 𝐏) ∈ homog k b (n • Pi.single a 1) := by
  obtain ⟨j, rfl⟩ := j; exact (isWeightedHomogeneous_X k _ j).pow n

variable (k b) in
abbrev BlockExact [LinearOrder σ] (K : _ → AddSubgroup (I → M)) (a : ι) (n : I → ℕ) (g : I → ι → ℤ) (q := 0) :=
  Exact K (fun (j : {j // b j = a}) i => (X j.1 ^ n i : 𝐏)) (fun _ i => n i • Pi.single a 1) g q

theorem exact_free [LinearOrder σ] {a} (s : Short u n) (l : ∀ i p, w p a < g i a) : BlockExact k b (family b u w (⊤ : Submodule 𝐏 _)) a n g := by
  refine exact_of_division (fun j => acts_family (.power _ s) fun _ => X_pow_homog ..)
    (fun j => .mk' (fun v i p => (v i p).divMonomial (.single j.1 (n i))) fun _ _ => funext₂ fun _ _ => add_divMonomial ..)
    (fun j g v h => ⟨fun p => ⟨?_, fun i m z => ?_⟩, by simp⟩) (fun j v => ?_) (fun j j' ne v => ?_) (fun j j' v => ?_) fun v h z => ?_
  · refine (h.1 p).1.monomials (fun i => .mk' (divMonomial · (.single j.1 (n i))) fun _ _ => add_divMonomial ..) fun e m c hm hc =>
      ((Digits.monomial (m := fun t => m t - .single j.1 (n (e t))) (hm.mono fun _ => Finsupp.degree_mono tsub_le_self) hc).ite
        (p := fun t => .single j.1 (n (e t)) ≤ m t) (.const 0)).congr fun t => ?_
    ext m'
    simp only [AddMonoidHom.mk'_apply, coeff_divMonomial, coeff_monomial]
    split
    next h => simp [tsub_eq_iff_eq_add_of_le h, add_comm]
    next h => simp [show m t ≠ .single j.1 (n (e t)) + m' from fun e => h (e ▸ le_self_add)]
  · have := (h.1 p).2 i z
    simp only [map_add, Finsupp.weight_single, j.2, Pi.add_apply] at this
    linear_combination this
  · funext i p; simp [X_pow_eq_monomial]
  · ext i p m
    have ne := Subtype.val_injective.ne ne
    simp only [AddMonoidHom.mk'_apply, Pi.smul_apply', Pi.smul_apply, smul_eq_mul, X_pow_eq_monomial, coeff_divMonomial, coeff_monomial_mul']
    exact ite_congr (by simp [ne]) (fun h => by rw [add_tsub_assoc_of_le h]) fun _ => rfl
  · funext i p; simp [← divMonomial_add, add_comm]
  · ext i p m
    by_contra ne
    have low (j : {j // b j = a}) : m j.1 ≤ n i := le_of_not_ge fun l => ne <| by
      simpa [add_tsub_cancel_of_le (Finsupp.single_le_iff.2 l)] using congr(($(z j) i p).coeff (m - .single j.1 (n i)))
    have e := congrFun ((h.1 p).2 i ne) a
    have le : ∑ j, (if a = b j then m j else 0 : ℤ) ≤ ∑ _j : {j // b j = a}, (n i : ℤ) := by
      rw [← sum_filter, sum_subtype (p := (b · = a)) _ (by simp [eq_comm])]; gcongr; exact low _
    simp [Finsupp.weight_eq_sum, Pi.single_apply] at e le
    linarith [l i p]

variable [Fintype κ]

def combine (m : κ → M) : (I → κ → 𝐏) →ₗ[I → 𝐏] I → M :=
  ⟨⟨fun v i => Fintype.linearCombination 𝐏 m (v i), fun _ _ => funext fun _ => map_add ..⟩, fun c v => funext fun i => map_smul _ (c i) (v i)⟩

variable (k b u) in
def spanned (m : κ → M) (w : κ → ι → ℤ) (g : I → ι → ℤ) := (family b u w ⊤ g).map (combine (k := k) (σ := σ) m).toAddMonoidHom

theorem acts_spanned {v : κ → M} (h : Digits u r) (m : ∀ i, r i ∈ homog k b (e i)) : Acts (spanned k b u v w) r e :=
  fun _ _ ⟨_, p, e⟩ => ⟨_, acts_family h m p, e ▸ (combine v).map_smul ..⟩

variable [IsNoetherianRing k] [Fintype ι]

variable (b) in
theorem exists_spanned (w) (N : Submodule 𝐏 (κ → 𝐏)) : ∃ (α : Type) (_ : Fintype α) (m : α → κ → 𝐏) (w' : _), ∀ I (u : I → ℕ), family b u w N = spanned k b u m w' := by
  obtain ⟨s, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {v | v ∈ N ∧ ∃ g, ∀ l, v l ∈ homog k b (g - w l)}).1 (IsNoetherian.noetherian (R := 𝐏) _)
  choose mem d hd using fun v : s => sub v.2
  refine ⟨s, inferInstance, (↑), d, fun I u => funext fun g => le_antisymm (fun v h => ?_) ?_⟩
  · obtain ⟨c, p, q⟩ := Digits.span (g := ((↑) : s → κ → 𝐏)) (fun l => (h.1 l).1) fun i => by
      simpa using e.le (Submodule.subset_span ⟨h.2 i, _, fun l => (h.1 l).2 i⟩)
    refine ⟨fun i a => part k b (g i - d a) (c a i), ⟨fun a => ⟨(p a).component .., fun _ => weightedHomogeneousComponent_mem ..⟩, by simp⟩, funext₂ fun i l => ?_⟩
    rw [← ((h.1 l).2 i).weightedHomogeneousComponent_same, q]
    simp [combine, Fintype.linearCombination_apply, part_mul (hd _ l)]
  · rintro _ ⟨c, h, rfl⟩
    simp only [family, combine, LinearMap.toAddMonoidHom_coe, LinearMap.coe_mk, AddHom.coe_mk, Fintype.linearCombination_apply]
    refine ⟨fun l => ?_, fun i => sum_mem fun a _ => N.smul_mem _ (mem a)⟩
    simp only [Finset.sum_apply]
    exact ⟨.finset_sum fun a _ => (h.1 a).1.mul (.const _), fun i => sum_mem fun a _ => homog_mul ((h.1 a).2 i) (hd a l) (by abel)⟩

variable (k b) in
theorem eventually_blockExact [LinearOrder σ] (a : ι) (v : κ → M) (w) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Type) (u n : I → ℕ) (g : I → ι → ℤ), Short u n → (∀ i, m ≤ g i a) → BlockExact k b (spanned k b u v w) a n g := by
  suffices ∀ p q, Fintype.card {j // b j = a} < p + q → ∀ᶠ m : ℕ in atTop, ∀ (I : Type) (u n : I → ℕ) (g : I → ι → ℤ), Short u n → (∀ i, m ≤ g i a) →
      BlockExact k b (spanned k b u v w) a n g q from this _ 0 (Nat.lt_succ_self _)
  intro p q l
  induction p generalizing q M κ with
  | zero =>
    exact .of_forall fun _ _ _ _ _ _ _ c _ low _ => ⟨0, zero_mem _, (map_zero _).trans (funext fun T => (low T (by have := T.card_le_univ; omega)).symm)⟩
  | succ p ih =>
    obtain ⟨α, _, v', w', e⟩ := exists_spanned b w (Fintype.linearCombination 𝐏 v).ker
    filter_upwards [ih v' w' (q + 1) (by omega), eventually_all.2 fun p => tendsto_natCast_atTop_atTop.eventually_gt_atTop (w p a)] with m h big I u n g s l
    refine (exact_free s fun i p => (big p).trans_le (l i)).image ?_ fun j => acts_family (.power _ s) fun _ => X_pow_homog ..
    convert h I u n g s l using 1
    rw [← e]; ext g y
    exact ⟨fun h => ⟨h.1.1, congrFun h.2⟩, fun h => ⟨⟨h.1, by simp⟩, funext h.2⟩⟩

theorem eventually_exact {α : Type} [Fintype α] [Fintype τ] [LinearOrder τ] (v : κ → M) (w) (S : Finset ι) {s : τ → 𝐏} {d : τ → ι → ℤ} (mem : ∀ j, s j ∈ homog k b (d j))
    (pos : ∀ j, 0 ≤ d j) {y : α → 𝐏} (kills : ∀ p, (∃ g, y p ∈ homog k b g) ∧ ∀ m : M, y p • m = 0)
    (rad : ∏ a ∈ S, Ideal.span (X '' (b ⁻¹' {a})) ≤ (Ideal.span (.range (Sum.elim s y))).radical) :
    ∀ᶠ m : ℕ in atTop, ∀ (I : Type) (u : I → ℕ) (n : τ → I → ℕ) (g : I → ι → ℤ), (∀ j, Short u (n j)) → (∀ i, ∀ a ∈ S, m ≤ g i a) →
      Exact (spanned k b u v w) (fun j i => s j ^ n j i) (fun j i => n j i • d j) g := by
  let := LinearOrder.lift' _ (Fintype.equivFin σ).injective
  refine (eventually_all.2 fun a => eventually_blockExact k b a v w).mono fun m block I u n g short big c hc _ zero => ?_
  let e (j i) := n j i • d j
  have key (S') (sub : S' ⊆ S) (z : 𝐏) (h) (hz : z ∈ homog k b h) (nonneg : 0 ≤ h)
      (rad : Ideal.span {z} * ∏ a ∈ S', Ideal.span (X '' (b ⁻¹' {a})) ≤ (Ideal.span (.range (Sum.elim s y))).radical) :
      ∃ N : ℕ, ∃ x ∈ chains (spanned k b u v w) e (g + N • fun i => (u i + 1) • h), Koszul.d (fun j i => s j ^ n j i) x = (fun i => z ^ (u i + 1)) ^ N • c := by
    induction S' using Finset.induction_on generalizing z h g c with
    | empty =>
      obtain ⟨C, l⟩ := (Short.sum (s := univ) short).add (.const 1)
      have le (j i) : n j i ≤ C * (u i + 1) := (single_le_sum (f := (n · i)) (by simp) (mem_univ j)).trans (Nat.le_of_succ_le (l i))
      obtain ⟨N, a, p, q⟩ := (eventually_radical (z := z) (rad (by simp)) (Short.succ.mul C) fun i => Nat.zero_lt_of_lt (l i)).exists
      let a' (j i) := part k b ((N * C) • (u i + 1) • h - e j i) (a (.inl j) i * s j ^ (C * (u i + 1) - n j i))
      refine ⟨N * C, ∑ j, a' j • Koszul.contract j c, sum_mem fun j _ T => ?_, funext₂ fun T i => ?_⟩
      · rw [Pi.smul_apply, Koszul.contract]; split
        · simp
        exact (acts_spanned (((p _).mul (.power _ ((Short.succ.mul C).mono (by simp)))).component ..) fun _ => weightedHomogeneousComponent_mem ..).mem
          (zsmul_mem (hc _) _) (by rw [sum_insert ‹_›]; funext i; simp only [Pi.add_apply, Pi.smul_apply]; abel)
      have := congr(part k b ((N * C) • (u i + 1) • h) $(q i) • c T i)
      rw [← mul_smul, mul_assoc, (hz.pow _).weightedHomogeneousComponent_same, map_sum, sum_smul, Fintype.sum_sum_type, sum_eq_zero (ι := α), add_zero] at this
      · simp only [map_sum, map_smul, eq_sub_of_add_eq (Koszul.d_contract ..), Finset.sum_apply, Pi.smul_apply, Pi.smul_apply', Pi.pow_apply, ← pow_mul', mul_assoc, this]
        refine sum_congr rfl fun j _ => ?_
        rw [Sum.elim_inl, ← pow_sub_mul_pow _ (le j i), ← mul_assoc (a _ _), part_mul ((mem j).pow _)]
        simp [zero, Koszul.contract, a', e, mul_smul]
      · intro p _
        obtain ⟨⟨_, m⟩, z⟩ := kills p
        rw [Sum.elim_inr, ← pow_sub_one_mul (Nat.zero_lt_of_lt (l i)).ne', ← mul_assoc (a _ _), part_mul m, mul_smul _ (y p), z, smul_zero]
    | insert a S' new ih =>
      let C : Cover (I → 𝐏) (I → ι → ℤ) {j // b j = a} := ⟨fun j i => X j.1 ^ (u i + 1), fun i => (u i + 1) • Pi.single a 1, fun i => z ^ (u i + 1), fun i => (u i + 1) • h⟩
      have up {g g' : I → ι → ℤ} (p : 0 ≤ g') (h : ∀ i, ∀ a ∈ S, m ≤ g i a) (i a s) : m ≤ (g + g') i a := le_add_of_le_of_nonneg (h i a s) (p i a)
      have pw : 0 ≤ C.w := fun _ => nsmul_nonneg nonneg _
      have ph : 0 ≤ C.h := fun _ => nsmul_nonneg (by simp) _
      refine C.exact ⟨fun j => acts_spanned (.power _ .succ) fun _ => X_pow_homog .., acts_spanned (.power _ .succ) fun _ => hz.pow _⟩
        (fun T => C.good_of_exact fun t => ?_) ⟨fun h => ⟨d_mem_chains (fun j => acts_spanned (.power _ (short j)) fun _ => (mem j).pow _) h, Koszul.d_d ..⟩,
          fun t t' j c hc => ?_⟩ hc zero
      · convert block a I u _ _ (Short.succ.mul t) fun i => up (sum_nonneg (s := T) (f := e) fun j _ _ => nsmul_nonneg (pos j) _) (up (nsmul_nonneg pw t) big) i a (sub (by simp)) using 1
        · funext j i; exact (pow_mul' ..).symm
        · funext j i; exact smul_smul t (u i + 1) _
        · exact add_right_comm ..
      obtain ⟨N, r⟩ := ih _ (up (nsmul_nonneg ph t') (up (nsmul_nonneg pw t) big)) c hc.1 (by simp) hc.2 ((subset_insert ..).trans sub) _ _
        (hz.mul (X_pow_homog j 1)) (add_nonneg nonneg (by simp)) (.trans (by
          rw [prod_insert new, ← Ideal.span_singleton_mul_span_singleton, mul_assoc, pow_one]; gcongr; exact Set.singleton_subset_iff.2 ⟨j, j.2, rfl⟩) rad)
      simp only [pow_one, one_smul, mul_pow, smul_add] at r
      exact ⟨N, r⟩
  simpa [← Pi.one_def, ← Pi.zero_def, e] using key S subset_rfl 1 0 (isWeightedHomogeneous_one ..) le_rfl (by simpa using rad)

end Arakelov.Digit
