import Gln.ArtinConjecture.AllFields.PatchedComplexes.Frames.GradedMapCalculus
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.Defs
noncomputable section
namespace ArtinAllFields.CyclicPatchedModules.ExteriorSigns
open CategoryTheory Ideal
variable {A : Type} [CommRing A] {r p q : ℕ} {E : Cx A} {u : Fin (r + 1) → A} {σ : Fin (r + 1)} {j : ℤ} {𝔞 𝔟 𝔯 : Ideal A} {x y : A}

theorem mem_sup_span : x ∈ 𝔞 ⊔ span {y} ↔ ∃ t, x - y * t ∈ 𝔞 := by
  rw [sup_comm, Ideal.mem_span_singleton_sup]
  exact ⟨by rintro ⟨t, b, hb, rfl⟩; exact ⟨t, by simpa [mul_comm]⟩, fun ⟨t, h⟩ => ⟨t, _, h, by ring⟩⟩

theorem self_mem : y ∈ 𝔞 ⊔ span {y} := mem_sup_right (mem_span_singleton_self y)
theorem sup_pair : 𝔞 ⊔ span {x, y} = 𝔞 ⊔ span {x} ⊔ span {y} := by rw [span_insert, sup_assoc]
theorem mem_of_eq (h : x ∈ 𝔞) (e : y = x := by ring) : y ∈ 𝔞 := e ▸ h

theorem reg_swap (hx : Reg 𝔞 x) (hy : Reg (𝔞 ⊔ span {x}) y) : Reg (𝔞 ⊔ span {y}) x := fun z h => by
  obtain ⟨t, ht⟩ := mem_sup_span.1 h
  obtain ⟨s, hs⟩ := mem_sup_span.1 (hy t (mem_sup_span.2 ⟨z, mem_of_eq (neg_mem ht)⟩))
  exact mem_sup_span.2 ⟨s, hx _ (mem_of_eq (add_mem ht (𝔞.mul_mem_left y hs)))⟩

theorem reg_pow (hx : Reg 𝔞 x) : ∀ n : ℕ, Reg 𝔞 (x ^ n)
  | 0 => fun _ h => mem_of_eq h
  | n + 1 => fun _ h => hx _ (reg_pow hx n _ (mem_of_eq h))

theorem nakayama [IsLocalRing A] [IsNoetherianRing A] (hm : x ∈ IsLocalRing.maximalIdeal A) (hx : Reg 𝔟 x) (l : 𝔞 ≤ 𝔟)
    (h : 𝔟 ≤ 𝔞 ⊔ span {x}) : 𝔟 ≤ 𝔞 := by
  refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _) (IsLocalRing.maximalIdeal_le_jacobson _) fun z hz => ?_
  obtain ⟨t, ht⟩ := mem_sup_span.1 (h hz)
  exact Submodule.mem_sup.2 ⟨_, ht, _, Submodule.smul_mem_smul hm (hx t (mem_of_eq (sub_mem hz (l ht)))), by simp⟩

theorem reg_of_sup [IsLocalRing A] [IsNoetherianRing A] (hm : x ∈ IsLocalRing.maximalIdeal A) (hx : Reg 𝔞 x)
    (hy : Reg (𝔞 ⊔ span {x}) y) : Reg 𝔞 y := fun _ h =>
  nakayama (𝔟 := Submodule.comap (LinearMap.mulLeft A y) 𝔞) hm (fun z (h : y * (x * z) ∈ 𝔞) => hx (y * z) (mem_of_eq h))
    (fun _ h => 𝔞.mul_mem_left y h) (fun z h => hy z (mem_sup_left h)) h

theorem prime_regular_mod_parameterIdeal [IsLocalRing A] (h : IsUnits p q u σ) : Reg (ParameterIdeal u) (p : A) := by
  have key : ∀ J : Finset (Fin (r + 1)), σ ∉ J → Reg (span (u '' J)) (p : A) := fun J => by
    induction J using Finset.induction_on with
    | empty => simpa using h.reg_p
    | insert a J ha ih =>
      rw [Finset.mem_insert, not_or, Finset.coe_insert, Set.image_insert_eq, span_insert, sup_comm]
      exact fun c => reg_swap (ih c.2) (by rw [sup_comm]; exact h.reg J a (Ne.symm c.1) ha)
  obtain ⟨J, hJ, e⟩ : ∃ J : Finset (Fin (r + 1)), σ ∉ J ∧ ParameterIdeal u = span (u '' J) ⊔ span {u σ} :=
    ⟨{σ}ᶜ, by simp, by rw [sup_comm, ← span_insert, ← Set.image_insert_eq, ← Finset.coe_insert]; simp⟩
  rw [e]
  intro x hx
  obtain ⟨y, hy⟩ := mem_sup_span.1 hx
  have f := h.free J hJ y
  rw [sup_comm (span {(p : A)})] at f
  obtain ⟨z, hz⟩ := mem_sup_span.1 (f.1 (mem_sup_span.2 ⟨x, mem_of_eq (neg_mem hy)⟩))
  obtain ⟨w, hw⟩ := mem_sup_span.1 hz
  obtain ⟨n, hn⟩ := h.pow
  obtain ⟨c, hc⟩ := exists_add_pow_prime_pow_eq h.prime 1 (u σ) (n + 1)
  rw [← hn, h.order, one_pow, ← mul_pow_sub_one (hn ▸ pow_ne_zero _ h.prime.ne_zero)] at hc
  exact mem_sup_span.2 ⟨w - c * z, key J hJ _ (mem_of_eq (add_mem hy (mul_mem_left _ (u σ) hw)) (by linear_combination (-z) * hc))⟩

section
variable {M : Type} [AddCommGroup M] [Module A M] {m : M}
theorem reg_free (_ : Module.Free A M) (h : Reg 𝔞 x) (hm : x • m ∈ 𝔞 • (⊤ : Submodule A M)) : m ∈ 𝔞 • (⊤ : Submodule A M) := by
  have b := Module.Free.chooseBasis A M
  rw [← b.linearCombination_repr m, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (h _ (by simpa using small_map (b.coord i) hm)) trivial

theorem small_split (hm : m ∈ (span {x} ⊔ 𝔞) • (⊤ : Submodule A M)) : ∃ n, m - x • n ∈ 𝔞 • (⊤ : Submodule A M) := by
  rw [Submodule.sup_smul, Submodule.ideal_span_singleton_smul] at hm
  obtain ⟨_, ⟨n, -, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 hm
  exact ⟨n, by simpa⟩
end

structure Gen (𝔟 : Ideal A) (v : E.X j) (𝔞 : Ideal A) : Prop where
  mem : v ∈ cyc E 𝔟 j
  gen : ∀ {y}, y ∈ cyc E 𝔟 j → ∃ a : A, cl 𝔟 y = a • cl 𝔟 v
  ann : ∀ {a : A}, a • cl 𝔟 v = 0 ↔ a ∈ 𝔞

theorem exists_gen (h : IsTop E 𝔟 j 𝔞) : ∃ v : E.X j, Gen 𝔟 v 𝔞 :=
  let ⟨v, a, b, c⟩ := h.gen
  ⟨v, a, fun h => (b _ h).imp fun _ => cl_eq_smul.2, smul_cl_eq_zero.trans (c _)⟩

variable {v : E.X j}
theorem Gen.eq (h : Gen 𝔟 v 𝔞) : x • cl 𝔟 v = y • cl 𝔟 v ↔ x - y ∈ 𝔞 := by rw [← h.ann, sub_smul, sub_eq_zero]

theorem Gen.cancel (h : Gen 𝔟 v 𝔞) (hx : Reg 𝔞 x) {y z : E.X j} (hy : y ∈ cyc E 𝔟 j) (hz : z ∈ cyc E 𝔟 j)
    (e : x • cl 𝔟 y = x • cl 𝔟 z) : cl 𝔟 y = cl 𝔟 z := by
  obtain ⟨a, ha⟩ := h.gen hy
  obtain ⟨b, hb⟩ := h.gen hz
  rw [ha, hb, smul_smul, smul_smul, h.eq] at e
  rw [ha, hb, h.eq]
  exact hx _ (mem_of_eq e)

theorem Gen.reduce (h : Gen 𝔟 v 𝔯) (l : IsLine E 𝔟 j 𝔯) (ff : IsTermwiseFiniteFree E) (h𝔟 : Reg 𝔟 x) (h𝔯 : Reg 𝔯 x) :
    Gen (span {x} ⊔ 𝔟) v (𝔯 ⊔ span {x}) ∧ ∀ i, i ≠ j → ∀ y ∈ cyc E (span {x} ⊔ 𝔟) i, cl (span {x} ⊔ 𝔟) y = 0 := by
  have off : ∀ i, i ≠ j → cyc E 𝔟 i ≤ boundary₂ E 𝔟 i := fun i c => c.lt_or_gt.elim (l.below i) (l.above i)
  have hx : x ∈ span {x} ⊔ 𝔟 := mem_sup_left (mem_span_singleton_self x)
  have div : ∀ i y, x • y ∈ cyc E 𝔟 i → y ∈ cyc E 𝔟 i := fun i y hy =>
    (mem_cyc_iff rfl).2 (reg_free (ff _).2 h𝔟 (by simpa using (mem_cyc_iff rfl).1 hy))
  have div' : ∀ i y, x • y ∈ boundary₂ E 𝔟 i → y ∈ boundary₂ E 𝔟 i := fun i y hy => by
    have := div i y (boundaries_le_cycles₃ hy)
    rcases eq_or_ne i j with rfl | c
    · simpa [cl_eq_zero] using h.cancel h𝔯 this (zero_mem _) (by simpa using smul_cl_eq_zero.2 hy)
    · exact off i c this
  have lift : ∀ i, ∀ y ∈ cyc E (span {x} ⊔ 𝔟) i, ∃ z ∈ cyc E 𝔟 i, cl (span {x} ⊔ 𝔟) y = cl (span {x} ⊔ 𝔟) z := fun i y hy => by
    obtain ⟨n, hn⟩ := small_split ((mem_cyc_iff rfl).1 hy)
    obtain ⟨z, hz⟩ := (mem_boundaries_iff_sub_mem_smul_top rfl).1 (div' _ n ((mem_boundaries_iff_sub_mem_smul_top rfl).2 ⟨y, by simpa using neg_mem hn⟩))
    exact ⟨y - x • z, (mem_cyc_iff rfl).2 (by simpa [smul_sub] using add_mem hn (Submodule.smul_mem _ x hz)),
      cl_eq.2 (by simpa using smul_mem_boundaries hx z)⟩
  refine ⟨⟨cyc_mono le_sup_right h.mem, fun hy => ?_, fun {a} => ?_⟩, fun i c y hy => ?_⟩
  · obtain ⟨z, hz, e⟩ := lift _ _ hy
    exact (h.gen hz).imp fun a ha => e.trans (cl_smul_mono le_sup_right ha)
  · rw [smul_cl_eq_zero, mem_sup_span]
    refine ⟨fun ha => ?_, fun ⟨t, ht⟩ => ?_⟩
    · obtain ⟨y, hy⟩ := (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel _ 1)).1 ha
      obtain ⟨n, hn⟩ := small_split hy
      have b : a • v - x • n ∈ boundary₂ E 𝔟 j := (mem_boundaries_iff_sub_mem_smul_top (sub_add_cancel _ 1)).2 ⟨y, by rwa [sub_right_comm]⟩
      obtain ⟨t, ht⟩ := h.gen (div _ n (by simpa using sub_mem (Submodule.smul_mem _ a h.mem) (boundaries_le_cycles₃ b)))
      exact ⟨t, h.eq.1 (by simpa [ht, smul_smul] using cl_eq.2 b)⟩
    · simpa [sub_smul, smul_smul] using
        add_mem (bdy_le_bdy_of_le (𝔠 := span {x} ⊔ 𝔟) le_sup_right (smul_cl_eq_zero.1 (h.ann.2 ht))) (smul_mem_boundaries hx (t • v))
  · obtain ⟨z, hz, e⟩ := lift _ _ hy
    exact e.trans (cl_eq_zero.2 (bdy_le_bdy_of_le le_sup_right (off i c hz)))

theorem alt_short {η : List (Cap r)} (h : η.length ≤ r) : alt η = 0 :=
  Matrix.det_eq_zero_of_row_eq_zero (Fin.last r) fun a => by simp [List.getElem?_eq_none h]

theorem alt_swap {η : List (Cap r)} (h : η.length < r) (a b : Cap r) : alt (a :: (η ++ [b])) = -alt (b :: (η ++ [a])) := by
  have ne : (0 : Fin (r + 1)) ≠ ⟨η.length + 1, by omega⟩ := by simp [Fin.ext_iff]
  have := fun M : Matrix _ _ ℤ => Matrix.det_permute (Equiv.swap (0 : Fin (r + 1)) ⟨η.length + 1, by omega⟩) M
  simp only [Equiv.Perm.sign_swap ne, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at this
  rw [alt, alt, ← this]
  congr 1
  ext i c
  have : (a :: (η ++ [b]))[i.1]? = (b :: (η ++ [a]))[(Equiv.swap (0 : Fin (r + 1)) ⟨η.length + 1, by omega⟩ i).1]? := by
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · simp [h1]
    · simp [h2]
    · simp only [Fin.ext_iff, Fin.val_zero] at h1 h2
      clear * - h1 h2
      grind
  simp only [Matrix.of_apply, Matrix.submatrix_apply, this]
  rfl

theorem sum_alt_alt {η : List (Cap r)} (h : η.length < r) (dL : Fin (r + 1) → A) :
    ∑ b, dL b * ∑ a, alt (some a :: (η ++ [some b])) • dL a = 0 := by
  simp only [Finset.mul_sum, zsmul_eq_mul]
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_ninvolution Prod.swap (fun x => ?_) (fun x c e => c ?_) (by simp) (by simp)
  · rw [alt_swap h]; simp; ring
  · have e : x.2 = x.1 := congrArg Prod.fst e
    have := alt_swap h (some x.1) (some x.1)
    rw [e, show alt (some x.1 :: (η ++ [some x.1])) = 0 by omega]; simp

theorem alt_ofFn (f : Fin (r + 1) → Fin (r + 1)) :
    alt (List.ofFn fun i => some (f i)) = ((1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).submatrix f id).det := by
  rw [alt]; congr 1; ext i a
  simp only [Matrix.of_apply, List.getElem?_ofFn, i.2, dite_true, Option.some.injEq, Matrix.submatrix_apply, Matrix.one_apply, id]

theorem exists_word {dL : Fin (r + 1) → A} {b : Fin (r + 1)} (h : IsUnit (dL b)) :
    ∃ η : List (Cap r), deg η = r ∧ IsUnit (∑ a, alt (some a :: η) • dL a) := by
  obtain ⟨τ, rfl⟩ : ∃ τ : Equiv.Perm (Fin (r + 1)), τ 0 = b := ⟨Equiv.swap 0 b, by simp⟩
  refine ⟨List.ofFn fun i : Fin r => some (τ i.succ), by simp [deg, List.sum_ofFn], ?_⟩
  rw [← Equiv.sum_comp τ, Fin.sum_univ_succ, Finset.sum_eq_zero, add_zero, ← List.ofFn_succ (f := fun i => some (τ i)), alt_ofFn,
    Matrix.det_permute]
  · rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with e | e <;> simpa [e]
  · intro i _
    have := alt_ofFn (Fin.cons (τ i.succ) fun i : Fin r => τ i.succ)
    replace this := this.trans (Matrix.det_zero_of_row_eq i.succ_ne_zero rfl)
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ] at this
    rw [this, zero_smul]
end ArtinAllFields.CyclicPatchedModules.ExteriorSigns
