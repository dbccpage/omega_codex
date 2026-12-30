import Gln.ArtinConjecture.AllFields.PatchedComplexes.Cyclicity.IdealDefs
namespace ArtinAllFields.CyclicPatchedModules.OneModule₂
open Ideal IsLocalRing
variable {A M ι : Type} [CommRing A] [AddCommGroup M] [Module A M] {b c : Ideal A} {x y z π : A}

theorem mem_eq {N : Submodule A M} {m m' : M} (h : m ∈ N) (e : m' = m) : m' ∈ N := e ▸ h
scoped macro "by_mem " t:term : tactic => `(tactic| (
  refine mem_eq $t ?_
  try simp only [map_add, map_sub, map_smul, map_neg, map_zero, smul_eq_mul]
  all_goals first | ring1 | module))

theorem mem_sup : z ∈ b ⊔ span {x} ↔ ∃ w, z - x * w ∈ b := by
  rw [sup_comm, mem_span_singleton_sup]
  exact exists_congr fun w => ⟨by rintro ⟨t, h, rfl⟩; by_mem h, fun h => ⟨_, h, by ring⟩⟩
theorem self_mem : x ∈ b ⊔ span {x} := mem_sup_right (mem_span_singleton_self x)
theorem sup_of_mem (h : x ∈ b) : b ⊔ span {x} = b := sup_eq_left.2 ((span_singleton_le_iff_mem _).2 h)

def Col (b : Ideal A) (x : A) (c : Ideal A) : Prop := ∀ z, x * z ∈ b ↔ z ∈ c
theorem col_reg (h : Reg b x) : Col b x b := fun z => ⟨h z, b.mul_mem_left x⟩
theorem ann_zero : Ann b x 0 ↔ Reg b x := by
  rw [Ann, sup_of_mem b.zero_mem]; exact ⟨fun h z => (h z).1, col_reg⟩
theorem ann_mul (h : Ann b x y) : x * y ∈ b := (h y).2 self_mem
theorem ann_ex (h : Ann b x y) (hz : x * z ∈ b) : ∃ w, z - y * w ∈ b := mem_sup.1 ((h z).1 hz)
theorem ann_mk (h0 : x * y ∈ b) (h : ∀ z, x * z ∈ b → ∃ w, z - y * w ∈ b) : Ann b x y := fun z => by
  rw [mem_sup]
  exact ⟨h z, fun ⟨w, hw⟩ => by by_mem add_mem (b.mul_mem_left x hw) (b.mul_mem_left w h0)⟩

theorem ann_pow {e : ℕ} (h : Ann b x (x ^ e)) (m n : ℕ) (H : m + n = e + 1) : Ann b (x ^ m) (x ^ n) := by
  refine ann_mk (by rw [← pow_add, H]; by_mem ann_mul h) ?_
  induction m generalizing n with
  | zero => exact fun z hz => ⟨0, by simpa using hz⟩
  | succ m ih =>
    intro z hz
    obtain rfl : e = m + n := by omega
    obtain ⟨w, hw⟩ := ih (n + 1) (by omega) (x * z) (by by_mem hz)
    obtain ⟨v, hv⟩ := ann_ex h (z := z - x ^ n * w) (by by_mem hw)
    exact ⟨w + x ^ m * v, by by_mem hv⟩
theorem ann_symm {e : ℕ} (h : Ann b x (x ^ e)) : Ann b (x ^ e) x := by simpa using ann_pow h e 1 rfl
theorem col_pow {e m : ℕ} (h : Ann b x (x ^ e)) (hm : m ≤ e) : Col (b ⊔ span {x ^ (m + 1)}) x (b ⊔ span {x ^ m}) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hm
  intro z
  simp only [mem_sup]
  refine ⟨fun ⟨w, hw⟩ => ?_, fun ⟨w, hw⟩ => ⟨w, by by_mem b.mul_mem_left x hw⟩⟩
  obtain ⟨v, hv⟩ := ann_ex h (z := z - x ^ m * w) (by by_mem hw)
  exact ⟨w + x ^ n * v, by by_mem hv⟩

def PrimeParameterIdeal (p : ℕ) (u : ι → A) (J : Set ι) : Ideal A := span {(p : A)} ⊔ span (u '' J)
variable {p q : ℕ} {u : ι → A} {σ : ι} {J J' : Set ι}
theorem span_image_insert (a) : span (u '' insert a J) = span (u '' J) ⊔ span {u a} := by
  rw [Set.image_insert_eq, span_insert, sup_comm]
theorem PJ_insert_eq_sup_span (a) : PrimeParameterIdeal p u (insert a J) = PrimeParameterIdeal p u J ⊔ span {u a} := by rw [PrimeParameterIdeal, span_image_insert, PrimeParameterIdeal, sup_assoc]
theorem PJ_empty_eq_span : PrimeParameterIdeal p u ∅ = span {(p : A)} := by simp [PrimeParameterIdeal]
theorem PJ_singleton_eq_sup_span (a) : PrimeParameterIdeal p u {a} = span {(p : A)} ⊔ span {u a} := by simp [PrimeParameterIdeal]
theorem PJ_univ_eq_sup_span_range : PrimeParameterIdeal p u .univ = span {(p : A)} ⊔ span (Set.range u) := by simp [PrimeParameterIdeal]
theorem primeParameterIdeal_mono (h : J ⊆ J') : PrimeParameterIdeal p u J ≤ PrimeParameterIdeal p u J' := sup_le_sup_left (span_mono (Set.image_mono h)) _
theorem primeParameterIdeal_le_span_sup_span : PrimeParameterIdeal p u J ≤ span {(p : A)} ⊔ span (Set.range u) := (primeParameterIdeal_mono J.subset_univ).trans PJ_univ_eq_sup_span_range.le
theorem mem_primeParameterIdeal {a} (h : a ∈ J) : u a ∈ PrimeParameterIdeal p u J := mem_sup_right (subset_span ⟨a, h, rfl⟩)
theorem PJ_compl_eq_sup_span {a} (h : a ∉ J) : PrimeParameterIdeal p u Jᶜ = PrimeParameterIdeal p u (insert a J)ᶜ ⊔ span {u a} := by
  rw [← PJ_insert_eq_sup_span]; congr 1; grind

variable [IsLocalRing A]

theorem ann_sq (hu : IsUnits p q u σ) (a) : ∃ e, ∀ J, a ∉ J → Ann (PrimeParameterIdeal p u J) (u a ^ 2) (u a * e) := by
  by_cases h : a = σ
  · subst h
    have : 3 ≤ q := by
      obtain ⟨e, he⟩ := hu.pow
      have := hu.prime.two_le; have := hu.odd; have := Nat.le_self_pow (n := e + 1) (by omega) p; omega
    exact ⟨u a ^ (q - 3), fun J hJ => by rw [← pow_succ']; exact ann_pow (hu.free J hJ) _ _ (by omega)⟩
  · exact ⟨0, fun J hJ => by
      rw [mul_zero, ann_zero]
      exact fun z hz => hu.reg J a h hJ _ (hu.reg J a h hJ _ (by by_mem hz))⟩

theorem quadratic [Fintype ι] (hu : IsUnits p q u σ) (f : ι → ι → A) (h : ∑ a, u a * ∑ b, u b * f a b ∈ span {(p : A)}) :
    (∀ a, f a a ∈ PrimeParameterIdeal p u .univ) ∧ ∀ a b, f a b + f b a ∈ PrimeParameterIdeal p u .univ := by
  classical
  have res : ∀ T : Finset ι, ∑ a ∈ T, u a * ∑ b ∈ T, u b * f a b ∈ PrimeParameterIdeal p u (↑T)ᶜ := fun T => by
    have h : _ ∈ PrimeParameterIdeal p u (↑T)ᶜ := mem_sup_left h
    have e : ∀ g : ι → A ⧸ PrimeParameterIdeal p u (↑T)ᶜ, ∑ a ∈ T, Ideal.Quotient.mk _ (u a) * g a = ∑ a, Ideal.Quotient.mk _ (u a) * g a :=
      fun g => Finset.sum_subset T.subset_univ fun a _ ha => by
        rw [Quotient.eq_zero_iff_mem.2 (mem_primeParameterIdeal (by simpa using ha)), zero_mul]
    rw [← Quotient.eq_zero_iff_mem] at h ⊢
    simpa only [map_sum, map_mul, e] using h
  have sq : ∀ a J z, a ∉ J → u a ^ 2 * z ∈ PrimeParameterIdeal p u J → z ∈ PrimeParameterIdeal p u .univ := fun a J z hJ hz => by
    obtain ⟨e, he⟩ := ann_sq hu a
    obtain ⟨w, hw⟩ := ann_ex (he J hJ) hz
    by_mem add_mem (primeParameterIdeal_mono J.subset_univ hw) (mul_mem_left _ (e * w) (mem_primeParameterIdeal (Set.mem_univ a)))
  have d : ∀ a, f a a ∈ PrimeParameterIdeal p u .univ := fun a => sq a {a}ᶜ _ (by simp) (by simpa [pow_two, mul_assoc] using res {a})
  have o : ∀ a b, a ≠ b → a ≠ σ → f a b + f b a ∈ PrimeParameterIdeal p u .univ := fun a b ab ha => by
    have h := res {a, b}
    simp only [Finset.sum_pair ab] at h
    generalize hJ : (↑({a, b} : Finset ι) : Set ι)ᶜ = J at h
    have aJ : a ∉ J := by simp [← hJ]
    have bJ : b ∉ J := by simp [← hJ]
    obtain ⟨e, he⟩ := ann_sq hu b
    have reg : ∀ J, a ∉ J → Reg (PrimeParameterIdeal p u J) (u a) := fun J => hu.reg J a ha
    obtain ⟨γ, hγ⟩ := ann_ex (he (insert a J) (by simp [bJ, ab.symm])) (z := f b b) (by
      rw [PJ_insert_eq_sup_span, mem_sup]; exact ⟨-(u a * f a a + u b * (f a b + f b a)), by by_mem h⟩)
    rw [PJ_insert_eq_sup_span, mem_sup] at hγ
    obtain ⟨β, hβ⟩ := hγ
    have h2 := reg J aJ (u a * f a a + u b * (f a b + f b a + u b * β)) (by
      by_mem sub_mem (sub_mem h (mul_mem_left _ (u b ^ 2) hβ)) (mul_mem_left _ γ (ann_mul (he J bJ))))
    have h3 := reg (insert b J) (by simp [aJ, ab]) (f a a)
    simp only [PJ_insert_eq_sup_span, mem_sup] at h3
    obtain ⟨α, hα⟩ := h3 ⟨-(f a b + f b a + u b * β), by by_mem h2⟩
    have h4 := sq b J (u a * α + f a b + f b a + u b * β) bJ (by
      by_mem mul_mem_left _ (u b) (sub_mem h2 (mul_mem_left _ (u a) hα)))
    by_mem sub_mem (sub_mem h4 (mul_mem_left _ α (mem_primeParameterIdeal (Set.mem_univ a)))) (mul_mem_left _ β (mem_primeParameterIdeal (Set.mem_univ b)))
  refine ⟨d, fun a b => ?_⟩
  by_cases ab : a = b
  · subst ab; exact add_mem (d a) (d a)
  by_cases ha : a = σ
  · rw [add_comm]; exact o b a (Ne.symm ab) (ha ▸ Ne.symm ab)
  · exact o a b ab ha

theorem le_of_nakayama [IsNoetherian A M] {N N' : Submodule A M} (hx : x ∈ maximalIdeal A)
    (h : ∀ m ∈ N, ∃ m' ∈ N, m - x • m' ∈ N') : N ≤ N' :=
  Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian N) (maximalIdeal_le_jacobson _) fun m hm => by
    obtain ⟨m', h1, h2⟩ := h m hm
    exact Submodule.mem_sup.2 ⟨_, h2, _, Submodule.smul_mem_smul hx h1, by simp⟩

theorem swap [IsNoetherianRing A] (hπ : π ∈ maximalIdeal A) (reg : Reg b π) (h0 : x * y ∈ b) (h : Ann (b ⊔ span {π}) x y) :
    Ann b x y ∧ Reg (b ⊔ span {x}) π := by
  have key : ∀ z w, π * z - x * w ∈ b → ∃ w' v, z - x * w' ∈ b ∧ w - y * v - π * w' ∈ b := fun z w H => by
    obtain ⟨v, hv⟩ := ann_ex h (z := w) (mem_sup.2 ⟨z, by by_mem neg_mem H⟩)
    obtain ⟨w', hw⟩ := mem_sup.1 hv
    exact ⟨w', v, reg _ (by by_mem add_mem (add_mem H (b.mul_mem_left x hw)) (b.mul_mem_left v h0)), hw⟩
  refine ⟨ann_mk h0 fun z hz => mem_sup.1 ?_, fun z hz => ?_⟩
  · refine le_of_nakayama (N := Submodule.comap (LinearMap.mulLeft A x) b) hπ (fun w (hw : x * w ∈ b) => ?_) hz
    obtain ⟨w', v, h1, h2⟩ := key 0 w (by simpa using hw)
    exact ⟨w', by simpa using h1, mem_sup.2 ⟨v, by by_mem h2⟩⟩
  · obtain ⟨w, hw⟩ := mem_sup.1 hz
    obtain ⟨w', v, h1, _⟩ := key z w hw
    exact mem_sup.2 ⟨w', h1⟩

theorem exists_norm (h : IsRoot p q x) : ∃ w, x * (x ^ (q - 1) + p * w) = 0 := by
  obtain ⟨e, he⟩ := h.pow
  obtain ⟨w, hw⟩ := exists_add_pow_prime_pow_eq h.prime 1 x (e + 1)
  rw [← he, h.order, one_pow] at hw
  refine ⟨w, ?_⟩
  rw [mul_add, mul_pow_sub_one (he ▸ pow_ne_zero _ h.prime.ne_zero)]
  linear_combination -hw

omit [IsLocalRing A] in
theorem ann_quot : Ann b x y ↔ ∀ z : A ⧸ b, Ideal.Quotient.mk b x * z = 0 ↔ Ideal.Quotient.mk b y ∣ z := by
  rw [Ideal.Quotient.mk_surjective.forall]
  refine forall_congr' fun z => ?_
  rw [mem_sup, dvd_def, Ideal.Quotient.mk_surjective.exists]
  simp only [← map_mul, Quotient.eq_zero_iff_mem, Ideal.Quotient.eq]
end ArtinAllFields.CyclicPatchedModules.OneModule₂
