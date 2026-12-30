import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part10

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Finset Polynomial IntermediateField
variable {k E : Type} [Field k] [Field E] [Algebra k E]
theorem p2_sum {Q : Type} {W : Q → ValuationSubring E} {s : Q → E} {r : Q → E →ₗ[k] k} {K : IntermediateField k E} {d : Derivation k E E}
    (hL : ∀ q, p2L (W q) (s q) (r q)) (sK : ∀ q, s q ∈ K) (d0 : ∀ q, d (s q) ≠ 0) (hD : ∀ q, ∀ a ∈ K, a ∈ W q → d a / d (s q) ∈ W q)
    (hb : ∀ q, ∀ a ∈ K, ∃ n, a * s q ^ n ∈ W q) (hc : ∀ a ∈ K, (∀ q, a ∈ W q) → ∃ c, a = algebraMap k E c)
    (hR : ∀ q, ∃ N, ∀ j, ∃ ρ ∈ K, (ρ - (s q)⁻¹ ^ (j + 1)) * s q ^ N ∈ W q ∧ ∀ q' ≠ q, ρ ∈ W q')
    (S : Finset Q) {f g : E} (fK : f ∈ K) (gK : g ∈ K) (hS : ∀ q ∉ S, f ∈ W q ∧ g ∈ W q) : ∑ q ∈ S, r q (f * d g / d (s q)) = 0 := by
  classical
  choose N ρ ρK ρ1 ρ2 using hR
  choose nf hf using fun q => hb q f fK
  choose ng hg using fun q => hb q g gK
  obtain ⟨e, he⟩ : ∃ e, ∀ q ∈ S, N q + nf q + ng q ≤ e := ⟨_, fun q m => le_sup (f := fun q => N q + nf q + ng q) m⟩
  have H : ∀ h, h = f ∨ h = g → h ∈ K ∧ (∀ q ∉ S, h ∈ W q) ∧ ∀ q ∈ S, h * s q ^ e ∈ W q := by
    rintro h (rfl | rfl)
    · exact ⟨fK, fun q m => (hS q m).1, fun q m => (hL q).up (hf q) (by have := he q m; omega)⟩
    · exact ⟨gK, fun q m => (hS q m).2, fun q m => (hL q).up (hg q) (by have := he q m; omega)⟩
  have near : ∀ q' ∈ S, ∀ q j, (ρ q' j - if q' = q then (s q)⁻¹ ^ (j + 1) else 0) * s q ^ e ∈ W q := fun q' m q j => by
    split_ifs with c
    · subst c; exact (hL _).up (ρ1 _ j) (by have := he _ m; omega)
    · rw [sub_zero]; exact mul_mem (ρ2 _ _ _ (Ne.symm c)) (pow_mem (hL q).s1 _)
  let Z : ℕ → Submodule k E := fun n =>
    { carrier := {y | y ∈ K ∧ (∀ q ∉ S, y ∈ W q) ∧ ∀ q ∈ S, y * s q ^ n ∈ W q}
      add_mem' := fun a b => ⟨add_mem a.1 b.1, fun q m => add_mem (a.2.1 q m) (b.2.1 q m), fun q m => by rw [add_mul]; exact add_mem (a.2.2 q m) (b.2.2 q m)⟩
      zero_mem' := ⟨zero_mem _, fun _ _ => zero_mem _, fun _ _ => by simp⟩
      smul_mem' := fun c _ a => ⟨K.smul_mem a.1, fun q m => (hL q).sm c (a.2.1 q m), fun q m => by rw [smul_mul_assoc]; exact (hL q).sm c (a.2.2 q m)⟩ }
  have fin : Module.Finite k (Z (2 * e)) := by
    let ψ : E →ₗ[k] S × Fin (2 * e) → k := LinearMap.pi fun z => r z.1 ∘ₗ LinearMap.mulRight k (s z.1 ^ z.2.1)
    refine Module.Finite.iff_fg.2 (Submodule.fg_of_fg_map_of_fg_inf_ker ψ (IsNoetherian.noetherian _) ?_)
    refine Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (S₂ := Submodule.span k {1}) ?_)
    rintro y ⟨m, z⟩
    obtain ⟨c, rfl⟩ := hc y m.1 fun q => by
      by_cases n : q ∈ S
      · have := (hL q).pol _ (m.2.2 q n)
        rwa [sum_eq_zero, sub_zero] at this
        intro i hi
        rw [show r q (y * s q ^ i) = 0 from congrFun z (⟨q, n⟩, ⟨i, mem_range.1 hi⟩), zero_smul]
      · exact m.2.1 q n
    exact Submodule.mem_span_singleton.2 ⟨c, (Algebra.algebraMap_eq_smul_one c).symm⟩
  let c : Q × ℕ → E →ₗ[k] k := fun z => r z.1 ∘ₗ LinearMap.mulRight k (s z.1 ^ (2 * e + z.2))
  have fA : ∀ y ∈ Z (4 * e), y - ∑ z ∈ S ×ˢ range (2 * e), c z y • ρ z.1 (2 * e + z.2) ∈ Z (2 * e) := fun y m => by
    refine ⟨sub_mem m.1 (sum_mem fun z _ => K.smul_mem (ρK _ _)), fun q n => sub_mem (m.2.1 q n) (sum_mem fun z hz => (hL q).sm _ (ρ2 _ _ _ fun e => n (e ▸ (mem_product.1 hz).1))), fun q n => ?_⟩
    have s0 := (hL q).ne
    convert sub_mem ((hL q).pol (2 * e) (a := y * s q ^ (2 * e)) (by convert m.2.2 q n using 1; ring))
      (sum_mem fun z (hz : z ∈ S ×ˢ range (2 * e)) => (hL q).sm (c z y) ((hL q).up (near _ (mem_product.1 hz).1 q (2 * e + z.2)) (show e ≤ 2 * e by omega))) using 1
    simp only [sub_mul, smul_sub, sum_sub_distrib, sum_mul, smul_mul_assoc, ite_mul, zero_mul, smul_ite, smul_zero]
    rw [sub_sub, sub_right_inj, ← add_sub_assoc, eq_sub_iff_add_eq', add_left_inj, sum_product_right]
    simp only [sum_ite_eq', if_pos n]
    refine sum_congr rfl fun i _ => ?_
    congr 1
    · simp [c, pow_add, mul_assoc]
    · simp only [inv_pow]; field_simp; ring
  have fB : ∀ h, h = f ∨ h = g → ∀ n, ∀ y ∈ Z n, ∀ m, n + e ≤ m → h * y ∈ Z m := fun h a n y b m le =>
    ⟨mul_mem (H h a).1 b.1, fun q n => mul_mem ((H h a).2.1 q n) (b.2.1 q n), fun q o => (hL q).up (by convert mul_mem ((H h a).2.2 q o) (b.2.2 q o) using 1; ring) le⟩
  have fC : ∀ q ∈ S, ∀ j < e, ρ q (2 * e + j) ∈ Z (3 * e) := fun q m j l => ⟨ρK _ _, fun q' n => ρ2 _ _ _ fun e => n (e ▸ m), fun q' n => by
    have : (if q = q' then (s q')⁻¹ ^ (2 * e + j + 1) else 0) * s q' ^ (2 * e + j + 1) ∈ W q' := by
      split_ifs
      · rw [← mul_pow, inv_mul_cancel₀ (hL _).ne, one_pow]; exact one_mem _
      · simp
    convert add_mem ((hL q').up (near q m q' (2 * e + j)) (show e ≤ 3 * e by omega)) ((hL q').up this (show _ ≤ 3 * e by omega)) using 1
    ring⟩
  have fD : ∀ h, h = f ∨ h = g → ∀ q ∈ S, ∀ q' ∈ S, ∀ i j : ℕ, c (q', i) (h * ρ q (2 * e + j)) = if q = q' then r q (h * s q ^ (i - j - 1 : ℤ)) else 0 := fun h a q m q' m' i j => by
    have := (hL q').r0 _ (mul_mem (mul_mem ((H h a).2.2 q' m') (near q m q' (2 * e + j))) (pow_mem (hL q').s1 i))
    have s0 := (hL q).ne
    change r q' (_ * _) = _
    split_ifs at this ⊢ with o
    · subst o
      rw [← sub_eq_zero, ← map_sub, ← this]
      congr 1
      simp only [zpow_sub₀ s0, zpow_natCast, zpow_one, inv_pow]; field_simp; ring
    · rw [← this]; congr 1; ring
  have T := p2_tr (Z (2 * e)) (product_subset_product_right (s := S) (range_subset_range.2 (show e ≤ 2 * e by omega))) (fun z => ρ z.1 (2 * e + z.2)) c f g fun h a =>
    ⟨fun y m => fA _ (fB h a _ y m _ (by omega)), fun y m z u n => (hL _).r0 _ ((fB h a _ y m _ (by simp only [mem_product, mem_range] at u n; have := mt (And.intro u.1) n; omega)).2.2 _ (mem_product.1 u).1),
      fun z u => fA _ (fB h a _ _ (fC _ (mem_product.1 u).1 _ (mem_range.1 (mem_product.1 u).2)) _ (by omega))⟩
  have U : ∀ a b, a = f ∨ a = g → b = f ∨ b = g → ∑ j ∈ S ×ˢ range e, ∑ i ∈ S ×ˢ range (2 * e), c i (a * ρ j.1 (2 * e + j.2)) * c j (b * ρ i.1 (2 * e + i.2)) =
      ∑ q ∈ S, ∑ j ∈ range e, ∑ i ∈ range (2 * e), r q (a * s q ^ (i - j - 1 : ℤ)) * r q (b * s q ^ (j - i - 1 : ℤ)) := fun a b ha hb => by
    rw [sum_product]
    refine sum_congr rfl fun q m => sum_congr rfl fun j _ => ?_
    rw [sum_product_right]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem q m fun q' m' n => by rw [fD b hb q' m' q m, if_neg n, mul_zero], fD a ha q m q m, fD b hb q m q m, if_pos rfl, if_pos rfl]
  rw [U _ _ (.inr rfl) (.inl rfl), U _ _ (.inl rfl) (.inr rfl), ← sub_eq_zero, ← sum_sub_distrib] at T
  rw [← neg_eq_zero, ← T, ← sum_neg_distrib]
  refine sum_congr rfl fun q m => ?_
  have z : ∀ h, h = f ∨ h = g → ∀ t : ℤ, e ≤ t → r q (h * s q ^ t) = 0 := fun h a t l => by
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ t by omega)
    exact (hL q).r0 _ (by rw [zpow_natCast]; exact (hL q).up ((H h a).2.2 q m) (by omega))
  rw [(hL q).res (sK q) (d0 q) (hD q) gK ((H f (.inl rfl)).2.2 q m) ((H g (.inr rfl)).2.2 q m),
    ← p2_cnt e (fun t => r q (g * s q ^ (-t - 1)) * r q (f * s q ^ (t - 1))) fun t o => by
      rcases o with o | o
      · rw [z g (.inr rfl) _ (by omega), zero_mul]
      · rw [z f (.inl rfl) _ (by omega), mul_zero]]
  simp only [neg_sub, mul_comm]
end ProPGrothendieck.CurveTowers.S
