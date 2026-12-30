import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.AdicCompletion.Saturation

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.M
variable {q : ℕ} [Fact q.Prime] {E : Type} [NormedCommRing E] [IsUltrametricDist E] {κ : Type} {g : ℕ}

def IsNearSubring (S : Subring E) (x : E) : Prop := ∃ b ∈ S, ‖x - b‖ < 1
theorem IsNearSubring.congr {S : Subring E} {x y : E} (h : IsNearSubring S x) (h' : ‖y - x‖ < 1) : IsNearSubring S y := by
  obtain ⟨b, hb, h⟩ := h
  exact ⟨b, hb, by simpa using ultrametric_norm_add_lt₉ h' h⟩
omit [IsUltrametricDist E] in
theorem IsNearSubring.of {S : Subring E} {x : E} (h : x ∈ S) : IsNearSubring S x := ⟨x, h, by simp⟩

structure NormedCohomologyCondition (L : Subring E) (B : Set κ → Subring E) (ph : κ → Fin g → E) : Prop where
  h0 : ∀ x, ‖x‖ ≤ 1 → (∀ i, IsNearSubring (B {i}) x) → IsNearSubring L x
  h1 : ∀ v : κ → E, (∀ i, ‖v i‖ ≤ 1) → (∀ i j, IsNearSubring (B {i, j}) (v i - v j)) →
    ∃ (a : Fin g → L) (e : E), ‖e‖ ≤ 1 ∧ ∀ i, IsNearSubring (B {i}) (v i - e - ∑ k, a k * ph i k)
  i1 : ∀ (a : Fin g → L) (e : E), ‖e‖ ≤ 1 → (∀ i, IsNearSubring (B {i}) (e + ∑ k, a k * ph i k)) → ∀ k, ‖(a k).1‖ < 1
  i2 : ∀ (N : Mat L g) (v : κ → E), Nᵀ = -N → (∀ i, ‖v i‖ ≤ 1) →
    (∀ i j, IsNearSubring (B {i, j}) (v i - v j + ∑ k, ∑ l, N k l * ph i k * (ph i l - ph j l))) → ∀ k l, ‖(N k l).1‖ < 1

variable [NormedAlgebra ℚ_[q] E]
theorem normedCohomologyCondition_of_map {R R' : Type} [CommRing R] [CommRing R'] {ι : R →+* E} (hC : Cmp q ι) (p : R →+* R') (hs : Function.Surjective p)
    (hp : ∀ x, p x = 0 ↔ (q : R) ∣ x) (L : Subring R) (B : Set κ → Subring R) (ph : κ → Fin g → R)
    (h : Coh (L.map p) (fun s => (B s).map p) fun i k => p (ph i k)) :
    NormedCohomologyCondition (L.map ι) (fun s => ((B s).map ι).topologicalClosure) fun i k => ι (ph i k) := by
  obtain ⟨h0, h1, i1, i2⟩ := h
  have k0 : ∀ x, p x = 0 ↔ ‖ι x‖ < 1 := fun x => (hp x).trans ⟨by
    rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]; exact norm_prime_mul_lt_one (hC.le y), hC.lt x⟩
  have k1 : ∀ (S : Subring R) r, p r ∈ S.map p → IsNearSubring (S.map ι) (ι r) := by
    rintro S r ⟨b, hb, h⟩
    exact ⟨_, ⟨b, hb, rfl⟩, by rw [← map_sub, ← k0, map_sub, h, sub_self]⟩
  have k2 : ∀ (S : Subring R) r, IsNearSubring (S.map ι).topologicalClosure (ι r) → p r ∈ S.map p := by
    rintro S r ⟨b, hb, h⟩
    obtain ⟨_, ⟨c, hc, rfl⟩, h'⟩ := near_of_cl hb one_pos
    have := ultrametric_norm_add_lt₉ h h'
    rw [sub_add_sub_cancel, ← map_sub, ← k0, map_sub, sub_eq_zero] at this
    exact ⟨c, hc, this.symm⟩
  refine ⟨fun x hx h => ?_, fun v hv h => ?_, fun a e he h k => ?_, fun N v hN hv h k l => ?_⟩
  · obtain ⟨r, hr⟩ := hC.den x hx 1 one_pos
    exact (k1 _ _ (h0 _ fun i => k2 _ _ ((h i).congr (by rwa [norm_sub_rev])))).congr hr
  · choose r hr using fun i => hC.den (v i) (hv i) 1 one_pos
    obtain ⟨a, e, he⟩ := h1 (fun i => p (r i)) fun i j => by
      rw [← map_sub]
      refine k2 _ _ ((h i j).congr ?_)
      convert ultrametric_norm_sub_lt₇ (hr j) (hr i) using 2
      rw [map_sub]; ring
    obtain ⟨e, rfl⟩ := hs e
    choose a' h2 h3 using fun k => (a k).2
    refine ⟨fun k => ⟨_, a' k, h2 k, rfl⟩, ι e, hC.le _, fun i => ?_⟩
    obtain ⟨b, hb, h4⟩ := k1 (B {i}) (r i - e - ∑ k, a' k * ph i k) (by simpa only [map_sub, map_sum, map_mul, h3] using he i)
    refine IsNearSubring.congr ⟨b, Subring.le_topologicalClosure _ hb, h4⟩ ?_
    convert hr i using 2
    simp only [map_sub, map_sum, map_mul]; ring
  · obtain ⟨r, hr⟩ := hC.den e he 1 one_pos
    choose a' h2 h3 using fun k => (a k).2
    have := i1 (fun k => ⟨_, a' k, h2 k, rfl⟩) (p r) fun i => by
      have := k2 (B {i}) (r + ∑ k, a' k * ph i k) ((h i).congr (by
        rw [norm_sub_rev]
        convert hr using 2
        simp only [map_add, map_sum, map_mul, h3]; ring))
      simpa only [map_add, map_sum, map_mul] using this
    rw [← h3, ← k0]
    exact congrArg Subtype.val (congrFun this k)
  · choose r hr using fun i => hC.den (v i) (hv i) 1 one_pos
    choose a' h2 h3 using fun k l => (N k l).2
    have := i2 (of fun k l => ⟨_, a' k l, h2 k l, rfl⟩) (fun i => p (r i)) (Matrix.ext fun k l => Subtype.ext (by
      have h5 : N l k = -N k l := congrFun (congrFun hN k) l
      have h6 := (k0 (a' l k + a' k l)).2 (by simp [h3, h5])
      rw [map_add] at h6
      exact eq_neg_of_add_eq_zero_left h6)) fun i j => by
      have := k2 (B {i, j}) (r i - r j + ∑ k, ∑ l, a' k l * ph i k * (ph i l - ph j l)) ((h i j).congr (by
        convert ultrametric_norm_sub_lt₇ (hr j) (hr i) using 2
        simp only [map_add, map_sub, map_sum, map_mul, h3]; ring))
      simpa only [map_add, map_sub, map_sum, map_mul, of_apply] using this
    rw [← h3, ← k0]
    exact congrArg Subtype.val (congrFun (congrFun this k) l)

variable {L : Subring E} {B : Set κ → Subring E} {ph : κ → Fin g → E}
omit [NormedAlgebra ℚ_[q] E] in
theorem NormedCohomologyCondition.tf (h : NormedCohomologyCondition L B ph) (hp : ∀ i k, ‖ph i k‖ ≤ 1) (a : Fin g → L) (e : E) (he : ‖e‖ ≤ 1)
    (h1 : ∀ i, IsNearSubring (B {i}) (e + ∑ k, a k * ph i k)) : (∀ k, ‖(a k).1‖ < 1) ∧ IsNearSubring L e := by
  have h2 := h.i1 a e he h1
  refine ⟨h2, h.h0 e he fun i => (h1 i).congr ?_⟩
  rw [sub_add_cancel_left, norm_neg]
  exact (ob E).sum_mem fun k _ => mul_lt1 (h2 k) (hp i k)

theorem NormedCohomologyCondition.coh [CompleteSpace E] [Fintype κ] (h : NormedCohomologyCondition L B ph) (hd : Dis q E) (o : ‖(1 : E)‖ ≤ 1) (i₀ : κ) (hp : ∀ i k, ‖ph i k‖ ≤ 1)
    (hL : Sat q L) (hB : ∀ s, s.Nonempty → Sat q (B s)) (hLB : ∀ s, L ≤ B s) (hm : ∀ s s', s ⊆ s' → B s ≤ B s')
    (hz : ∀ i j k, ph i k - ph j k ∈ B {i, j}) : Coh L B ph := by
  have b1 := fun i => hB {i} (Set.singleton_nonempty i)
  have b2 := fun i j => hB {i, j} (Set.insert_nonempty i _)
  have hp' : ∀ i k, ph i k ∈ ball o := hp
  have hL' : L ≤ ball o := hL.2.1
  have hs1 : ∀ x : Fin g → E, (∀ k, x k ∈ L) → ∀ i, ‖∑ k, x k * ph i k‖ ≤ 1 := fun x hx i =>
    (ball o).sum_mem fun k _ => mul_mem (hL' (hx k)) (hp' i k)
  have cob : ∀ (a : Fin g → L) (e : E) (b : κ → E), (∀ i, b i ∈ B {i}) → ∀ i j,
      (e + ∑ k, a k * ph i k + b i) - (e + ∑ k, a k * ph j k + b j) ∈ B {i, j} := fun a e b hb i j => by
    convert add_mem (sum_mem (t := Finset.univ) fun k _ => mul_mem (hLB _ (a k).2) (hz i j k))
      (sub_mem (hm _ _ (by simp) (hb i)) (hm _ _ (by simp) (hb j))) using 1
    simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have st : ∀ v : κ → E, (∀ i, ‖v i‖ ≤ 1) → (∀ i j, IsNearSubring (B {i, j}) (v i - v j)) → ∃ (a : Fin g → L) (e : E) (b w : κ → E), ‖e‖ ≤ 1 ∧
      (∀ i, b i ∈ B {i}) ∧ (∀ i, ‖w i‖ ≤ 1) ∧ ∀ i, v i = e + ∑ k, a k * ph i k + b i + q * w i := fun v h1 h2 => by
    obtain ⟨a, e, he, h3⟩ := h.h1 v h1 h2
    choose b hb h4 using h3
    choose w hw h5 using fun i => hd.div (h4 i)
    exact ⟨a, e, b, w, he, hb, hw, fun i => by rw [← h5]; ring⟩
  refine ⟨fun x hx => ?_, fun v hv => ?_, fun a e he => ?_, fun N v hN hv => ?_⟩
  · obtain ⟨u, hu, h1⟩ := approx (q := q) L.toAddSubgroup hL.1 hL.2.1 (AddMonoidHom.id E) continuous_id {x | ∀ i, x ∈ B {i}}
      (fun x hx => (b1 i₀).2.1 x (hx i₀)) (fun x hx => by
        obtain ⟨c, hc, h1⟩ := h.h0 x ((b1 i₀).2.1 x (hx i₀)) fun i => .of (hx i)
        obtain ⟨y, hy, h2⟩ := hd.div h1
        exact ⟨c, hc, y, fun i => (b1 i).2.2 y hy (h2 ▸ sub_mem (hx i) (hLB _ hc)), by simp [← h2]⟩) x hx
    exact h1 ▸ hu
  · let ψ : (Fin g → E) × E × (κ → E) →+ κ → E := AddMonoidHom.mk' (fun u i => u.2.1 + ∑ k, u.1 k * ph i k + u.2.2 i) fun u u' => by
      ext i
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring
    let U : AddSubgroup ((Fin g → E) × E × (κ → E)) := (AddSubgroup.pi Set.univ fun _ => L.toAddSubgroup).prod
      ((ball o).toAddSubgroup.prod (AddSubgroup.pi Set.univ fun i => (B {i}).toAddSubgroup))
    obtain ⟨u, hu, h1⟩ := approx (q := q) U
      ((isClosed_set_pi fun _ _ => hL.1).prod ((isClosed_le continuous_norm continuous_const).prod (isClosed_set_pi fun i _ => (b1 i).1)))
      (fun u hu => max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => hL.2.1 _ (hu.1 k trivial))
        (max_le hu.2.1 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (b1 i).2.1 _ (hu.2.2 i trivial))))
      ψ (by change Continuous fun (u : (Fin g → E) × E × (κ → E)) i => u.2.1 + ∑ k, u.1 k * ph i k + u.2.2 i; fun_prop)
      {v | (∀ i, ‖v i‖ ≤ 1) ∧ ∀ i j, v i - v j ∈ B {i, j}} (fun v hv => (pi_norm_le_iff_of_nonneg zero_le_one).2 hv.1) (fun v hv => by
        obtain ⟨a, e, b, w, he, hb, hw, h1⟩ := st v hv.1 fun i j => .of (hv.2 i j)
        refine ⟨(fun k => a k, e, b), ⟨fun k _ => (a k).2, he, fun i _ => hb i⟩, w, ⟨hw, fun i j => (b2 i j).2.2 _ (ultrametric_norm_sub_le₉ (hw i) (hw j)) ?_⟩,
          funext fun i => (h1 i).trans (by rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]; rfl)⟩
        convert sub_mem (hv.2 i j) (cob a e b hb i j) using 1
        rw [h1 i, h1 j]; ring)
      (fun i => v i - v i₀) ⟨fun i => (b2 _ _).2.1 _ (hv i i₀), fun i j => by simpa using hv i j⟩
    refine ⟨fun k => ⟨u.1 k, hu.1 k trivial⟩, u.2.1 + v i₀, fun i => ?_⟩
    have h2 : v i - v i₀ = u.2.1 + ∑ k, u.1 k * ph i k + u.2.2 i := congrFun h1 i
    have h3 : u.2.2 i ∈ B {i} := hu.2.2 i trivial
    convert h3 using 1
    linear_combination h2
  · have := approx0 (q := q) {x : Fin g → E | (∀ k, x k ∈ L) ∧ ∃ e, ∀ i, e + ∑ k, x k * ph i k ∈ B {i}}
      (fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => hL.2.1 _ (hx.1 k)) (by
        rintro x ⟨hx, e, he⟩
        have h1 : ‖e‖ ≤ 1 := by
          simpa using ultrametric_norm_sub_le₉ ((b1 i₀).2.1 _ (he i₀)) (hs1 x hx i₀)
        obtain ⟨h2, c, hc, h3⟩ := h.tf hp (fun k => ⟨x k, hx k⟩) e h1 fun i => .of (he i)
        choose y hy h4 using fun k => hL.div hd (hx k) (h2 k)
        obtain ⟨e', h5, h6⟩ := hd.div h3
        refine ⟨y, ⟨hy, e', fun i => (b1 i).2.2 _ (ultrametric_norm_add_le₁₀ h5 (hs1 y hy i)) ?_⟩,
          funext fun k => by rw [h4, Pi.smul_apply, nsmul_eq_mul]⟩
        convert sub_mem (he i) (hLB _ hc) using 1
        simp only [mul_add, ← h6, h4, Finset.mul_sum, mul_assoc]; ring) (fun k => a k) ⟨fun k => (a k).2, e, he⟩
    exact funext fun k => Subtype.ext (congrFun this k)
  · have hs : ∀ x : Fin g → Fin g → E, (∀ k l, x k l ∈ L) → ∀ i j, ‖∑ k, ∑ l, x k l * ph i k * (ph i l - ph j l)‖ ≤ 1 := fun x hx i j =>
      (ball o).sum_mem fun k _ => sum_mem fun l _ => mul_mem (mul_mem (hL' (hx k l)) (hp' i k)) (sub_mem (hp' i l) (hp' j l))
    have := approx0 (q := q) {x : Fin g → Fin g → E | (∀ k l, x k l ∈ L) ∧ (∀ k l, x l k = -x k l) ∧ ∃ v : κ → E, (∀ i, ‖v i‖ ≤ 1) ∧
        ∀ i j, v i - v j + ∑ k, ∑ l, x k l * ph i k * (ph i l - ph j l) ∈ B {i, j}}
      (fun x hx => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun l => hL.2.1 _ (hx.1 k l)) (by
        rintro x ⟨hx, h0, v, h1, hv⟩
        have h2 := h.i2 (of fun k l => ⟨x k l, hx k l⟩) v (Matrix.ext fun k l => Subtype.ext (h0 k l)) h1 fun i j => .of (hv i j)
        choose y hy h4 using fun k l => hL.div hd (hx k l) (h2 k l)
        have h5 : ∀ i j, ∑ k, ∑ l, x k l * ph i k * (ph i l - ph j l) = q * ∑ k, ∑ l, y k l * ph i k * (ph i l - ph j l) := fun i j => by
          simp only [h4, Finset.mul_sum, mul_assoc]
        obtain ⟨a, e, b, w, he, hb, hw, h6⟩ := st v h1 fun i j => (IsNearSubring.of (hv i j)).congr (by
          rw [sub_add_cancel_left, norm_neg, h5]; exact norm_prime_mul_lt_one (hs y hy i j))
        refine ⟨y, ⟨hy, fun k l => eq_of_natCast_mul_eq (q := q) (by rw [mul_neg, ← h4, ← h4, h0]), w, hw, fun i j =>
          (b2 i j).2.2 _ (ultrametric_norm_add_le₁₀ (ultrametric_norm_sub_le₉ (hw i) (hw j)) (hs y hy i j)) ?_⟩, funext fun k => funext fun l => by
            rw [h4, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul]⟩
        convert sub_mem (hv i j) (cob a e b hb i j) using 1
        rw [h5, h6 i, h6 j]; ring) (fun k l => N k l) ⟨fun k l => (N k l).2, fun k l => congrArg Subtype.val (congrFun (congrFun hN k) l),
          fun i => v i - v i₀, fun i => by simpa using ultrametric_norm_sub_le₉ ((b2 _ _).2.1 _ (hv i i₀)) (hs (fun k l => N k l) (fun k l => (N k l).2) i i₀),
          fun i j => by simpa using hv i j⟩
    exact Matrix.ext fun k l => Subtype.ext (congrFun (congrFun this k) l)

end MumfordTateTateForms.LG.LevelRing.M
