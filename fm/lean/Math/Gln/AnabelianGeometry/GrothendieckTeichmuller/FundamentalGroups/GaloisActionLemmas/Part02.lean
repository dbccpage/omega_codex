import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.GaloisActionLemmas.Part05

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
open Polynomial
namespace EquivariantTuples

theorem exists_collision_set {K : Type} [Field K] (A : Set K[X]) (hA : A.Finite) (hd : ∀ f ∈ A, f.natDegree ≤ 1) :
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K),
      ∀ (J : Type) (h : J → K[X]), Function.Injective h → (∀ j, h j ∈ A) → Col S h := by
  let R : Set K := {0, 1} ∪ ⋃ f ∈ A, ⋃ g ∈ A, {r | r ∈ (f - g).roots}
  have hR : R.Finite := (Set.toFinite _).union
    (hA.biUnion fun f _ => hA.biUnion fun g _ => Multiset.finite_toSet _)
  refine ⟨R, hR, ⟨⟨0, Or.inl (by simp)⟩, ⟨1, Or.inl (by simp)⟩,
    fun h => zero_ne_one (congrArg Subtype.val h)⟩, .subtype _, ?_⟩
  intro J h hi hm j k hjk
  have hne : h j ≠ h k := hi.ne hjk
  refine ⟨hne, Splits.of_natDegree_le_one ((natDegree_sub_le _ _).trans (max_le (hd _ (hm j)) (hd _ (hm k)))), ?_⟩
  intro r hr
  refine ⟨⟨r, Or.inr ?_⟩, rfl⟩
  simp only [Set.mem_iUnion]
  exact ⟨_, hm j, _, hm k, (mem_roots (sub_ne_zero.2 hne)).2 hr⟩

theorem exists_isRoot_map_eq_of_natDegree_le_one {K : Type} [Field K] (ρ : K →+* ℂ) (g : K[X]) (hd : g.natDegree ≤ 1) (h0 : g ≠ 0)
    (z : ℂ) (hz : g.eval₂ ρ z = 0) : ∃ r, g.IsRoot r ∧ ρ r = z := by
  obtain ⟨a, b, rfl⟩ : ∃ a b, g = C a * X + C b := ⟨_, _, eq_X_add_C_of_natDegree_le_one hd⟩
  simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X] at hz
  have ha : a ≠ 0 := by
    rintro rfl
    have : b = 0 := by simpa using hz
    subst this
    simp at h0
  have ha' : ρ a ≠ 0 := by simpa using ha
  refine ⟨-b / a, ?_, ?_⟩
  · simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_X]
    field_simp
    ring
  · rw [map_div₀, map_neg, div_eq_iff ha']
    linear_combination -hz

theorem injective_option_elim_val {K : Type} [Field K] (T : Set K[X]) (w : K[X]) (hw : w ∉ T) :
    Function.Injective (fun o : Option T => o.elim w Subtype.val) := by
  rintro (_ | i) (_ | k) h
  · rfl
  · exact (hw (by rw [show w = k.1 from h]; exact k.2)).elim
  · exact (hw (by rw [← show i.1 = w from h]; exact i.2)).elim
  · exact congrArg some (Subtype.ext h)

theorem exists_col_isEquivariantTuple_C_mul_add (hb : Base) (kit : EquivarianceFacts) (B : Fam) (K : Type) [Field K] (ι σ : K →+* ℂ) (E : Fam)
    (hP : Pre ι σ E B) (V W : Set K[X]) (hV : EquivariantOnPolynomialClass ι σ E V) (hW : EquivariantOnPolynomialClass ι σ E W)
    (hd : ∀ f ∈ V, f.natDegree ≤ 1) (hc : ∀ b, C b ∈ V) (w : K[X]) (hwV : w ∈ V) (hwc : ∀ b, w ≠ C b)
    (J : Type) [Finite J] (c : J → K) (e : J → K[X])
    (hi : Function.Injective fun j => C (c j) * w + e j)
    (he : ∀ j b, C b + e j ∈ V) (hf : ∀ j u, C (c j) * X + C ((e j).eval u) ∈ W)
    (hm : ∀ j k, c j ≠ c k → C (c j - c k)⁻¹ * (e k - e j) ∈ V) :
    ∃ (I : Type) (_ : Finite I) (_ : Nontrivial I) (S : I ↪ K),
      Col S (fun j => C (c j) * w + e j) ∧ IsEquivariantTuple ι σ E S (fun j => C (c j) * w + e j) := by
  have : CharZero K := ι.charZero
  let T : Set K[X] := {C 0, C 1} ∪
    Set.range fun p : {p : J × J // c p.1 ≠ c p.2} => C (c p.1.1 - c p.1.2)⁻¹ * (e p.1.2 - e p.1.1)
  have hT : T.Finite := (Set.toFinite _).union (Set.finite_range _)
  have hTV : T ⊆ V := by
    rintro f ((rfl | rfl) | ⟨p, rfl⟩)
    exacts [hc _, hc _, hm _ _ p.2]
  have hwT : w ∉ T := by
    rintro ((h | h) | ⟨p, h⟩)
    · exact hwc _ h
    · exact hwc _ h
    · have h1 : (C (c p.1.1 - c p.1.2) : K[X]) * C (c p.1.1 - c p.1.2)⁻¹ = 1 := by
        rw [← C_mul, mul_inv_cancel₀ (sub_ne_zero.2 p.2), C_1]
      refine p.2 (congrArg c (hi ?_))
      simp only at h ⊢
      rw [C_sub] at h1
      linear_combination (e p.1.2 - e p.1.1) * h1 - (C (c p.1.1) - C (c p.1.2)) * h
  obtain ⟨κ, hκ⟩ : ∃ κ : K, C κ ∉ T := (hT.preimage C_injective.injOn).exists_notMem
  have hdh : ∀ j, (C (c j) * w + e j).natDegree ≤ 1 := fun j =>
    (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (hd _ hwV))
      (by simpa using hd _ (he j 0)))
  obtain ⟨I, _, _, S, hS⟩ := exists_collision_set (({w, C κ} ∪ T) ∪ Set.range fun j => C (c j) * w + e j)
    (((Set.toFinite _).union hT).union (Set.finite_range _)) (by
      rintro f (((rfl | rfl) | h) | ⟨j, rfl⟩)
      exacts [hd _ hwV, hd _ (hc _), hd _ (hTV h), hdh j])
  have hcol := hS J _ hi fun j => Or.inr ⟨j, rfl⟩
  refine ⟨I, inferInstance, inferInstance, S, hcol, ?_⟩
  have : Finite T := hT
  have : Nontrivial T := ⟨⟨C 0, Or.inl (Or.inl rfl)⟩, ⟨C 1, Or.inl (Or.inr rfl)⟩, by simp⟩
  have key := kit.gp hb kit.rp kit.pa kit.sq B K ι σ E hP I T J S Subtype.val w (C κ)
    (fun j => C (C (c j)) * X + C (e j))
    (hS _ _ (injective_option_elim_val T w hwT) (by
      rintro (_ | t)
      exacts [Or.inl (Or.inl (Or.inl rfl)), Or.inl (Or.inr t.2)]))
    (hS _ _ (injective_option_elim_val T _ hκ) (by
      rintro (_ | t)
      exacts [Or.inl (Or.inl (Or.inr rfl)), Or.inl (Or.inr t.2)]))
    (by
      intro ρ _ z p hz hp j k hjk
      simp only [evalEval, Polynomial.map_add, Polynomial.map_mul, map_C, map_X, coe_mapRingHom,
        eval_add, eval_mul, eval_C, eval_X, eval_map] at hjk
      by_contra hne
      by_cases hck : c j = c k
      · obtain ⟨h1, -, h3⟩ := hcol j k hne
        obtain ⟨r, hr, rfl⟩ := exists_isRoot_map_eq_of_natDegree_le_one ρ _ ((natDegree_sub_le _ _).trans (max_le (hdh j) (hdh k)))
          (sub_ne_zero.2 h1) z (by
            simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C]
            rw [hck] at hjk ⊢
            linear_combination hjk)
        obtain ⟨i, rfl⟩ := h3 r hr
        exact hz ⟨i, rfl⟩
      · refine hp ⟨_, Or.inr ⟨⟨(j, k), hck⟩, rfl⟩⟩ ?_
        have h0 : ρ (c j) - ρ (c k) ≠ 0 := sub_ne_zero.2 (ρ.injective.ne hck)
        simp only [eval₂_sub, eval₂_mul, eval₂_C, map_inv₀, map_sub]
        rw [eq_inv_mul_iff_mul_eq₀ h0]
        linear_combination hjk)
    (hV I _ S _ (by
      rintro (_ | t)
      exacts [hwV, hTV t.2]))
    (hV I _ S _ (by
      rintro (_ | t)
      exacts [hc _, hTV t.2]))
    (hV I _ S _ (fun j => by simpa using he j (c j * κ)))
    (fun u F _ _ => hW T _ F _ (fun j => by simpa using hf j u))
  simpa using key

theorem fundamentalGroupAction_second_holds : E1 := by
  intro hb kit B F K _ _ _ ι σ E hP α n hn hs hW hV J _ h hh hi
  have hα : α ≠ 0 := by
    rintro rfl
    rw [minpoly.zero, natDegree_X] at hn
    omega
  have H : ∀ j, ∃ (c : K) (e : K[X]), h j = C c * (C (α ^ n) * X) + e ∧ ((c = α ∧ e = 0) ∨
      ∃ (x : F) (q : F[X]) (b : K), c = algebraMap F K x ∧ ((X - C x) * q).natDegree ≤ n ∧
        q.natDegree ≤ n ∧ e = C (aeval α ((X - C x) * q)) * X + C b) := by
    intro j
    rcases hh j with h1 | ⟨a, b, ha, h1⟩
    · exact ⟨α, 0, by rw [h1, pow_succ', C_mul]; ring, Or.inl ⟨rfl, rfl⟩⟩
    · have hdeg : (X ^ (n + 1) - a : F[X]).natDegree = n + 1 := by
        rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega), natDegree_X_pow]
      obtain ⟨x, hx⟩ := (hs _ hdeg.le).exists_eval_eq_zero
        (degree_ne_of_natDegree_ne (n := 0) (by omega))
      have hr : (a - C x * X ^ n).IsRoot x := by
        simp only [IsRoot.def, eval_sub, eval_mul, eval_C, eval_pow, eval_X] at hx ⊢
        linear_combination -hx
      have hd : (a - C x * X ^ n).natDegree ≤ n :=
        (natDegree_sub_le _ _).trans (max_le ha (natDegree_C_mul_X_pow_le _ _))
      have hq := mul_divByMonic_eq_iff_isRoot.2 hr
      refine ⟨_, _, ?_, Or.inr ⟨x, (a - C x * X ^ n) /ₘ (X - C x), b, rfl, by rwa [hq], ?_, rfl⟩⟩
      · rw [hq, h1]
        simp only [map_sub, map_mul, aeval_C, map_pow, aeval_X]
        ring
      · rw [natDegree_divByMonic _ (monic_X_sub_C x)]
        omega
  choose c e hce hk using H
  have hfun : h = fun j => C (c j) * (C (α ^ n) * X) + e j := funext hce
  rw [hfun] at hi ⊢
  refine exists_col_isEquivariantTuple_C_mul_add hb kit B K ι σ E hP _ _ hV hW ?_ ?_ _ ?_ ?_ J c e hi ?_ ?_ ?_
  · rintro f ⟨a, b, -, rfl⟩
    exact natDegree_linear_le
  · exact fun b => ⟨0, b, by simp, by simp⟩
  · exact ⟨X ^ n, 0, by simp, by simp⟩
  · intro b hb'
    have := congrArg (fun f => coeff f 1) hb'
    simp only [coeff_C_mul, coeff_X_one, mul_one, coeff_C_succ] at this
    exact pow_ne_zero n hα this
  · intro j b
    rcases hk j with ⟨-, h1⟩ | ⟨x, q, b', -, h1, -, h2⟩
    · exact ⟨0, b, by simp, by simp [h1]⟩
    · exact ⟨_, b + b', h1, by rw [h2, C_add]; ring⟩
  · intro j u
    rcases hk j with ⟨h0, h1⟩ | ⟨x, q, b', h0, -⟩
    · exact Or.inl (by simp [h0, h1])
    · exact Or.inr ⟨x, _, by rw [h0]⟩
  · intro j k hjk
    have h0 := sub_ne_zero.2 hjk
    rcases hk j with ⟨a1, a2⟩ | ⟨x, q, b, a1, a2, a3, a4⟩ <;>
      rcases hk k with ⟨b1, b2⟩ | ⟨y, r, d, b1, b2, b3, b4⟩
    · exact (hjk (a1.trans b1.symm)).elim
    · refine ⟨r, (c j - c k)⁻¹ * d, b3, ?_⟩
      have : (c j - c k)⁻¹ * aeval α ((X - C y) * r) = aeval α r := by
        rw [map_mul, map_sub, aeval_X, aeval_C, ← b1, inv_mul_eq_iff_eq_mul₀ h0, a1]
      rw [a2, b4, ← this, C_mul, C_mul]
      ring
    · refine ⟨q, -((c j - c k)⁻¹ * b), a3, ?_⟩
      have : (c j - c k)⁻¹ * -aeval α ((X - C x) * q) = aeval α q := by
        rw [map_mul, map_sub, aeval_X, aeval_C, ← a1, inv_mul_eq_iff_eq_mul₀ h0, b1]
        ring
      rw [b2, a4, ← this, C_mul, C_neg, C_neg, C_mul]
      ring
    · refine ⟨C (x - y)⁻¹ * ((X - C y) * r - (X - C x) * q), (c j - c k)⁻¹ * (d - b),
        (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le b2 a2)), ?_⟩
      rw [a4, b4, map_mul (aeval α) (C _), aeval_C, map_inv₀ (algebraMap F K), map_sub (algebraMap F K), ← a1, ← b1,
        map_sub (aeval (R := F) α) ((X - C y) * r), C_mul, C_mul, C_sub, C_sub]
      ring

end EquivariantTuples
end PadicSections.GrothendieckTeichmullerTheory
