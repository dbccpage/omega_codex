import Gln.AnabelianGeometry.Foundations.FundamentalGroups.HondaTateConverse.HomologyForm

namespace PadicSections
namespace G

open Classical Polynomial

theorem lefschetzCondition_unique {Ga XX : Type} [Group Ga] [TopologicalSpace Ga] [IsTopologicalGroup Ga]
    [MulAction Ga XX] (p q : ℕ) (c : XX → Ga) (ph : Ga ≃ₜ* Ga) (Ph : Equiv.Perm XX)
    (N : Subgroup Ga) (g : Ga) (j : ℕ) (P P' : Polynomial ℤ)
    (h : LefschetzCondition p q c ph Ph N g j P) (h' : LefschetzCondition p q c ph Ph N g j P') : P = P' := by
  obtain ⟨l, hl1, hl2⟩ := Nat.exists_infinite_primes (p + 1)
  haveI : Fact l.Prime := ⟨hl2⟩
  have hlp : l ≠ p := by omega
  obtain ⟨hσ, h1, -⟩ := h
  obtain ⟨hσ', h1', -⟩ := h'
  obtain ⟨_, _, -, e, -⟩ := h1 l ‹_› hlp
  obtain ⟨_, _, -, e', -⟩ := h1' l ‹_› hlp
  have : P.map (Int.castRingHom ℤ_[l]) = P'.map (Int.castRingHom ℤ_[l]) := by
    rw [← e, ← e']
  exact Polynomial.map_injective _ (RingHom.injective_int _) this


theorem reverse_X_sub_C_complex (a : ℂ) (ha : a ≠ 0) : (X - C a).reverse = C (-a) * (X - C a⁻¹) := by
  have h1 : (X - C a).natDegree = 1 := natDegree_X_sub_C a
  ext n
  rw [coeff_reverse, h1]
  rcases n with _ | _ | n
  · rw [revAt_le (by norm_num)]; simp [ha]
  · rw [revAt_le (by norm_num)]; simp
  · rw [revAt_eq_self_of_lt (by omega)]; simp [coeff_X]

theorem reverse_prod_X_sub_C_complex (s : Multiset ℂ) (hs : ∀ a ∈ s, a ≠ 0) :
    ((s.map (fun a => X - C a)).prod).reverse =
      C ((s.map (fun a => -a)).prod) * (s.map (fun a => X - C a⁻¹)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, map_one, one_mul]; rw [← C_1, reverse_C]
  | cons b s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    rw [reverse_mul_of_domain, reverse_X_sub_C_complex b (hs b (Multiset.mem_cons_self _ _)),
      ih (fun a ha => hs a (Multiset.mem_cons_of_mem ha)), C_mul]
    ring

theorem roots_reverse_eq_map_inv (f : ℂ[X]) (hf : f.Monic) (h0 : f.coeff 0 ≠ 0) :
    f.reverse.roots = f.roots.map (·⁻¹) := by
  have hne : ∀ a ∈ f.roots, a ≠ 0 := by
    intro a ha h
    subst h
    rw [mem_roots hf.ne_zero, IsRoot, ← coeff_zero_eq_eval_zero] at ha
    exact h0 ha
  have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hf IsAlgClosed.card_roots_eq_natDegree
  have hc : (f.roots.map (fun a => -a)).prod ≠ 0 := by
    apply Multiset.prod_ne_zero
    intro h
    obtain ⟨a, ha, h⟩ := Multiset.mem_map.1 h
    exact hne a ha (neg_eq_zero.1 h)
  conv_lhs => rw [← e]
  rw [reverse_prod_X_sub_C_complex _ hne, roots_C_mul _ hc,
    show (f.roots.map fun a => X - C a⁻¹) = ((f.roots.map (·⁻¹)).map fun a => X - C a) by
      rw [Multiset.map_map]; rfl, roots_multiset_prod_X_sub_C]

theorem map_reverse_intCast_of_monic (P : ℤ[X]) (hP : P.Monic) : (P.reverse).map (Int.castRingHom ℂ) = (P.map (Int.castRingHom ℂ)).reverse := by
  rw [reverse, reverse, reflect_map, hP.natDegree_map]

theorem coeff_zero_ne_zero_and_roots_reverse (P : ℤ[X]) (hP : P.Monic) (Q : ℝ) (hQ : 0 < Q)
    (hr : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = Q) :
    (P.map (Int.castRingHom ℂ)).coeff 0 ≠ 0 ∧
    (P.reverse.map (Int.castRingHom ℂ)).roots = (P.map (Int.castRingHom ℂ)).roots.map (·⁻¹) := by
  have hm : (P.map (Int.castRingHom ℂ)).Monic := hP.map _
  have h0 : (P.map (Int.castRingHom ℂ)).coeff 0 ≠ 0 := by
    intro h
    have : (0 : ℂ) ∈ (P.map (Int.castRingHom ℂ)).roots := by
      rw [mem_roots hm.ne_zero, IsRoot, ← coeff_zero_eq_eval_zero]; exact h
    have := hr 0 this
    simp at this; linarith
  exact ⟨h0, by rw [map_reverse_intCast_of_monic P hP, roots_reverse_eq_map_inv _ hm h0]⟩

theorem norm_root_reverse_eq_rpow (P : ℤ[X]) (hP : P.Monic) (Q : ℕ) (hQ : 0 < Q)
    (hr : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = (Q : ℝ)) :
    ∀ r ∈ (P.reverse.map (Int.castRingHom ℂ)).roots, ‖r‖ = (Q : ℝ) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨-, e⟩ := coeff_zero_ne_zero_and_roots_reverse P hP Q (by exact_mod_cast hQ) hr
  intro r hr'
  rw [e] at hr'
  obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hr'
  have h := hr α hα
  have hn : ‖α‖ = Real.sqrt Q := by
    rw [← h, Real.sqrt_sq (norm_nonneg _)]
  rw [norm_inv, hn, Real.sqrt_eq_rpow, Real.rpow_neg (Nat.cast_nonneg _)]

theorem coeff_zero_eq_pow_of_norm_sq_roots (P : ℤ[X]) (hP : P.Monic) (g Q n : ℕ) (hd : P.natDegree = 2 * g) (hQ : 2 ≤ Q)
    (hr : ∀ α ∈ (P.map (Int.castRingHom ℂ)).roots, ‖α‖ ^ 2 = (Q : ℝ)) (hn : 0 < n)
    (hc : (((P.map (Int.castRingHom ℂ)).roots.map (fun α => 1 - α)).prod : ℂ) = (n : ℂ)) :
    P.coeff 0 = (Q : ℤ) ^ g := by
  set f := P.map (Int.castRingHom ℂ) with hf
  have hm : f.Monic := hP.map _
  have e := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm IsAlgClosed.card_roots_eq_natDegree
  have hdeg : f.roots.card = 2 * g := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hf, hP.natDegree_map, hd]
  have ev : ∀ z : ℂ, f.eval z = (f.roots.map (fun a => z - a)).prod := by
    intro z
    conv_lhs => rw [← e]
    rw [eval_multiset_prod, Multiset.map_map]
    congr 1; apply Multiset.map_congr rfl; intro a _; simp
  have c0 : ((P.coeff 0 : ℤ) : ℂ) = f.eval 0 := by
    rw [← coeff_zero_eq_eval_zero, hf, coeff_map]; simp
  have hsq : (P.coeff 0) ^ 2 = ((Q : ℤ) ^ g) ^ 2 := by
    have h1 : Complex.normSq (f.eval 0) = (Q : ℝ) ^ (2 * g) := by
      rw [ev, map_multiset_prod, Multiset.map_map]
      rw [show (f.roots.map (⇑Complex.normSq ∘ fun a => (0 : ℂ) - a)) = f.roots.map (fun _ => (Q : ℝ)) by
        apply Multiset.map_congr rfl; intro a ha
        simp only [Function.comp, zero_sub, Complex.normSq_eq_norm_sq, norm_neg]
        exact hr a ha]
      rw [Multiset.map_const', Multiset.prod_replicate, hdeg]
    rw [← c0, Complex.normSq_intCast] at h1
    have : ((P.coeff 0 : ℤ) : ℝ) ^ 2 = (((Q : ℤ) ^ g) ^ 2 : ℤ) := by
      push_cast; rw [sq, h1]; ring
    exact_mod_cast this
  have hQc : f.eval (Q : ℂ) = f.eval 0 * (n : ℂ) := by
    have hconj : (f.roots.map (fun a => 1 - (starRingEnd ℂ) a)).prod = (n : ℂ) := by
      have := congrArg (starRingEnd ℂ) hc
      rw [map_multiset_prod, Multiset.map_map, Complex.conj_natCast] at this
      rw [← this]; congr 1; apply Multiset.map_congr rfl; intro a _; simp
    rw [ev, ev, ← hconj, ← Multiset.prod_map_mul]
    congr 1; apply Multiset.map_congr rfl; intro a ha
    have h2 : a * (starRingEnd ℂ) a = (Q : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hr a ha]; simp
    linear_combination (-1 : ℂ) * h2
  have hPQ : P.eval (Q : ℤ) = P.coeff 0 * n := by
    have : ((P.eval (Q : ℤ) : ℤ) : ℂ) = ((P.coeff 0 * n : ℤ) : ℂ) := by
      rw [Int.cast_mul, c0, Int.cast_natCast, ← hQc, hf, eval_map,
        show ((Q : ℂ)) = (Int.castRingHom ℂ) (Q : ℤ) by simp, eval₂_at_apply]
      rfl
    exact_mod_cast this
  have hpos : 0 < P.eval (Q : ℤ) := by
    by_contra hle
    push Not at hle
    set h := P.map (Int.castRingHom ℝ) with hh
    have hhm : h.Monic := hP.map _
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | h0
    · have : P = 1 := eq_one_of_monic_natDegree_zero hP h0
      rw [this] at hle; simp at hle
    have hdeg' : 0 < h.degree := by
      rw [degree_eq_natDegree hhm.ne_zero, hh, hP.natDegree_map]; exact_mod_cast h0
    have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := h) hdeg'
      (by rw [hhm.leadingCoeff]; norm_num)
    obtain ⟨M, hM1, hM2⟩ :=
      ((ht.eventually (Filter.eventually_gt_atTop 0)).and (Filter.eventually_ge_atTop (Q : ℝ))).exists
    have hevQ : h.eval (Q : ℝ) ≤ 0 := by
      have : h.eval (Q : ℝ) = ((P.eval (Q : ℤ) : ℤ) : ℝ) := by
        rw [hh, eval_map, show ((Q : ℝ)) = (Int.castRingHom ℝ) (Q : ℤ) by simp, eval₂_at_apply]; rfl
      rw [this]; exact_mod_cast hle
    obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc hM2 h.continuous.continuousOn ⟨hevQ, hM1.le⟩
    have hfh : f = h.map Complex.ofRealHom := by
      rw [hf, hh, map_map]; congr 1
    have hxr : (x : ℂ) ∈ f.roots := by
      rw [mem_roots hm.ne_zero, IsRoot, hfh, eval_map,
        show ((x : ℂ)) = Complex.ofRealHom x from rfl, eval₂_at_apply]; simp [show eval x h = 0 from hx0]
    have h4 := hr _ hxr
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at h4
    have hQ2 : (2 : ℝ) ≤ Q := by exact_mod_cast hQ
    nlinarith [hx.1]
  have hc0 : 0 < P.coeff 0 := by
    rw [hPQ] at hpos
    by_contra hc'
    push Not at hc'
    have : (0 : ℤ) < n := by exact_mod_cast hn
    nlinarith
  have h3 : (P.coeff 0 - (Q : ℤ) ^ g) * (P.coeff 0 + (Q : ℤ) ^ g) = 0 := by
    linear_combination hsq
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · have : (0 : ℤ) < (Q : ℤ) ^ g := by positivity
    linarith

theorem charpoly_eq_map_padicInt_of_zmod {l : ℕ} [Fact l.Prime] {X : Type} [AddCommGroup X] [Module ℤ_[l] X] [Module.Free ℤ_[l] X]
    [Module.Finite ℤ_[l] X] (F : X →ₗ[ℤ_[l]] X) (P : ℤ[X]) (n : ℕ)
    (h : ∀ c : ℕ, 1 ≤ c → ∃ (b : Module.Basis (Fin n) ℤ_[l] X) (M : Matrix (Fin n) (Fin n) ℤ),
      ((∀ i i', PadicInt.toZModPow c (LinearMap.toMatrix b b F i i') = (M i i' : ZMod (l ^ c))) ∨
       (∀ i i', PadicInt.toZModPow c (LinearMap.toMatrix b b F i i') = (M i' i : ZMod (l ^ c)))) ∧
      (M.map (Int.cast : ℤ → ZMod (l ^ c))).charpoly = P.map (Int.castRingHom (ZMod (l ^ c)))) :
    F.charpoly = P.map (Int.castRingHom ℤ_[l]) := by
  ext i
  apply PadicInt.ext_of_toZModPow.mp
  intro c
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc
    have : Subsingleton (ZMod (l ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  obtain ⟨b, M, hM, hch⟩ := h c hc
  have key : (LinearMap.toMatrix b b F).charpoly.map (PadicInt.toZModPow c) =
      P.map (Int.castRingHom (ZMod (l ^ c))) := by
    rw [← Matrix.charpoly_map, ← hch]
    rcases hM with hM | hM
    · congr 1; ext i i'; simp [hM]
    · rw [← Matrix.charpoly_transpose]
      congr 1; ext i i'; simp [hM]
  rw [LinearMap.charpoly_toMatrix] at key
  have := congrArg (fun p => Polynomial.coeff p i) key
  simp only [coeff_map] at this
  rw [this, coeff_map]
  simp

end G
end PadicSections
