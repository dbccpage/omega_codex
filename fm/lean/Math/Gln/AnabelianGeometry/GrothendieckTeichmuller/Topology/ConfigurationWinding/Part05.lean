import Gln.AnabelianGeometry.GrothendieckTeichmuller.Topology.ConfigurationWinding.Defs

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory
namespace LaminarSeparatedConfiguration

theorem up {X : Type} [Fintype X] (rk : X → ℕ) (R : ℝ) (hR : 1 ≤ R) (s : X → ℝ)
    (hs : ∀ x, |s x| ≤ 1) (n : ℕ) (h : ∀ x, s x ≠ 0 → rk x < n) :
    R * |∑ x, s x * R ^ rk x| ≤ Fintype.card X * R ^ n := by
  have h0 : 0 ≤ R := by linarith
  calc R * |∑ x, s x * R ^ rk x| ≤ R * ∑ x, |s x * R ^ rk x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) h0
    _ = ∑ x, R * |s x * R ^ rk x| := Finset.mul_sum _ _ _
    _ ≤ ∑ _x : X, R ^ n := by
        refine Finset.sum_le_sum fun x _ => ?_
        by_cases hx : s x = 0
        · simp [hx, pow_nonneg h0]
        · have h1 : R ^ (rk x + 1) ≤ R ^ n := pow_le_pow_right₀ hR (h x hx)
          have h2 : 0 ≤ R ^ (rk x + 1) := pow_nonneg h0 _
          rw [abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
          have h3 := mul_le_mul_of_nonneg_right (hs x) h2
          rw [pow_succ] at h1 h3
          nlinarith
    _ = _ := by simp

theorem low {X : Type} [Fintype X] (rk : X → ℕ) (hrk : Function.Injective rk) (R : ℝ) (hR : 1 ≤ R)
    (hN : (Fintype.card X : ℝ) ≤ R) (s : X → ℝ)
    (hs : ∀ x, s x = 0 ∨ |s x| = 1) (a : X) (h : s a ≠ 0) :
    (R - Fintype.card X) * R ^ rk a ≤ R * |∑ x, s x * R ^ rk x| := by
  classical
  have h0 : 0 ≤ R := by linarith
  obtain ⟨m, hm, hmax⟩ := Set.exists_max_image {x | s x ≠ 0} rk (Set.toFinite _) ⟨a, h⟩
  have hu := up rk R hR (fun x => if x = m then 0 else s x) (fun x => by
    by_cases hx : x = m
    · simp [hx]
    · rcases hs x with e | e <;> simp [hx, e]) (rk m) (fun x hx => by
    by_cases e : x = m
    · simp [e] at hx
    · simp only [e, if_false] at hx
      exact lt_of_le_of_ne (hmax x hx) fun e' => e (hrk e'))
  have e : s m * R ^ rk m = ∑ x, s x * R ^ rk x - ∑ x, (if x = m then 0 else s x) * R ^ rk x := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  have e2 : |s m * R ^ rk m| = R ^ rk m := by
    rw [abs_mul, (hs m).resolve_left hm, one_mul, abs_of_nonneg (pow_nonneg h0 _)]
  have e3 := abs_sub (∑ x, s x * R ^ rk x) (∑ x, (if x = m then 0 else s x) * R ^ rk x)
  rw [← e, e2] at e3
  have e4 := mul_le_mul_of_nonneg_left e3 h0
  have e5 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (hmax a h)) (sub_nonneg.2 hN)
  nlinarith

theorem rank (I : Type) [Finite I] : ∃ rk : Set I → ℕ, Function.Injective rk ∧
    ∀ A B, B ⊂ A → rk B < rk A := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Set I)
  refine ⟨fun A => (e A).1 + n * A.ncard, fun A B h => ?_, fun A B h => ?_⟩
  · have := congrArg (· % n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e _).2] at this
    exact e.injective (Fin.ext this)
  · have h1 : B.ncard + 1 ≤ A.ncard := Set.ncard_lt_ncard h
    have h2 := Nat.mul_le_mul_left n h1
    have h3 := (e B).2
    rw [Nat.mul_add] at h2
    show (e B).1 + n * B.ncard < (e A).1 + n * A.ncard
    omega

theorem exists_conf_separating_laminar (I : Type) [Finite I] (L : List (Set I)) (hL : Lam L) (K : ℝ) (hK : 1 ≤ K) :
    ∃ b : PlaneConfiguration I, ∀ A ∈ L, ∃ r : ℝ, ∀ i ∈ A, (∀ j ∈ A, K * ‖b.1 i - b.1 j‖ < r) ∧
      ∀ k ∉ A, r < ‖b.1 i - b.1 k‖ := by
  classical
  obtain ⟨rk, hinj, hmono⟩ := rank I
  letI : Fintype (Set I) := Fintype.ofFinite _
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = Fintype.card (Set I) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = K * N + N + 1 := ⟨_, rfl⟩
  have hKN : 0 ≤ K * N := mul_nonneg (by linarith) hN0
  have hR1 : 1 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  let c : I → Set I → ℝ := fun i B => if (B ∈ L ∨ ∃ x, B = {x}) ∧ i ∈ B then 1 else 0
  let f : I → ℝ := fun i => ∑ B, c i B * R ^ rk B
  have hf : ∀ i j, f i - f j = ∑ B, (c i B - c j B) * R ^ rk B := fun i j => by
    simp only [f, ← Finset.sum_sub_distrib, sub_mul]
  have hc : ∀ i j B, c i B - c j B = 0 ∨ |c i B - c j B| = 1 := fun i j B => by
    simp only [c]; split_ifs <;> simp
  have hlow : ∀ A, (A ∈ L ∨ ∃ x, A = {x}) → ∀ i ∈ A, ∀ k ∉ A,
      (K * N + 1) * R ^ rk A ≤ R * |f i - f k| := fun A hA i hi k hk => by
    have := low rk hinj R hR1 (by linarith) (fun B => c i B - c k B) (hc i k) A (by
      simp only [c]; rw [if_pos ⟨hA, hi⟩, if_neg fun h => hk h.2]; norm_num)
    rw [hf]
    convert this using 2
    linarith
  have hfi : Function.Injective fun i => (f i : ℂ) := fun i k h => by
    by_contra hne
    have h1 : f i = f k := Complex.ofReal_injective h
    have := hlow {i} (Or.inr ⟨i, rfl⟩) i rfl k (fun e => hne (Eq.symm e))
    rw [h1, sub_self, abs_zero, mul_zero] at this
    have : 0 < (K * N + 1) * R ^ rk {i} := by positivity
    linarith
  have hn : ∀ i j, ‖(f i : ℂ) - (f j : ℂ)‖ = |f i - f j| := fun i j => by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨⟨_, hfi⟩, fun A hA => ⟨(K * N + 1 / 2) * R ^ rk A / R, fun i hi => ⟨fun j hj => ?_,
    fun k hk => ?_⟩⟩⟩
  · have key : ∀ i ∈ A, ∀ j ∈ A, ∀ B, (B ∈ L ∨ ∃ x, B = {x}) → i ∈ B → j ∉ B → B ⊂ A := by
      intro i hi j hj B hB hiB hjB
      refine ⟨?_, fun h => hjB (h hj)⟩
      rcases hB with hB | ⟨x, rfl⟩
      · rcases hL A hA B hB with h | h | h
        · exact (hjB (h hj)).elim
        · exact h
        · exact (Set.disjoint_left.1 h hi hiB).elim
      · obtain rfl : i = x := hiB
        exact Set.singleton_subset_iff.2 hi
    have := up rk R hR1 (fun B => c i B - c j B) (fun B => by
      rcases hc i j B with e | e <;> simp [e]) (rk A) (fun B hB => by
        apply hmono
        simp only [c] at hB
        split_ifs at hB with h1 h2 h2
        · simp at hB
        · exact key i hi j hj B h1.1 h1.2 fun h => h2 ⟨h1.1, h⟩
        · exact key j hj i hi B h2.1 h2.2 fun h => h1 ⟨h2.1, h⟩
        · simp at hB)
    rw [← hf, ← hN] at this
    show K * ‖(f i : ℂ) - (f j : ℂ)‖ < _
    rw [hn, lt_div_iff₀ hR0]
    have h1 := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ K)
    have h2 : 0 < R ^ rk A := by positivity
    nlinarith
  · show _ < ‖(f i : ℂ) - (f k : ℂ)‖
    rw [hn, div_lt_iff₀ hR0]
    have h1 := hlow A (Or.inl hA) i hi k hk
    have h2 : 0 < R ^ rk A := by positivity
    nlinarith

end LaminarSeparatedConfiguration

theorem LaminarSeparatedConfiguration.main (cn : ConfigurationFact) (tc : T.ClusterTurnsExistAndConjugate) (tp : ModuliFrameLemmas.TurnTransport) (fr : ModuliFrameLemmas.FrameProperties₂) (sep : ModuliFrameLemmas.SeparatedClustersFrame) : ModuliFrameLemmas.TorusReordering := by
  intro I _ a o'
  constructor
  · rintro o L g ⟨hg, hL, ho⟩ ho'
    obtain ⟨κ, hκ⟩ := sep I
    obtain ⟨b, hb⟩ := LaminarSeparatedConfiguration.exists_conf_separating_laminar I L hL (max κ 1) (le_max_right _ _)
    have hs : ∀ A ∈ L, ∀ i ∈ A, ∀ j ∈ A, ∀ k ∉ A, κ * ‖b.1 i - b.1 j‖ < ‖b.1 i - b.1 k‖ := by
      intro A hA i hi j hj k hk
      obtain ⟨r, hr⟩ := hb A hA
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        (((hr i hi).1 j hj).trans ((hr i hi).2 k hk))
    have ht : ∀ A ∈ L, ∃ γ : Path b b, Turn A γ := by
      intro A hA
      have : ∃ (z : ℂ) (r : ℝ), (∀ i ∈ A, ‖b.1 i - z‖ < r) ∧ (∀ i ∉ A, r < ‖b.1 i - z‖) := by
        rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
        · exact ⟨0, -1, fun _ h => h.elim, fun _ _ => lt_of_lt_of_le (by norm_num) (norm_nonneg _)⟩
        · obtain ⟨r, hr⟩ := hb A hA
          refine ⟨b.1 i, r, fun j hj => ?_, fun k hk => ?_⟩
          · exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
              ((hr j hj).1 i hi)
          · rw [norm_sub_rev]; exact (hr i hi).2 k hk
      obtain ⟨z, r, h1, h2⟩ := this
      obtain ⟨γ, hγ⟩ := (tc I A).1 b z r h1 h2
      exact ⟨γ, z, r, h1, h2, hγ⟩
    obtain ⟨h, hh, e, -⟩ := hκ o L b hL ho hs
    obtain ⟨h', hh', e', -⟩ := hκ o' L b hL ho' hs
    obtain ⟨q, hq, eq⟩ := ((fr I o (mk b)).2.2 h hh).2.2.2.1 o a g (fun _ _ => Iff.rfl) hg
    refine ⟨_, ((fr I o' (mk b)).2.2 h' hh').2.2.1 a q hq, fun A hA => ?_⟩
    obtain ⟨γ, hγ⟩ := ht A hA
    show q * h' A * q⁻¹ = g A
    rw [eq A (ho A hA), e A hA γ hγ, e' A hA γ hγ]
  · rintro A t ⟨b, γ, hγ, s, hs, rfl⟩ hA
    obtain ⟨g, hg⟩ := (fr I o' a).1
    obtain ⟨δ, hδ⟩ := ((fr I o' a).2.1 A).1 hA
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := (tc I A).2 _ _ δ γ hδ hγ
    have hu' : profinitePathMap mk (cls u) * profinitePathMap mk (cls δ) = profinitePathMap mk (cls γ) * profinitePathMap mk (cls u) := by
      rw [← map_mul, ← map_mul, cls, cls, cls, ← map_mul, ← map_mul, hu]
    obtain ⟨p, hp, e⟩ := id hg
    refine ⟨_, ((fr I o' a).2.2 g hg).2.2.1 a (s * (profinitePathMap mk (cls u) * p⁻¹))
      (P.mul hs (P.mul (P.map mk (cls_mem u)) (P.inv hp))), ?_⟩
    show _ * g A * _ = _
    rw [e A δ hδ, ← mul_inv_eq_iff_eq_mul.2 hu']
    group

end PadicSections.GrothendieckTeichmullerTheory
