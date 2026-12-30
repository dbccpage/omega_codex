import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionSeven.Part07

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Function
open scoped Classical
section E
variable {H : Type} [AddCommGroup H] {I ι : Type} [Fintype I] [Fintype ι]
theorem sum_zsmul_sum_comm (J : I → H) (Js : I → ι → H) (h : ∀ t, J t = ∑ j, Js t j) (n : I → ℤ) : ∑ t, n t • J t = ∑ j, ∑ t, n t • Js t j := by
  simp_rw [h, Finset.smul_sum]
  exact Finset.sum_comm
theorem eq_single_term_of_sum_of_others_eq_zero (J : I → H) (Js : I → ι → H) (h : ∀ t, J t = ∑ j, Js t j) (t : I) (j : ι) (h0 : ∀ j' ≠ j, Js t j' = 0) : J t = Js t j := by
  rw [h, Finset.sum_eq_single j (fun j' _ hj => h0 j' hj) (by simp)]
theorem sum_zsmul_pi_single [DecidableEq ι] (N : ℤ) (i : ι) (x : H) : ∑ j, N • (Pi.single i x : ι → H) j = N • x := by
  rw [← Finset.smul_sum, Finset.sum_pi_single']
  simp
end E
section F
variable {K Z A : Type} [Field K] [AddCommGroup Z] [Module K Z] [AddCommGroup A]
theorem quaternion_relations_of_injective (β : Z →+ ℕ → A) (hβ : Injective β) (I : Fin 2 → Module.End K Z) (I' : Fin 2 → AddMonoid.End A) (h : ∀ s z n, β (I s z) n = I' s (β z n)) (m n : ℤ)
    (h0 : I' 0 * I' 0 = m) (h1 : I' 1 * I' 1 = n) (h01 : I' 0 * I' 1 = -(I' 1 * I' 0)) : I 0 * I 0 = m • 1 ∧ I 1 * I 1 = n • 1 ∧ I 0 * I 1 = -(I 1 * I 0) := by
  have bz : ∀ (q : ℤ) z k, β (q • z) k = q • β z k := fun q z k => by rw [map_zsmul]; rfl
  refine ⟨LinearMap.ext fun z => hβ (funext fun k => ?_), LinearMap.ext fun z => hβ (funext fun k => ?_), LinearMap.ext fun z => hβ (funext fun k => ?_)⟩
  · have e := congrArg (fun δ : AddMonoid.End A => δ (β z k)) h0
    rw [Module.End.mul_apply, h, h, LinearMap.smul_apply, Module.End.one_apply, bz]
    simpa using e
  · have e := congrArg (fun δ : AddMonoid.End A => δ (β z k)) h1
    rw [Module.End.mul_apply, h, h, LinearMap.smul_apply, Module.End.one_apply, bz]
    simpa using e
  · have e := congrArg (fun δ : AddMonoid.End A => δ (β z k)) h01
    rw [Module.End.mul_apply, h, h, LinearMap.neg_apply, Module.End.mul_apply, map_neg, Pi.neg_apply, h, h]
    exact e
end F
section G
variable {K Z W A I ι T : Type} [Field K] [CharZero K] [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W] [AddCommGroup A] [Fintype I] [Fintype ι] [Fintype T]
theorem latticesFilled_main_aux (I0 I1 : Module.End K Z) (m0 n0 : ℤ) (hm : m0 ≠ 0) (hn : n0 ≠ 0) (h0 : I0 * I0 = m0 • 1) (h1 : I1 * I1 = n0 • 1) (h01 : I0 * I1 = -(I1 * I0))
    (hli : LinearIndependent K ![1, I0, I1, I0 * I1]) (Gen : Set (W →ₗ[K] Z)) (Lu : Set (Z →ₗ[K] W)) (J : I → W →ₗ[K] Z) (J' : I → Z →ₗ[K] W) (p : I → ι) (D : Set I)
    (G : (I → ℤ) → (I → ℤ) → A →+ A)
    (hX : ∀ (m : ℕ) (n n' : Fin m → I → ℤ) (d : ℤ), ∑ s, (∑ i, n s i • J i) ∘ₗ (∑ i, n' s i • J' i) = d • LinearMap.id ↔ ∑ s, G (n s) (n' s) = d • AddMonoidHom.id A)
    (hJ : ∀ s, J s ∈ AddSubgroup.closure Gen) (hJ' : ∀ s, J' s ∈ Lu) (hI : ∀ j ∈ AddSubgroup.closure Gen, I0 ∘ₗ j ∈ AddSubgroup.closure Gen ∧ I1 ∘ₗ j ∈ AddSubgroup.closure Gen)
    (hB : ∀ j' ∈ Lu, ∀ j ∈ AddSubgroup.closure Gen, ∃ N : ℤ, N ≠ 0 ∧ N • (j ∘ₗ j') ∈ AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z)))
    (e : ℤ) (π : W ≃ₗ[K] W) (hπ : ∀ j' ∈ Lu, ∀ z, π (j' z) = e • j' z) (J4 : T → W →ₗ[K] Z) (J4' : T → Z →ₗ[K] W) (N4 : ℕ) (hN4 : 0 < N4)
    (h4 : ∀ w, π w = e • w → N4 • w = ∑ s, J4' s (J4 s w)) (hJ4 : ∀ s, J4 s ∈ AddSubgroup.closure Gen)
    (g1 : ∀ t t', p t ≠ p t' → G (Pi.single t 1) (Pi.single t' 1) = 0) (g2 : ∀ t, ∃ d : ℕ, 0 < d ∧ G (Pi.single t 1) (Pi.single t 1) = (d : ℤ) • AddMonoidHom.id A)
    (hspan : ∀ j ∈ Gen, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : I → ℤ, support n ⊆ D ∧ ∑ s, n s • J s = N • j)
    (hD2 : ∀ n : I → ℤ, support n ⊆ D → (∀ n', G n' n = 0) ∨ (∀ n', G n n' = 0) → n = 0)
    (hD3 : (∃ (m : ℕ) (n : Fin m → I → ℤ), (∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, G (n s) (n s) = 0) →
      ∃ (m : ℕ) (n : Fin m → I → ℤ), ((∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, G (n s) (n s) = 0) ∧
        ∀ s, ∃ k : ι → W →ₗ[K] Z, ∑ i, n s i • J i = ∑ j, k j ∧ ∀ j, k j = 0 ∨ ∃ t, ∃ N : ℤ, N ≠ 0 ∧ p t = j ∧ J t = N • k j) :
    (∀ i, J i ∘ₗ J' i ≠ 0) ∧ (∀ j ∈ AddSubgroup.closure Gen, ∃ N : ℤ, N ≠ 0 ∧ N • j ∈ AddSubgroup.closure (Set.range J)) ∧
      (∀ j ∈ Lu, ∃ N : ℤ, N ≠ 0 ∧ N • j ∈ AddSubgroup.closure (Set.range J')) ∧
      ((∀ n : I → ℤ, ∑ i, n i • J i = 0 → ∑ i, n i • J' i = 0) → ∀ (m : ℕ) (n : Fin m → I → ℤ), ∑ s, (∑ i, n s i • J i) ∘ₗ (∑ i, n s i • J' i) = 0 → ∀ s, ∑ i, n s i • J i = 0) := by
  have hnt : Nontrivial Z := by
    by_contra hh
    have := not_nontrivial_iff_subsingleton.1 hh
    exact hli.ne_zero (0 : Fin 4) (LinearMap.ext fun z => Subsingleton.elim _ _)
  have hid : (LinearMap.id : Z →ₗ[K] Z) ≠ 0 := fun h => by
    obtain ⟨z, hz⟩ := exists_ne (0 : Z)
    exact hz (LinearMap.congr_fun h z)
  have hLLa : ∀ n, spL J n ∈ AddSubgroup.closure Gen := fun n => sum_mem fun i _ => zsmul_mem (hJ i) _
  have hXz : ∀ (m : ℕ) (n n' : Fin m → I → ℤ), ∑ s, spL J (n s) ∘ₗ spL J' (n' s) = 0 ↔ ∑ s, G (n s) (n' s) = 0 := fun m n n' => by
    have := hX m n n' 0
    rwa [zero_smul, zero_smul] at this
  have hX1 : ∀ (n n' : I → ℤ) (d : ℤ), spL J n ∘ₗ spL J' n' = d • LinearMap.id ↔ G n n' = d • AddMonoidHom.id A := fun n n' d => by
    have := hX 1 (fun _ => n) (fun _ => n') d
    simp only [Fin.sum_univ_one] at this
    exact this
  have hX0 : ∀ n n' : I → ℤ, spL J n ∘ₗ spL J' n' = 0 ↔ G n n' = 0 := fun n n' => by
    have := hX1 n n' 0
    rwa [zero_smul, zero_smul] at this
  have orth : ∀ t t', p t ≠ p t' → J t ∘ₗ J' t' = 0 := fun t t' h => by
    have := (hX0 _ _).2 (g1 t t' h)
    rwa [intCombination_single, intCombination_single] at this
  have diag : ∀ t, ∃ d : ℕ, 0 < d ∧ J t ∘ₗ J' t = d • LinearMap.id := fun t => by
    obtain ⟨d, hd0, hd⟩ := g2 t
    have := (hX1 _ _ _).2 hd
    rw [intCombination_single, intCombination_single, natCast_zsmul] at this
    exact ⟨d, hd0, this⟩
  have hsp : AddSubgroup.closure Gen ≤ saturationAddSubgroup (spL fun t : D => J t).range := by
    refine (AddSubgroup.closure_le _).2 fun j hj => ?_
    obtain ⟨N, hN, n, hn, hc⟩ := hspan j hj
    exact ⟨N, hN, fun t => n t, (sum_zsmul_eq_sum_subtype_of_support_subset D n hn J).symm.trans hc⟩
  have nd1 : ∀ c : D → ℤ, (∀ j ∈ AddSubgroup.closure Gen, j ∘ₗ ∑ t, c t • J' t = 0) → c = 0 := fun c h => by
    refine eq_zero_of_extendByZeroInt_eq_zero D c (hD2 _ (support_extendByZeroInt_subset D c) (Or.inl fun n' => (hX0 _ _).1 ?_))
    rw [show spL J' (extendIntFunByZero D c) = ∑ t : D, c t • J' t from sum_extendByZeroInt_smul D c J']
    exact h _ (hLLa n')
  have nd2 : ∀ n : I → ℤ, support n ⊆ D → spL J n = 0 → n = 0 := fun n hn h =>
    hD2 n hn (Or.inr fun n' => (hX0 _ _).1 (by rw [h, LinearMap.zero_comp]))
  refine ⟨fun i h => ?_, fun j hj => ?_, fun j' hj' => ?_, fun ad => ?_⟩
  · obtain ⟨d, hd0, hd⟩ := diag i
    rw [hd, ← natCast_zsmul] at h
    exact hid (eq_zero_of_zsmul_eq_zero_of_module (K := K) (Int.natCast_ne_zero.2 hd0.ne') h)
  · obtain ⟨N, hN, c, hc⟩ := hsp hj
    refine ⟨N, hN, ?_⟩
    rw [← hc]
    change ∑ t : D, c t • J t ∈ _
    exact sum_mem fun t _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _
  · obtain ⟨N, hN, c, hc⟩ := exists_comp_zsmul_sub_dual_combination_eq_zero I0 I1 m0 n0 hm hn h0 h1 h01 hli (AddSubgroup.closure Gen) (fun t : D => J t) (fun t : D => J' t) j' hI (fun t => hJ t)
      (fun j hj => by
        obtain ⟨N, hN, c, hc⟩ := hsp hj
        exact ⟨N, hN, c, hc.symm⟩) (fun j hj => ⟨fun t => hB _ (hJ' t) j hj, hB _ hj' j hj⟩) nd1
    have hg : ∀ z, π ((N • j' - ∑ t : D, c t • J' t) z) = e • (N • j' - ∑ t : D, c t • J' t) z := fun z => by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.sum_apply, map_sub, map_zsmul, map_sum, hπ j' hj', hπ _ (hJ' _), smul_sub, Finset.smul_sum]
      congr 1
      · rw [smul_comm]
      · exact Finset.sum_congr rfl fun t _ => smul_comm _ _ _
    have hz : N • j' - ∑ t : D, c t • J' t = 0 := LinearMap.ext fun z => by
      have := h4 _ (hg z)
      have hs0 : ∑ s, J4' s (J4 s ((N • j' - ∑ t : D, c t • J' t) z)) = 0 := Finset.sum_eq_zero fun s _ => by
        rw [show J4 s ((N • j' - ∑ t : D, c t • J' t) z) = (J4 s ∘ₗ (N • j' - ∑ t : D, c t • J' t)) z from rfl, hc _ (hJ4 s)]; simp
      rw [hs0, ← natCast_zsmul] at this
      exact eq_zero_of_zsmul_eq_zero_of_module (K := K) (Int.natCast_ne_zero.2 hN4.ne') this
    refine ⟨N, hN, ?_⟩
    rw [sub_eq_zero.1 hz]
    exact sum_mem fun t _ => zsmul_mem (AddSubgroup.subset_closure (Set.mem_range_self _)) _
  · refine intCombination_eq_zero_of_sum_comp_eq_zero J J' p D ad orth diag (fun i => ?_) nd2 fun hex => ?_
    · obtain ⟨N, hN, c, hc⟩ := hsp (hJ i)
      exact ⟨N, hN, extendIntFunByZero D c, support_extendByZeroInt_subset D c, hc.symm.trans (sum_extendByZeroInt_smul D c J).symm⟩
    · obtain ⟨m, n, hs, hne, hz⟩ := hex
      obtain ⟨m', n', ⟨hs', hne', hz'⟩, hk⟩ := hD3 ⟨m, n, hs, hne, (hXz m n n).1 hz⟩
      exact ⟨m', n', ⟨hs', hne', (hXz m' n' n').2 hz'⟩, hk⟩
end G
end ProPGrothendieck.ProPGrothendieckLemmas
