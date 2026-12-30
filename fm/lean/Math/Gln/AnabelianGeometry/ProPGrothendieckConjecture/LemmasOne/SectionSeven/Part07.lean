import Mathlib

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Function
open scoped Classical
section A
variable {H : Type} [AddCommGroup H]
def saturationAddSubgroup (L : AddSubgroup H) : AddSubgroup H where
  carrier := {x | ∃ N : ℤ, N ≠ 0 ∧ N • x ∈ L}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨N, hN, hx⟩ ⟨N', hN', hy⟩
    have e1 : (N * N') • x = N' • (N • x) := by rw [smul_smul, mul_comm]
    have e2 : (N * N') • y = N • (N' • y) := by rw [smul_smul]
    exact ⟨N * N', mul_ne_zero hN hN', by rw [smul_add, e1, e2]; exact L.add_mem (L.zsmul_mem hx _) (L.zsmul_mem hy _)⟩
  neg_mem' := by
    rintro x ⟨N, hN, hx⟩
    exact ⟨N, hN, by rw [smul_neg]; exact L.neg_mem hx⟩
theorem exists_common_zsmul_mem_of_mem_saturation {ι : Type} [Fintype ι] (L : AddSubgroup H) (x : ι → H) (h : ∀ i, x i ∈ saturationAddSubgroup L) : ∃ N : ℤ, N ≠ 0 ∧ ∀ i, N • x i ∈ L := by
  have h' : ∀ i, ∃ N : ℤ, N ≠ 0 ∧ N • x i ∈ L := h
  choose N hN hx using h'
  refine ⟨∏ i, N i, Finset.prod_ne_zero_iff.2 fun i _ => hN i, fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  rw [hk, mul_comm, mul_smul]
  exact L.zsmul_mem (hx i) k
variable {I : Type} [Fintype I] (D : Set I)
theorem sum_zsmul_eq_sum_subtype_of_support_subset (n : I → ℤ) (h : support n ⊆ D) (x : I → H) : ∑ i, n i • x i = ∑ t : D, n t • x t := by
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ D)) (by simp) (fun i => n i • x i)]
  exact (Finset.sum_filter_of_ne fun i _ hi => h (show n i ≠ 0 from fun h0 => hi (by rw [h0, zero_smul]))).symm
def extendIntFunByZero (n : D → ℤ) : I → ℤ := fun i => if h : i ∈ D then n ⟨i, h⟩ else 0
theorem support_extendByZeroInt_subset (n : D → ℤ) : support (extendIntFunByZero D n) ⊆ D := fun i hi => by
  by_contra h
  exact hi (by simp [extendIntFunByZero, h])
theorem sum_extendByZeroInt_smul (n : D → ℤ) (x : I → H) : ∑ i, extendIntFunByZero D n i • x i = ∑ t : D, n t • x t := by
  rw [sum_zsmul_eq_sum_subtype_of_support_subset D _ (support_extendByZeroInt_subset D n)]
  exact Finset.sum_congr rfl fun t _ => by simp [extendIntFunByZero]
theorem eq_zero_of_extendByZeroInt_eq_zero (n : D → ℤ) (h : extendIntFunByZero D n = 0) : n = 0 := funext fun t => by
  have := congrFun h t
  simpa [extendIntFunByZero] using this
end A
section B
variable {K Z : Type} [Field K] [CharZero K] [AddCommGroup Z] [Module K Z]
theorem quaternion_order_eq_zero_of_functional_vanishing (I0 I1 : Module.End K Z) (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) (h0 : I0 * I0 = m • 1) (h1 : I1 * I1 = n • 1) (h01 : I0 * I1 = -(I1 * I0))
    (hli : LinearIndependent K ![1, I0, I1, I0 * I1]) :
    ∃ c : Module.End K Z →ₗ[K] K, (∀ x ∈ AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z)), ∃ a : ℤ, c x = a) ∧
      ∀ x ∈ AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z)), c x = 0 → c (I0 * x) = 0 → c (I1 * x) = 0 → c (I0 * (I1 * x)) = 0 → x = 0 := by
  obtain ⟨c, hc⟩ := LinearMap.exists_extend ((Module.Basis.span hli).coord 0)
  have key : ∀ i, c (![1, I0, I1, I0 * I1] i) = if i = 0 then 1 else 0 := fun i => by
    have := LinearMap.congr_fun hc (Module.Basis.span hli i)
    rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, Module.Basis.span_apply] at this
    exact this
  have c1 : c 1 = 1 := by simpa using key 0
  have c2 : c I0 = 0 := by simpa using key 1
  have c3 : c I1 = 0 := by simpa using key 2
  have c4 : c (I0 * I1) = 0 := by simpa using key 3
  have rep : ∀ x ∈ AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z)), ∃ a0 a1 a2 a3 : ℤ, x = a0 • 1 + a1 • I0 + a2 • I1 + a3 • (I0 * I1) := by
    intro x hx
    refine AddSubgroup.closure_induction (p := fun x _ => ∃ a0 a1 a2 a3 : ℤ, x = a0 • 1 + a1 • I0 + a2 • I1 + a3 • (I0 * I1)) ?_ ?_ ?_ ?_ hx
    · rintro x (rfl | rfl | rfl | rfl)
      · exact ⟨1, 0, 0, 0, by simp⟩
      · exact ⟨0, 1, 0, 0, by simp⟩
      · exact ⟨0, 0, 1, 0, by simp⟩
      · exact ⟨0, 0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, 0, by simp⟩
    · rintro x y - - ⟨a0, a1, a2, a3, rfl⟩ ⟨b0, b1, b2, b3, rfl⟩
      exact ⟨a0 + b0, a1 + b1, a2 + b2, a3 + b3, by simp only [add_smul]; abel⟩
    · rintro x - ⟨a0, a1, a2, a3, rfl⟩
      exact ⟨-a0, -a1, -a2, -a3, by simp only [neg_smul]; abel⟩
  have q1 : I0 * (I0 * I1) = m • I1 := by rw [← mul_assoc, h0, smul_mul_assoc, one_mul]
  have q2 : I1 * I0 = -(I0 * I1) := by rw [h01, neg_neg]
  have q3 : I1 * (I0 * I1) = -(n • I0) := by rw [← mul_assoc, q2, neg_mul, mul_assoc, h1, mul_smul_comm, mul_one]
  refine ⟨c, fun x hx => ?_, fun x hx e0 e1 e2 e3 => ?_⟩
  · obtain ⟨a0, a1, a2, a3, rfl⟩ := rep x hx
    exact ⟨a0, by simp only [map_add, map_zsmul, c1, c2, c3, c4, smul_zero, add_zero]; simp⟩
  · obtain ⟨a0, a1, a2, a3, rfl⟩ := rep x hx
    have mK : (m : K) ≠ 0 := Int.cast_ne_zero.2 hm
    have nK : (n : K) ≠ 0 := Int.cast_ne_zero.2 hn
    simp only [mul_add, mul_smul_comm, mul_one, h0, h1, q1, q2, q3, mul_neg, smul_neg, map_add, map_neg, map_zsmul, c1, c2, c3, c4, smul_zero, neg_zero, add_zero, zero_add] at e0 e1 e2 e3
    have z0 : a0 = 0 := by simpa using e0
    have z1 : a1 = 0 := by simpa [hm] using e1
    have z2 : a2 = 0 := by simpa [hn] using e2
    have z3 : a3 = 0 := by simpa [hm, hn] using e3
    simp [z0, z1, z2, z3]
variable {W : Type} [AddCommGroup W] [Module K W]
theorem eq_zero_of_zsmul_eq_zero_of_module {V : Type} [AddCommGroup V] [Module K V] {N : ℤ} (hN : N ≠ 0) {x : V} (h : N • x = 0) : x = 0 := by
  rw [← Int.cast_smul_eq_zsmul K] at h
  exact (smul_eq_zero.1 h).resolve_left (Int.cast_ne_zero.2 hN)
theorem exists_comp_zsmul_sub_dual_combination_eq_zero {D : Type} [Fintype D] (I0 I1 : Module.End K Z) (m n : ℤ) (hm : m ≠ 0) (hn : n ≠ 0) (h0 : I0 * I0 = m • 1) (h1 : I1 * I1 = n • 1) (h01 : I0 * I1 = -(I1 * I0))
    (hli : LinearIndependent K ![1, I0, I1, I0 * I1]) (La : AddSubgroup (W →ₗ[K] Z)) (J : D → W →ₗ[K] Z) (J' : D → Z →ₗ[K] W) (j' : Z →ₗ[K] W)
    (hI : ∀ j ∈ La, I0 ∘ₗ j ∈ La ∧ I1 ∘ₗ j ∈ La) (hJ : ∀ s, J s ∈ La) (ha : ∀ j ∈ La, ∃ N : ℤ, N ≠ 0 ∧ ∃ k : D → ℤ, N • j = ∑ s, k s • J s)
    (hB : ∀ j ∈ La, (∀ t, j ∘ₗ J' t ∈ saturationAddSubgroup (AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z)))) ∧ j ∘ₗ j' ∈ saturationAddSubgroup (AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z))))
    (he : ∀ k : D → ℤ, (∀ j ∈ La, j ∘ₗ ∑ t, k t • J' t = 0) → k = 0) :
    ∃ N : ℤ, N ≠ 0 ∧ ∃ k : D → ℤ, ∀ j ∈ La, j ∘ₗ (N • j' - ∑ t, k t • J' t) = 0 := by
  obtain ⟨c, hc, hq⟩ := quaternion_order_eq_zero_of_functional_vanishing I0 I1 m n hm hn h0 h1 h01 hli
  have cs : ∀ (j : W →ₗ[K] Z) (k : D → ℤ), j ∘ₗ ∑ t, k t • J' t = ∑ t, k t • (j ∘ₗ J' t) := fun j k => by ext z; simp
  have core : ∀ g : Z →ₗ[K] W, (∀ j ∈ La, j ∘ₗ g ∈ saturationAddSubgroup (AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z)))) → (∀ s, c (J s ∘ₗ g) = 0) → ∀ j ∈ La, j ∘ₗ g = 0 := by
    intro g hg hs
    have S : ∀ j ∈ La, c (j ∘ₗ g) = 0 := by
      intro j hj
      obtain ⟨N, hN, k, e⟩ := ha j hj
      have e2 : N • (j ∘ₗ g) = ∑ s, k s • (J s ∘ₗ g) := by
        rw [← LinearMap.smul_comp, e]; ext z; simp
      have e3 := congrArg c e2
      rw [map_zsmul, map_sum] at e3
      simp only [map_zsmul, hs, smul_zero, Finset.sum_const_zero] at e3
      exact eq_zero_of_zsmul_eq_zero_of_module (K := K) hN e3
    intro j hj
    obtain ⟨N, hN, hx⟩ := hg j hj
    refine eq_zero_of_zsmul_eq_zero_of_module (K := K) hN (hq _ hx ?_ ?_ ?_ ?_)
    · rw [map_zsmul, S j hj, smul_zero]
    · rw [mul_smul_comm, map_zsmul, show I0 * (j ∘ₗ g) = (I0 ∘ₗ j) ∘ₗ g from rfl, S _ (hI j hj).1, smul_zero]
    · rw [mul_smul_comm, map_zsmul, show I1 * (j ∘ₗ g) = (I1 ∘ₗ j) ∘ₗ g from rfl, S _ (hI j hj).2, smul_zero]
    · rw [mul_smul_comm, mul_smul_comm, map_zsmul, show I0 * (I1 * (j ∘ₗ g)) = (I0 ∘ₗ (I1 ∘ₗ j)) ∘ₗ g from rfl, S _ (hI _ (hI j hj).2).1, smul_zero]
  have hfam : ∀ q : D × Option D, J q.1 ∘ₗ q.2.elim j' J' ∈ saturationAddSubgroup (AddSubgroup.closure ({1, I0, I1, I0 * I1} : Set (Module.End K Z))) := by
    rintro ⟨s, _ | t⟩
    · exact (hB _ (hJ s)).2
    · exact (hB _ (hJ s)).1 t
  obtain ⟨N0, hN0, hx⟩ := exists_common_zsmul_mem_of_mem_saturation _ _ hfam
  have hint : ∀ q : D × Option D, ∃ a : ℤ, N0 • c (J q.1 ∘ₗ q.2.elim j' J') = a := fun q => by
    obtain ⟨a, ha⟩ := hc _ (hx q)
    exact ⟨a, by rw [← ha, map_zsmul]⟩
  choose a ha' using hint
  obtain ⟨A, hA⟩ : ∃ A : Matrix D D ℤ, ∀ s t, A s t = a (s, some t) := ⟨Matrix.of fun s t => a (s, some t), fun _ _ => rfl⟩
  have hsum : ∀ (k : D → ℤ) s, N0 • c (J s ∘ₗ ∑ t, k t • J' t) = ((A.mulVec k s : ℤ) : K) := fun k s => by
    rw [cs, map_sum, Finset.smul_sum, show A.mulVec k s = ∑ t, A s t * k t from rfl, Int.cast_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_zsmul, smul_comm, show c (J s ∘ₗ J' t) = c (J (s, some t).1 ∘ₗ (s, some t).2.elim j' J') from rfl, ha', zsmul_eq_mul, Int.cast_mul, mul_comm, hA]
  have hdet : A.det ≠ 0 := by
    intro h
    obtain ⟨w, hw, hAw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hw (he w (core _ (fun j hj => ?_) fun s => ?_))
    · rw [cs]
      exact sum_mem fun t _ => zsmul_mem ((hB j hj).1 t) _
    · have := hsum w s
      rw [hAw] at this
      exact eq_zero_of_zsmul_eq_zero_of_module (K := K) hN0 (by simpa using this)
  refine ⟨_, hdet, A.adjugate.mulVec fun s => a (s, none), core _ (fun j hj => ?_) fun s => ?_⟩
  · rw [LinearMap.comp_sub, LinearMap.comp_smul, cs]
    exact sub_mem (zsmul_mem (hB j hj).2 _) (sum_mem fun t _ => zsmul_mem ((hB j hj).1 t) _)
  · refine eq_zero_of_zsmul_eq_zero_of_module (K := K) hN0 ?_
    rw [LinearMap.comp_sub, LinearMap.comp_smul, map_sub, smul_sub, hsum, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec, map_zsmul, smul_comm,
      show c (J s ∘ₗ j') = c (J (s, (none : Option D)).1 ∘ₗ (s, (none : Option D)).2.elim j' J') from rfl, ha']
    simp
end B
section C
variable {H : Type} [AddCommGroup H] {I : Type} [Fintype I]
def spL (x : I → H) : (I → ℤ) →+ H where
  toFun n := ∑ i, n i • x i
  map_zero' := by simp
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
theorem intCombination_single (x : I → H) (t : I) : spL x (Pi.single t 1) = x t := by
  change ∑ i, (Pi.single t (1 : ℤ) : I → ℤ) i • x i = x t
  simp [Pi.single_apply, ite_smul]
variable {K Z W : Type} [Field K] [CharZero K] [AddCommGroup Z] [Module K Z] [AddCommGroup W] [Module K W]
theorem sum_comp_sum_linearMap {ι : Type} [Fintype ι] (a : ι → W →ₗ[K] Z) (b : ι → Z →ₗ[K] W) : (∑ j, a j) ∘ₗ (∑ j, b j) = ∑ j, ∑ j', a j ∘ₗ b j' := by
  ext z; simp [map_sum]
theorem sum_comp_intCombination_eq_mul_self_smul (J : I → W →ₗ[K] Z) (J' : I → Z →ₗ[K] W) (ad : ∀ n, spL J n = 0 → spL J' n = 0) {m : ℕ} (n E : Fin m → I → ℤ) (N : ℤ)
    (h : ∀ s, spL J (E s) = N • spL J (n s)) : ∑ s, spL J (E s) ∘ₗ spL J' (E s) = (N * N) • ∑ s, spL J (n s) ∘ₗ spL J' (n s) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h' : spL J' (E s) = N • spL J' (n s) := by
    have := ad (E s - N • n s) (by rw [map_sub, map_zsmul, h, sub_self])
    rwa [map_sub, map_zsmul, sub_eq_zero] at this
  rw [h, h', LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
theorem intCombination_eq_zero_of_sum_comp_eq_zero {ι : Type} [Fintype ι] [Nontrivial Z] (J : I → W →ₗ[K] Z) (J' : I → Z →ₗ[K] W) (p : I → ι) (D : Set I)
    (ad : ∀ n, spL J n = 0 → spL J' n = 0) (orth : ∀ t t', p t ≠ p t' → J t ∘ₗ J' t' = 0) (diag : ∀ t, ∃ d : ℕ, 0 < d ∧ J t ∘ₗ J' t = d • LinearMap.id)
    (span : ∀ i, ∃ N : ℤ, N ≠ 0 ∧ ∃ n : I → ℤ, support n ⊆ D ∧ N • J i = spL J n) (nd : ∀ n : I → ℤ, support n ⊆ D → spL J n = 0 → n = 0)
    (bad : (∃ (m : ℕ) (n : Fin m → I → ℤ), (∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, spL J (n s) ∘ₗ spL J' (n s) = 0) →
      ∃ (m : ℕ) (n : Fin m → I → ℤ), ((∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, spL J (n s) ∘ₗ spL J' (n s) = 0) ∧
        ∀ s, ∃ k : ι → W →ₗ[K] Z, spL J (n s) = ∑ j, k j ∧ ∀ j, k j = 0 ∨ ∃ t, ∃ N : ℤ, N ≠ 0 ∧ p t = j ∧ J t = N • k j) :
    ∀ (m : ℕ) (n : Fin m → I → ℤ), ∑ s, spL J (n s) ∘ₗ spL J' (n s) = 0 → ∀ s, spL J (n s) = 0 := by
  have nobad : ¬ ∃ (m : ℕ) (n : Fin m → I → ℤ), (∀ s, support (n s) ⊆ D) ∧ n ≠ 0 ∧ ∑ s, spL J (n s) ∘ₗ spL J' (n s) = 0 := by
    intro hex
    obtain ⟨m, n, ⟨hs, hne, hz⟩, hK⟩ := bad hex
    choose k hsum hk using hK
    have h2 : ∀ q : Fin m × ι, ∃ N : ℤ, N ≠ 0 ∧ ∃ e : I → ℤ, spL J e = N • k q.1 q.2 ∧ (e = 0 ∨ ∃ t, p t = q.2 ∧ e = Pi.single t 1) := by
      rintro ⟨s, j⟩
      rcases hk s j with h | ⟨t, N, hN, hp, hJ⟩
      · exact ⟨1, one_ne_zero, 0, by simp [h], Or.inl rfl⟩
      · exact ⟨N, hN, Pi.single t 1, by rw [intCombination_single, hJ], Or.inr ⟨t, hp, rfl⟩⟩
    choose N hN e he hcase using h2
    have hNN : ∏ q, N q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q _ => hN q
    have hdv : ∀ q, ∃ c, ∏ q, N q = N q * c := fun q => Finset.dvd_prod_of_mem N (Finset.mem_univ q)
    choose c hc using hdv
    have hc0 : ∀ q, c q ≠ 0 := fun q h => hNN (by rw [hc q, h, mul_zero])
    have hE : ∀ s, spL J (∑ j, c (s, j) • e (s, j)) = (∏ q, N q) • spL J (n s) := fun s => by
      rw [map_sum, hsum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, he, smul_smul, mul_comm, ← hc]
    have hz' := sum_comp_intCombination_eq_mul_self_smul J J' ad n (fun s => ∑ j, c (s, j) • e (s, j)) _ hE
    rw [hz, smul_zero] at hz'
    have cross : ∀ s j j', j ≠ j' → spL J (e (s, j)) ∘ₗ spL J' (e (s, j')) = 0 := by
      intro s j j' hj
      rcases hcase (s, j) with h | ⟨t, hp, h⟩
      · rw [h, map_zero, LinearMap.zero_comp]
      rcases hcase (s, j') with h' | ⟨t', hp', h'⟩
      · rw [h', map_zero, LinearMap.comp_zero]
      rw [h, h', intCombination_single, intCombination_single]
      exact orth t t' (by rw [hp, hp']; exact hj)
    have dg : ∀ q, ∃ δ : ℕ, spL J (e q) ∘ₗ spL J' (e q) = δ • LinearMap.id ∧ (δ = 0 → e q = 0) := by
      intro q
      rcases hcase q with h | ⟨t, hp, h⟩
      · exact ⟨0, by simp [h], fun _ => h⟩
      · obtain ⟨d, hd, hdd⟩ := diag t
        exact ⟨d, by rw [h, intCombination_single, intCombination_single, hdd], fun h0 => absurd h0 hd.ne'⟩
    choose δ hδ hδ0 using dg
    have ex : ∀ s, spL J (∑ j, c (s, j) • e (s, j)) ∘ₗ spL J' (∑ j, c (s, j) • e (s, j)) = ∑ j, (c (s, j) * c (s, j) * δ (s, j)) • (LinearMap.id : Z →ₗ[K] Z) := fun s => by
      rw [map_sum, map_sum, sum_comp_sum_linearMap]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j (fun j' _ hj => by rw [map_zsmul, map_zsmul, LinearMap.smul_comp, LinearMap.comp_smul, cross s j j' hj.symm, smul_zero, smul_zero]) (by simp)]
      rw [map_zsmul, map_zsmul, LinearMap.smul_comp, LinearMap.comp_smul, hδ, mul_smul, mul_smul, natCast_zsmul]
    simp only [ex] at hz'
    rw [← Fintype.sum_prod_type' (f := fun s j => (c (s, j) * c (s, j) * δ (s, j)) • (LinearMap.id : Z →ₗ[K] Z)), ← Finset.sum_smul] at hz'
    have hid : (LinearMap.id : Z →ₗ[K] Z) ≠ 0 := fun h => by
      obtain ⟨z, hz⟩ := exists_ne (0 : Z)
      exact hz (LinearMap.congr_fun h z)
    have hT : ∑ q : Fin m × ι, c q * c q * δ q = 0 := by
      by_contra h
      exact hid (eq_zero_of_zsmul_eq_zero_of_module (K := K) h hz')
    have hq := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => mul_nonneg (mul_self_nonneg (c q)) (Int.natCast_nonneg (δ q))).1 hT
    have he0 : ∀ q, e q = 0 := fun q => hδ0 q (by
      have := hq q (Finset.mem_univ q)
      simpa [hc0 q] using this)
    refine hne (funext fun s => nd _ (hs s) ?_)
    rw [hsum]
    refine Finset.sum_eq_zero fun j _ => eq_zero_of_zsmul_eq_zero_of_module (K := K) (hN (s, j)) ?_
    rw [← he (s, j), he0, map_zero]
  intro m n hz s
  choose N hN c hc hcN using span
  have hNN : ∏ i, N i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hN i
  have hdv : ∀ i, ∃ k, ∏ i, N i = N i * k := fun i => Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  choose k hk using hdv
  have hE : ∀ s, spL J (∑ i, n s i • k i • c i) = (∏ i, N i) • spL J (n s) := fun s => by
    rw [map_sum]
    change _ = (∏ i, N i) • ∑ i, n s i • J i
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, ← hcN, smul_smul (k i), mul_comm (k i), ← hk, smul_comm]
  have hz' := sum_comp_intCombination_eq_mul_self_smul J J' ad n (fun s => ∑ i, n s i • k i • c i) _ hE
  rw [hz, smul_zero] at hz'
  have h0 : (fun s => ∑ i, n s i • k i • c i) = 0 := by
    by_contra hne
    refine nobad ⟨m, _, fun s => support_subset_iff'.2 fun x hx => ?_, hne, hz'⟩
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [support_subset_iff'.1 (hc i) x hx]
  refine eq_zero_of_zsmul_eq_zero_of_module (K := K) hNN ?_
  rw [← hE, congrFun h0 s]
  exact map_zero _
end C
end ProPGrothendieck.ProPGrothendieckLemmas
