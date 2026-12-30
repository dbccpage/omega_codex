import Gln.Functoriality.SmallRank.GroupTheory.ResidualImage.AdjointStatement
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

def M (m : ℕ) (k : Type) [Field k] (h : ℤ) : Submodule k (Mat m k) where
  carrier := {X | ∀ a b : Fin m, (b : ℤ) - a < h → X a b = 0}
  zero_mem' := by intro a b _; rfl
  add_mem' := by intro X Y hX hY a b hab; simp [hX a b hab, hY a b hab]
  smul_mem' := by intro c X hX a b hab; simp [hX a b hab]

theorem mem_M {h : ℤ} {X : Mat m k} : X ∈ M m k h ↔ ∀ a b : Fin m, (b : ℤ) - a < h → X a b = 0 :=
  Iff.rfl

theorem M_mul {h j n : ℤ} {X Y : Mat m k} (hX : X ∈ M m k h) (hY : Y ∈ M m k j) (hn : n ≤ h + j) :
    X * Y ∈ M m k n := by
  intro a b hab
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  by_cases hs : (s : ℤ) - a < h
  · rw [hX a s hs, zero_mul]
  · rw [hY s b (by omega), mul_zero]

theorem M_mono {h j : ℤ} {X : Mat m k} (hX : X ∈ M m k h) (hj : j ≤ h) : X ∈ M m k j :=
  fun a b hab => hX a b (by omega)

theorem M_top {h : ℤ} {X : Mat m k} (hX : X ∈ M m k h) (hh : (m : ℤ) ≤ h) : X = 0 := by
  ext a b; exact hX a b (by have := b.2; omega)

theorem M_bot (X : Mat m k) : X ∈ M m k (-m) := fun a b hab => by have := a.2; omega

theorem one_mem_M : (1 : Mat m k) ∈ M m k 0 := fun a b hab => one_apply_ne (by rintro rfl; omega)

theorem diag_mem_M (d : Fin m → k) : diagonal d ∈ M m k 0 :=
  fun a b hab => diagonal_apply_ne _ (by rintro rfl; omega)

theorem single_mem_M (a b : Fin m) (x : k) : single a b x ∈ M m k (b - a) := by
  intro i j hij
  apply single_apply_of_ne
  rintro ⟨rfl, rfl⟩; omega

theorem isUpperUnitriangular_iff_sub_one_mem {g : GL (Fin m) k} : IsUpperUnitriangularElement g ↔ (g : Mat m k) - 1 ∈ M m k 1 := by
  constructor
  · rintro ⟨h1, h2⟩ a b hab
    rcases eq_or_ne a b with rfl | hne
    · simp [h2]
    · have : b < a := by
        have : (b : ℕ) ≠ a := fun h => hne (Fin.ext h.symm)
        rw [Fin.lt_def]; omega
      simp [h1 a b this, one_apply_ne hne]
  · intro h
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · have := h i j (by rw [Fin.lt_def] at hij; omega)
      simpa [one_apply_ne hij.ne'] using this
    · have := h i i (by omega)
      simpa [sub_eq_zero] using this

theorem mem_M0_of {g : Mat m k} {h : ℤ} (hh : 0 ≤ h) (hg : g - 1 ∈ M m k h) : g ∈ M m k 0 := by
  have := (M m k 0).add_mem (M_mono hg hh) one_mem_M
  simpa using this

theorem inv_mem_M0 {g : GL (Fin m) k} (hg : (g : Mat m k) - 1 ∈ M m k 1) :
    ((g⁻¹ : GL (Fin m) k) : Mat m k) ∈ M m k 0 := by
  have e : ((g⁻¹ : GL (Fin m) k) : Mat m k) = 1 - ((g : Mat m k) - 1) * ((g⁻¹ : GL (Fin m) k) : Mat m k) := by
    rw [sub_mul]; simp
  have : ∀ n : ℕ, n ≤ m → ((g⁻¹ : GL (Fin m) k) : Mat m k) ∈ M m k (n - m) := by
    intro n
    induction n with
    | zero => intro _; simpa using M_bot _
    | succ n ih =>
      intro hn
      rw [e]
      exact (M m k _).sub_mem (M_mono one_mem_M (by omega)) (M_mul hg (ih (by omega)) (by push_cast; omega))
  simpa using this m le_rfl

theorem inv_sub_one {g : GL (Fin m) k} {h : ℤ} (hh : 1 ≤ h) (hg : (g : Mat m k) - 1 ∈ M m k h) :
    ((g⁻¹ : GL (Fin m) k) : Mat m k) - 1 ∈ M m k h := by
  have e : ((g⁻¹ : GL (Fin m) k) : Mat m k) - 1 =
      -(((g : Mat m k) - 1) * ((g⁻¹ : GL (Fin m) k) : Mat m k)) := by
    rw [sub_mul]; simp
  rw [e]
  exact (M m k _).neg_mem (M_mul hg (inv_mem_M0 (M_mono hg hh)) (by omega))

theorem conj_sub {a b X : Mat m k} {h : ℤ} (ha : a - 1 ∈ M m k 1) (hb : b - 1 ∈ M m k 1)
    (hX : X ∈ M m k h) : a * X * b - X ∈ M m k (h + 1) := by
  have e : a * X * b - X = (a - 1) * X * b + X * (b - 1) := by noncomm_ring
  rw [e]
  exact (M m k _).add_mem (M_mul (M_mul ha hX le_rfl) (mem_M0_of (by omega) hb) (by omega))
    (M_mul hX hb le_rfl)

def UnitriangularSubgroup₃ (G : Subgroup (GL (Fin m) k)) : Subgroup (GL (Fin m) k) where
  carrier := {g | g ∈ G ∧ IsUpperUnitriangularElement g}
  one_mem' := ⟨G.one_mem, by simp [isUpperUnitriangular_iff_sub_one_mem]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨G.mul_mem ha hb, ?_⟩
    rw [isUpperUnitriangular_iff_sub_one_mem] at *
    have := (M m k 1).add_mem (M_mul ha' (mem_M0_of (by omega) hb') le_rfl) hb'
    convert this using 1
    rw [Units.val_mul]; noncomm_ring
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨G.inv_mem ha, isUpperUnitriangular_iff_sub_one_mem.2 (inv_sub_one le_rfl (isUpperUnitriangular_iff_sub_one_mem.1 ha'))⟩

theorem pow_mem_M {X : Mat m k} (hX : X ∈ M m k 1) (n : ℕ) : X ^ n ∈ M m k n := by
  induction n with
  | zero => simpa using one_mem_M
  | succ n ih => rw [pow_succ]; exact M_mul ih hX (by push_cast; omega)

theorem diag_mul_M0 {X Y : Mat m k} (hX : X ∈ M m k 0) (hY : Y ∈ M m k 0) (a : Fin m) :
    (X * Y) a a = X a a * Y a a := by
  rw [mul_apply]
  apply Finset.sum_eq_single a
  · intro s _ hs
    have : (s : ℕ) ≠ a := fun h => hs (Fin.ext h)
    by_cases h : (s : ℤ) - a < 0
    · rw [hX a s h, zero_mul]
    · rw [hY s a (by omega), mul_zero]
  · simp

theorem pow_M0 {X : Mat m k} (hX : X ∈ M m k 0) (n : ℕ) :
    X ^ n ∈ M m k 0 ∧ ∀ a, (X ^ n) a a = X a a ^ n := by
  induction n with
  | zero => exact ⟨by simpa using one_mem_M, by simp⟩
  | succ n ih =>
    refine ⟨by rw [pow_succ]; exact M_mul ih.1 hX le_rfl, fun a => ?_⟩
    rw [pow_succ, diag_mul_M0 ih.1 hX, ih.2, pow_succ]

def Simple (G : Subgroup (GL (Fin m) k)) : Prop :=
  ∀ a b : Fin m, (b : ℕ) = a + 1 → ∃ u ∈ G, IsUpperUnitriangularElement u ∧ (u : Mat m k) a b ≠ 0

theorem normalizer_upper {G : Subgroup (GL (Fin m) k)} (hG : Simple G) (g : GL (Fin m) k)
    (hg : ∀ u ∈ UnitriangularSubgroup₃ G, g⁻¹ * u * g ∈ UnitriangularSubgroup₃ G) : (g : Mat m k) ∈ M m k 0 := by
  have key : ∀ n : ℕ, ∀ j : Fin m, (j : ℕ) < n → ∀ i : Fin m, (j : ℕ) < i → (g : Mat m k) i j = 0 := by
    intro n
    induction n with
    | zero => intro j hj; omega
    | succ n ih =>
      intro j hj
      have : ∀ r : ℕ, ∀ i : Fin m, m - r ≤ i → (j : ℕ) < i → (g : Mat m k) i j = 0 := by
        intro r
        induction r with
        | zero => intro i hi; have := i.2; omega
        | succ r ihr =>
          intro i hi hji
          let a : Fin m := ⟨i - 1, by have := i.2; omega⟩
          have ha : (a : ℕ) = i - 1 := rfl
          obtain ⟨u, hu, hu', hne⟩ := hG a i (by omega)
          have hv := isUpperUnitriangular_iff_sub_one_mem.1 (hg u ⟨hu, hu'⟩).2
          have hu1 := isUpperUnitriangular_iff_sub_one_mem.1 hu'
          have e : ((u : Mat m k) - 1) * g = g * (((g⁻¹ * u * g : GL (Fin m) k) : Mat m k) - 1) := by
            simp [mul_sub, sub_mul, ← mul_assoc]
          have e1 := congrFun (congrFun e a) j
          rw [mul_apply, mul_apply, Finset.sum_eq_single i, Finset.sum_eq_zero] at e1
          · have hai : a ≠ i := by intro h; rw [← h] at ha; omega
            simpa [one_apply_ne hai, hne] using e1
          · intro s _
            by_cases hs : (s : ℕ) < j
            · rw [ih s (by omega) a (by omega), zero_mul]
            · rw [hv s j (by omega), mul_zero]
          · intro s _ hs
            have : (s : ℕ) ≠ i := fun h => hs (Fin.ext h)
            by_cases h : (s : ℕ) < i
            · rw [hu1 a s (by omega), zero_mul]
            · rw [ihr s (by omega) (by omega), mul_zero]
          · simp
      intro i hi
      exact this m i (by omega) hi
  intro a b hab
  exact key m b b.2 a (by omega)

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

theorem isPGroup_U (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (hm : 0 < m) (G : Subgroup (GL (Fin m) k)) :
    IsPGroup ℓ (UnitriangularSubgroup₃ G) := by
  intro u
  refine ⟨m, ?_⟩
  haveI : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hu := isUpperUnitriangular_iff_sub_one_mem.1 u.2.2
  have h1 : ((u.1 : Mat m k) - 1) ^ ℓ ^ m = 0 :=
    M_top (pow_mem_M hu _) (by exact_mod_cast (Nat.lt_pow_self (Fact.out : ℓ.Prime).one_lt).le)
  rw [sub_pow_char_pow_of_commute _ _ (Commute.one_right _), one_pow, sub_eq_zero] at h1
  ext1; ext1
  simpa using h1

theorem index_U (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (hm : 0 < m) {G : Subgroup (GL (Fin m) k)}
    [Finite G] (hG : Simple G) : ¬ ℓ ∣ (UnitriangularSubgroup₃ G).relIndex G := by
  have hp : IsPGroup ℓ ((UnitriangularSubgroup₃ G).subgroupOf G) := (isPGroup_U ℓ hm G).comap_of_injective _ G.subtype_injective
  obtain ⟨P, hP⟩ := hp.exists_le_sylow
  suffices h : (UnitriangularSubgroup₃ G).subgroupOf G = P by
    rw [Subgroup.relIndex, h]; exact P.not_dvd_index
  haveI := P.isPGroup'.isNilpotent
  have hn : NormalizerCondition P := normalizerCondition_of_isNilpotent
  have : ((UnitriangularSubgroup₃ G).subgroupOf G).subgroupOf P = ⊤ := by
    rw [normalizerCondition_iff_only_full_group_self_normalizing] at hn
    apply hn
    apply le_antisymm _ Subgroup.le_normalizer
    intro g hg
    have h0 : (g.1.1 : Mat m k) ∈ M m k 0 := by
      apply normalizer_upper hG
      intro u hu
      have := (Subgroup.mem_normalizer_iff''.1 hg ⟨⟨u, hu.1⟩, hP hu⟩).1 hu
      exact this
    obtain ⟨n, hn⟩ := P.isPGroup' g
    have hn' : (g.1.1 : Mat m k) ^ ℓ ^ n = 1 := by
      have := congrArg (fun x : P => (x.1.1 : Mat m k)) hn
      simpa using this
    refine ⟨g.1.2, fun i j hij => h0 i j (by rw [Fin.lt_def] at hij; omega), fun i => ?_⟩
    have h2 := (pow_M0 h0 (ℓ ^ n)).2 i
    rw [hn', one_apply_eq] at h2
    have h3 : ((g.1.1 : Mat m k) i i - 1) ^ ℓ ^ n = 0 := by
      rw [sub_pow_char_pow, ← h2]; simp
    exact sub_eq_zero.1 (pow_eq_zero_iff (pow_pos (Fact.out : ℓ.Prime).pos n).ne' |>.1 h3)
  exact le_antisymm hP (Subgroup.subgroupOf_eq_top.1 this)

theorem IsDiagonalElement.eq_diag {t : GL (Fin m) k} (ht : IsDiagonalElement t) :
    (t : Mat m k) = diagonal fun i => (t : Mat m k) i i := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp
  · rw [ht i j h, diagonal_apply_ne _ h]

theorem IsDiagonalElement.ne_zero {t : GL (Fin m) k} (ht : IsDiagonalElement t) (i : Fin m) : (t : Mat m k) i i ≠ 0 := by
  have h := t.det_ne_zero
  rw [ht.eq_diag, det_diagonal] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ _)

theorem IsDiagonalElement.inv_eq {t : GL (Fin m) k} (ht : IsDiagonalElement t) :
    ((t⁻¹ : GL (Fin m) k) : Mat m k) = diagonal fun i => ((t : Mat m k) i i)⁻¹ := by
  symm
  apply Units.eq_inv_of_mul_eq_one_right
  conv_lhs => rw [ht.eq_diag]
  simp only [diagonal_apply_eq, diagonal_mul_diagonal, inv_mul_cancel₀ (ht.ne_zero _)]
  exact diagonal_one

theorem IsDiagonalElement.conj_apply {t : GL (Fin m) k} (ht : IsDiagonalElement t) (X : Mat m k) (a b : Fin m) :
    ((t : Mat m k) * X * ((t⁻¹ : GL (Fin m) k) : Mat m k)) a b =
      (t : Mat m k) a a / (t : Mat m k) b b * X a b := by
  rw [ht.inv_eq]
  conv_lhs => rw [ht.eq_diag]
  simp only [mul_diagonal, diagonal_mul, diagonal_apply_eq]
  ring

theorem IsDiagonalElement.mul_apply {s t : GL (Fin m) k} (hs : IsDiagonalElement s) (i j : Fin m) :
    ((s * t : GL (Fin m) k) : Mat m k) i j = (s : Mat m k) i i * (t : Mat m k) i j := by
  rw [Units.val_mul]
  conv_lhs => rw [hs.eq_diag]
  rw [diagonal_mul]

def Tsub (G : Subgroup (GL (Fin m) k)) : Subgroup (GL (Fin m) k) where
  carrier := {g | g ∈ G ∧ IsDiagonalElement g}
  one_mem' := ⟨G.one_mem, fun i j h => by simp [one_apply_ne h]⟩
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨G.mul_mem ha hb, fun i j h => by rw [ha'.mul_apply, hb' i j h, mul_zero]⟩
  inv_mem' := by
    rintro a ⟨ha, ha'⟩
    exact ⟨G.inv_mem ha, fun i j h => by rw [ha'.inv_eq, diagonal_apply_ne _ h]⟩

theorem card_T (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (G : Subgroup (GL (Fin m) k)) [Finite (Tsub G)] :
    ¬ ℓ ∣ Nat.card (Tsub G) := by
  intro h
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card' ℓ h
  have h1 : (t.1 : Mat m k) ^ ℓ = 1 := by
    have := congrArg (fun x : Tsub G => (x.1 : Mat m k)) (pow_orderOf_eq_one t)
    simpa [ht] using this
  have h0 : (t.1 : Mat m k) ∈ M m k 0 := by rw [t.2.2.eq_diag]; exact diag_mem_M _
  have : t = 1 := by
    ext1; ext1
    rw [t.2.2.eq_diag, Subgroup.coe_one, Units.val_one, ← diagonal_one]
    congr 1; funext i
    have h2 := (pow_M0 h0 ℓ).2 i
    rw [h1, one_apply_eq] at h2
    have h3 : ((t.1 : Mat m k) i i - 1) ^ ℓ = 0 := by rw [sub_pow_char, ← h2]; simp
    exact sub_eq_zero.1 (pow_eq_zero_iff (Fact.out : ℓ.Prime).pos.ne' |>.1 h3)
  rw [this, orderOf_one] at ht
  exact (Fact.out : ℓ.Prime).one_lt.ne ht

section Res
variable {H V : Type} [Group H] [AddCommGroup V] [Module k V] (ρ : Representation k H V)

theorem exists_coboundary_of_cocycle_vanishing_on_subgroup [Finite H] (K : Subgroup H) (hK : (K.index : k) ≠ 0) (c : H → V)
    (hc : ∀ g h, c (g * h) = ρ g (c h) + c g) (h0 : ∀ g ∈ K, c g = 0) :
    ∃ x, ∀ g, c g = ρ g x - x := by
  classical
  haveI := Fintype.ofFinite (H ⧸ K)
  refine ⟨-((K.index : k)⁻¹ • ∑ q : H ⧸ K, c q.out), fun g => ?_⟩
  have h1 : ∀ q : H ⧸ K, c (g • q).out = ρ g (c q.out) + c g := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul K (g * q.out)
    have : g • q = ((g * q.out : H) : H ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [this, hy, hc, h0 y y.2, map_zero, zero_add, hc]
  have h2 : ∑ q : H ⧸ K, c (g • q).out = ∑ q : H ⧸ K, c q.out :=
    Equiv.sum_comp (MulAction.toPerm g) (fun q : H ⧸ K => c q.out)
  simp only [h1, Finset.sum_add_distrib, Finset.sum_const, ← map_sum, Finset.card_univ] at h2
  rw [← Nat.card_eq_fintype_card, ← Subgroup.index, ← Nat.cast_smul_eq_nsmul k] at h2
  have h3 : (K.index : k) • c g = ∑ q : H ⧸ K, c q.out - ρ g (∑ q : H ⧸ K, c q.out) :=
    eq_sub_of_add_eq' h2
  rw [map_neg, map_smul, neg_sub_neg, ← smul_sub, ← h3, inv_smul_smul₀ hK]

theorem res_inj [Finite H] (K : Subgroup H) (hK : (K.index : k) ≠ 0) (c : H → V)
    (hc : ∀ g h, c (g * h) = ρ g (c h) + c g) (h0 : ∃ x, ∀ g ∈ K, c g = ρ g x - x) :
    ∃ x, ∀ g, c g = ρ g x - x := by
  obtain ⟨x, hx⟩ := h0
  obtain ⟨y, hy⟩ := exists_coboundary_of_cocycle_vanishing_on_subgroup ρ K hK (fun g => c g - (ρ g x - x))
    (fun g h => by simp only [hc, map_mul, map_sub, Module.End.mul_apply]; abel)
    (fun g hg => by simp [hx g hg])
  refine ⟨x + y, fun g => ?_⟩
  rw [map_add, sub_eq_iff_eq_add.1 (hy g)]; abel

end Res

theorem subsingleton_H1_of_torus_unitriangular (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ] (hm : 0 < m) {G H : Subgroup (GL (Fin m) k)}
    [Finite H] (hGH : G ≤ H) (hind : ¬ ℓ ∣ G.relIndex H) (hG : Simple G)
    {V : Type} [AddCommGroup V] [Module k V] (ρ : Representation k H V)
    (hyp : ∀ c : H → V, (∀ g h, c (g * h) = ρ g (c h) + c g) → (∀ t : H, t.1 ∈ Tsub G → c t = 0) →
      ∃ x, ∀ u : H, u.1 ∈ UnitriangularSubgroup₃ G → c u = ρ u x - x) :
    Subsingleton (groupCohomology.H1 (Rep.of ρ)) := by
  have hT : Tsub G ≤ H := fun g hg => hGH hg.1
  haveI : Finite G := Finite.of_injective _ (Subgroup.inclusion_injective hGH)
  haveI : Finite (Tsub G) := Finite.of_injective _ (Subgroup.inclusion_injective hT)
  have key : ∀ c : H → V, (∀ g h, c (g * h) = ρ g (c h) + c g) → ∃ x, ∀ g, c g = ρ g x - x := by
    intro c hc
    have h1 : c 1 = 0 := by simpa using hc 1 1
    obtain ⟨x, hx⟩ := exists_coboundary_of_cocycle_vanishing_on_subgroup (ρ.comp (Subgroup.inclusion hT)) ⊥
      (by rw [Subgroup.index_bot, Ne, CharP.cast_eq_zero_iff k ℓ]; exact card_T ℓ G)
      (fun t => c (Subgroup.inclusion hT t)) (fun g h => by simp only [map_mul, hc]; rfl)
      (fun g hg => by rw [Subgroup.mem_bot.1 hg, map_one, h1])
    obtain ⟨y, hy⟩ := hyp (fun g => c g - (ρ g x - x))
      (fun g h => by simp only [hc, map_mul, map_sub, Module.End.mul_apply]; abel)
      (fun t ht => sub_eq_zero.2 (hx ⟨t.1, ht⟩))
    apply res_inj ρ ((UnitriangularSubgroup₃ G).subgroupOf H) _ c hc
    · refine ⟨x + y, fun g hg => ?_⟩
      rw [map_add, sub_eq_iff_eq_add.1 (hy g hg)]; abel
    · rw [Ne, CharP.cast_eq_zero_iff k ℓ, ← Subgroup.relIndex,
        ← Subgroup.relIndex_mul_relIndex (UnitriangularSubgroup₃ G) G H (fun g hg => hg.1) hGH,
        (Fact.out : ℓ.Prime).dvd_mul]
      exact fun h => h.elim (index_U ℓ hm hG) hind
  refine ⟨fun a b => ?_⟩
  have : ∀ a : groupCohomology.H1 (Rep.of ρ), a = 0 := by
    intro a
    induction a using groupCohomology.H1_induction_on with
    | h x =>
      rw [groupCohomology.H1π_eq_zero_iff]
      obtain ⟨y, hy⟩ := key x ((groupCohomology.mem_cocycles₁_iff _).1 x.2)
      exact ⟨y, funext fun g => (hy g).symm⟩
  rw [this a, this b]

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

def KeyHom (G : Subgroup (GL (Fin m) k)) : Prop :=
  ∀ (c d : Fin m) (ψ : GL (Fin m) k → k), (∀ u ∈ UnitriangularSubgroup₃ G, ∀ v ∈ UnitriangularSubgroup₃ G, ψ (u * v) = ψ u + ψ v) →
    (∀ t ∈ Tsub G, ∀ u ∈ UnitriangularSubgroup₃ G, ψ (t * u * t⁻¹) = (t : Mat m k) c c / (t : Mat m k) d d * ψ u) →
    ∃ lam : k, ∀ u ∈ UnitriangularSubgroup₃ G, ψ u = if (d : ℕ) = c + 1 then lam * (u : Mat m k) c d else 0

def ph (o a b : Fin m) : Mat m k →ₗ[k] k where
  toFun X := X a b - if a = b then X o o else 0
  map_add' X Y := by split_ifs <;> simp; ring
  map_smul' c X := by split_ifs <;> simp; ring

theorem ph_apply (o a b : Fin m) (X : Mat m k) :
    ph o a b X = X a b - if a = b then X o o else 0 := rfl

theorem ph_eq_zero_of_mem_scalars (o a b : Fin m) {X : Mat m k} (hX : X ∈ scalars m k) : ph o a b X = 0 := by
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hX
  rw [map_smul, ph_apply]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

theorem ph_eq_of_sub_mem_scalars (o a b : Fin m) {X Y : Mat m k} (h : X - Y ∈ scalars m k) : ph o a b X = ph o a b Y := by
  rw [← sub_eq_zero, ← map_sub, ph_eq_zero_of_mem_scalars o a b h]

theorem ph_eq_zero_of_lt_height (o a b : Fin m) {h : ℤ} {Y : Mat m k} (hY : Y ∈ M m k h) (hab : (b : ℤ) - a < h) :
    ph o a b Y = 0 := by
  rw [ph_apply, hY a b hab]
  split_ifs with e
  · subst e; rw [hY o o (by omega)]; simp
  · simp

def VanishesBelowHeight (o : Fin m) (h : ℤ) (X : Mat m k) : Prop := ∀ a b : Fin m, (b : ℤ) - a < h → ph o a b X = 0

theorem VanishesBelowHeight.sub_mem {o : Fin m} {h : ℤ} {X : Mat m k} (hX : VanishesBelowHeight o h X) :
    ∃ s : k, X - s • (1 : Mat m k) ∈ M m k h := by
  refine ⟨X o o, ?_⟩
  by_cases hh : 0 < h
  all_goals
    intro a b hab
    have := hX a b hab
    rw [ph_apply] at this
    by_cases e : a = b <;> simp_all [one_apply_ne]

theorem VanishesBelowHeight.scalar {o : Fin m} {X : Mat m k} (hX : VanishesBelowHeight o m X) : X ∈ scalars m k := by
  obtain ⟨s, hs⟩ := hX.sub_mem
  exact Submodule.mem_span_singleton.2 ⟨s, (sub_eq_zero.1 (M_top hs le_rfl)).symm⟩

theorem VanishesBelowHeight.conj {o : Fin m} {h : ℤ} {X : Mat m k} (hX : VanishesBelowHeight o h X) {u : GL (Fin m) k} (hu : IsUpperUnitriangularElement u)
    {a b : Fin m} (hab : (b : ℤ) - a < h + 1) :
    ph o a b ((u : Mat m k) * X * ((u⁻¹ : GL (Fin m) k) : Mat m k)) = ph o a b X := by
  obtain ⟨s, hs⟩ := hX.sub_mem
  have h1 := conj_sub (isUpperUnitriangular_iff_sub_one_mem.1 hu) (inv_sub_one le_rfl (isUpperUnitriangular_iff_sub_one_mem.1 hu)) hs
  rw [← sub_eq_zero, ← map_sub, ← ph_eq_zero_of_lt_height o a b h1 hab]
  congr 1
  simp [mul_sub, sub_mul]

theorem ph_conj_torus (o a b : Fin m) {t : GL (Fin m) k} (ht : IsDiagonalElement t) (X : Mat m k) :
    ph o a b ((t : Mat m k) * X * ((t⁻¹ : GL (Fin m) k) : Mat m k)) =
      (t : Mat m k) a a / (t : Mat m k) b b * ph o a b X := by
  rw [ph_apply, ph_apply, ht.conj_apply, ht.conj_apply]
  split_ifs with e
  · subst e; simp [div_self (ht.ne_zero _)]
  · simp

structure Coc (G : Subgroup (GL (Fin m) k)) (C : GL (Fin m) k → Mat m k) : Prop where
  coc : ∀ u ∈ UnitriangularSubgroup₃ G, ∀ v ∈ UnitriangularSubgroup₃ G, C (u * v) -
    ((u : Mat m k) * C v * ((u⁻¹ : GL (Fin m) k) : Mat m k) + C u) ∈ scalars m k
  eqv : ∀ t ∈ Tsub G, ∀ u ∈ UnitriangularSubgroup₃ G, C (t * u * t⁻¹) -
    (t : Mat m k) * C u * ((t⁻¹ : GL (Fin m) k) : Mat m k) ∈ scalars m k

theorem Coc.step {G : Subgroup (GL (Fin m) k)} (hK : KeyHom G) {C : GL (Fin m) k → Mat m k}
    (hC : Coc G C) (o : Fin m) {h : ℤ} (hN : ∀ u ∈ UnitriangularSubgroup₃ G, VanishesBelowHeight o h (C u)) (a b : Fin m)
    (hab : (b : ℤ) - a < h + 1) : ∃ lam : k, ∀ u ∈ UnitriangularSubgroup₃ G,
      ph o a b (C u) = if (b : ℕ) = a + 1 then lam * (u : Mat m k) a b else 0 := by
  apply hK a b (fun u => ph o a b (C u))
  · intro u hu v hv
    rw [ph_eq_of_sub_mem_scalars o a b (hC.coc u hu v hv), map_add, (hN v hv).conj hu.2 hab, add_comm]
  · intro t ht u hu
    rw [ph_eq_of_sub_mem_scalars o a b (hC.eqv t ht u hu), ph_conj_torus o a b ht.2]

theorem Coc.climb {G : Subgroup (GL (Fin m) k)} (hK : KeyHom G) {C : GL (Fin m) k → Mat m k}
    (hC : Coc G C) (o : Fin m) {h : ℤ} (hN : ∀ u ∈ UnitriangularSubgroup₃ G, VanishesBelowHeight o h (C u)) (n : ℕ)
    (hn : 1 < h ∨ h + n ≤ 1) : ∀ u ∈ UnitriangularSubgroup₃ G, VanishesBelowHeight o (h + n) (C u) := by
  induction n with
  | zero => simpa using hN
  | succ n ih =>
    have ih' := ih (by omega)
    intro u hu a b hab
    by_cases e : (b : ℤ) - a < h + n
    · exact ih' u hu a b e
    · obtain ⟨lam, hl⟩ := hC.step hK o ih' a b (by push_cast at hab; omega)
      rw [hl u hu, if_neg (by push_cast at hab hn; omega)]

def cob (D : Mat m k) (u : GL (Fin m) k) : Mat m k :=
  (u : Mat m k) * D * ((u⁻¹ : GL (Fin m) k) : Mat m k) - D

theorem Coc.sub_cob {G : Subgroup (GL (Fin m) k)} {C : GL (Fin m) k → Mat m k}
    (hC : Coc G C) (d : Fin m → k) : Coc G (fun u => C u - cob (diagonal d) u) := by
  constructor
  · intro u hu v hv
    convert hC.coc u hu v hv using 1
    simp only [cob, _root_.mul_inv_rev, Units.val_mul]
    noncomm_ring
  · intro t ht u hu
    convert hC.eqv t ht u hu using 1
    have e : ∀ s : GL (Fin m) k, IsDiagonalElement s →
        (s : Mat m k) * diagonal d * ((s⁻¹ : GL (Fin m) k) : Mat m k) = diagonal d := by
      intro s hs
      ext a b
      rw [hs.conj_apply]
      by_cases e : a = b
      · subst e; simp [div_self (hs.ne_zero _)]
      · simp [diagonal_apply_ne _ e]
    have e1 := e t ht.2
    have e2 := e t⁻¹ ((Tsub G).inv_mem ht).2
    rw [inv_inv] at e2
    have e3 : cob (diagonal d) (t * u * t⁻¹) = (t : Mat m k) * ((u : Mat m k) *
        (((t⁻¹ : GL (Fin m) k) : Mat m k) * diagonal d * t) * ((u⁻¹ : GL (Fin m) k) : Mat m k)) *
        ((t⁻¹ : GL (Fin m) k) : Mat m k) - (t : Mat m k) * diagonal d * ((t⁻¹ : GL (Fin m) k) : Mat m k) := by
      rw [e1]; simp only [cob, _root_.mul_inv_rev, Units.val_mul, inv_inv, mul_assoc]
    rw [e3, e2, cob]; noncomm_ring

theorem cob_entry (d : Fin m → k) {u : GL (Fin m) k} (hu : IsUpperUnitriangularElement u) (a b : Fin m)
    (hab : (b : ℤ) - a < 2) (o : Fin m) : ph o a b (cob (diagonal d) u) =
      if (b : ℕ) = a + 1 then (d b - d a) * (u : Mat m k) a b else 0 := by
  have h1 := isUpperUnitriangular_iff_sub_one_mem.1 hu
  have hY : (u : Mat m k) * diagonal d - diagonal d * u ∈ M m k 1 := by
    have := (M m k 1).sub_mem (M_mul h1 (diag_mem_M d) le_rfl) (M_mul (diag_mem_M d) h1 le_rfl)
    convert this using 1; noncomm_ring
  have h2 := conj_sub (a := 1) (by simp) (inv_sub_one le_rfl h1) hY
  have e : cob (diagonal d) u = (1 * ((u : Mat m k) * diagonal d - diagonal d * u) *
      ((u⁻¹ : GL (Fin m) k) : Mat m k) - ((u : Mat m k) * diagonal d - diagonal d * u)) +
      ((u : Mat m k) * diagonal d - diagonal d * u) := by
    simp [cob, sub_mul, mul_assoc]
  rw [e, map_add, ph_eq_zero_of_lt_height o a b h2 hab, zero_add]
  split_ifs with hb
  · rw [ph_apply, if_neg (by rintro rfl; omega)]; simp; ring
  · exact ph_eq_zero_of_lt_height o a b hY (by omega)

theorem Coc.exists_diag {G : Subgroup (GL (Fin m) k)} (hK : KeyHom G) {C : GL (Fin m) k → Mat m k}
    (hC : Coc G C) (hm : 2 ≤ m) : ∃ d : Fin m → k, d ⟨0, by omega⟩ = 0 ∧
      ∀ u ∈ UnitriangularSubgroup₃ G, C u - cob (diagonal d) u ∈ scalars m k := by
  let o : Fin m := ⟨0, by omega⟩
  have h1 : ∀ u ∈ UnitriangularSubgroup₃ G, VanishesBelowHeight o 1 (C u) := by
    have := hC.climb hK o (h := -m) (fun u _ a b hab => by have := a.2; omega) (m + 1)
      (Or.inr (by push_cast; omega))
    simpa using this
  have h2 : ∀ i : ℕ, ∃ lam : k, ∀ a b : Fin m, (a : ℕ) = i → (b : ℕ) = a + 1 → ∀ u ∈ UnitriangularSubgroup₃ G,
      ph o a b (C u) = lam * (u : Mat m k) a b := by
    intro i
    by_cases hi : i + 1 < m
    · obtain ⟨lam, hl⟩ := hC.step hK o h1 ⟨i, by omega⟩ ⟨i + 1, hi⟩ (by simp)
      refine ⟨lam, fun a b ha hb u hu => ?_⟩
      have ea : a = ⟨i, by omega⟩ := Fin.ext ha
      have eb : b = ⟨i + 1, hi⟩ := Fin.ext (by simp; omega)
      have := hl u hu
      rw [if_pos rfl] at this
      rwa [← ea, ← eb] at this
    · exact ⟨0, fun a b ha hb => by have := b.2; omega⟩
  choose lam hlam using h2
  refine ⟨fun j => ∑ i ∈ Finset.range j, lam i, by simp, fun u hu => ?_⟩
  have h3 := (hC.sub_cob fun j => ∑ i ∈ Finset.range j, lam i).climb hK o (h := 2) (by
    intro u hu a b hab
    rw [map_sub, cob_entry _ hu.2 a b hab]
    split_ifs with hb
    · rw [hlam a a b rfl hb u hu, hb, Finset.sum_range_succ]; ring
    · rw [h1 u hu a b (by omega), sub_zero]) (m - 2) (Or.inl (by norm_num)) u hu
  have e : (2 : ℤ) + ((m - 2 : ℕ) : ℤ) = m := by omega
  rw [e] at h3
  exact h3.scalar

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

def Lead (G : Subgroup (GL (Fin m) k)) (h : ℤ) (u : GL (Fin m) k) (Y : Mat m k) : Prop :=
  u ∈ G ∧ Y ∈ M m k h ∧ (u : Mat m k) - 1 - Y ∈ M m k (h + 1)

section
variable {G : Subgroup (GL (Fin m) k)} {h j : ℤ} {u v : GL (Fin m) k} {Y Z : Mat m k}

theorem Lead.sub_one (hu : Lead G h u Y) : (u : Mat m k) - 1 ∈ M m k h := by
  have := (M m k h).add_mem (M_mono hu.2.2 (by omega)) hu.2.1
  simpa using this

theorem Lead.memU (hh : 1 ≤ h) (hu : Lead G h u Y) : u ∈ UnitriangularSubgroup₃ G :=
  ⟨hu.1, isUpperUnitriangular_iff_sub_one_mem.2 (M_mono hu.sub_one hh)⟩

theorem Lead.mul (hh : 1 ≤ h) (hu : Lead G h u Y) (hv : Lead G h v Z) : Lead G h (u * v) (Y + Z) := by
  refine ⟨G.mul_mem hu.1 hv.1, add_mem hu.2.1 hv.2.1, ?_⟩
  have := add_mem (add_mem hu.2.2 hv.2.2) (M_mul hu.sub_one hv.sub_one (by omega : h + 1 ≤ h + h))
  convert this using 1
  rw [Units.val_mul]; noncomm_ring

theorem Lead.inv (hh : 1 ≤ h) (hu : Lead G h u Y) : Lead G h u⁻¹ (-Y) := by
  refine ⟨G.inv_mem hu.1, neg_mem hu.2.1, ?_⟩
  have := neg_mem (add_mem hu.2.2
    (M_mul hu.sub_one (inv_sub_one hh hu.sub_one) (by omega : h + 1 ≤ h + h)))
  convert this using 1
  simp only [mul_sub, sub_mul, Units.mul_inv]; noncomm_ring

theorem Lead.comm (hh : 1 ≤ h) (hj : 1 ≤ j) (hu : Lead G h u Y) (hv : Lead G j v Z) :
    Lead G (h + j) (u * v * (u⁻¹ * v⁻¹)) (Y * Z - Z * Y) := by
  have hc : Y * Z - Z * Y ∈ M m k (h + j) :=
    sub_mem (M_mul hu.2.1 hv.2.1 le_rfl) (M_mul hv.2.1 hu.2.1 (by omega))
  refine ⟨G.mul_mem (G.mul_mem hu.1 hv.1) (G.mul_mem (G.inv_mem hu.1) (G.inv_mem hv.1)), hc, ?_⟩
  have hw := isUpperUnitriangular_iff_sub_one_mem.1 ((UnitriangularSubgroup₃ G).mul_mem ((UnitriangularSubgroup₃ G).inv_mem (hu.memU hh)) ((UnitriangularSubgroup₃ G).inv_mem (hv.memU hj))).2
  have hA : ((u : Mat m k) - 1) * ((v : Mat m k) - 1) - ((v : Mat m k) - 1) * ((u : Mat m k) - 1)
      ∈ M m k (h + j) :=
    sub_mem (M_mul hu.sub_one hv.sub_one le_rfl) (M_mul hv.sub_one hu.sub_one (by omega))
  have h1 := M_mul hA hw le_rfl
  have h2 := M_mul hu.2.2 hv.sub_one (by omega : h + j + 1 ≤ _)
  have h3 := M_mul hu.2.1 hv.2.2 (by omega : h + j + 1 ≤ _)
  have h4 := M_mul hv.2.2 hu.sub_one (by omega : h + j + 1 ≤ _)
  have h5 := M_mul hv.2.1 hu.2.2 (by omega : h + j + 1 ≤ _)
  have e : (v : Mat m k) * u * ((u⁻¹ * v⁻¹ : GL (Fin m) k) : Mat m k) = 1 := by
    simp [mul_assoc]
  convert add_mem h1 (sub_mem (add_mem h2 h3) (add_mem h4 h5)) using 1
  rw [Units.val_mul, Units.val_mul]
  generalize ((u⁻¹ * v⁻¹ : GL (Fin m) k) : Mat m k) = w at e ⊢
  have e2 : (((u : Mat m k) - 1) * ((v : Mat m k) - 1) - ((v : Mat m k) - 1) * ((u : Mat m k) - 1)) *
    (w - 1) = u * v * w - v * u * w - (u * v - v * u) := by noncomm_ring
  rw [e2, e]; noncomm_ring

theorem diagonal_conj_mem_filtration {t : GL (Fin m) k} (ht : IsDiagonalElement t) (hY : Y ∈ M m k h) :
    (t : Mat m k) * Y * ((t⁻¹ : GL (Fin m) k) : Mat m k) ∈ M m k h :=
  fun a b hab => by rw [ht.conj_apply, hY a b hab, mul_zero]

theorem Lead.lead_torus_conj {t : GL (Fin m) k} (ht : t ∈ Tsub G) (hu : Lead G h u Y) :
    Lead G h (t * u * t⁻¹) ((t : Mat m k) * Y * ((t⁻¹ : GL (Fin m) k) : Mat m k)) := by
  refine ⟨G.mul_mem (G.mul_mem ht.1 hu.1) (G.inv_mem ht.1), diagonal_conj_mem_filtration ht.2 hu.2.1, ?_⟩
  convert diagonal_conj_mem_filtration ht.2 hu.2.2 using 1
  simp [mul_sub, sub_mul]
end

structure RootData (G : Subgroup (GL (Fin m) k)) (F : Subfield k)
    (X : Fin m → Fin m → k → Mat m k) : Prop where
  add : ∀ a b x y, X a b (x + y) = X a b x + X a b y
  r1 : ∀ a b : Fin m, a < b → ∀ x ∈ F, ∃ u, Lead G (b - a) u (X a b x)
  r2 : ∀ h : ℤ, 1 ≤ h → ∀ u ∈ G, (u : Mat m k) - 1 ∈ M m k h → ∃ y : Fin m → Fin m → k,
    (∀ a b, y a b ∈ F) ∧ (u : Mat m k) - 1 -
      ∑ p : Fin m × Fin m, (if (p.2 : ℤ) - p.1 = h then X p.1 p.2 (y p.1 p.2) else 0) ∈ M m k (h + 1)
  r3 : ∀ a c b : Fin m, (c : ℕ) = a + 1 → c < b → ∀ x ∈ F, ∃ y ∈ F, ∃ z ∈ F,
    X a c y * X c b z - X c b z * X a c y = X a b x
  r4 : ∀ t ∈ Tsub G, ∀ a b, ∀ x ∈ F, (t : Mat m k) * X a b x * ((t⁻¹ : GL (Fin m) k) : Mat m k) =
    X a b ((t : Mat m k) a a / (t : Mat m k) b b * x)
  r6 : ∀ a b : Fin m, a < b → ∃ x ∈ F, X a b x a b ≠ 0

section
variable {G : Subgroup (GL (Fin m) k)} {F : Subfield k} {X : Fin m → Fin m → k → Mat m k}
  {ψ : GL (Fin m) k → k}

theorem RootData.upper (R : RootData G F X) (a b : Fin m) (hab : a < b) :
    ∃ u ∈ G, IsUpperUnitriangularElement u ∧ (u : Mat m k) a b ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := R.r6 a b hab
  obtain ⟨u, hu⟩ := R.r1 a b hab x hx
  refine ⟨u, hu.1, (hu.memU (by rw [Fin.lt_def] at hab; omega)).2, ?_⟩
  have := hu.2.2 a b (by omega)
  simp only [Matrix.sub_apply, one_apply_ne hab.ne, sub_zero, sub_eq_zero] at this
  rwa [this]

theorem RootData.simple (R : RootData G F X) : Simple G :=
  fun a b hab => R.upper a b (by rw [Fin.lt_def]; omega)

theorem lead_eq (hψ : ∀ u ∈ UnitriangularSubgroup₃ G, ∀ v ∈ UnitriangularSubgroup₃ G, ψ (u * v) = ψ u + ψ v) {h : ℤ} (hh : 1 ≤ h)
    (h0 : ∀ u ∈ G, (u : Mat m k) - 1 ∈ M m k (h + 1) → ψ u = 0) {u v : GL (Fin m) k} {Y : Mat m k}
    (hu : Lead G h u Y) (hv : Lead G h v Y) : ψ u = ψ v := by
  have h1 := hu.mul hh (hv.inv hh)
  have h2 := hψ _ (h1.memU hh) _ (hv.memU hh)
  rw [h0 _ h1.1 (by simpa using h1.2.2)] at h2
  simpa using h2

theorem RootData.level (R : RootData G F X)
    (hψ : ∀ u ∈ UnitriangularSubgroup₃ G, ∀ v ∈ UnitriangularSubgroup₃ G, ψ (u * v) = ψ u + ψ v) {h : ℤ} (hh : 1 ≤ h)
    (h0 : ∀ u ∈ G, (u : Mat m k) - 1 ∈ M m k (h + 1) → ψ u = 0) (lam : Mat m k →+ k)
    (hl : ∀ Y ∈ M m k (h + 1), lam Y = 0)
    (hg : ∀ a b : Fin m, (b : ℤ) - a = h → ∀ x ∈ F, ∃ u, Lead G h u (X a b x) ∧ ψ u = lam (X a b x))
    (u : GL (Fin m) k) (hu : u ∈ G) (hu' : (u : Mat m k) - 1 ∈ M m k h) :
    ψ u = lam ((u : Mat m k) - 1) := by
  obtain ⟨y, hy, hy'⟩ := R.r2 h hh u hu hu'
  have hone : ∃ u, Lead G h u 0 ∧ ψ u = lam 0 :=
    ⟨1, ⟨G.one_mem, zero_mem _, by simp⟩, by rw [map_zero]; exact h0 1 G.one_mem (by simp)⟩
  obtain ⟨v, hv, hv'⟩ := Finset.sum_induction
    (fun p : Fin m × Fin m => if (p.2 : ℤ) - p.1 = h then X p.1 p.2 (y p.1 p.2) else 0)
    (fun Y => ∃ u, Lead G h u Y ∧ ψ u = lam Y) (s := Finset.univ)
    (by
      rintro Y Z ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
      exact ⟨a * b, ha.mul hh hb, by rw [hψ _ (ha.memU hh) _ (hb.memU hh), ha', hb', map_add]⟩)
    hone (by
      intro p _
      split_ifs with e
      · exact hg _ _ e _ (hy _ _)
      · exact hone)
  rw [lead_eq hψ hh h0 ⟨hu, hv.2.1, hy'⟩ hv, hv', eq_comm, ← sub_eq_zero, ← map_sub, hl _ hy']

theorem RootData.frattini (R : RootData G F X)
    (hψ : ∀ u ∈ UnitriangularSubgroup₃ G, ∀ v ∈ UnitriangularSubgroup₃ G, ψ (u * v) = ψ u + ψ v) :
    ∀ u ∈ G, (u : Mat m k) - 1 ∈ M m k 2 → ψ u = 0 := by
  have h1 : ψ 1 = 0 := by simpa using hψ 1 (one_mem _) 1 (one_mem _)
  have hinv : ∀ u ∈ UnitriangularSubgroup₃ G, ψ u⁻¹ = -ψ u := fun u hu => by
    have := hψ u hu u⁻¹ (inv_mem hu)
    rw [mul_inv_cancel, h1] at this
    exact eq_neg_of_add_eq_zero_right this.symm
  have : ∀ n : ℕ, ∀ h : ℤ, 2 ≤ h → m ≤ h + n → ∀ u ∈ G, (u : Mat m k) - 1 ∈ M m k h → ψ u = 0 := by
    intro n
    induction n with
    | zero =>
      intro h _ hn u _ hu
      have : u = 1 := Units.ext (sub_eq_zero.1 (M_top hu (by simpa using hn)))
      rw [this, h1]
    | succ n ih =>
      intro h hh hn u hu hu'
      refine R.level hψ (by omega) (ih (h + 1) (by omega) (by push_cast at hn; omega)) 0
        (fun _ _ => rfl) ?_ u hu hu'
      intro a b hab x hx
      let c : Fin m := ⟨a + 1, by have := b.2; omega⟩
      have hc : (c : ℕ) = a + 1 := rfl
      have hcb : c < b := by rw [Fin.lt_def]; omega
      obtain ⟨y, hy, z, hz, e⟩ := R.r3 a c b hc hcb x hx
      obtain ⟨v, hv⟩ := R.r1 a c (by rw [Fin.lt_def]; omega) y hy
      obtain ⟨w, hw⟩ := R.r1 c b hcb z hz
      have h2 := hv.comm (by omega) (by omega) hw
      rw [e, show (c : ℤ) - a + (b - c) = h by omega] at h2
      have hv' := hv.memU (by omega)
      have hw' := hw.memU (by omega)
      refine ⟨_, h2, ?_⟩
      rw [hψ _ (mul_mem hv' hw') _ (mul_mem (inv_mem hv') (inv_mem hw')), hψ _ hv' _ hw',
        hψ _ (inv_mem hv') _ (inv_mem hw'), hinv _ hv', hinv _ hw']
      simp only [AddMonoidHom.zero_apply]; ring
  exact this m 2 le_rfl (by omega)

def R5 (G : Subgroup (GL (Fin m) k)) (F : Subfield k) (X : Fin m → Fin m → k → Mat m k) : Prop :=
  ∀ (c d : Fin m) (Φ : Mat m k → k),
    (∀ a b : Fin m, (b : ℕ) = a + 1 → ∀ x ∈ F, ∀ y ∈ F,
      Φ (X a b (x + y)) = Φ (X a b x) + Φ (X a b y)) →
    (∀ t ∈ Tsub G, ∀ a b : Fin m, (b : ℕ) = a + 1 → ∀ x ∈ F,
      Φ (X a b ((t : Mat m k) a a / (t : Mat m k) b b * x)) =
        (t : Mat m k) c c / (t : Mat m k) d d * Φ (X a b x)) →
    ∃ lam : k, ∀ a b : Fin m, (b : ℕ) = a + 1 → ∀ x ∈ F,
      Φ (X a b x) = if (d : ℕ) = c + 1 then lam * X a b x c d else 0

theorem RootData.keyHom (R : RootData G F X) (h5 : R5 G F X) : KeyHom G := by
  classical
  intro c d ψ hψ hT
  have h0 := R.frattini hψ
  let Φ : Mat m k → k := fun Y => if h : ∃ u, Lead G 1 u Y then ψ h.choose else 0
  have hΦ : ∀ u Y, Lead G 1 u Y → Φ Y = ψ u := by
    intro u Y hu
    have h : ∃ u, Lead G 1 u Y := ⟨u, hu⟩
    simp only [Φ, dif_pos h]
    exact lead_eq hψ le_rfl h0 h.choose_spec hu
  have r1 : ∀ a b : Fin m, (b : ℕ) = a + 1 → ∀ x ∈ F, ∃ u, Lead G 1 u (X a b x) := by
    intro a b hab x hx
    have := R.r1 a b (by rw [Fin.lt_def]; omega) x hx
    rwa [show (b : ℤ) - a = 1 by omega] at this
  obtain ⟨lam, hl⟩ := h5 c d Φ
    (by
      intro a b hab x hx y hy
      obtain ⟨u, hu⟩ := r1 a b hab x hx
      obtain ⟨v, hv⟩ := r1 a b hab y hy
      rw [R.add, hΦ _ _ (hu.mul le_rfl hv), hΦ _ _ hu, hΦ _ _ hv,
        hψ _ (hu.memU le_rfl) _ (hv.memU le_rfl)])
    (by
      intro t ht a b hab x hx
      obtain ⟨u, hu⟩ := r1 a b hab x hx
      rw [← R.r4 t ht a b x hx, hΦ _ _ (hu.lead_torus_conj ht), hΦ _ _ hu, hT t ht u (hu.memU le_rfl)])
  refine ⟨lam, fun u hu => ?_⟩
  let L : Mat m k →+ k :=
    { toFun := fun Y => if (d : ℕ) = c + 1 then lam * Y c d else 0
      map_zero' := by simp
      map_add' := by intro Y Z; split_ifs <;> simp [mul_add] }
  have hL : ∀ Y, L Y = if (d : ℕ) = c + 1 then lam * Y c d else 0 := fun _ => rfl
  rw [R.level hψ le_rfl h0 L ?_ ?_ u hu.1 (isUpperUnitriangular_iff_sub_one_mem.1 hu.2), hL]
  · split_ifs with e
    · rw [Matrix.sub_apply, one_apply_ne (by rintro rfl; omega), sub_zero]
    · rfl
  · intro Y hY
    rw [hL]
    split_ifs with e
    · rw [hY c d (by omega), mul_zero]
    · rfl
  · intro a b hab x hx
    obtain ⟨v, hv⟩ := r1 a b (by omega) x hx
    exact ⟨v, hv, by rw [← hΦ _ _ hv, hl a b (by omega) x hx, hL]⟩
end

end ResidualImage
end
section
namespace ResidualImage
open Matrix Polynomial
variable {k : Type} [Field k] {m : ℕ}

def Good (σ : Mat m k) : Prop := ∃ s : Finset k, aeval σ (∏ α ∈ s, (X - C α)) = 0

def GoodSpan (H : Subgroup (GL (Fin m) k)) : Prop :=
  Submodule.span k {x : Mat m k | ∃ σ ∈ H, (σ : Mat m k) = x ∧ Good x} = ⊤

theorem Good.semisimple {σ : Mat m k} (h : Good σ) : Module.End.IsSemisimple (toLin' σ) := by
  obtain ⟨s, hs⟩ := h
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (p := ∏ α ∈ s, (X - C α))
  · exact (separable_prod_X_sub_C_iff'.2 (fun _ _ _ _ h => h)).squarefree
  · have := aeval_algHom_apply (toLinAlgEquiv' : Mat m k ≃ₐ[k] _) σ (∏ α ∈ s, (X - C α))
    rw [hs, map_zero] at this
    exact this

theorem good_of_semisimple {σ : Mat m k} (h : Module.End.IsSemisimple (toLin' σ))
    (hs : (charpoly σ).Splits) : Good σ := by
  classical
  have h1 : Squarefree (minpoly k σ) := by
    rw [← Matrix.minpoly_toLin']; exact h.minpoly_squarefree
  have h2 : (minpoly k σ).Splits := hs.of_dvd (charpoly_monic σ).ne_zero (minpoly_dvd_charpoly σ)
  have h3 := h2.eq_prod_roots_of_monic (minpoly.monic (Matrix.isIntegral σ))
  have h4 : (minpoly k σ).roots.Nodup := by
    rw [Multiset.nodup_iff_count_le_one]
    intro a
    rw [count_roots]
    by_contra h
    have h5 := (pow_dvd_pow (X - C a) (show 2 ≤ _ by omega)).trans (pow_rootMultiplicity_dvd (minpoly k σ) a)
    exact not_isUnit_X_sub_C a (h1 _ (by rwa [← sq]))
  refine ⟨(minpoly k σ).roots.toFinset, ?_⟩
  rw [Finset.prod, Multiset.toFinset_val, h4.dedup, ← h3, minpoly.aeval]

def matrixConjAlgHom₂ (P : GL (Fin m) k) : Mat m k →ₐ[k] Mat m k :=
  AlgHom.ofLinearMap (ad ⊤ ⟨P, trivial⟩) (by simp [ad]) (by intro x y; simp [ad, mul_assoc])

theorem matrixConjAlgHom_apply (P : GL (Fin m) k) (x : Mat m k) :
    matrixConjAlgHom₂ P x = (P : Mat m k) * x * ((P⁻¹ : GL (Fin m) k) : Mat m k) := by
  simp [matrixConjAlgHom₂, ad, mul_assoc]

theorem Good.conj {σ : Mat m k} (h : Good σ) (P : GL (Fin m) k) : Good (matrixConjAlgHom₂ P σ) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s, by rw [aeval_algHom_apply, hs, map_zero]⟩

theorem good_diag (d : Fin m → k) : Good (diagonal d) := by
  classical
  refine ⟨Finset.univ.image d, ?_⟩
  have := aeval_algHom_apply (diagonalAlgHom k : (Fin m → k) →ₐ[k] Mat m k) d
    (∏ α ∈ Finset.univ.image d, (X - C α))
  rw [diagonalAlgHom_apply] at this
  rw [this]
  refine (congrArg _ ?_).trans (map_zero _)
  funext i
  simp only [map_prod, map_sub, aeval_X, aeval_C, Finset.prod_apply, Pi.zero_apply]
  exact Finset.prod_eq_zero (Finset.mem_image_of_mem d (Finset.mem_univ i)) (by simp)

theorem Good.proj {σ : Mat m k} (h : Good σ) {w : Mat m k} (hw : trace (σ * w) ≠ 0) :
    ∃ α, Module.End.HasEigenvalue (toLin' σ) α ∧ ∃ e, IsEigenProj σ e α ∧ trace (e * w) ≠ 0 := by
  classical
  obtain ⟨s, hs⟩ := h
  have hne : s.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    rw [Finset.prod_empty, map_one] at hs
    apply hw
    rw [← one_mul (σ * w), hs, zero_mul, trace_zero]
  let e : k → Mat m k := fun α => aeval σ (Lagrange.basis s id α)
  have h1 : ∑ α ∈ s, e α = 1 := by
    rw [← map_sum, Lagrange.sum_basis (Set.injOn_id _) hne, map_one]
  have h2 : ∀ α, e α * σ = σ * e α := by
    intro α
    have : aeval σ (Lagrange.basis s id α * X) = aeval σ (X * Lagrange.basis s id α) := by
      rw [mul_comm]
    simpa using this
  have h3 : ∀ α ∈ s, σ * e α = α • e α := by
    intro α hα
    have : aeval σ ((X - C α) * Lagrange.basis s id α) = 0 := by
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hα, ← Lagrange.nodal_erase_eq_nodal_div hα,
        mul_left_comm]
      have := Lagrange.nodal_eq_mul_nodal_erase (v := id) hα
      rw [id] at this
      rw [← this, map_mul, Lagrange.nodal]
      simp only [id, hs, mul_zero]
    rw [map_mul, map_sub, aeval_X, aeval_C, sub_mul, sub_eq_zero, ← Algebra.smul_def] at this
    exact this
  have h4 : σ * w = ∑ α ∈ s, α • (e α * w) := by
    rw [← mul_one σ, ← h1, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun α hα => by rw [h3 α hα, smul_mul_assoc]
  rw [h4, trace_sum] at hw
  obtain ⟨α, hα, hα'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h5 : trace (e α * w) ≠ 0 := fun h => hα' (by rw [trace_smul, h, smul_zero])
  have h6 : ∀ v, σ *ᵥ (e α *ᵥ v) = α • (e α *ᵥ v) := fun v => by
    rw [mulVec_mulVec, h3 α hα, smul_mulVec]
  have h7 : ∀ v, σ *ᵥ v = α • v → e α *ᵥ v = v := by
    intro v hv
    conv_rhs => rw [← one_mulVec v, ← h1, sum_mulVec]
    rw [Finset.sum_eq_single_of_mem α hα]
    intro β hβ hβ'
    have : β • (e β *ᵥ v) = α • (e β *ᵥ v) := by
      rw [← smul_mulVec, ← h3 β hβ, ← h2, ← mulVec_mulVec, hv, mulVec_smul]
    rw [← sub_eq_zero, ← sub_smul] at this
    exact (smul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hβ')
  refine ⟨α, ?_, e α, ⟨?_, h2 α, fun v => ⟨fun hv => by rw [← hv, h6], h7 v⟩⟩, h5⟩
  · have : ∃ v, e α *ᵥ v ≠ 0 := by
      by_contra h
      push Not at h
      have : e α = 0 := ext_of_mulVec_single fun i => by rw [h, zero_mulVec]
      exact h5 (by rw [this, zero_mul, trace_zero])
    obtain ⟨v, hv⟩ := this
    exact Module.End.hasEigenvalue_of_hasEigenvector
      ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply, h6]), hv⟩
  · exact ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, h7 _ (h6 _)]

theorem GoodSpan.traceCond {H : Subgroup (GL (Fin m) k)} (h : GoodSpan H) : TraceCond H := by
  intro W hW
  have : W.toSubmodule ≠ ⊥ := fun e => hW.1 (Subrepresentation.toSubmodule_injective e)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff _).1 this
  have : ∃ σ ∈ H, Good (σ : Mat m k) ∧ trace ((σ : Mat m k) * w) ≠ 0 := by
    by_contra hc
    push Not at hc
    have h1 : ∀ x : Mat m k, trace (x * w) = 0 := by
      intro x
      have hx : x ∈ Submodule.span k {x : Mat m k | ∃ σ ∈ H, (σ : Mat m k) = x ∧ Good x} := by
        rw [h]; trivial
      induction hx using Submodule.span_induction with
      | mem x hx => obtain ⟨σ, h1, rfl, h2⟩ := hx; exact hc σ h1 h2
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul, trace_add, hx, hy, add_zero]
      | smul a x _ hx => rw [smul_mul_assoc, trace_smul, hx, smul_zero]
    exact hw0 (Matrix.ext_iff_trace_mul_left.2 fun x => by rw [h1, mul_zero, trace_zero])
  obtain ⟨σ, h1, h2, h3⟩ := this
  obtain ⟨α, h4, e, h5, h6⟩ := h2.proj h3
  exact ⟨σ, h1, h2.semisimple, α, h4, e, h5, w, hw, h6⟩

theorem GoodSpan.semisimpleSpan {H : Subgroup (GL (Fin m) k)} (h : GoodSpan H) : SemisimpleSpan H :=
  eq_top_mono (Submodule.span_mono (by
    rintro _ ⟨σ, h1, h2, h3⟩; exact ⟨σ, h1, h2, h3.semisimple⟩)) h

theorem spanSuffices : SpanSuffices := fun _ _ _ _ hs h =>
  GoodSpan.traceCond (eq_top_mono (Submodule.span_mono (by
    rintro _ ⟨σ, h1, rfl, h3⟩; exact ⟨σ, h1, rfl, good_of_semisimple h3 (hs σ h1)⟩)) h)

end ResidualImage
end
section
namespace ResidualImage
open Matrix
variable {k : Type} [Field k] {m : ℕ}

def chi (G : Subgroup (GL (Fin m) k)) (a b : Fin m) : Tsub G →* k where
  toFun t := (t.1 : Mat m k) a a / (t.1 : Mat m k) b b
  map_one' := by simp
  map_mul' s t := by
    rw [Subgroup.coe_mul, s.2.2.mul_apply, s.2.2.mul_apply, mul_div_mul_comm]

def torusDiagonalEntryChar (G : Subgroup (GL (Fin m) k)) (a : Fin m) : Tsub G →* k where
  toFun t := (t.1 : Mat m k) a a
  map_one' := by simp
  map_mul' s t := by rw [Subgroup.coe_mul, s.2.2.mul_apply]

theorem goodSpan_of {G : Subgroup (GL (Fin m) k)}
    (hw : ∀ a b c d : Fin m, a ≠ b → chi G a b = chi G c d → c = a ∧ d = b)
    (hu : ∀ i j : Fin m, i ≠ j → ∃ u ∈ G, (u : Mat m k) j i ≠ 0 ∧
      ((u⁻¹ : GL (Fin m) k) : Mat m k) j j ≠ 0) : GoodSpan G := by
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  let w : Mat m k := of fun i j => φ (single j i 1)
  have hφw : ∀ x, φ x = trace (x * w) := by
    intro x
    conv_lhs => rw [matrix_eq_sum_single x]
    simp only [map_sum, trace, diag, mul_apply, w, of_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have h0 : ∀ σ ∈ G, Good (σ : Mat m k) → trace ((σ : Mat m k) * w) = 0 := fun σ h1 h2 => by
    rw [← hφw]; exact hφ (Submodule.subset_span ⟨σ, h1, rfl, h2⟩)
  have hind1 : LinearIndependent k (fun a : Fin m => (torusDiagonalEntryChar G a : Tsub G → k)) := by
    refine (linearIndependent_monoidHom (Tsub G) k).comp (torusDiagonalEntryChar G) fun a b hab => ?_
    by_contra h
    have := hw a b b b h (MonoidHom.ext fun t => by
      have : (t.1 : Mat m k) a a = (t.1 : Mat m k) b b := DFunLike.congr_fun hab t
      change (t.1 : Mat m k) a a / (t.1 : Mat m k) b b = (t.1 : Mat m k) b b / (t.1 : Mat m k) b b
      rw [this])
    exact h this.1.symm
  have hdiag : ∀ g ∈ G, ∀ s, matrixConjAlgHom₂ g w s s = 0 := by
    intro g hg
    apply Fintype.linearIndependent_iff.1 hind1
    funext t
    have h1 := h0 (g⁻¹ * t.1 * g) (G.mul_mem (G.mul_mem (G.inv_mem hg) t.2.1) hg) (by
      have := (good_diag fun i => (t.1 : Mat m k) i i).conj g⁻¹
      rw [← t.2.2.eq_diag, matrixConjAlgHom_apply, inv_inv] at this
      exact this)
    rw [Units.val_mul, Units.val_mul, mul_assoc, mul_assoc, trace_mul_comm, mul_assoc,
      ← matrixConjAlgHom_apply, t.2.2.eq_diag] at h1
    rw [Finset.sum_apply, Pi.zero_apply, ← h1]
    simp only [trace, diag, diagonal_mul]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have hd : ∀ s, w s s = 0 := fun s => by simpa [matrixConjAlgHom_apply] using hdiag 1 G.one_mem s
  have hind2 : LinearIndependent k
      (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => (chi G p.1.1 p.1.2 : Tsub G → k)) := by
    refine (linearIndependent_monoidHom (Tsub G) k).comp
      (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} => chi G p.1.1 p.1.2) fun p p' h => ?_
    have := hw _ _ _ _ p.2 h
    exact Subtype.ext (Prod.ext this.1.symm this.2.symm)
  have hoff : ∀ i j, i ≠ j → w i j = 0 := by
    intro i j hij
    obtain ⟨u, hu1, hu2, hu3⟩ := hu i j hij
    have := Fintype.linearIndependent_iff.1 hind2 (fun p => (u : Mat m k) j p.1.1 * w p.1.1 p.1.2 *
      ((u⁻¹ : GL (Fin m) k) : Mat m k) p.1.2 j) (by
      funext t
      have h1 := hdiag (u * t.1) (G.mul_mem hu1 t.2.1) j
      have e : matrixConjAlgHom₂ (u * t.1) w = (u : Mat m k) * ((t.1 : Mat m k) * w *
          ((t.1⁻¹ : GL (Fin m) k) : Mat m k)) * ((u⁻¹ : GL (Fin m) k) : Mat m k) := by
        simp only [matrixConjAlgHom_apply, _root_.mul_inv_rev, Units.val_mul, mul_assoc]
      rw [e, mul_apply] at h1
      simp only [mul_apply (M := (u : Mat m k)), t.2.2.conj_apply, Finset.sum_mul] at h1
      rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← Fintype.sum_subtype_add_sum_subtype
        (fun p : Fin m × Fin m => p.1 ≠ p.2), Finset.sum_eq_zero (s := Finset.univ)
          (ι := {p : Fin m × Fin m // ¬ p.1 ≠ p.2}) (fun p _ => by
            rw [← not_not.1 p.2, hd]; simp), add_zero] at h1
      rw [Finset.sum_apply, Pi.zero_apply, ← h1]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, chi, MonoidHom.coe_mk, OneHom.coe_mk]
      ring) ⟨(i, j), hij⟩
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hu3)).resolve_left hu2
  apply hφ0
  ext1 x
  have : w = 0 := by
    ext i j
    by_cases h : i = j
    · rw [h, hd]; rfl
    · exact hoff i j h
  rw [hφw, this]; simp

theorem GoodSpan.conj {G H : Subgroup (GL (Fin m) k)} (h : GoodSpan G) (P : GL (Fin m) k)
    (hGH : G.map (MulAut.conj P).toMonoidHom ≤ H) : GoodSpan H := by
  rw [GoodSpan, eq_top_iff]
  intro x _
  have e : x = matrixConjAlgHom₂ P (matrixConjAlgHom₂ P⁻¹ x) := by simp [matrixConjAlgHom_apply, mul_assoc]
  have hx : matrixConjAlgHom₂ P⁻¹ x ∈ Submodule.span k {x : Mat m k | ∃ σ ∈ G, (σ : Mat m k) = x ∧ Good x} := by
    rw [h]; trivial
  have := Submodule.apply_mem_span_image_of_mem_span (matrixConjAlgHom₂ P).toLinearMap hx
  rw [e]
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨σ, h1, rfl, h2⟩, rfl⟩
  exact ⟨P * σ * P⁻¹, hGH ⟨σ, h1, rfl⟩, (matrixConjAlgHom_apply P _).symm, h2.conj P⟩

end ResidualImage
end
