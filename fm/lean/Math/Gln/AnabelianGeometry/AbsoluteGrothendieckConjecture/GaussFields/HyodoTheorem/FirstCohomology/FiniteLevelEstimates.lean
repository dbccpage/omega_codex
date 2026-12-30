import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.TowerApproximation

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

open AbsoluteGrothendieck.GaussFields.KummerTowerAverages

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [CharZero CC]
  [IsUltrametricDist CC]

def isCharacterComponents (S : gaussFieldSetting p CC) (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (m0 : ℕ)
    (s : Fin S.g → isometricAutFixing S.FF) (k : ℕ) (comp : (Fin S.g → Fin (p ^ k)) → CC → CC) : Prop :=
  (∀ b, ∀ a ∈ rootTowerLevel S r (m0 + k), comp b a ∈ rootTowerLevel S r (m0 + k) ∧
    ‖comp b a‖ ≤ ‖S.de‖⁻¹ * ‖a‖) ∧
  (∀ b, ∀ a ∈ rootTowerLevel S r (m0 + k), ∀ a' ∈ rootTowerLevel S r (m0 + k),
    comp b (a - a') = comp b a - comp b a') ∧
  (∀ a ∈ rootTowerLevel S r (m0 + k), ∑ b, comp b a = a) ∧
  (∀ b j, ∀ a ∈ rootTowerLevel S r (m0 + k), (s j).1 (comp b a) = ε k ^ (b j : ℕ) * comp b a) ∧
  (∀ b j, ∀ a ∈ rootTowerLevel S r (m0 + k), comp b ((s j).1 a) = ε k ^ (b j : ℕ) * comp b a) ∧
  (∀ a ∈ rootTowerLevel S r (m0 + k), comp 0 a ∈ rootTowerLevel S r m0)

def hasCharacterComponents (S : gaussFieldSetting p CC) : Prop :=
  ∀ (ε : ℕ → CC) (r : Fin S.g → ℕ → CC) (κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]),
    isKummerData S ε r κ → ∀ (m0 : ℕ) (s : Fin S.g → isometricAutFixing S.FF), isKummerDualGenerators S κ m0 s → ∀ k : ℕ,
    ∃ comp : (Fin S.g → Fin (p ^ k)) → CC → CC, isCharacterComponents S ε r m0 s k comp

theorem le_mul_of_mul_le_of_inv_le {A Q z : ℝ} (hp : 0 < (p : ℝ)) (hz : (p : ℝ)⁻¹ ≤ z) (hA : 0 ≤ A)
    (h : A * z ≤ Q) : A ≤ p * Q := by
  have h1 : A * (p : ℝ)⁻¹ ≤ Q := le_trans (mul_le_mul_of_nonneg_left hz hA) h
  have h2 : A = (A * (p : ℝ)⁻¹) * p := by field_simp
  rw [h2]
  nlinarith

section kd

variable (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
  {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (h : isKummerData S ε r κ)

include h in
theorem Gm_maps (σ : isometricAutFixing S.FF) (n : ℕ) : ∀ a ∈ rootTowerLevel S r n, σ.1 a ∈ rootTowerLevel S r n :=
  maps_rootTowerLevel_of_mul_root S σ r n (fun i => ⟨_, pow_mem (eps_mem_FF S h n) _, (h.2 i).2 σ n⟩)

include h in
theorem mem_rootTowerLevel_of_mem_FF₂ (n : ℕ) {a : CC} (ha : a ∈ S.FF) : a ∈ rootTowerLevel S r n :=
  subset_closure (Subfield.subset_closure (Or.inl ha))

include h in
theorem zeta_facts (k : ℕ) (b : Fin (p ^ k)) (hb : b ≠ 0) :
    ε k ^ (b : ℕ) ≠ 1 ∧ (ε k ^ (b : ℕ)) ^ (p ^ k) = 1 := by
  have hpr := isCompatibleRootsOfUnity_isPrimitiveRoot h.1 k
  have hb' : (b : ℕ) ≠ 0 := by
    intro h0
    apply hb
    ext
    simp [h0]
  refine ⟨hpr.pow_ne_one_of_pos_of_lt hb' b.isLt, ?_⟩
  rw [← pow_mul, mul_comm, pow_mul, hpr.pow_eq_one, one_pow]

theorem exists_apply_ne_zero_of_fin_ne_zero {g N : ℕ} [NeZero N] {b : Fin g → Fin N} (hb : b ≠ 0) : ∃ j, b j ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hb (funext hall)

variable {m0 : ℕ} {s : Fin S.g → isometricAutFixing S.FF} {k : ℕ} {comp : (Fin S.g → Fin (p ^ k)) → CC → CC}

include h in
theorem norm_sub_component_zero_le (hc : isCharacterComponents S ε r m0 s k comp) {u : CC} (hu : u ∈ rootTowerLevel S r (m0 + k))
    (γ : Fin S.g → CC) (hγ : ∀ l, γ l ∈ rootTowerLevel S r (m0 + k))
    (hγs : ∀ j l, (s j).1 (γ l) = γ l) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ l, ‖(s l).1 u - u - γ l‖ ≤ D) : ‖u - comp 0 u‖ ≤ p * ‖S.de‖⁻¹ * D := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  set L := rootTowerLevelSubfield S r (m0 + k)
  have hsL : ∀ j, (s j).1 u ∈ rootTowerLevel S r (m0 + k) := fun j => Gm_maps S h (s j) _ u hu
  have e : u - comp 0 u = ∑ b ∈ Finset.univ.erase 0, comp b u := by
    have := h3 u hu
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at this
    linear_combination -this
  rw [e]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro b hb
  have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
  obtain ⟨j, hj⟩ := exists_apply_ne_zero_of_fin_ne_zero hb0
  obtain ⟨hz1, hzp⟩ := zeta_facts S h k (b j) hj
  set ζ := ε k ^ ((b j : Fin (p ^ k)) : ℕ) with hζ
  have hzb := inv_le_norm_rootOfUnity_sub_one S.norm_p hzp hz1
  have hw : (s j).1 u - u ∈ rootTowerLevel S r (m0 + k) := L.sub_mem (hsL j) hu
  have hcγ : comp b (γ j) = 0 := by
    have := h5 b j (γ j) (hγ j)
    rw [hγs j j] at this
    have h0 : (ζ - 1) * comp b (γ j) = 0 := by rw [sub_mul, one_mul, ← this, sub_self]
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact absurd (sub_eq_zero.1 h0) hz1
    · exact h0
  have key : comp b ((s j).1 u - u - γ j) = (ζ - 1) * comp b u := by
    rw [h2 b _ hw _ (hγ j), hcγ, sub_zero, h2 b _ (hsL j) _ hu, h5 b j u hu]
    ring
  have hbd := (h1 b _ (L.sub_mem hw (hγ j))).2
  rw [key, norm_mul] at hbd
  have hA : ‖comp b u‖ * ‖ζ - 1‖ ≤ ‖S.de‖⁻¹ * D := by
    rw [mul_comm]
    exact le_trans hbd (mul_le_mul_of_nonneg_left (hD j) (by positivity))
  have := le_mul_of_mul_le_of_inv_le hpos hzb (norm_nonneg _) hA
  linarith

include h in
theorem exists_approx_coboundary_of_components (hc : isCharacterComponents S ε r m0 s k comp) (c : Fin S.g → CC)
    (hcL : ∀ l, c l ∈ rootTowerLevel S r (m0 + k)) (T D : ℝ) (hT0 : 0 ≤ T) (hD0 : 0 ≤ D)
    (hcT : ∀ l, ‖c l‖ ≤ T)
    (hcD : ∀ j l, ‖((s j).1 (c l) - c l) - ((s l).1 (c j) - c j)‖ ≤ D) :
    ∃ X ∈ rootTowerLevel S r (m0 + k), ‖X‖ ≤ p * ‖S.de‖⁻¹ * T ∧
      ∀ l, ‖c l - comp 0 (c l) - ((s l).1 X - X)‖ ≤ p * ‖S.de‖⁻¹ * D := by
  classical
  have hp := (Fact.out : p.Prime)
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hc
  set L := rootTowerLevelSubfield S r (m0 + k)
  have hεL : ε k ∈ rootTowerLevel S r (m0 + k) := mem_rootTowerLevel_of_mem_FF₂ S h _ (eps_mem_FF S h k)
  let tb : (Fin S.g → Fin (p ^ k)) → CC := fun b =>
    if hb : ∃ j, b j ≠ 0 then (ε k ^ ((b hb.choose : Fin (p ^ k)) : ℕ) - 1)⁻¹ * comp b (c hb.choose)
    else 0
  have hzFF : ∀ n : ℕ, (ε k ^ n - 1)⁻¹ ∈ S.FF := fun n =>
    S.FF.inv_mem (S.FF.sub_mem (S.FF.pow_mem (eps_mem_FF S h k) n) S.FF.one_mem)
  have htL : ∀ b, tb b ∈ rootTowerLevel S r (m0 + k) := by
    intro b
    simp only [tb]
    split_ifs with hb
    · exact L.mul_mem (mem_rootTowerLevel_of_mem_FF₂ S h _ (hzFF _)) (h1 b _ (hcL _)).1
    · exact L.zero_mem
  refine ⟨∑ b ∈ Finset.univ.erase 0, tb b, L.sum_mem (fun b _ => htL b), ?_, ?_⟩
  · apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro b hb
    simp only [tb]
    split_ifs with hb'
    · set j := hb'.choose
      obtain ⟨hz1, hzp⟩ := zeta_facts S h k (b j) hb'.choose_spec
      have hzb := inv_le_norm_rootOfUnity_sub_one S.norm_p hzp hz1
      rw [norm_mul, norm_inv]
      have hcb := (h1 b _ (hcL j)).2
      have hq : ‖comp b (c j)‖ * ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ) - 1‖ ≤ ‖S.de‖⁻¹ * T := by
        have : ‖comp b (c j)‖ ≤ ‖S.de‖⁻¹ * T :=
          le_trans hcb (mul_le_mul_of_nonneg_left (hcT j) (by positivity))
        have hle1 : ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ) - 1‖ ≤ 1 := by
          have hn : ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ)‖ = 1 := by
            have : ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ)‖ ^ (p ^ k) = 1 := by
              rw [← norm_pow, hzp, norm_one]
            exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ hp.ne_zero)).1 this
          calc _ ≤ max ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ)‖ ‖(1 : CC)‖ := by
                rw [sub_eq_add_neg, ← norm_neg (1 : CC)]
                exact IsUltrametricDist.norm_add_le_max _ _
            _ = 1 := by rw [hn, norm_one, max_self]
        nlinarith [norm_nonneg (comp b (c j))]
      have := le_mul_of_mul_le_of_inv_le hpos hzb (norm_nonneg _) hq
      have hz0 : 0 < ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ) - 1‖ := lt_of_lt_of_le (by positivity) hzb
      rw [mul_comm]
      calc ‖comp b (c j)‖ * ‖ε k ^ ((b j : Fin (p ^ k)) : ℕ) - 1‖⁻¹
          ≤ ‖comp b (c j)‖ * p := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
            rw [inv_le_comm₀ hz0 hpos]
            exact hzb
        _ ≤ p * ‖S.de‖⁻¹ * T := by
            have hcb' : ‖comp b (c j)‖ ≤ ‖S.de‖⁻¹ * T :=
              le_trans hcb (mul_le_mul_of_nonneg_left (hcT j) (by positivity))
            nlinarith
    · rw [norm_zero]; positivity
  · intro l
    have e1 : c l - comp 0 (c l) = ∑ b ∈ Finset.univ.erase 0, comp b (c l) := by
      have := h3 (c l) (hcL l)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at this
      linear_combination -this
    rw [e1, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
    intro b hb
    have hb0 : b ≠ 0 := Finset.ne_of_mem_erase hb
    have hex := exists_apply_ne_zero_of_fin_ne_zero hb0
    simp only [tb, dif_pos hex]
    set j := hex.choose
    obtain ⟨hz1, hzp⟩ := zeta_facts S h k (b j) hex.choose_spec
    have hzb := inv_le_norm_rootOfUnity_sub_one S.norm_p hzp hz1
    set ζ := ε k ^ ((b j : Fin (p ^ k)) : ℕ) with hζ
    rw [map_mul, isometricAutFixing_fix (s l) (hzFF _), h4 b l _ (hcL j)]
    have hw1 : (s j).1 (c l) - c l ∈ rootTowerLevel S r (m0 + k) :=
      L.sub_mem (Gm_maps S h (s j) _ _ (hcL l)) (hcL l)
    have hw2 : (s l).1 (c j) - c j ∈ rootTowerLevel S r (m0 + k) :=
      L.sub_mem (Gm_maps S h (s l) _ _ (hcL j)) (hcL j)
    have key : comp b (((s j).1 (c l) - c l) - ((s l).1 (c j) - c j)) =
        (ζ - 1) * comp b (c l) - (ε k ^ ((b l : Fin (p ^ k)) : ℕ) - 1) * comp b (c j) := by
      rw [h2 b _ hw1 _ hw2, h2 b _ (Gm_maps S h (s j) _ _ (hcL l)) _ (hcL l),
        h2 b _ (Gm_maps S h (s l) _ _ (hcL j)) _ (hcL j), h5 b j _ (hcL l),
        h5 b l _ (hcL j)]
      ring
    have hz0 : ζ - 1 ≠ 0 := sub_ne_zero.2 hz1
    have eterm : comp b (c l) - ((ζ - 1)⁻¹ * (ε k ^ ((b l : Fin (p ^ k)) : ℕ) * comp b (c j)) -
        (ζ - 1)⁻¹ * comp b (c j)) =
        (ζ - 1)⁻¹ * comp b (((s j).1 (c l) - c l) - ((s l).1 (c j) - c j)) := by
      rw [key]
      field_simp
      try ring
    rw [eterm, norm_mul, norm_inv]
    have hbd := (h1 b _ (L.sub_mem hw1 hw2)).2
    have hq : ‖comp b (((s j).1 (c l) - c l) - ((s l).1 (c j) - c j))‖ ≤ ‖S.de‖⁻¹ * D :=
      le_trans hbd (mul_le_mul_of_nonneg_left (hcD j l) (by positivity))
    have hzpos : 0 < ‖ζ - 1‖ := lt_of_lt_of_le (by positivity) hzb
    calc ‖ζ - 1‖⁻¹ * ‖comp b (((s j).1 (c l) - c l) - ((s l).1 (c j) - c j))‖
        ≤ p * (‖S.de‖⁻¹ * D) := by
          apply mul_le_mul _ hq (norm_nonneg _) hpos.le
          rw [inv_le_comm₀ hzpos hpos]
          exact hzb
      _ = p * ‖S.de‖⁻¹ * D := by ring

end kd

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
