import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part08.FirstLemmas.Part10

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.H
open Filter IntermediateField ProPGrothendieck.CurveTowers Multiplicative
open ProPGrothendieck.CurveTowers.T.L (LocalGaloisTower CyclicTowerLevel₂ Km admissibility_aux levelSubgroup_succ_le inv_mul_mul_mem_levelSubgroup conj_generator_pow_apply action_smul_scalar d2_mem)
open AbsoluteGrothendieck.L0 (Qb)
variable {p : ℕ} [Fact p.Prime] {Y : T.L.Su p} {T : LocalGaloisTower (Qb p) Y.Q} {ζ : ℕ → Qb p} {τ : Y.Q →* Multiplicative ℤ_[p]} {T₀ : Y.Q}
section
variable (t1 : τ T₀ = ofAdd 1)
include t1
theorem toAdd_character_generator_pow₂ (n : ℕ) : (τ (T₀ ^ n)).toAdd = n := by simp [t1]
theorem generator_pow_prime_pow_mem_level (k : ℕ) : T₀ ^ p ^ k ∈ CyclicTowerLevel₂ τ k := admissibility_aux.2 (by rw [toAdd_character_generator_pow₂ t1]; simp)
theorem generator_pow_prime_pow_pow_mem_level_succ (k : ℕ) : (T₀ ^ p ^ k) ^ p ∈ CyclicTowerLevel₂ τ (k + 1) := admissibility_aux.2 (by rw [← pow_mul, toAdd_character_generator_pow₂ t1, pow_succ]; simp)
theorem f2_dec {k : ℕ} {d : Y.Q} (h : d ∈ CyclicTowerLevel₂ τ k) : ∃ n : ℕ, ((T₀ ^ p ^ k) ^ n)⁻¹ * d ∈ CyclicTowerLevel₂ τ (k + 1) := by
  obtain ⟨u, hu⟩ := admissibility_aux.1 h
  obtain ⟨w, hw⟩ := CurveTowers.F.g2_as u 1
  refine ⟨u.appr 1, admissibility_aux.2 ⟨w, ?_⟩⟩
  rw [map_mul, map_inv, toAdd_mul, toAdd_inv, ← pow_mul, toAdd_character_generator_pow₂ t1, hu]
  push_cast
  rw [pow_succ]
  linear_combination (p : ℤ_[p]) ^ k * hw
theorem f2_sup (k : ℕ) : Subgroup.zpowers (T₀ ^ p ^ k) ⊔ CyclicTowerLevel₂ τ (k + 1) = CyclicTowerLevel₂ τ k :=
  le_antisymm (sup_le (Subgroup.zpowers_le.2 (generator_pow_prime_pow_mem_level t1 k)) (levelSubgroup_succ_le k)) fun d m => by
    obtain ⟨n, hn⟩ := f2_dec t1 m
    rw [← mul_inv_cancel_left ((T₀ ^ p ^ k) ^ n) d]
    exact Subgroup.mul_mem_sup (pow_mem (Subgroup.mem_zpowers _) n) hn
variable (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {e : ℕ → Y.Q → ℤ_[p]} (nc : CurveTowers.T.L.IsNormCompatibleFamily τ T₀ e)
include z nc
theorem f2_tr {k M : ℕ} {l : CyclicTowerLevel₂ τ k →* Multiplicative ℤ_[p]} {l' : CyclicTowerLevel₂ τ (k + 1) →* Multiplicative ℤ_[p]} (a : ∀ d, (l d).toAdd = e k d) (a' : ∀ d, (l' d).toAdd = e (k + 1) d) {y : T.KK} (hy : Km T ζ l' M y) :
    Km T ζ l M (∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) y) := by
  have hp := (Fact.out : p.Prime)
  have tm := generator_pow_prime_pow_mem_level t1 (p := p) k
  have tq := generator_pow_prime_pow_pow_mem_level_succ t1 (p := p) k
  generalize hW : ∏ i ∈ Finset.range p, T.af (T₀ ^ (i * p ^ k)) y = W
  have W0 : W ≠ 0 := hW ▸ Finset.prod_ne_zero_iff.2 fun i _ => (map_ne_zero _).2 hy.1
  let χ : Multiplicative ℤ_[p] →* Qb p := CurveTowers.F.g2c (z M).1.1
  have s1 : ∀ (d : Y.Q) (m : d ∈ CyclicTowerLevel₂ τ (k + 1)), T.af d W = χ (l ⟨d, levelSubgroup_succ_le k m⟩) • W := fun d m => by
    have k1 : ∀ g : Y.Q, T.af d (T.af g y) = ζ M ^ (l' ⟨_, inv_mul_mul_mem_levelSubgroup m g⟩).toAdd.appr M • T.af g y := fun g => by
      have : T.af (g⁻¹ * d * g) y = _ := hy.2 ⟨_, inv_mul_mul_mem_levelSubgroup m g⟩
      rw [← action_smul_scalar, ← this, ← RingAut.mul_apply, ← RingAut.mul_apply, ← map_mul, ← map_mul, ← mul_assoc, mul_inv_cancel_left]
    have k2 : l ⟨d, levelSubgroup_succ_le k m⟩ = ∏ i ∈ Finset.range p, l' ⟨_, inv_mul_mul_mem_levelSubgroup m (T₀ ^ (i * p ^ k))⟩ := toAdd.injective (by
      rw [a, toAdd_prod, (nc k).2 d m]
      simp only [conj_generator_pow_apply, a'])
    show _ = ζ M ^ (l ⟨d, levelSubgroup_succ_le k m⟩).toAdd.appr M • W
    rw [k2, CurveTowers.F.pow_appr_prod_eq_prod_pow_appr (z M).1.1, ← hW, map_prod, ← Finset.prod_smul]
    exact Finset.prod_congr rfl fun i _ => k1 _
  have r : l ⟨_, tm⟩ = l' ⟨_, tq⟩ := toAdd.injective (by
    rw [a, a']
    have x1 : e k ((T₀ ^ p ^ k) ^ p) = p * e k (T₀ ^ p ^ k) := by
      have := congrArg toAdd (map_pow l ⟨_, tm⟩ p)
      rw [toAdd_pow, a, a, nsmul_eq_mul] at this
      exact this
    have x2 : e k ((T₀ ^ p ^ k) ^ p) = p * e (k + 1) ((T₀ ^ p ^ k) ^ p) := by
      rw [(nc k).2 _ tq]
      simp only [conj_generator_pow_apply]
      rw [Finset.sum_congr rfl (fun i _ => congrArg (e (k + 1)) (show (T₀ ^ (i * p ^ k))⁻¹ * (T₀ ^ p ^ k) ^ p * T₀ ^ (i * p ^ k) = (T₀ ^ p ^ k) ^ p by
        rw [← pow_mul, mul_assoc, ← pow_add, add_comm, pow_add, inv_mul_cancel_left])), Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hp.ne_zero) (x1.symm.trans x2))
  have s2 : T.af (T₀ ^ p ^ k) W = χ (l ⟨_, tm⟩) • W := by
    have f : ∀ i, T.af (T₀ ^ p ^ k) (T.af (T₀ ^ (i * p ^ k)) y) = T.af (T₀ ^ ((i + 1) * p ^ k)) y := fun i => by
      rw [← RingAut.mul_apply, ← map_mul, ← pow_add, add_mul, one_mul, add_comm]
    have e1 : T.af (T₀ ^ p ^ k) W * y = W * T.af (T₀ ^ (p * p ^ k)) y := by
      rw [← hW, map_prod, Finset.prod_congr rfl (fun i _ => f i)]
      have A := Finset.prod_range_succ' (fun i => T.af (T₀ ^ (i * p ^ k)) y) p
      rw [Finset.prod_range_succ] at A
      simpa using A.symm
    have e2 : T.af (T₀ ^ (p * p ^ k)) y = χ (l' ⟨_, tq⟩) • y := by
      rw [show T₀ ^ (p * p ^ k) = (T₀ ^ p ^ k) ^ p by rw [← pow_mul, mul_comm]]
      exact hy.2 ⟨_, tq⟩
    exact mul_right_cancel₀ hy.1 (by rw [e1, e2, ← r, smul_mul_assoc, mul_smul_comm])
  let S : Subgroup (CyclicTowerLevel₂ τ k) :=
    { carrier := {d | T.af d.1 W = χ (l d) • W}
      one_mem' := by simp
      mul_mem' := fun {d d'} h h' => by
        show T.af (d.1 * d'.1) W = χ (l (d * d')) • W
        rw [map_mul, RingAut.mul_apply, h', action_smul_scalar, h, map_mul, map_mul, smul_smul, mul_comm]
      inv_mem' := fun {d} h => by
        show T.af (d.1)⁻¹ W = χ (l d⁻¹) • W
        apply (T.af d.1).injective
        rw [action_smul_scalar, h, ← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, smul_smul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_smul]
        rfl }
  refine ⟨W0, fun d => ?_⟩
  obtain ⟨n, hn⟩ := f2_dec t1 d.2
  have ed : d = (⟨_, tm⟩ : CyclicTowerLevel₂ τ k) ^ n * ⟨_, levelSubgroup_succ_le k hn⟩ := Subtype.ext (by simp)
  rw [ed]
  exact S.mul_mem (S.pow_mem s2 n) (s1 _ hn)
end
section
variable {v : AbsoluteValue T.KK ℝ} {D : Derivation (Qb p) T.KK T.KK}
theorem f2_op (ct : Continuous τ) (k : ℕ) : IsOpen (CyclicTowerLevel₂ τ k : Set Y.Q) := by
  obtain ⟨U, h, h'⟩ := CurveTowers.F.g2_op (e := τ) ct k
  rwa [show CyclicTowerLevel₂ τ k = U from Subgroup.ext fun d => admissibility_aux.trans (h' d).symm]
theorem compatible_roots_succ_pow_eq (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) (k : ℕ) : ζ (k + 1) ^ p ^ k = ζ 1 := by
  induction k with
  | zero => simp
  | succ k i => rw [pow_succ', pow_mul, (z _).2, i]
theorem kummer_generator_pow_mem_fixedField (z : ∀ m, IsPrimitiveRoot (ζ m) (p ^ m) ∧ ζ (m + 1) ^ p = ζ m) {O : Subgroup Y.Q} {e : O →* Multiplicative ℤ_[p]} {k : ℕ} {y : T.KK} (h : Km T ζ e k y) : y ^ p ^ k ∈ fx (Qb p) T.af O :=
  (d2_mem T _ _).2 fun d o => by rw [map_pow, h.2 ⟨d, o⟩, smul_pow, pow_right_comm, (z k).1.1, one_pow, one_smul]
theorem f2_step (h : Lw T v D ζ) (ct : Continuous τ) (t1 : τ T₀ = ofAdd 1) (k : ℕ) : ∃ (η : Qb p) (G y w g Yt : T.KK) (σ : T.KK ≃ₐ[fx (Qb p) T.af (CyclicTowerLevel₂ τ k)] T.KK), (∀ a, σ a = T.af (T₀ ^ p ^ k) a) ∧
    CurveTowers.F.IsRadicialStep v D (fx (Qb p) T.af (CyclicTowerLevel₂ τ k)) (ζ 1) η G y w σ ∧ (fx (Qb p) T.af (CyclicTowerLevel₂ τ k))⟮y⟯.restrictScalars (Qb p) = fx (Qb p) T.af (CyclicTowerLevel₂ τ (k + 1)) ∧ Km T ζ (τ.comp (⊤ : Subgroup _).subtype) (k + 1) Yt ∧
    g ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) ∧ g ≠ 0 ∧ y = Yt / g := by
  have hp := (Fact.out : p.Prime)
  have z := h.2.2.2.2
  have z1 : IsPrimitiveRoot (ζ 1) p := by simpa using (z 1).1
  have tm := generator_pow_prime_pow_mem_level t1 (p := p) k
  obtain ⟨s, sm⟩ := exists_smooth_fixedField_of_isOpen h (f2_op ct k)
  obtain ⟨Yt, hY⟩ := exists_kummer_root_of_isOpen h (O := ⊤) (e := τ.comp (⊤ : Subgroup _).subtype) isOpen_univ (ct.comp continuous_subtype_val) (k + 1)
  have fx1 : ∀ d, T.af d Yt = Yt ↔ (p : ℤ_[p]) ^ (k + 1) ∣ (τ d).toAdd := fun d => CurveTowers.T.L.section12_lemma11 z hY ⟨d, trivial⟩
  have fL : Yt ^ p ∈ fx (Qb p) T.af (CyclicTowerLevel₂ τ k) := (d2_mem T _ _).2 fun d m => by
    refine (CurveTowers.T.L.section12_lemma11 z (CurveTowers.T.L.section12_lemma13 z hY p) ⟨d, trivial⟩).2 ?_
    obtain ⟨u, hu⟩ := admissibility_aux.1 m
    exact ⟨u, by simp [hu, pow_succ]; ring⟩
  have sY : T.af (T₀ ^ p ^ k) Yt = ζ 1 • Yt := by
    have := hY.2 ⟨T₀ ^ p ^ k, trivial⟩
    rw [this, ← compatible_roots_succ_pow_eq z k]
    exact congrArg (· • Yt) (CurveTowers.F.g2_ap (z (k + 1)).1.1 (by
      show _ ∣ (τ (T₀ ^ p ^ k)).toAdd - _
      rw [toAdd_character_generator_pow₂ t1, sub_self]; exact dvd_zero _))
  obtain ⟨g, gL, G, Gm, η, ef, vG, alt⟩ := CurveTowers.F.kummerNormalForm_of CurveTowers.F.s0_holds p T.KK v D _ Y.odd h.1.1 h.1.2 s (ζ 1) sm z1 (Yt ^ p) fL (pow_ne_zero _ hY.1)
  have g0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne_zero, zero_mul] at ef
    exact pow_ne_zero _ hY.1 ef
  have yp : (Yt / g) ^ p = 1 + η ^ p • G := by rw [div_pow, ef, mul_div_cancel_left₀ _ (pow_ne_zero _ g0)]
  have sy : T.af (T₀ ^ p ^ k) (Yt / g) = ζ 1 • (Yt / g) := by rw [map_div₀, sY, (d2_mem T _ _).1 gL _ tm, smul_div_assoc]
  have y0 : Yt / g ≠ 0 := div_ne_zero hY.1 g0
  rcases alt with rfl | ⟨l1, l2, rd⟩
  · refine absurd (f2_triv h.1 z1 (T.af (T₀ ^ p ^ k)) (T.lin.1 _) (h.2.2.2.1 _) (a := 1) (by rw [pow_one]; exact sy) ?_) (by rw [pow_one]; exact z1.ne_one hp.one_lt)
    rw [yp, add_sub_cancel_left, Algebra.smul_def, map_mul, h.1.2, norm_pow]
    exact mul_le_of_le_one_right (by positivity) vG
  have η0 : η ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt l1)
  refine ⟨η, G, Yt / g, η⁻¹ • (Yt / g - 1), g, Yt, AlgEquiv.ofRingEquiv (f := T.af (T₀ ^ p ^ k)) fun a => (d2_mem T _ _).1 a.2 _ tm, fun _ => rfl,
    ⟨z1, l1, l2, ((CurveTowers.F.s0_holds p T.KK v D _ Y.odd h.1.1 h.1.2 s sm).2 G Gm).2.2 rd, yp, by rw [smul_smul, mul_inv_cancel₀ η0, one_smul]; ring, sy⟩, ?_, hY, gL, g0, rfl⟩
  rw [← f2_sup t1 k]
  refine CurveTowers.T.L.section12_lemma2 T (f2_op ct (k + 1)) (Subgroup.mem_normalizer_iff.2 fun d => by simp [admissibility_aux]) (generator_pow_prime_pow_pow_mem_level_succ t1 k) z1 ?_ y0 sy
  exact div_mem ((d2_mem T _ _).2 fun d m => (fx1 d).2 (admissibility_aux.1 m)) ((d2_mem T _ _).2 fun d m => (d2_mem T _ _).1 gL d (levelSubgroup_succ_le k m))
end
end ProPGrothendieck.MotivicMarkedExtensions.T1.H
