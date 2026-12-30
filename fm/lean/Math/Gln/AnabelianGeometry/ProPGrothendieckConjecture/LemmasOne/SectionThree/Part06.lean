import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasOne.SectionThree.Part03
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.ProPGrothendieckLemmas
open Module Function PadicSections.B PadicSections.G.SectionDatumSenTheory PadicSections.G.LocalCurveModels ProPGrothendieck.AbsoluteGenusZero.N
open scoped Classical

theorem norm_prod_sub_prod_le_of_norm_le_one {l : ℕ} [Fact l.Prime] {ι : Type} (s : Finset ι) (a b : ι → ℂ_[l]) {δ : ℝ} (hδ : 0 ≤ δ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 1)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) (h : ∀ i ∈ s, ‖a i - b i‖ ≤ δ) : ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ δ := by
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i = a j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) + (a j - b j) * ∏ i ∈ s, b i := by ring
    rw [e]
    have hB : ‖∏ i ∈ s, b i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi)) (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      calc ‖a j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ 1 * δ := mul_le_mul (ha j (Finset.mem_insert_self _ _)) ih' (norm_nonneg _) zero_le_one
        _ = δ := one_mul _
    · rw [norm_mul]
      calc ‖a j - b j‖ * ‖∏ i ∈ s, b i‖ ≤ δ * 1 := mul_le_mul (h j (Finset.mem_insert_self _ _)) hB (norm_nonneg _) hδ
        _ = δ := mul_one _

theorem padic_norm_natCast_le_one {l : ℕ} [Fact l.Prime] (m : ℕ) : ‖(m : ℚ_[l])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := l) (m : ℤ)

theorem padic_norm_sub_zmod_val_le {l : ℕ} [Fact l.Prime] (n j : ℕ) : ‖(j : ℚ_[l]) - (((j : ZMod (l ^ n)).val : ℕ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := by
  rw [ZMod.val_natCast]
  have e : (j : ℚ_[l]) - ((j % l ^ n : ℕ) : ℚ_[l]) = (l : ℚ_[l]) ^ n * ((j / l ^ n : ℕ) : ℚ_[l]) := by
    have := Nat.div_add_mod j (l ^ n)
    have h2 : ((l ^ n * (j / l ^ n) + j % l ^ n : ℕ) : ℚ_[l]) = (j : ℚ_[l]) := by rw [this]
    push_cast at h2
    rw [← h2]; ring
  rw [e, norm_mul, Padic.norm_p_pow]
  calc (l : ℝ) ^ (-(n : ℤ)) * ‖((j / l ^ n : ℕ) : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(n : ℤ)) * 1 :=
        mul_le_mul_of_nonneg_left (padic_norm_natCast_le_one _) (zpow_nonneg (Nat.cast_nonneg l) _)
    _ = _ := mul_one _

section
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R Ω κ : Type} [NormedCommRing R] [Field Ω] [Field κ] {P : PadicSections.G.LocalCurveModels.HeightTwoPeriodRing k ρ f R} {b : ConstantFieldWithResidueMap l Ω κ} {a : κ} {ε : ℤˣ} (E : El P b a ε)

theorem levelParameter_smul_eq_of_norm_sub_le (e : E.toSv.Z) (h0 : E.toSv.at e 0 = 0) (n : ℕ) (d d' : ℚ_[l]) (h : ‖d - d'‖ ≤ (l : ℝ) ^ (-(n : ℤ))) :
    levelParameter E (d • e) n = levelParameter E (d' • e) n := by
  have h1 : E.toSv.at ((d - d') • e) (0 + n) ∈ E.C.toCe.G 0 := at_smul_add_mem_of_norm_le E e (d - d') n 0 h (by rw [h0]; exact zero_mem _)
  rw [zero_add, sub_smul] at h1
  have h2 : E.toSv.at (d • e - d' • e) n = E.toSv.at (d • e) n - E.toSv.at (d' • e) n := map_sub (levelAddHom E n) _ _
  rw [h2] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 ((at_sub_at_mem_iff_norm_levelParameter_sub_le E _ _ n le_rfl).1 h1))

def multipleLevelParameter (e : E.toSv.Z) (n : ℕ) (z : ZMod (l ^ n)) : ℂ_[l] := levelParameter E (((z.val : ℕ) : ℚ_[l]) • e) n

theorem levelParameter_natCast_smul_eq_multiple (e : E.toSv.Z) (h0 : E.toSv.at e 0 = 0) (n j : ℕ) : levelParameter E ((j : ℚ_[l]) • e) n = multipleLevelParameter E e n (j : ZMod (l ^ n)) :=
  levelParameter_smul_eq_of_norm_sub_le E e h0 n _ _ (padic_norm_sub_zmod_val_le n j)

theorem norm_multipleLevelParameter_unit (e : E.toSv.Z) (n : ℕ) (hn : 0 < n) (u : (ZMod (l ^ n))ˣ) : ‖multipleLevelParameter E e n u‖ = ‖levelParameter E e n‖ := by
  refine norm_levelParameter_smul_eq E e _ n (Padic.norm_natCast_eq_one_iff.2 ?_)
  exact ((Nat.coprime_pow_right_iff hn _ _).1 (ZMod.val_coe_unit_coprime u)).symm

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem galois_permutes_multipleLevelParameter_approx (e : E.toSv.Z) (h0 : E.toSv.at e 0 = 0) (n : ℕ) (hn : 0 < n) {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : ℚ_[l]) (hc : E.V.g σ e = c • e) (c1 : ‖c‖ = 1) :
    ∃ c' : (ZMod (l ^ n))ˣ, ∀ u : (ZMod (l ^ n))ˣ, ‖σ (multipleLevelParameter E e n u) - multipleLevelParameter E e n ((u * c' : (ZMod (l ^ n))ˣ) : ZMod (l ^ n))‖ ≤ ρ := by
  have hp : l.Prime := Fact.out
  have hlt : (l : ℝ) ^ (-(n : ℤ)) < 1 := by
    rw [zpow_neg, zpow_natCast]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast hp.one_lt) hn.ne')
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ‖c - j‖ ≤ (l : ℝ) ^ (-(n : ℤ)) := by
    refine ⟨PadicInt.appr (⟨c, c1.le⟩ : ℤ_[l]) n, ?_⟩
    have := (PadicInt.norm_le_pow_iff_mem_span_pow _ n).2 (PadicInt.appr_spec n (⟨c, c1.le⟩ : ℤ_[l]))
    exact this
  have hjl : ¬ l ∣ j := by
    intro hd
    have h1 : ‖(j : ℚ_[l])‖ < 1 := Padic.norm_natCast_lt_one_iff.2 hd
    have h2 : ‖c‖ ≤ max ((l : ℝ) ^ (-(n : ℤ))) ‖(j : ℚ_[l])‖ := (ultrametric_norm_le_iff_of_norm_sub_le (hj.trans (le_max_left _ _))).2 (le_max_right _ _)
    rw [c1] at h2
    exact absurd h2 (not_le.2 (max_lt hlt h1))
  have hcop : Nat.Coprime j (l ^ n) := Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hjl).symm
  refine ⟨ZMod.unitOfCoprime j hcop, fun u => ?_⟩
  have g := norm_levelParameter_galois_sub_le E hσ ((((u : ZMod (l ^ n)).val : ℕ) : ℚ_[l]) • e) n
  rw [map_smul, hc, smul_smul] at g
  have e1 : levelParameter E (((((u : ZMod (l ^ n)).val : ℕ) : ℚ_[l]) * c) • e) n = levelParameter E (((((u : ZMod (l ^ n)).val * j : ℕ)) : ℚ_[l]) • e) n := by
    refine levelParameter_smul_eq_of_norm_sub_le E e h0 n _ _ ?_
    rw [Nat.cast_mul, ← mul_sub, norm_mul]
    calc ‖(((u : ZMod (l ^ n)).val : ℕ) : ℚ_[l])‖ * ‖c - j‖ ≤ 1 * (l : ℝ) ^ (-(n : ℤ)) := mul_le_mul (padic_norm_natCast_le_one _) hj (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have e2 : ((((u : ZMod (l ^ n)).val * j : ℕ)) : ZMod (l ^ n)) = ((u * ZMod.unitOfCoprime j hcop : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, Units.val_mul, ZMod.coe_unitOfCoprime]
  rw [e1, levelParameter_natCast_smul_eq_multiple E e h0, e2, norm_sub_rev] at g
  exact g

variable {B : Type} [NormedField B] [Algebra κ B] (Y : TiltedEllipticCover E B)
include Y

theorem norm_galois_eigenvalue_eq_one (e : E.toSv.Z) (he : e ≠ 0) {σ : Au l} (hσ : IsIsometryFixingField k σ) (c : ℚ_[l]) (hc : E.V.g σ e = c • e) : ‖c‖ = 1 := by
  obtain ⟨m, hm⟩ := exists_lt_norm_levelParameter_of_ne_zero E he
  have g1 := norm_levelParameter_succ_pow E Y e m hm
  have g3 := (norm_levelParameter_add_pow E Y e m hm 1).2
  have hp : l.Prime := Fact.out
  have hlt : ‖levelParameter E e m‖ < ‖levelParameter E e (m + 1)‖ := by
    rw [← g1]
    exact pow_lt_self_of_lt_one₀ ((radius_pos_lt_one_inv_le P).1.trans g3) (norm_levelParameter_lt_one E e _) (Nat.one_lt_pow (by norm_num) hp.one_lt)
  have hG : ∀ (n : ℕ) (δ : ℝ), ρ ≤ δ → (‖levelParameter E (E.V.g σ e) n‖ ≤ δ ↔ ‖levelParameter E e n‖ ≤ δ) := fun n δ h => by
    rw [ultrametric_norm_le_iff_of_norm_sub_le ((norm_levelParameter_galois_sub_le E hσ e n).trans h), hσ.1]
  rcases lt_trichotomy ‖c‖ 1 with h | h | h
  · exfalso
    have h1 := norm_levelParameter_smul_succ_le E e c m h
    rw [← hc] at h1
    exact absurd ((hG (m + 1) _ hm.le).1 h1) (not_le.2 hlt)
  · exact h
  · exfalso
    have c0 : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      linarith
    have h1 := norm_levelParameter_smul_succ_le E (E.V.g σ e) c⁻¹ m (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
    have e1 : c⁻¹ • E.V.g σ e = e := by rw [hc, smul_smul, inv_mul_cancel₀ c0, one_smul]
    rw [e1] at h1
    exact absurd (h1.trans ((hG m _ hm.le).2 le_rfl)) (not_le.2 hlt)

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
theorem no_galois_stable_line (e : E.toSv.Z) (he : e ≠ 0) (h0 : E.toSv.at e 0 = 0) (hs : ∀ σ, IsIsometryFixingField k σ → ∃ c : ℚ_[l], E.V.g σ e = c • e) : False := by
  have hp : l.Prime := Fact.out
  obtain ⟨hρ0, hρ1, hρl⟩ := radius_pos_lt_one_inv_le P
  obtain ⟨m, hm⟩ := exists_lt_norm_levelParameter_of_ne_zero E he
  have hα0 : 0 < ‖levelParameter E e m‖ := hρ0.trans hm
  obtain ⟨e₀, he₀, hAx⟩ := Pf.hSd_AxV l k (ρ / ‖levelParameter E e m‖) ((div_lt_one hα0).2 hm)
  obtain ⟨i, hi⟩ : ∃ i, i = e₀ + m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = m + i := ⟨_, rfl⟩
  have hn0 : 0 < n := by omega
  obtain ⟨g3, g4⟩ := norm_levelParameter_add_pow E Y e m hm i
  rw [← hn] at g3 g4
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ‖levelParameter E e n‖ := ⟨_, rfl⟩
  rw [← hA] at g3 g4
  have hA1 : A < 1 := by rw [hA]; exact norm_levelParameter_lt_one E e n
  have hA0 : 0 < A := hρ0.trans g4
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨N, hN⟩ : ∃ N : ℂ_[l], N = ∏ u : (ZMod (l ^ n))ˣ, multipleLevelParameter E e n u := ⟨_, rfl⟩
  have hNn : ‖N‖ = A ^ Fintype.card (ZMod (l ^ n))ˣ := by
    rw [hN, norm_prod, Finset.prod_congr rfl (fun u _ => norm_multipleLevelParameter_unit E e n hn0 u), Finset.prod_const, Finset.card_univ, hA]
  have hcard : Fintype.card (ZMod (l ^ n))ˣ ≤ l ^ n := by
    calc Fintype.card (ZMod (l ^ n))ˣ ≤ Fintype.card (ZMod (l ^ n)) := Fintype.card_le_of_injective _ Units.val_injective
      _ = l ^ n := ZMod.card _
  have hcard0 : Fintype.card (ZMod (l ^ n))ˣ ≠ 0 := Fintype.card_ne_zero
  have harith : e₀ * l ^ n ≤ l ^ (2 * i) := by
    have h1 : e₀ ≤ l ^ e₀ := (Nat.lt_pow_self hp.one_lt).le
    calc e₀ * l ^ n ≤ l ^ e₀ * l ^ n := Nat.mul_le_mul_right _ h1
      _ = l ^ (2 * i) := by
        rw [← pow_add]
        congr 1
        omega
  have hlow : ‖levelParameter E e m‖ ≤ ‖N‖ ^ e₀ := by
    rw [hNn, ← pow_mul, ← g3]
    refine pow_le_pow_of_le_one hA0.le hA1.le (le_trans ?_ harith)
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ hcard
  have hlow1 : ‖levelParameter E e m‖ ≤ ‖N‖ := by
    rw [hNn, ← g3]
    refine pow_le_pow_of_le_one hA0.le hA1.le (le_trans (hcard.trans ?_) harith)
    exact Nat.le_mul_of_pos_left _ he₀
  have hN0 : N ≠ 0 := norm_pos_iff.1 (hα0.trans_le hlow1)
  have hinv : ∀ σ, IsIsometryFixingField k σ → ‖σ N - N‖ ≤ ρ / ‖levelParameter E e m‖ * ‖N‖ := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hs σ hσ
    obtain ⟨c', hc'⟩ := galois_permutes_multipleLevelParameter_approx E e h0 n hn0 hσ c hc (norm_galois_eigenvalue_eq_one E Y e he hσ c hc)
    have h3 := norm_prod_sub_prod_le_of_norm_le_one Finset.univ (fun u : (ZMod (l ^ n))ˣ => σ (multipleLevelParameter E e n u))
      (fun u : (ZMod (l ^ n))ˣ => multipleLevelParameter E e n ((u * c' : (ZMod (l ^ n))ˣ) : ZMod (l ^ n))) hρ0.le
      (fun u _ => by rw [hσ.1]; exact (norm_levelParameter_lt_one E _ n).le) (fun u _ => (norm_levelParameter_lt_one E _ n).le) (fun u _ => hc' u)
    rw [← map_prod, Fintype.prod_equiv (Equiv.mulRight c') (fun u : (ZMod (l ^ n))ˣ => multipleLevelParameter E e n ((u * c' : (ZMod (l ^ n))ˣ) : ZMod (l ^ n)))
      (fun u : (ZMod (l ^ n))ˣ => multipleLevelParameter E e n u) (fun u => rfl), ← hN] at h3
    calc ‖σ N - N‖ ≤ ρ := h3
      _ = ρ / ‖levelParameter E e m‖ * ‖levelParameter E e m‖ := (div_mul_cancel₀ _ hα0.ne').symm
      _ ≤ ρ / ‖levelParameter E e m‖ * ‖N‖ := mul_le_mul_of_nonneg_left hlow1 (div_nonneg hρ0.le hα0.le)
  obtain ⟨z, hz⟩ := hAx N hN0 hinv
  have hN1 : ‖N‖ < 1 := by
    rw [hNn]
    exact pow_lt_one₀ hA0.le hA1 hcard0
  have hx : ‖N‖ ^ e₀ = (l : ℝ) ^ z := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg l), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 he₀.ne'), Real.rpow_intCast]
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hp.one_lt.le
  have hz0 : z < 0 := by
    by_contra hc
    push_neg at hc
    have h5 : (1 : ℝ) ≤ (l : ℝ) ^ z := one_le_zpow₀ hl1 hc
    rw [← hx] at h5
    exact absurd h5 (not_le.2 (pow_lt_one₀ (norm_nonneg _) hN1 he₀.ne'))
  have hz1 : (l : ℝ) ^ z ≤ (l : ℝ)⁻¹ := by
    rw [← zpow_neg_one]
    exact zpow_le_zpow_right₀ hl1 (by omega)
  rw [hx] at hlow
  exact absurd (hlow.trans (hz1.trans hρl)) (not_le.2 hm)
end
end ProPGrothendieck.ProPGrothendieckLemmas
