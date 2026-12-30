module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRelations.FourierCoefficientsProduct
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Forms

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights.Relations

open Matrix Complex

variable {g M : ℕ}

def IntSeries (M d H E : ℕ) (F : BaseRing g) : Prop :=
  IsThetaSeries ⊤ M F ∧ IsFormOfDegree d F ∧ ∀ m : SiegelIndex g → ℤ, ∃ w : Fin (8 * M ^ 2) → ℤ,
    seriesCoeff M d m F = ∑ j, (w j : ℂ) * levelRoot M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ H * ((exponentTrace m).toNat + 1) ^ E

private theorem levelRoot_pow_order (hM : 0 < M) : levelRoot M ^ (8 * M ^ 2) = 1 := by
  rw [levelRoot, ← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

private theorem exists_levelRoot_sum (hM : 0 < M) {ι : Type*} (s : Finset ι) (c : ι → ℤ) (n : ι → ℕ) :
    ∃ w : Fin (8 * M ^ 2) → ℤ, ∑ i ∈ s, (c i : ℂ) * levelRoot M ^ n i = ∑ j, (w j : ℂ) * levelRoot M ^ (j : ℕ) ∧
      ∑ j, |w j| ≤ ∑ i ∈ s, |c i| := by
  classical
  have hN : 0 < 8 * M ^ 2 := by positivity
  let f : ι → Fin (8 * M ^ 2) := fun i => ⟨n i % (8 * M ^ 2), Nat.mod_lt _ hN⟩
  have hpow : ∀ i, levelRoot M ^ n i = levelRoot M ^ (f i : ℕ) := fun i => by
    conv_lhs => rw [← Nat.div_add_mod (n i) (8 * M ^ 2)]
    rw [pow_add, pow_mul, levelRoot_pow_order hM, one_pow, one_mul]
  refine ⟨fun j => ∑ i ∈ s with f i = j, c i, ?_, ?_⟩
  · calc ∑ i ∈ s, (c i : ℂ) * levelRoot M ^ n i = ∑ i ∈ s, (c i : ℂ) * levelRoot M ^ (f i : ℕ) :=
          Finset.sum_congr rfl fun i _ => by rw [hpow]
      _ = ∑ j, ∑ i ∈ s with f i = j, (c i : ℂ) * levelRoot M ^ (f i : ℕ) := (Finset.sum_fiberwise s f _).symm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
  · calc ∑ j, |∑ i ∈ s with f i = j, c i| ≤ ∑ j, ∑ i ∈ s with f i = j, |c i| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ s, |c i| := Finset.sum_fiberwise s f _

private theorem exponentTrace_sub (m m₁ : SiegelIndex g → ℤ) :
    exponentTrace (m - m₁) = exponentTrace m - exponentTrace m₁ := by
  simp only [exponentTrace, Pi.sub_apply, Finset.sum_sub_distrib]

private theorem seriesCoeff_of_eq_pow (hM : 0 < M) (d₀ : ℕ) {F : BaseRing g}
    (hF : ∀ x : baseOpen g, F.1 x = x.1 none ^ d₀) (m : SiegelIndex g → ℤ) :
    seriesCoeff M d₀ m F = if m = 0 then 1 else 0 := by
  have hadm : IsAdmissibleExponent (0 : SiegelIndex g → ℤ) := fun p => by simp
  rw [seriesCoeff_eq_tsum hM (I := Unit) (d := fun _ => d₀) (m := fun _ => 0) (a := fun _ => 1)
    (fun _ => hadm) (fun _ _ => Set.toFinite _) (fun x => ⟨?_, (hasSum_fintype _).summable⟩) d₀ m]
  · simp [eq_comm]
  · rw [hF x]
    convert hasSum_fintype (fun _ : Unit => (1 : ℂ) * seriesTerm M d₀ (0 : SiegelIndex g → ℤ) x.1) using 1
    simp [seriesTerm]

theorem abs_le_of_isAdmissibleExponent {m : SiegelIndex g → ℤ} (hm : IsAdmissibleExponent m) {T : ℤ}
    (hT : exponentTrace m ≤ T) (p : SiegelIndex g) : |m p| ≤ T := by
  have hdiag : ∀ j, 0 ≤ m (diagIndex j) := fun j => by
    have h1 : 2 * |m (diagIndex j)| ≤ m (diagIndex j) + m (diagIndex j) := hm (diagIndex j)
    have h2 := abs_nonneg (m (diagIndex j))
    linarith
  have hle : ∀ j, m (diagIndex j) ≤ T := fun j =>
    (Finset.single_le_sum (fun i _ => hdiag i) (Finset.mem_univ j)).trans hT
  have h1 := hm p
  have h2 := hle p.1.1
  have h3 := hle p.1.2
  linarith

theorem IntSeries.mono {d H H' E E' : ℕ} {F : BaseRing g} (hF : IntSeries M d H E F) (hH : H ≤ H') (hE : E ≤ E') :
    IntSeries M d H' E' F := by
  refine ⟨hF.1, hF.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨w, hw, hb.trans ?_⟩
  have h1 : (1 : ℤ) ≤ ((exponentTrace m).toNat : ℤ) + 1 := by omega
  exact mul_le_mul (by exact_mod_cast hH) (pow_le_pow_right₀ h1 hE) (by positivity) (by positivity)

private theorem IntSeries.of_eq {d d' H H' E E' : ℕ} {F : BaseRing g} (hF : IntSeries M d H E F) (hd : d = d')
    (hH : H = H') (hE : E = E') : IntSeries M d' H' E' F := by
  subst hd hH hE
  exact hF

private theorem intSeries_zero {d H E : ℕ} : IntSeries M d H E (0 : BaseRing g) := by
  refine ⟨?_, isFormOfDegree_zero d, fun m => ⟨0, by simp, by simp⟩⟩
  simpa using isThetaSeries_algebraMap (g := g) (L := ⊤) M (Subfield.zero_mem ⊤)

theorem intSeries_one (hM : 0 < M) : IntSeries M 0 1 0 (1 : BaseRing g) := by
  refine ⟨?_, ?_, fun m => ?_⟩
  · simpa using isThetaSeries_algebraMap (g := g) (L := ⊤) M (Subfield.one_mem ⊤)
  · simpa using isFormOfDegree_algebraMap (g := g) 1
  · obtain ⟨w, hw, hb⟩ := exists_levelRoot_sum hM (Finset.univ : Finset Unit)
      (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
    refine ⟨w, ?_, hb.trans ?_⟩
    · rw [← hw, seriesCoeff_of_eq_pow hM 0 (fun x => by rw [pow_zero]; rfl) m]
      split_ifs <;> simp
    · split_ifs <;> simp

theorem intSeries_baseScale (hM : 0 < M) : IntSeries M 1 1 0 (baseScale g) := by
  refine ⟨isThetaSeries_baseScale ⊤ M, isFormOfDegree_baseScale, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := exists_levelRoot_sum hM (Finset.univ : Finset Unit)
    (fun _ => if m = 0 then 1 else 0) (fun _ => 0)
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [← hw, seriesCoeff_of_eq_pow hM 1 (fun x => by rw [pow_one]; rfl) m]
    split_ifs <;> simp
  · split_ifs <;> simp

theorem IntSeries.add {d H H' E : ℕ} {F G : BaseRing g} (hF : IntSeries M d H E F) (hG : IntSeries M d H' E G) :
    IntSeries M d (H + H') E (F + G) := by
  refine ⟨hF.1.add hG.1, hF.2.1.add hG.2.1, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := hG.2.2 m
  refine ⟨w + w', ?_, ?_⟩
  · rw [map_add, hw, hw', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · calc ∑ j, |(w + w') j| ≤ ∑ j, |w j| + ∑ j, |w' j| := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ ≤ _ := by
          push_cast
          linarith

theorem IntSeries.zsmul {d H E : ℕ} {F : BaseRing g} (hF : IntSeries M d H E F) (a : ℤ) :
    IntSeries M d (a.natAbs * H) E ((a : ℂ) • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  refine ⟨fun j => a * w j, ?_, ?_⟩
  · rw [map_smul, hw, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  · simp_rw [abs_mul]
    rw [← Finset.mul_sum]
    push_cast
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg a)

theorem IntSeries.levelRoot_pow_smul (hM : 0 < M) {d H E : ℕ} {F : BaseRing g} (hF : IntSeries M d H E F)
    (e : ℕ) : IntSeries M d H E (levelRoot M ^ e • F) := by
  refine ⟨hF.1.smul (Subfield.mem_top _), hF.2.1.smul _, fun m => ?_⟩
  obtain ⟨w, hw, hb⟩ := hF.2.2 m
  obtain ⟨w', hw', hb'⟩ := exists_levelRoot_sum hM Finset.univ w (fun j => (j : ℕ) + e)
  refine ⟨w', ?_, hb'.trans hb⟩
  rw [map_smul, hw, smul_eq_mul, Finset.mul_sum, ← hw']
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

theorem intSeries_sum {ι : Type*} (s : Finset ι) {d E : ℕ} (H : ι → ℕ) (F : ι → BaseRing g)
    (hF : ∀ i ∈ s, IntSeries M d (H i) E (F i)) : IntSeries M d (∑ i ∈ s, H i) E (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact intSeries_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem IntSeries.mul (hM : 0 < M) {d d' H H' E E' : ℕ} {F G : BaseRing g} (hF : IntSeries M d H E F)
    (hG : IntSeries M d' H' E' G) :
    IntSeries M (d + d') (2 ^ Fintype.card (SiegelIndex g) * H * H') (E + E' + Fintype.card (SiegelIndex g))
      (F * G) := by
  classical
  refine ⟨hF.1.mul hG.1, hF.2.1.mul hG.2.1, fun m => ?_⟩
  choose w₁ hw₁ hb₁ using hF.2.2
  choose w₂ hw₂ hb₂ using hG.2.2
  set t := (exponentTrace m).toNat with ht
  have htm : exponentTrace m ≤ t := Int.self_le_toNat _
  set s := (Fintype.piFinset fun _ : SiegelIndex g => Finset.Icc (-(t : ℤ)) t).filter
    (fun m₁ => IsAdmissibleExponent m₁ ∧ IsAdmissibleExponent (m - m₁)) with hs
  have htr : ∀ m₁, IsAdmissibleExponent m₁ → IsAdmissibleExponent (m - m₁) →
      exponentTrace m₁ ≤ t ∧ exponentTrace (m - m₁) ≤ t := by
    intro m₁ h1 h2
    have e1 := exponentTrace_nonneg h1
    have e2 := exponentTrace_nonneg h2
    have e3 := exponentTrace_sub m m₁
    constructor <;> linarith
  have hsub : ∀ m₁, IsAdmissibleExponent m₁ → IsAdmissibleExponent (m - m₁) → m₁ ∈ s := by
    intro m₁ h1 h2
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun p => Finset.mem_Icc.mpr
      (abs_le.mp (abs_le_of_isAdmissibleExponent h1 (htr m₁ h1 h2).1 p)), h1, h2⟩
  obtain ⟨w, hw, hb⟩ := exists_levelRoot_sum hM (s ×ˢ (Finset.univ ×ˢ Finset.univ))
    (fun x => w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2) (fun x => (x.2.1 : ℕ) + (x.2.2 : ℕ))
  refine ⟨w, ?_, hb.trans ?_⟩
  · rw [seriesCoeff_mul hM hF.1 hG.1 hF.2.1 hG.2.1 m s hsub, ← hw, Finset.sum_product]
    refine Finset.sum_congr rfl fun m₁ _ => ?_
    rw [Finset.sum_product, hw₁, hw₂, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    dsimp only
    push_cast
    ring
  · have hcard : (s.card : ℤ) ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (SiegelIndex g) := by
      have h := Finset.card_filter_le (Fintype.piFinset fun _ : SiegelIndex g => Finset.Icc (-(t : ℤ)) t)
        (fun m₁ => IsAdmissibleExponent m₁ ∧ IsAdmissibleExponent (m - m₁))
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc] at h
      have h2 : ((t : ℤ) + 1 - -(t : ℤ)).toNat = 2 * t + 1 := by omega
      rw [h2] at h
      exact_mod_cast h
    calc ∑ x ∈ s ×ˢ (Finset.univ ×ˢ Finset.univ), |w₁ x.1 x.2.1 * w₂ (m - x.1) x.2.2|
        = ∑ m₁ ∈ s, (∑ j, |w₁ m₁ j|) * ∑ k, |w₂ (m - m₁) k| := by
          rw [Finset.sum_product]
          refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_product, Finset.sum_mul_sum]
          simp only [abs_mul]
      _ ≤ ∑ m₁ ∈ s, ((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E') := by
          refine Finset.sum_le_sum fun m₁ hm₁ => ?_
          obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp hm₁
          obtain ⟨k1, k2⟩ := htr m₁ h1 h2
          have e1 : (((exponentTrace m₁).toNat : ℤ) + 1) ^ E ≤ ((t : ℤ) + 1) ^ E :=
            pow_le_pow_left₀ (by positivity) (by omega) E
          have e2 : (((exponentTrace (m - m₁)).toNat : ℤ) + 1) ^ E' ≤ ((t : ℤ) + 1) ^ E' :=
            pow_le_pow_left₀ (by positivity) (by omega) E'
          refine mul_le_mul ((hb₁ m₁).trans ?_) ((hb₂ _).trans ?_) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (by positivity)
          · exact mul_le_mul_of_nonneg_left e1 (by positivity)
          · exact mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = (s.card : ℤ) * (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (t : ℤ) + 1) ^ Fintype.card (SiegelIndex g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
      _ ≤ (2 * ((t : ℤ) + 1)) ^ Fintype.card (SiegelIndex g) *
            (((H : ℤ) * ((t : ℤ) + 1) ^ E) * ((H' : ℤ) * ((t : ℤ) + 1) ^ E')) := by
          gcongr
          omega
      _ = _ := by
          rw [mul_pow]
          push_cast
          ring

theorem intSeries_prod (hM : 0 < M) {ι : Type*} (s : Finset ι) (d H E : ι → ℕ) (F : ι → BaseRing g)
    (hF : ∀ i ∈ s, IntSeries M (d i) (H i) (E i) (F i)) :
    IntSeries M (∑ i ∈ s, d i) (∏ i ∈ s, 2 ^ Fintype.card (SiegelIndex g) * H i)
      (∑ i ∈ s, (E i + Fintype.card (SiegelIndex g))) (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.prod_empty]
    exact intSeries_one hM
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, Finset.prod_insert ha]
    exact ((hF a (Finset.mem_insert_self a s)).mul hM (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))).mono
      le_rfl (by omega)

theorem IntSeries.pow (hM : 0 < M) {d H E : ℕ} {F : BaseRing g} (hF : IntSeries M d H E F) (k : ℕ) :
    IntSeries M (d * k) ((2 ^ Fintype.card (SiegelIndex g) * H) ^ k) ((E + Fintype.card (SiegelIndex g)) * k)
      (F ^ k) := by
  induction k with
  | zero => simpa using intSeries_one (g := g) hM
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul hM hF).of_eq (by ring) (by ring) (by ring)

end AbcNumberFields.ThetaHeights.Relations
