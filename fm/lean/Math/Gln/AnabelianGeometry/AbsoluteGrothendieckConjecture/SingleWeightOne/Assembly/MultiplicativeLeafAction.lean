import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.MaximalIdealGaussNorms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Assembly.InfinitelyDivisibleUnits

namespace AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

def castVariables {R : Type*} [CommSemiring R] {m n : ℕ} (h : m = n) :
    MvPowerSeries (Fin n) R →+* MvPowerSeries (Fin m) R := by
  subst h; exact RingHom.id _

theorem castVariables_coeff {R : Type*} [CommSemiring R] {m n : ℕ} (h : m = n)
    (f : MvPowerSeries (Fin n) R) (I : Fin m →₀ ℕ) :
    coeff I (castVariables h f) = coeff (Finsupp.equivMapDomain (finCongr h) I) f := by
  subst h
  simp [castVariables]

theorem castVariables_subst {R : Type*} [CommRing R] {m n k : ℕ} (h : m = n)
    (a : Fin k → MvPowerSeries (Fin n) R) (f : MvPowerSeries (Fin k) R) :
    castVariables h (subst a f) = subst (fun i => castVariables h (a i)) f := by
  subst h; rfl

theorem subst_cst {R : Type*} [CommRing R] {m n k : ℕ} (h : m = n)
    (φ : Fin m → MvPowerSeries (Fin k) R) (f : MvPowerSeries (Fin n) R) :
    subst φ (castVariables h f) = subst (fun i => φ (Fin.cast h.symm i)) f := by
  subst h; rfl

theorem castVariables_map {R R' : Type*} [CommRing R] [CommRing R'] {m n : ℕ} (h : m = n)
    (ι : R →+* R') (f : MvPowerSeries (Fin n) R) :
    map ι (castVariables h f) = castVariables h (map ι f) := by
  subst h; rfl

theorem castVariables_X {R : Type*} [CommSemiring R] {m n : ℕ} (h : m = n) (i : Fin n) :
    castVariables h (X i : MvPowerSeries (Fin n) R) = X (Fin.cast h.symm i) := by
  subst h; rfl

variable {p : ℕ} [Fact p.Prime]

section Emb

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {h : ℕ} (hg : S.g = h)

theorem iwasawaEmbedding_eq_map_castVariables (f : padicIntMvPowerSeries p h) : padicSeriesToLeafSeries hg f = map S.ι (castVariables hg f) := by
  ext I
  rw [coeff_map, castVariables_coeff]
  rfl

def leafEmbeddingHom : padicIntMvPowerSeries p h →+* S.PS := (map S.ι).comp (castVariables hg)

theorem leafEmbeddingHom_apply (f : padicIntMvPowerSeries p h) : leafEmbeddingHom hg f = padicSeriesToLeafSeries hg f :=
  (iwasawaEmbedding_eq_map_castVariables hg f).symm

theorem iwasawaEmbedding_X (i : Fin h) : padicSeriesToLeafSeries hg (X i) = X (Fin.cast hg.symm i) := by
  rw [iwasawaEmbedding_eq_map_castVariables, castVariables_X, map_X]

theorem constantCoeff_iwasawaEmbedding (f : padicIntMvPowerSeries p h) :
    constantCoeff (padicSeriesToLeafSeries hg f) = S.ι (constantCoeff f) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_padicSeriesEmbedding, ← coeff_zero_eq_constantCoeff_apply]
  congr 2

end Emb

section Pw

variable (p) {h : ℕ}

theorem hasSubst_const_X_padicSeries (j : Fin h) : HasSubst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) :=
  hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X j

theorem padicBinomialPow_add (j : Fin h) (a b : ℤ_[p]) :
    onePlusXPadicPow p j (a + b) = onePlusXPadicPow p j a * onePlusXPadicPow p j b := by
  unfold onePlusXPadicPow
  rw [padicBinomialSeries_add, subst_mul (hasSubst_const_X_padicSeries p j)]

theorem padicBinomialPow_zero (j : Fin h) : onePlusXPadicPow p j 0 = 1 := by
  unfold onePlusXPadicPow
  rw [padicBinomialSeries_zero, ← coe_substAlgHom (hasSubst_const_X_padicSeries p j), map_one]

theorem padicBinomialPow_one (j : Fin h) : onePlusXPadicPow p j 1 = 1 + X j := by
  unfold onePlusXPadicPow
  rw [binomialSeries_one_eq_one_add_X, ← coe_substAlgHom (hasSubst_const_X_padicSeries p j), map_add, map_one, coe_substAlgHom,
    subst_X (hasSubst_const_X_padicSeries p j)]

theorem constantCoeff_padicBinomialPow (j : Fin h) (a : ℤ_[p]) : constantCoeff (onePlusXPadicPow p j a) = 1 := by
  have h0 : constantCoeff (subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h))
      (padicBinomialSeries₂ (RingHom.id ℤ_[p]) a - 1)) = 0 :=
    constantCoeff_subst_eq_zero (hasSubst_const_X_padicSeries p j) (fun _ => constantCoeff_X j)
      (by rw [map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self])
  have h1 : subst (fun _ : Fin 1 => (X j : padicIntMvPowerSeries p h)) (1 : MvPowerSeries (Fin 1) ℤ_[p]) = 1 := by
    rw [← coe_substAlgHom (hasSubst_const_X_padicSeries p j), map_one]
  rw [subst_sub (hasSubst_const_X_padicSeries p j), h1, map_sub, map_one, sub_eq_zero] at h0
  exact h0

theorem constantCoeff_prod_padicBinomialPow (c : Fin h → ℤ_[p]) :
    constantCoeff (∏ j, onePlusXPadicPow p j (c j)) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun j _ => constantCoeff_padicBinomialPow p j (c j)

theorem sub_hs (c : Fin h → Fin h → ℤ_[p]) :
    HasSubst (fun i : Fin h => (∏ j, onePlusXPadicPow p j (c i j)) - 1) :=
  hasSubst_of_constantCoeff_zero fun i => by
    rw [map_sub, constantCoeff_prod_padicBinomialPow, map_one, sub_self]

end Pw

section Char

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)}

def latticeCoord {n : ℕ} (a : padicRationalSpace p n) (j : Fin n) : ℤ_[p] :=
  if hx : ‖a j‖ ≤ 1 then (⟨a j, hx⟩ : ℤ_[p]) else 0

theorem latticeCoord_of {n : ℕ} {a : padicRationalSpace p n} (ha : ∀ i, ‖a i‖ ≤ 1) (j : Fin n) :
    ((latticeCoord a j : ℤ_[p]) : ℚ_[p]) = a j := by
  simp [latticeCoord, ha j]

theorem latticeCoord_add₂ {n : ℕ} {a b : padicRationalSpace p n} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (j : Fin n) : latticeCoord (a + b) j = latticeCoord a j + latticeCoord b j := by
  have hab : ∀ i, ‖(a + b) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max (a i) (b i)).trans (max_le (ha i) (hb i))
  apply Subtype.ext
  rw [PadicInt.coe_add, latticeCoord_of hab, latticeCoord_of ha, latticeCoord_of hb]
  rfl

theorem latticeCoord_neg {n : ℕ} {a : padicRationalSpace p n} (ha : ∀ i, ‖a i‖ ≤ 1) (j : Fin n) :
    latticeCoord (-a) j = -latticeCoord a j := by
  have hna : ∀ i, ‖(-a) i‖ ≤ 1 := fun i => by simpa using ha i
  apply Subtype.ext
  rw [PadicInt.coe_neg, latticeCoord_of hna, latticeCoord_of ha]
  rfl

theorem latticeCoord_zero {n : ℕ} (j : Fin n) : latticeCoord (0 : padicRationalSpace p n) j = 0 := by
  apply Subtype.ext
  rw [latticeCoord_of (fun i => by simp)]
  rfl

theorem latticeCoord_single {n : ℕ} (i j : Fin n) :
    latticeCoord (Pi.single i 1 : padicRationalSpace p n) j = if j = i then 1 else 0 := by
  have hs : ∀ k, ‖(Pi.single i 1 : padicRationalSpace p n) k‖ ≤ 1 := fun k => by
    rcases eq_or_ne k i with rfl | hk
    · simp
    · simp [hk]
  apply Subtype.ext
  rw [latticeCoord_of hs]
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

variable {h : ℕ} (hg : S.g = h) (hh : S.h = h)

def groupLikeSeries (a : padicRationalSpace p S.h) : S.PS :=
  padicSeriesToLeafSeries hg (∏ j : Fin h, onePlusXPadicPow p j (latticeCoord a (Fin.cast hh.symm j)))

theorem groupLikeSeries_add {a b : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (hb : b ∈ S.lat 0) :
    groupLikeSeries hg hh (a + b) = groupLikeSeries hg hh a * groupLikeSeries hg hh b := by
  have ha' : ∀ i, ‖a i‖ ≤ 1 := fun i => by simpa using ha i
  have hb' : ∀ i, ‖b i‖ ≤ 1 := fun i => by simpa using hb i
  unfold groupLikeSeries
  rw [← leafEmbeddingHom_apply, ← leafEmbeddingHom_apply, ← leafEmbeddingHom_apply, ← map_mul,
    ← Finset.prod_mul_distrib]
  congr 2
  funext j
  rw [latticeCoord_add₂ ha' hb', padicBinomialPow_add]

theorem groupLikeSeries_zero : groupLikeSeries hg hh 0 = 1 := by
  unfold groupLikeSeries
  simp only [latticeCoord_zero, padicBinomialPow_zero, Finset.prod_const_one]
  rw [← leafEmbeddingHom_apply, map_one]

theorem groupLikeSeries_single (i : Fin h) :
    groupLikeSeries hg hh (Pi.single (Fin.cast hh.symm i) 1) = 1 + X (Fin.cast hg.symm i) := by
  unfold groupLikeSeries
  have : (∏ j : Fin h, onePlusXPadicPow p j (latticeCoord (Pi.single (Fin.cast hh.symm i) 1 : padicRationalSpace p S.h)
      (Fin.cast hh.symm j))) = 1 + X i := by
    rw [Finset.prod_eq_single i]
    · rw [latticeCoord_single, if_pos rfl, padicBinomialPow_one]
    · intro j _ hji
      rw [latticeCoord_single, if_neg, padicBinomialPow_zero]
      intro hc
      exact hji (by simpa [Fin.ext_iff] using hc)
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [this, ← leafEmbeddingHom_apply, map_add, map_one, leafEmbeddingHom_apply, iwasawaEmbedding_X]

theorem groupLikeSeries_int (a : padicRationalSpace p S.h) : groupLikeSeries hg hh a ∈ S.integralPowerSeries :=
  emb_mem_int S hg _

theorem groupLikeSeries_const (a : padicRationalSpace p S.h) : constantCoeff (groupLikeSeries hg hh a) = 1 := by
  unfold groupLikeSeries
  rw [constantCoeff_iwasawaEmbedding, constantCoeff_prod_padicBinomialPow, map_one]

theorem latticeHom_map_nsmul (Φ : padicRationalSpace p S.h → S.PS) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Φ (a + b) = Φ a * Φ b) {a : padicRationalSpace p S.h}
    (ha : a ∈ S.lat 0) (m : ℕ) : Φ (m • a) = Φ a ^ m := by
  induction m with
  | zero => rw [zero_smul, hΦ0, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, hΦ _ (AddSubgroup.nsmul_mem _ ha m) _ ha, ih, pow_succ]

theorem latticeHom_map_sum (Φ : padicRationalSpace p S.h → S.PS) (hΦ0 : Φ 0 = 1)
    (hΦ : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Φ (a + b) = Φ a * Φ b) {ι : Type*} (s : Finset ι)
    (v : ι → padicRationalSpace p S.h) (hv : ∀ i, v i ∈ S.lat 0) :
    Φ (∑ i ∈ s, v i) = ∏ i ∈ s, Φ (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty, hΦ0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi,
      hΦ _ (hv i) _ (AddSubgroup.sum_mem _ fun j _ => hv j), ih]

theorem single_one_mem_lattice (i : Fin S.h) : (Pi.single i 1 : padicRationalSpace p S.h) ∈ S.lat 0 := by
  intro k
  rcases eq_or_ne k i with rfl | hk
  · simp
  · simp [hk]

theorem ua_eq_groupLikeSeries {L : LeafData S} (Y : leafFunctionData S L)
    (hX : ∀ i : Fin S.h, Y.ua (Pi.single i 1) = groupLikeSeries hg hh (Pi.single i 1))
    {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) : Y.ua a = groupLikeSeries hg hh a := by
  classical
  set G := groupLikeSeries hg hh with hGdef
  have hG0 : G 0 = 1 := groupLikeSeries_zero hg hh
  have hGa : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, G (a + b) = G a * G b :=
    fun a ha b hb => groupLikeSeries_add hg hh ha hb
  have hGneg : ∀ a ∈ S.lat 0, G a * G (-a) = 1 := fun a ha => by
    rw [← hGa a ha (-a) (neg_mem ha), add_neg_cancel, hG0]
  set Q : padicRationalSpace p S.h → S.PS := fun a => Y.ua a * G (-a) with hQ
  have hQ0 : Q 0 = 1 := by simp only [hQ, neg_zero, Y.unit_zero₂, hG0, mul_one]
  have hQa : ∀ a ∈ S.lat 0, ∀ b ∈ S.lat 0, Q (a + b) = Q a * Q b := by
    intro a ha b hb
    simp only [hQ]
    rw [Y.unit_add₂ a ha b hb, neg_add, hGa _ (neg_mem ha) _ (neg_mem hb)]
    ring
  have hQs : ∀ i : Fin S.h, Q (Pi.single i 1) = 1 := fun i => by
    simp only [hQ]
    rw [hX i, hGneg _ (single_one_mem_lattice i)]
  have hQmem : ∀ b ∈ S.lat 0, Q b ∈ S.integralPowerSeries := fun b hb =>
    S.integralPowerSeries.mul_mem (Y.unit_integral b hb) (groupLikeSeries_int hg hh _)
  have hQconst : ∀ b ∈ S.lat 0, constantCoeff (Q b) = 1 := fun b hb => by
    simp only [hQ]
    rw [map_mul, Y.unit_constantCoeff b hb, groupLikeSeries_const, mul_one]
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hQ1 : Q a = 1 := by
    refine eq_one_of_forall_integral_pow_prime_pow hp1 S.norm_p (Q a) fun k => ?_
    have ha' : ∀ i, ‖a i‖ ≤ 1 := fun i => by simpa using ha i
    set x : Fin S.h → ℤ_[p] := fun i => ⟨a i, ha' i⟩ with hx
    set n : Fin S.h → ℕ := fun i => (PadicInt.toZModPow k (x i)).val with hn
    have hdiv : ∀ i, ∃ y : ℤ_[p], x i - (n i : ℤ_[p]) = (p : ℤ_[p]) ^ k * y := by
      intro i
      have hker : x i - (n i : ℤ_[p]) ∈ RingHom.ker (PadicInt.toZModPow (p := p) k) := by
        rw [RingHom.mem_ker, map_sub, map_natCast, hn, ZMod.natCast_zmod_val, sub_self]
      rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
      obtain ⟨y, hy⟩ := hker
      exact ⟨y, hy⟩
    choose y hy using hdiv
    set b : padicRationalSpace p S.h := fun i => (y i : ℚ_[p]) with hb
    have hbm : b ∈ S.lat 0 := fun i => by
      simp only [hb, pow_zero]
      exact (y i).2
    set nv : padicRationalSpace p S.h := ∑ i, n i • (Pi.single i 1 : padicRationalSpace p S.h) with hnv
    have hnvm : nv ∈ S.lat 0 :=
      AddSubgroup.sum_mem _ fun i _ => AddSubgroup.nsmul_mem _ (single_one_mem_lattice i) _
    have hpb : (p ^ k) • b ∈ S.lat 0 := AddSubgroup.nsmul_mem _ hbm _
    have hnvj : ∀ j, nv j = (n j : ℚ_[p]) := fun j => by
      simp [hnv, Finset.sum_apply, Pi.single_apply]
    have hpbj : ∀ j, ((p ^ k) • b) j = (p : ℚ_[p]) ^ k * (y j : ℚ_[p]) := fun j => by
      simp [hb, nsmul_eq_mul]
    have hdec : a = nv + (p ^ k) • b := by
      funext j
      have hyj := congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) (hy j)
      simp only [PadicInt.coe_sub, PadicInt.coe_mul, PadicInt.coe_pow, PadicInt.coe_natCast] at hyj
      have hxj : ((x j : ℤ_[p]) : ℚ_[p]) = a j := rfl
      rw [hxj] at hyj
      rw [Pi.add_apply, hnvj, hpbj]
      linear_combination hyj
    refine ⟨Q b - 1, ?_, ?_, ?_⟩
    · rw [map_sub, hQconst b hbm, map_one, sub_self]
    · intro I
      exact S.integralPowerSeries.sub_mem (hQmem b hbm) S.integralPowerSeries.one_mem I
    · rw [add_sub_cancel, hdec, hQa _ hnvm _ hpb, latticeHom_map_nsmul Q hQ0 hQa hbm,
        hnv, latticeHom_map_sum Q hQ0 hQa _ _ (fun i => AddSubgroup.nsmul_mem _ (single_one_mem_lattice i) _)]
      rw [Finset.prod_eq_one fun i _ => by
        rw [latticeHom_map_nsmul Q hQ0 hQa (single_one_mem_lattice i), hQs i, one_pow], one_mul]
  have : Y.ua a = Q a * G a := by
    simp only [hQ]
    rw [mul_assoc, mul_comm (G (-a)), hGneg a ha, mul_one]
  rw [this, hQ1, one_mul]

end Char

section Act

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)

theorem act_iwasawaEmbedding_eq_subst {h : ℕ} (hg : S.g = h) (σ : padicInertiaSubgroup p) (f : padicIntMvPowerSeries p h) :
    Y.act σ (padicSeriesToLeafSeries hg f) = subst (fun i => Y.act σ (X i)) (padicSeriesToLeafSeries hg f) := by
  rw [Y.act_subst]
  congr 1
  funext I
  exact ι_fix S σ _

theorem act_iwasawaEmbedding_eq_embedding_subst {e : ℕ} (hg : S.g = 1 + e)
    (act : padicInertiaSubgroup p →* (padicRationalSpace p (1 + e) ≃ₗ[ℚ_[p]] padicRationalSpace p (1 + e))) (σ : padicInertiaSubgroup p)
    (hσ : ∀ i : Fin (1 + e), Y.act σ (X (Fin.cast hg.symm i)) =
      padicSeriesToLeafSeries hg ((∏ j, onePlusXPadicPow p j (latticeActionMatrixEntry p act σ i j)) - 1))
    (f : padicIntMvPowerSeries p (1 + e)) :
    Y.act σ (padicSeriesToLeafSeries hg f) = padicSeriesToLeafSeries hg (latticeActionSubst p act σ f) := by
  rw [act_iwasawaEmbedding_eq_subst, iwasawaEmbedding_eq_map_castVariables, castVariables_map, subst_cst]
  simp only [hσ]
  unfold latticeActionSubst
  rw [iwasawaEmbedding_eq_map_castVariables, castVariables_map, map_subst (sub_hs p _), castVariables_subst]
  congr 1
  funext i
  rw [iwasawaEmbedding_eq_map_castVariables, castVariables_map]

end Act

end

end AbsoluteGrothendieck.MultivariableSenOperator.WeightOneAssembly
