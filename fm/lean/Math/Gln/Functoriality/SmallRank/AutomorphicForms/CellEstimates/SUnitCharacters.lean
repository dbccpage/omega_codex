import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.CellEstimates.GaussExpansion
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

def SU (S : Finset (FinitePrime F)) (a : 𝓞 F) : Prop := a ≠ 0 ∧ ∀ v ∉ S, a ∉ v.asIdeal

theorem SU.mul {a b : 𝓞 F} (ha : SU S a) (hb : SU S b) : SU S (a * b) :=
  ⟨mul_ne_zero ha.1 hb.1, fun v hv h => (v.isPrime.mem_or_mem h).elim (ha.2 v hv) (hb.2 v hv)⟩

theorem SU.one : SU S (1 : 𝓞 F) :=
  ⟨one_ne_zero, fun v _ h => v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)⟩

theorem SU.unit (u : (𝓞 F)ˣ) : SU S (u : 𝓞 F) :=
  ⟨u.ne_zero, fun v _ h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)⟩

theorem SU.inv_mem {a : 𝓞 F} (ha : SU S a) : (a : F)⁻¹ ∈ SIntegerRing₂ S := by
  intro v hv
  have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) v).2 (ha.2 v hv)
  rw [map_inv₀, RingOfIntegers.coe_eq_algebraMap, this, inv_one]

theorem finitePlace_absv_mul (v : FinitePrime F) (x y : F) : finitePlaceAbs₂ v (x * y) = finitePlaceAbs₂ v x * finitePlaceAbs₂ v y := map_mul _ _ _
theorem finitePlace_absv_nonneg (v : FinitePrime F) (x : F) : 0 ≤ finitePlaceAbs₂ v x := AbsoluteValue.nonneg _ _

theorem absv_le_one_iff_valuation_le_one (v : FinitePrime F) (x : F) : finitePlaceAbs₂ v x ≤ 1 ↔ v.valuation F x ≤ 1 := by
  rw [finitePlaceAbs₂, HeightOneSpectrum.adicAbv_def, ← WithZeroMulInt.toNNReal_le_one_iff
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)]
  norm_cast

theorem finitePlace_absv_integer_le_one (v : FinitePrime F) (a : 𝓞 F) : finitePlaceAbs₂ v (a : F) ≤ 1 :=
  (absv_le_one_iff_valuation_le_one v _).2 (v.valuation_le_one a)

theorem absv_le_inv_absNorm_pow_of_mem_pow (v : FinitePrime F) (a : 𝓞 F) (m : ℕ) (h : a ∈ v.asIdeal ^ m) :
    finitePlaceAbs₂ v (a : F) ≤ ((Ideal.absNorm v.asIdeal : ℝ) ^ m)⁻¹ := by
  have h1 := (v.intValuation_le_pow_iff_mem a m).2 h
  have h2 := (WithZeroMulInt.toNNReal_strictMono
    (HeightOneSpectrum.one_lt_absNorm_nnreal v)).monotone h1
  rw [WithZeroMulInt.toNNReal_neg_apply _ (WithZero.exp_ne_zero (a := -(m : ℤ)))] at h2
  rw [finitePlaceAbs₂, HeightOneSpectrum.adicAbv_def, RingOfIntegers.coe_eq_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap]
  have h3 : (WithZero.unzero (WithZero.exp_ne_zero (a := -(m : ℤ)))).toAdd = -(m : ℤ) := rfl
  rw [h3, zpow_neg, zpow_natCast] at h2
  exact_mod_cast h2

theorem a2_nrm_eq (a : 𝓞 F) : nrm a = (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
  rw [Ideal.absNorm_span_singleton, nrm, Nat.cast_natAbs, Int.cast_abs]

theorem exists_pi (v : FinitePrime F) : ∃ π : 𝓞 F, Ideal.span {π} = v.asIdeal ^ classNumber F := by
  have h0 : v.asIdeal ∈ nonZeroDivisors (Ideal (𝓞 F)) := mem_nonZeroDivisors_of_ne_zero v.ne_bot
  have h1 : ClassGroup.mk0 ⟨v.asIdeal ^ classNumber F, pow_mem h0 _⟩ = 1 := by
    have : (⟨v.asIdeal ^ classNumber F, pow_mem h0 _⟩ : nonZeroDivisors (Ideal (𝓞 F))) =
      ⟨v.asIdeal, h0⟩ ^ classNumber F := rfl
    rw [this, map_pow, classNumber, pow_card_eq_one]
  obtain ⟨π, hπ⟩ := (ClassGroup.mk0_eq_one_iff _).1 h1
  exact ⟨π, hπ.symm⟩

theorem exists_small_one (v : FinitePrime F) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ a : 𝓞 F,
    a ≠ 0 ∧ (∀ w, w ≠ v → a ∉ w.asIdeal) ∧ finitePlaceAbs₂ v (a : F) ≤ Y⁻¹ ∧ nrm a ≤ C * Y := by
  obtain ⟨π, hπ⟩ := exists_pi v
  have hq : (1 : ℝ) < Ideal.absNorm v.asIdeal := by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hQ : (1 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) ^ classNumber F :=
    one_lt_pow₀ hq (classNumber_ne_zero F)
  refine ⟨_, hQ.le, fun Y hY => ?_⟩
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hY hQ
  have hs : Ideal.span {π ^ (k + 1)} = v.asIdeal ^ (classNumber F * (k + 1)) := by
    rw [← Ideal.span_singleton_pow, hπ, pow_mul]
  refine ⟨π ^ (k + 1), fun h => ?_, fun w hw h => ?_, ?_, ?_⟩
  · rw [h, Ideal.span_singleton_zero] at hs
    exact pow_ne_zero _ v.ne_bot hs.symm
  · have h1 : v.asIdeal ^ (classNumber F * (k + 1)) ≤ w.asIdeal := by
      rw [← hs]; exact (Ideal.span_singleton_le_iff_mem _).2 h
    have h2 := (Ideal.IsPrime.pow_le_iff (hP := w.isPrime)
      (mul_ne_zero (classNumber_ne_zero F) (Nat.succ_ne_zero k))).1 h1
    exact hw (HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top h2).symm)
  · refine (absv_le_inv_absNorm_pow_of_mem_pow v _ (classNumber F * (k + 1)) (hs ▸ Ideal.mem_span_singleton_self _)).trans ?_
    rw [pow_mul]
    exact inv_anti₀ (by linarith) hk2.le
  · rw [a2_nrm_eq, hs, map_pow, Nat.cast_pow, pow_mul, pow_succ']
    exact mul_le_mul_of_nonneg_left hk1 (by positivity)

omit [NumberField F] in
theorem a2_nrm_mul (a b : 𝓞 F) : nrm (a * b) = nrm a * nrm b := by
  simp [nrm, abs_mul]

theorem exists_small_unit (S : Finset (FinitePrime F)) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ a : 𝓞 F,
    SU S a ∧ (∀ v ∈ S, finitePlaceAbs₂ v (a : F) ≤ Y⁻¹) ∧ nrm a ≤ C * Y ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun Y _ => ⟨1, SU.one, by simp, by simp [nrm]⟩⟩
  | insert v S hv ih =>
    obtain ⟨C, hC, ih⟩ := ih
    obtain ⟨C', hC', h'⟩ := exists_small_one v
    refine ⟨C' * C, one_le_mul_of_one_le_of_one_le hC' hC, fun Y hY => ?_⟩
    obtain ⟨a, ha, ha1, ha2⟩ := ih Y hY
    obtain ⟨b, hb, hb0, hb1, hb2⟩ := h' Y hY
    refine ⟨b * a, ⟨mul_ne_zero hb ha.1, fun w hw h => ?_⟩, fun w hw => ?_, ?_⟩
    · rw [Finset.mem_insert, not_or] at hw
      exact (w.isPrime.mem_or_mem h).elim (hb0 w hw.1) (ha.2 w hw.2)
    · push_cast
      rw [finitePlace_absv_mul]
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact (mul_le_of_le_one_right (finitePlace_absv_nonneg _ _) (finitePlace_absv_integer_le_one _ _)).trans hb1
      · exact (mul_le_of_le_one_left (finitePlace_absv_nonneg _ _) (finitePlace_absv_integer_le_one _ _)).trans (ha1 w hw)
    · rw [a2_nrm_mul, Finset.card_insert_of_notMem hv]
      calc nrm b * nrm a ≤ (C' * Y) * (C * Y ^ S.card) :=
            mul_le_mul hb2 ha2 (abs_nonneg _) (by positivity)
        _ = _ := by ring

theorem exists_sUnit_mul_integral (ζ : Fin n → SIntegerRing₂ S) :
    ∃ a : 𝓞 F, SU S a ∧ ∃ z : Fin n → 𝓞 F, ∀ i, (z i : F) = a * (ζ i : F) := by
  obtain ⟨C, -, h⟩ := exists_small_unit S
  set Y : ℝ := 1 + ∑ i, ∑ v ∈ S, finitePlaceAbs₂ v (ζ i : F)
  have hY : ∀ i, ∀ v ∈ S, finitePlaceAbs₂ v (ζ i : F) ≤ Y := fun i v hv => by
    have h1 : finitePlaceAbs₂ v (ζ i : F) ≤ ∑ v ∈ S, finitePlaceAbs₂ v (ζ i : F) :=
      Finset.single_le_sum (f := fun v => finitePlaceAbs₂ v (ζ i : F)) (fun _ _ => finitePlace_absv_nonneg _ _) hv
    have h2 : ∑ v ∈ S, finitePlaceAbs₂ v (ζ i : F) ≤ ∑ i, ∑ v ∈ S, finitePlaceAbs₂ v (ζ i : F) :=
      Finset.single_le_sum (f := fun i => ∑ v ∈ S, finitePlaceAbs₂ v (ζ i : F))
        (fun _ _ => Finset.sum_nonneg fun _ _ => finitePlace_absv_nonneg _ _) (Finset.mem_univ i)
    linarith
  have hY1 : 1 ≤ Y := le_add_of_nonneg_right
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => finitePlace_absv_nonneg _ _)
  obtain ⟨a, ha, ha1, -⟩ := h Y hY1
  refine ⟨a, ha, ?_⟩
  have : ∀ i, ∃ z : 𝓞 F, (z : F) = a * (ζ i : F) := fun i => by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one F _ fun v => ?_
    by_cases hv : v ∈ S
    · rw [← absv_le_one_iff_valuation_le_one, finitePlace_absv_mul]
      calc _ ≤ Y⁻¹ * Y := mul_le_mul (ha1 v hv) (hY i v hv) (finitePlace_absv_nonneg _ _) (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    · exact (mul_mem ((SIntegerRing₂ S).algebraMap_mem a) (ζ i).2) v hv
  choose z hz using this
  exact ⟨z, hz⟩

theorem SU.inv_mod {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} (hθ : cond θ ≠ ⊥) {a : 𝓞 F} (ha : SU S a) :
    ∃ b, b * a - 1 ∈ cond θ := by
  have : Finite (𝓞 F ⧸ cond θ) := Ideal.finiteQuotientOfFreeOfNeBot _ hθ
  have hinj : Function.Injective fun x : 𝓞 F ⧸ cond θ => x * Ideal.Quotient.mk _ a := by
    intro x y hxy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [← map_mul] at hxy
    rw [Ideal.Quotient.eq] at hxy ⊢
    intro ζ
    have := hxy ((⟨_, ha.inv_mem⟩ : SIntegerRing₂ S) • ζ)
    rw [← this]
    congr 1
    ext i
    have h0 : (a : F) ≠ 0 := by exact_mod_cast ha.1
    simp only [Pi.smul_apply, smul_eq_mul, SetLike.val_smul, MulMemClass.coe_mul]
    simp only [Algebra.smul_def, map_sub, map_mul, ← RingOfIntegers.coe_eq_algebraMap]
    field_simp
  obtain ⟨b, hb⟩ := Finite.injective_iff_surjective.1 hinj 1
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨b, ?_⟩
  rw [← Ideal.Quotient.eq, map_mul, map_one]; exact hb

abbrev GenIx (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)

theorem card_genIx : Fintype.card (GenIx F n) = n * Module.finrank ℚ F := by
  rw [Fintype.card_prod, Fintype.card_fin, ← Module.finrank_eq_card_chooseBasisIndex,
    RingOfIntegers.rank]

def gen (S : Finset (FinitePrime F)) (a : 𝓞 F) (k : GenIx F n) : Fin n → SIntegerRing₂ S :=
  Pi.single k.1 (algebraMap (𝓞 F) (SIntegerRing₂ S) (a * RingOfIntegers.basis F k.2))

theorem eq_one_of_gen {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} (hθ : cond θ ≠ ⊥) {a : 𝓞 F} (ha : SU S a)
    (h : ∀ k, θ (gen S a k) = 1) : θ = 1 := by
  let Kr : AddSubgroup (Fin n → SIntegerRing₂ S) :=
    { carrier := {x | θ x = 1}
      zero_mem' := θ.map_zero_eq_one
      add_mem' := fun {x y} hx hy => by
        rw [Set.mem_ofPred_eq] at *; rw [θ.map_add_eq_mul, hx, hy, one_mul]
      neg_mem' := fun {x} hx => by
        rw [Set.mem_ofPred_eq] at *; rw [θ.map_neg_eq_inv, hx, inv_one] }
  ext ζ
  obtain ⟨a', ha', z, hz⟩ := exists_sUnit_mul_integral ζ
  obtain ⟨b, hb⟩ := (ha.mul ha').inv_mod hθ
  have h1 : ζ = ∑ i, ∑ k, (RingOfIntegers.basis F).repr (b * z i) k • gen S a (i, k) -
      (b * (a * a') - 1) • ζ := by
    ext j
    have h2 := congrArg (fun x : 𝓞 F => (a : F) * (x : F)) ((RingOfIntegers.basis F).sum_repr (b * z j))
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, gen]
    rw [Finset.sum_eq_single j (fun i _ hi => by simp [Pi.single_eq_of_ne hi.symm]) (by simp)]
    simp only [Pi.single_eq_same, Algebra.smul_def, AddSubgroupClass.coe_sub,
      AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      Subalgebra.coe_algebraMap, map_sub, map_mul, map_one, ← RingOfIntegers.coe_eq_algebraMap]
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_mul, Finset.mul_sum,
      zsmul_eq_mul, map_intCast] at h2 hz ⊢
    rw [hz] at h2
    simp only [eq_intCast]
    have h3 : ∀ k, algebraMap (𝓞 F) F a * (((RingOfIntegers.basis F).repr (b * z j) k : F) *
      algebraMap (𝓞 F) F (RingOfIntegers.basis F k)) = ((RingOfIntegers.basis F).repr (b * z j) k : F) *
      (algebraMap (𝓞 F) F a * algebraMap (𝓞 F) F (RingOfIntegers.basis F k)) := fun k => by ring
    simp only [h3] at h2
    rw [h2]; simp; ring
  have : ζ ∈ Kr := by
    rw [h1]
    exact sub_mem (sum_mem fun i _ => sum_mem fun k _ => zsmul_mem (h (i, k) : _ ∈ Kr) _) (hb ζ)
  exact this

theorem char_ne_zero {A : Type} [AddCommGroup A] (θ : AddChar A ℂ) (x : A) : θ x ≠ 0 := fun h => by
  have := θ.map_add_eq_mul x (-x)
  rw [add_neg_cancel, θ.map_zero_eq_one, h, zero_mul] at this
  exact one_ne_zero this

theorem cond_mul_le (θ θ' : AddChar (Fin n → SIntegerRing₂ S) ℂ) : cond θ * cond θ' ≤ cond (θ / θ') := by
  refine le_trans Ideal.mul_le_inf fun a ha ζ => ?_
  rw [AddChar.div_apply', ha.1 ζ, ha.2 ζ, div_one]

theorem cond_div_ne_bot {θ θ' : AddChar (Fin n → SIntegerRing₂ S) ℂ} (h : cond θ ≠ ⊥) (h' : cond θ' ≠ ⊥) :
    cond (θ / θ') ≠ ⊥ := fun h0 =>
  mul_ne_zero h h' (le_bot_iff.1 (h0 ▸ cond_mul_le θ θ'))

theorem pow_absNorm_cond (θ : AddChar (Fin n → SIntegerRing₂ S) ℂ) (x : Fin n → SIntegerRing₂ S) :
    θ x ^ Ideal.absNorm (cond θ) = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, ← Nat.cast_smul_eq_nsmul (𝓞 F)]
  exact Ideal.absNorm_mem (cond θ) x

theorem exists_chars_finset (S : Finset (FinitePrime F)) (n N : ℕ) :
    ∃ T : Finset (AddChar (Fin n → SIntegerRing₂ S) ℂ),
      (∀ θ, θ ∈ T ↔ cond θ ≠ ⊥ ∧ Ideal.absNorm (cond θ) ≤ N) ∧
        T.card ≤ N ^ (2 * (n * Module.finrank ℚ F)) := by
  classical
  let R : Finset ℂ := (Finset.Icc 1 N).biUnion fun m => Polynomial.nthRootsFinset m 1
  have hR : R.card ≤ N ^ 2 := by
    refine Finset.card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ N fun m hm => ?_).trans (by simp [sq])
    exact (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_nthRoots _ _).trans (Finset.mem_Icc.1 hm).2)
  let A : Set (AddChar (Fin n → SIntegerRing₂ S) ℂ) := {θ | cond θ ≠ ⊥ ∧ Ideal.absNorm (cond θ) ≤ N}
  let f : AddChar (Fin n → SIntegerRing₂ S) ℂ → GenIx F n → ℂ := fun θ k => θ (gen S 1 k)
  have hinj : Set.InjOn f A := fun θ hθ θ' hθ' h => by
    rw [← div_eq_one]
    refine eq_one_of_gen (cond_div_ne_bot hθ.1 hθ'.1) SU.one fun k => ?_
    rw [AddChar.div_apply', show θ (gen S 1 k) = θ' (gen S 1 k) from congrFun h k,
      div_self (char_ne_zero _ _)]
  have hmap : Set.MapsTo f A (Fintype.piFinset fun _ : GenIx F n => R) := fun θ hθ => by
    have h0 : 0 < Ideal.absNorm (cond θ) :=
      Nat.pos_of_ne_zero fun h => hθ.1 (Ideal.absNorm_eq_zero_iff.1 h)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, R, Finset.mem_biUnion]
    exact fun k => ⟨_, Finset.mem_Icc.2 ⟨h0, hθ.2⟩,
      (Polynomial.mem_nthRootsFinset h0 _).2 (pow_absNorm_cond θ _)⟩
  have hfin : A.Finite := Set.Finite.of_injOn hmap hinj (Finset.finite_toSet _)
  refine ⟨hfin.toFinset, fun θ => hfin.mem_toFinset, ?_⟩
  refine (Finset.card_le_card_of_injOn f (by rwa [hfin.coe_toFinset]) (by rwa [hfin.coe_toFinset])).trans ?_
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, card_genIx, pow_mul N]
  exact Nat.pow_le_pow_left hR _

theorem finite_chars (S : Finset (FinitePrime F)) (n : ℕ) (Y : ℝ) :
    {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ | cond θ ≠ ⊥ ∧ (Ideal.absNorm (cond θ) : ℝ) ≤ Y}.Finite := by
  obtain ⟨T, hT, -⟩ := exists_chars_finset S n ⌊Y⌋₊
  exact T.finite_toSet.subset fun θ hθ => (hT θ).2 ⟨hθ.1, Nat.le_floor hθ.2⟩
end CellEstimates
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)} {n : ℕ}

theorem a2_den_ne_bot (β : Matrix (Fin n) (Fin n) F) : den S β ≠ ⊥ := by
  choose m hm a ha using fun ij : Fin n × Fin n => exists_den (β ij.1 ij.2)
  intro h
  have h1 : ((∏ ij, m ij : ℕ) : 𝓞 F) ∈ den S β := fun i j => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (i, j))]
    have := mul_mem (coe_ringOfIntegers_mem_sIntegerRing (S := S) (a (i, j)))
      (natCast_mem (SIntegerRing₂ S) (∏ ij ∈ Finset.univ.erase (i, j), m ij))
    rw [ha] at this
    convert this using 1
    push_cast; ring
  rw [h, Ideal.mem_bot, Nat.cast_eq_zero] at h1
  exact Finset.prod_ne_zero_iff.2 (fun ij _ => Nat.one_le_iff_ne_zero.1 (hm ij)) h1

theorem mem_den_smul {β : Matrix (Fin n) (Fin n) F} {a ν : 𝓞 F} (h : a * ν ∈ den S β) :
    a ∈ den S ((ν : F) • β) := fun i j => by
  have := h i j
  rw [Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
  simpa using this

theorem den_le_smul (β : Matrix (Fin n) (Fin n) F) (ν : 𝓞 F) : den S β ≤ den S ((ν : F) • β) :=
  fun _ ha => mem_den_smul (Ideal.mul_mem_right _ _ ha)

theorem le_pow_succ_of_colon {R : Type} [CommRing R] [IsDedekindDomain R] {𝔟 𝔡 : Ideal R} {ν : R}
    {j : ℕ} (hν : ν ∈ 𝔡 ^ j) (h : ∀ a, a * ν ∈ 𝔟 → a ∈ 𝔡) : 𝔟 ≤ 𝔡 ^ (j + 1) := by
  have : ∀ i ≤ j + 1, 𝔟 ≤ 𝔡 ^ i := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      obtain ⟨𝔟', h'⟩ := Ideal.dvd_iff_le.2 (ih (by omega))
      rw [h', pow_succ]
      refine Ideal.mul_mono_right fun a ha => h a ?_
      rw [h', mul_comm a]
      exact Ideal.mul_mem_mul (Ideal.pow_le_pow_right (by omega) hν) ha
  exact this _ le_rfl

theorem cond_ne_top {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} (h : θ ≠ 1) : cond θ ≠ ⊤ := fun h' => h (by
  ext ζ
  have : (1 : 𝓞 F) ∈ cond θ := h' ▸ Submodule.mem_top
  simpa using this ζ)

theorem cond_of_den {θ : AddChar (Fin n → SIntegerRing₂ S) ℂ} {β : Matrix (Fin n) (Fin n) F} {ν : 𝓞 F}
    (h : den S ((ν : F) • β) ≤ cond θ) :
    cond θ ≠ ⊥ ∧ (Ideal.absNorm (cond θ) : ℝ) ≤ Ideal.absNorm (den S β) := by
  have h1 := (den_le_smul β ν).trans h
  refine ⟨fun h0 => a2_den_ne_bot β (le_bot_iff.1 (h0 ▸ h1)), ?_⟩
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 =>
    a2_den_ne_bot β (Ideal.absNorm_eq_zero_iff.1 h0)) (Ideal.absNorm_dvd_absNorm_of_le h1)

theorem exists_nu [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ θ : AddChar (Fin n → SIntegerRing₂ S) ℂ, θ ≠ 1 → cond θ ≠ ⊥ → ∀ X : ℝ, 1 ≤ X → ∃ ν : 𝓞 F,
      PrimeTo S ν ∧ nrm ν ≤ C * X ^ Module.finrank ℚ F ∧
      ∀ β : Matrix (Fin n) (Fin n) F, den S ((ν : F) • β) ≤ cond θ →
        X < Ideal.absNorm (den S β) := by
  obtain ⟨C, hC, hrep⟩ := exists_near_rep (F := F)
  obtain ⟨_, -, hu⟩ := exists_small_unit S
  obtain ⟨π, hπ, hπ1, -⟩ := hu 2 one_le_two
  have hπv : ∀ v ∈ S, π ∈ v.asIdeal := fun v hv =>
    (absValue_lt_one_iff_mem_asIdeal v π).1 ((hπ1 v hv).trans_lt (by norm_num))
  have hπn := one_le_nrm hπ.1
  refine ⟨(3 * C * nrm π) ^ Module.finrank ℚ F, one_le_pow₀ (by nlinarith), fun θ h1 h0 X hX => ?_⟩
  have hq : (1 : ℝ) < Ideal.absNorm (cond θ) := by
    have h2 : Ideal.absNorm (cond θ) ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.1 h)
    have h3 : Ideal.absNorm (cond θ) ≠ 1 := fun h => cond_ne_top h1 (Ideal.absNorm_eq_one_iff.1 h)
    exact_mod_cast (by omega : 1 < Ideal.absNorm (cond θ))
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near hX hq
  obtain ⟨b, hb⟩ := hπ.inv_mod h0
  set I : Ideal (𝓞 F) := cond θ ^ j * Ideal.span {π} with hI
  have hI0 : I ≠ ⊥ := mul_ne_zero (pow_ne_zero _ h0) (by simpa using hπ.1)
  have hIn : (Ideal.absNorm I : ℝ) ≤ X * nrm π := by
    rw [hI, map_mul, map_pow, nrm_eq_absNorm]; push_cast; gcongr
  have hI1 := one_le_absNorm hI0
  obtain ⟨ν, hν, hν1⟩ := hrep I hI0 ((b * π - 1) ^ j) fun _ => 2 * (C * Ideal.absNorm I)
  have hCI : 0 < C * Ideal.absNorm I := by positivity
  have hνd : ν ∈ cond θ ^ j := by
    simpa using add_mem (Ideal.mul_le_left hν) (Ideal.pow_mem_pow hb j)
  refine ⟨ν, ⟨fun h => ?_, fun v hv h => ?_⟩, ?_, fun β hβ => ?_⟩
  · obtain ⟨σ⟩ : Nonempty (RPl F) := inferInstance
    have := (abs_le.1 (hν1 σ)).1
    rw [h] at this
    simp only [map_zero, zero_sub] at this
    linarith
  · have h2 : ν - (b * π - 1) ^ j ∈ v.asIdeal :=
      (Ideal.span_singleton_le_iff_mem _).2 (hπv v hv) (Ideal.mul_le_right hν)
    have h3 : (b * π - 1) ^ j ∈ v.asIdeal := by simpa using sub_mem h h2
    have h4 := sub_mem (Ideal.mul_mem_left _ b (hπv v hv)) (v.isPrime.mem_of_pow_mem _ h3)
    rw [sub_sub_cancel] at h4
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h4)
  · rw [nrm_eq_prod, ← mul_pow, ← card_realPlaces_eq_finrank₂, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun σ _ => ?_
    have := abs_le.1 (hν1 σ)
    have h2 : C * Ideal.absNorm I ≤ C * (X * nrm π) := by gcongr
    rw [abs_le]; constructor <;> nlinarith
  · have h2 := le_pow_succ_of_colon (𝔟 := den S β) hνd fun a ha => hβ (mem_den_smul ha)
    refine hj2.trans_le ?_
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 =>
      a2_den_ne_bot β (Ideal.absNorm_eq_zero_iff.1 h0)) (Ideal.absNorm_dvd_absNorm_of_le h2)
    rw [map_pow] at this
    exact_mod_cast this
end CellEstimates
end
end
section
open NumberField IsDedekindDomain
noncomputable section
namespace CellEstimates
variable {F : Type} [Field F] [NumberField F] {S : Finset (FinitePrime F)}

theorem exists_small_nat (S : Finset (FinitePrime F)) : ∃ C : ℝ, 1 ≤ C ∧ ∀ Y : ℝ, 1 ≤ Y → ∃ m : ℕ,
    1 ≤ m ∧ (∀ v ∈ S, finitePlaceAbs₂ v (m : F) ≤ Y⁻¹) ∧ (m : ℝ) ≤ C * Y ^ S.card := by
  obtain ⟨C, hC, h⟩ := exists_small_unit S
  refine ⟨C, hC, fun Y hY => ?_⟩
  obtain ⟨a, ha, h1, h2⟩ := h Y hY
  rw [nrm_eq_absNorm] at h2
  refine ⟨Ideal.absNorm (Ideal.span {a}), ?_, fun v hv => ?_, h2⟩
  · have := one_le_nrm ha.1
    rw [nrm_eq_absNorm] at this
    exact_mod_cast this
  · obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {a}))
    have : ((Ideal.absNorm (Ideal.span {a}) : ℕ) : F) = (b : F) * a := by
      rw [← map_natCast (algebraMap (𝓞 F) F), ← hb, map_mul]
    rw [this, finitePlaceAbs₂_mul]
    exact (mul_le_mul (finitePlaceAbs₂_int_le_one v b) (h1 v hv) (finitePlaceAbs₂_nonneg _ _) zero_le_one).trans
      (by rw [one_mul])

theorem exists_mul_near_one (v : FinitePrime F) {c : 𝓞 F} (hc : c ∉ v.asIdeal) (R : ℝ) :
    ∃ a : 𝓞 F, finitePlaceAbs₂ v ((a : F) * c - 1) * R ≤ 1 := by
  obtain ⟨a, b, hb, h⟩ := v.isMaximal.exists_inv hc
  obtain ⟨k, hk⟩ := exists_absValue_pow_mul_le_one {v} (b : F)
    (fun w hw => by rw [Finset.mem_singleton.1 hw]; exact (absValue_lt_one_iff_mem_asIdeal v b).2 hb) fun _ => R
  obtain ⟨e, he⟩ := one_sub_dvd_one_sub_pow b k
  refine ⟨e * a, ?_⟩
  have h1 : e * a * c - 1 = -b ^ k := by
    have : 1 - b = a * c := by rw [← h]; ring
    rw [this] at he
    linear_combination -he
  have h2 : ((e * a : 𝓞 F) : F) * c - 1 = -(b : F) ^ k := by exact_mod_cast congrArg (fun x : 𝓞 F => (x : F)) h1
  rw [h2, finitePlaceAbs₂_neg, finitePlaceAbs₂_pow]
  exact hk v (Finset.mem_singleton_self v)

theorem exists_sInteger_near_at_place_small_elsewhere {v : FinitePrime F} (hv : v ∈ S) (r : F) {η : ℝ} (hη : 0 < η) :
    ∃ y ∈ SIntegerRing₂ S, finitePlaceAbs₂ v (y - r) ≤ η ∧ ∀ w ∈ S, w ≠ v → finitePlaceAbs₂ w y ≤ η := by
  classical
  obtain ⟨D, hD, hr⟩ := exists_primeTo_den S r
  have : ¬ ∏ w ∈ S.erase v, w.asIdeal ≤ v.asIdeal := fun h => by
    obtain ⟨w, hw, h⟩ := (Ideal.IsPrime.prod_le v.isPrime).1 h
    exact Finset.ne_of_mem_erase hw
      (HeightOneSpectrum.ext (w.isMaximal.eq_of_le v.isPrime.ne_top h))
  obtain ⟨b, hb, hbv⟩ := SetLike.not_le_iff_exists.1 this
  obtain ⟨k, hk⟩ := exists_absValue_pow_mul_le_one (S.erase v) (b : F) (fun w hw =>
    (absValue_lt_one_iff_mem_asIdeal w b).2 ((Ideal.prod_le_inf.trans (Finset.inf_le hw)) hb))
    fun w => finitePlaceAbs₂ w (D * r) / η
  obtain ⟨a, ha⟩ := exists_mul_near_one v (c := D * b ^ k) (fun h =>
    (v.isPrime.mem_or_mem h).elim (hD.2 v hv) fun h => hbv (v.isPrime.mem_of_pow_mem _ h))
    (finitePlaceAbs₂ v r / η)
  refine ⟨a * (b ^ k * (D * r)), mul_mem (coe_ringOfIntegers_mem_sIntegerRing a) (mul_mem (pow_mem (coe_ringOfIntegers_mem_sIntegerRing b) _) hr),
    ?_, fun w hw hne => ?_⟩
  · have : (a : F) * (b ^ k * (D * r)) - r = ((a : F) * (D * b ^ k : 𝓞 F) - 1) * r := by
      push_cast; ring
    rw [this, finitePlaceAbs₂_mul]
    rwa [← mul_div_assoc, div_le_one hη] at ha
  · have := hk w (Finset.mem_erase.2 ⟨hne, hw⟩)
    rw [← mul_div_assoc, div_le_one hη, ← finitePlaceAbs₂_pow, ← finitePlaceAbs₂_mul] at this
    rw [finitePlaceAbs₂_mul]
    exact (mul_le_mul (finitePlaceAbs₂_int_le_one w a) this (finitePlaceAbs₂_nonneg _ _) zero_le_one).trans
      (by rw [one_mul])

theorem norm_sub_le_max' {v : FinitePrime F} (a b c : v.adicCompletion F) {η : ℝ} (h : ‖a - b‖ ≤ η)
    (h' : ‖b - c‖ ≤ η) : ‖a - c‖ ≤ η := by
  have := IsUltrametricDist.norm_add_le_max (a - b) (b - c)
  rw [sub_add_sub_cancel] at this
  exact this.trans (max_le h h')

theorem exists_sInteger_div_approx_completions {D : 𝓞 F} (hD : PrimeTo S D) (x : (v : S) → v.1.adicCompletion F) {η : ℝ}
    (hη : 0 < η) : ∃ ζ ∈ SIntegerRing₂ S, ∀ v : S, ‖FinitePlace.embedding v.1 (ζ / D) - x v‖ ≤ η := by
  classical
  have h1 : ∀ v : S, ∃ r : F, ‖FinitePlace.embedding v.1 r - x v‖ ≤ η := fun v => by
    obtain ⟨r, hr⟩ := (HeightOneSpectrum.denseRange_algebraMap F v.1).exists_dist_lt (x v) hη
    exact ⟨r, by rw [dist_comm, dist_eq_norm] at hr; exact hr.le⟩
  choose r hr using h1
  choose y hy h2 h3 using fun v : S => exists_sInteger_near_at_place_small_elsewhere v.2 (D * r v) hη
  refine ⟨∑ v, y v, sum_mem fun v _ => hy v, fun v => norm_sub_le_max' _ _ _ ?_ (hr v)⟩
  have hD0 := hD.coe_ne_zero
  have : (∑ v, y v) / D - r v = ((y v - D * r v) + ∑ w ∈ Finset.univ.erase v, y w) / D := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]; field_simp; ring
  rw [← map_sub, ← finitePlaceAbs_eq_norm_embedding, this, finitePlaceAbs₂_div, hD.absValue_eq_one_of_primeTo v.2, div_one]
  refine (finitePlaceAbs₂_add_le _ _ _).trans (max_le (h2 v) (finitePlaceAbs₂_sum_le _ _ _ hη.le fun w hw =>
    h3 w v v.2 fun h => Finset.ne_of_mem_erase hw (Subtype.ext h.symm)))

abbrev GIx (F : Type) [Field F] [NumberField F] (n : ℕ) :=
  Fin n × Module.Free.ChooseBasisIndex ℤ (𝓞 F)

theorem exists_grid [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ) : ∃ Cb : ℝ, 0 ≤ Cb ∧
    ∀ (D : 𝓞 F) (m : ℕ) (η ρ : ℝ) (x : Rn S n), PrimeTo S D → 1 ≤ m → 0 < η → 0 ≤ ρ →
      (∀ v ∈ S, finitePlaceAbs₂ v (m : F) ≤ η) → (∀ σ : RPl F, |σ (D : F)|⁻¹ ≤ ρ) →
      ∃ (x₀ : Arch F n) (b : GIx F n → Arch F n) (t : GIx F n → ℝ), (∀ j, ‖b j‖ ≤ Cb * m * ρ) ∧
        (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) ∧ x.1 = x₀ + ∑ j, t j • b j ∧
        ∀ k : GIx F n → ℕ, ∃ ζ : Fin n → SIntegerRing₂ S,
          (emb S fun i => (ζ i : F) / D).1 = x₀ + ∑ j, (k j : ℝ) • b j ∧
          ∀ i v, ‖(emb S fun i => (ζ i : F) / D).2 i v - x.2 i v‖ ≤ η := by
  classical
  obtain ⟨B, hB, -⟩ := exists_rbasis (F := F)
  refine ⟨‖fun l => B l‖, norm_nonneg _, fun D m η ρ x hD hm hη hρ hmv hρD => ?_⟩
  choose z hz hz' using fun i => exists_sInteger_div_approx_completions hD (x.2 i) hη
  have hD0 := hD.coe_ne_zero
  have hσ : ∀ σ : RPl F, σ (D : F) ≠ 0 := fun σ => (map_ne_zero σ).2 hD0
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  set s : GIx F n → ℝ := fun j =>
    B.repr (fun σ => (σ (D : F) * x.1 j.1 σ - σ (z j.1)) / m) j.2 with hs
  set b : GIx F n → Arch F n := fun j i σ => if j.1 = i then m * B j.2 σ / σ (D : F) else 0 with hb
  have hsum : ∀ (u : GIx F n → ℝ) i σ, (∑ j, u j • b j) i σ =
      m * (∑ l, u (i, l) * B l σ) / σ (D : F) := fun u i σ => by
    simp only [Finset.sum_apply, Pi.smul_apply, hb, smul_eq_mul, Fintype.sum_prod_type_right,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum,
      Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by ring
  refine ⟨fun i σ => σ (z i) / σ (D : F) + (∑ j, (⌊s j⌋ : ℝ) • b j) i σ, b, fun j => Int.fract (s j),
    fun j => ?_, fun j => ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ?_, fun k => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i =>
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => ?_
    simp only [hb]
    split_ifs
    · rw [div_eq_mul_inv, norm_mul, norm_mul, norm_inv, Real.norm_natCast, mul_comm (m : ℝ)]
      gcongr
      · exact (norm_le_pi_norm _ σ).trans (norm_le_pi_norm (fun l => B l) j.2)
      · exact hρD σ
    · rw [norm_zero]; positivity
  · ext i σ
    have := congrFun (B.sum_repr (fun σ => (σ (D : F) * x.1 i σ - σ (z i)) / m)) σ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : ∑ l, (⌊s (i, l)⌋ : ℝ) * B l σ + ∑ l, Int.fract (s (i, l)) * B l σ =
        (σ (D : F) * x.1 i σ - σ (z i)) / m := by
      rw [← this, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by rw [← add_mul, Int.floor_add_fract]
    have h0 := hσ σ
    simp only [Pi.add_apply, hsum]
    rw [add_assoc, ← add_div, ← mul_add, e]
    field_simp
    ring
  · set a : Fin n → 𝓞 F := fun i => ∑ l, (⌊s (i, l)⌋ + k (i, l) : ℤ) • RingOfIntegers.basis F l
      with ha
    refine ⟨fun i => ⟨z i + m * a i, add_mem (hz i) (mul_mem (natCast_mem _ _) (coe_ringOfIntegers_mem_sIntegerRing _))⟩,
      ?_, fun i v => norm_sub_le_max' _ _ _ ?_ (hz' i v)⟩
    · ext i σ
      have e : σ (a i : F) = ∑ l, (⌊s (i, l)⌋ : ℝ) * B l σ + ∑ l, (k (i, l) : ℝ) * B l σ := by
        rw [← Finset.sum_add_distrib]
        simp only [ha, hB, RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul]
        exact Finset.sum_congr rfl fun l _ => by simp; ring
      simp only [emb, Pi.add_apply, hsum, map_div₀, map_add, map_mul, map_natCast, e]
      ring
    · simp only [emb]
      have : (z i + m * a i) / D - z i / D = (m : F) * a i / D := by ring
      rw [← map_sub, ← finitePlaceAbs_eq_norm_embedding, this, finitePlaceAbs₂_div, hD.absValue_eq_one_of_primeTo v.2, div_one, finitePlaceAbs₂_mul]
      exact (mul_le_mul (hmv v v.2) (finitePlaceAbs₂_int_le_one _ _) (finitePlaceAbs₂_nonneg _ _) hη.le).trans
        (by rw [mul_one])

theorem Omega_near {n i₀ : ℕ} {x y : Loc S n} (hx : x ∈ Omega S n i₀) (h : ∀ i v, ‖y i v - x i v‖ ≤ 1) :
    y ∈ Omega S n i₀ := fun i v => by
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀ := one_le_pow₀ (one_le_absNorm v.1.ne_bot)
  simpa using norm_sub_le_max' (y i v) (x i v) 0 ((h i v).trans h1) (by simpa using hx i v)

theorem isClopen_Omega (n i₀ : ℕ) : IsClopen (Omega S n i₀) := by
  have : Omega S n i₀ = ⋂ i, ⋂ v : S, (fun x : Loc S n => x i v) ⁻¹'
      Metric.closedBall 0 ((Ideal.absNorm v.1.asIdeal : ℝ) ^ i₀) := by
    ext x; simp [Omega]
  rw [this]
  refine isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun v =>
    (IsUltrametricDist.isClopen_closedBall _ ?_).preimage (by fun_prop)
  exact (lt_of_lt_of_le one_pos (one_le_pow₀ (one_le_absNorm v.1.ne_bot))).ne'

theorem denseRange_emb [IsTotallyReal F] (S : Finset (FinitePrime F)) (n : ℕ) :
    DenseRange (emb S (n := n)) := by
  obtain ⟨Cb, hCb, h⟩ := exists_grid S n
  obtain ⟨C, -, hm⟩ := exists_small_nat S
  obtain ⟨l, hl, hl'⟩ := exists_prime_isPrimeToExceptionalSet S
  refine Metric.denseRange_iff.2 fun x ε hε => ?_
  obtain ⟨m, hm1, hm, -⟩ := hm (1 + (ε / 2)⁻¹) (by simp; positivity)
  have hη : (1 + (ε / 2)⁻¹)⁻¹ ≤ ε / 2 := inv_le_of_inv_le₀ (by positivity) (by linarith)
  have hl1 : (1 : ℝ) < l := by exact_mod_cast hl.one_lt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (Fintype.card (GIx F n) * (Cb * m) / ε) hl1
  obtain ⟨x₀, b, t, hb, ht, hx, H⟩ := h ((l ^ k : ℕ) : 𝓞 F) m (ε / 2) ((l : ℝ) ^ k)⁻¹ x (hl'.pow k) hm1
    (by positivity) (by positivity) (fun v hv => (hm v hv).trans hη) fun σ => by simp
  obtain ⟨ζ, h1, h2⟩ := H 0
  refine ⟨fun i => (ζ i : F) / ((l ^ k : ℕ) : 𝓞 F), ?_⟩
  rw [Prod.dist_eq]
  refine max_lt ?_ (lt_of_le_of_lt (b := ε / 2) ((dist_pi_le_iff (by positivity)).2 fun i =>
    (dist_pi_le_iff (by positivity)).2 fun v => by rw [dist_comm, dist_eq_norm]; exact h2 i v)
    (by linarith))
  rw [h1, hx]
  simp only [Pi.zero_apply, Nat.cast_zero, zero_smul, Finset.sum_const_zero, add_zero,
    dist_self_add_left]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum (g := fun _ => Cb * m * ((l : ℝ) ^ k)⁻¹)
    fun j _ => ?_)).trans_lt ?_
  · rw [norm_smul, Real.norm_of_nonneg (ht j).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ht j).2).trans (hb j)
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← div_eq_mul_inv,
      div_lt_iff₀ (by positivity), mul_comm ε]
    rwa [div_lt_iff₀ hε] at hk
end CellEstimates
end
end
