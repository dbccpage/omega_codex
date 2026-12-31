import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc

open Filter Topology

namespace ArtinSoluble.P

variable {p : ℕ} [hp : Fact p.Prime] {σ : Type}

namespace Disc

theorem norm_p : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_p]

theorem norm_p_lt : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

noncomputable def ofNat (n : σ → ℕ) : Multiplicative (σ → ℤ_[p]) := .ofAdd fun s => n s

theorem dense_ofNat : DenseRange (ofNat : (σ → ℕ) → Multiplicative (σ → ℤ_[p])) :=
  DenseRange.piMap fun _ => PadicInt.denseRange_natCast

theorem apply_ofNat [Fintype σ] {K : Type} [NormedField K] (χ : CharsIn p σ K) (n : σ → ℕ) :
    (χ (ofNat n) : K) = ∏ s, (1 + coord χ s) ^ n s := by
  classical
  have : ofNat (p := p) n = ∏ s, Multiplicative.ofAdd (Pi.single s 1) ^ n s :=
    Multiplicative.toAdd.injective (funext fun s => by simp [ofNat, Pi.single_apply])
  simp [this, coord]

theorem coord_mul {K : Type} [NormedField K] (χ ξ : CharsIn p σ K) (s) :
    coord (χ * ξ) s = coord χ s + (1 + coord χ s) * coord ξ s := by
  simp only [coord, ContinuousMonoidHom.mul_apply, Units.val_mul]; ring

theorem exists_addChar {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [CompleteSpace K] {t : K} (h : ‖t‖ < 1) :
    ∃ κ : AddChar ℤ_[p] K, Continuous κ ∧ κ 1 = 1 + t := by
  let _ := ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).toAlgebra
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x => by
    change ‖algebraMap ℚ_[p] K r * x‖ ≤ _; simp
  have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one h
  exact ⟨_, PadicInt.continuous_addChar_of_value_at_one h, PadicInt.addChar_of_value_at_one_def h⟩

theorem norm_addChar_lt {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] (κ : AddChar ℤ_[p] K) (h : Continuous κ) :
    ‖κ 1 - 1‖ < 1 := by
  let _ := ((algebraMap ℚ_[p] K).comp PadicInt.Coe.ringHom).toAlgebra
  have : IsUltrametricDist K := .of_normedAlgebra ℚ_[p]
  have : IsBoundedSMul ℤ_[p] K := .of_norm_smul_le fun r x => by
    change ‖algebraMap ℚ_[p] K r * x‖ ≤ _; simp
  exact tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.1 (AddChar.tendsto_eval_one_sub_pow h)

end Disc

open Disc

theorem Disc.nonempty_roots : Nonempty (Roots p) := by
  let Z := (PadicInt.subring p).toAddSubgroup
  let q := QuotientAddGroup.mk' Z
  have hq (x) : q x = 0 ↔ ‖x‖ ≤ 1 := QuotientAddGroup.eq_zero_iff x
  have p0 : (p : ℚ_[p]) ≠ 0 := by simp [hp.out.ne_zero]
  have p1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  obtain ⟨ζ, rfl⟩ := hζ.isUnit hp.out.ne_zero
  have lift {A : Type} [AddCommGroup A] (a : A) (h : p • a = 0) : ∃ f : ZMod p →+ A, f 1 = a :=
    ⟨ZMod.lift p ⟨zmultiplesHom _ a, by simpa using h⟩, by rw [← Int.cast_one, ZMod.lift_coe]; simp⟩
  obtain ⟨f, hf⟩ := lift (q (p : ℚ_[p])⁻¹) (by rw [← map_nsmul, hq, nsmul_eq_mul, mul_inv_cancel₀ p0, norm_one])
  obtain ⟨g, hg⟩ := lift (Additive.ofMul ζ) (Units.ext hζ.pow_eq_one : ζ ^ p = 1)
  let _ : DivisibleBy (Additive (PadicAlgCl p)ˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn a => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq a.toMul.1 (Nat.pos_of_ne_zero hn)
    obtain ⟨z, rfl⟩ : IsUnit z := (isUnit_pow_iff hn).1 (hz ▸ Units.isUnit _)
    exact ⟨.ofMul z, (Units.ext hz : z ^ n = a.toMul)⟩
  let _ := AddGroup.divisibleByIntOfDivisibleByNat (Additive (PadicAlgCl p)ˣ)
  obtain ⟨h, rfl⟩ := (Module.Baer.of_divisible _).extension_property_addMonoidHom f
    ((injective_iff_map_eq_zero _).2 fun a ha => by_contra fun a0 => by
      have := map_nsmul f a⁻¹.val a
      rw [ha, smul_zero, nsmul_eq_mul, ZMod.natCast_zmod_val, inv_mul_cancel₀ a0, hf, hq, norm_inv, Padic.norm_p, inv_inv] at this
      linarith) g
  have : DiscreteTopology (ℚ_[p] ⧸ Z) := QuotientAddGroup.discreteTopology (by
    convert IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero
    exact Set.ext fun _ => mem_closedBall_zero_iff.symm)
  have hc : Continuous fun x => (h (q x)).toMul :=
    (continuous_of_discreteTopology (f := fun y => (h y).toMul)).comp continuous_quot_mk
  refine ⟨⟨AddMonoidHom.toMultiplicativeLeft (h.comp q), hc⟩, fun x => ?_⟩
  change (h (q x)).toMul = 1 ↔ _
  refine ⟨fun hx => by_contra fun x1 => ?_, fun hx => by simp [(hq x).2 hx]⟩
  have H : (fun a : ℤ_[p] => (h (q (a * x))).toMul) = 1 := PadicInt.denseRange_natCast.equalizer
    (hc.comp (by fun_prop)) continuous_const (funext fun n => by
      simp only [Function.comp, PadicInt.coe_natCast, ← nsmul_eq_mul, map_nsmul, toMul_nsmul, hx, one_pow, Pi.one_apply])
  have x0 : x ≠ 0 := by rintro rfl; simp at x1
  have x2 := (Padic.norm_le_pow_iff_norm_lt_pow_add_one x 0).not.1 (by simpa using x1)
  have := congr_fun H ⟨(p : ℚ_[p])⁻¹ / x, by rw [norm_div, div_le_one (by positivity)]; simpa using x2⟩
  change (h (q ((p : ℚ_[p])⁻¹ / x * x))).toMul = 1 at this
  rw [div_mul_cancel₀ _ x0, ← hf, ← AddMonoidHom.comp_apply, hg] at this
  exact hζ.ne_one hp.out.one_lt (congrArg Units.val this)

variable [Fintype σ]

theorem Disc.finOrder_θ (z : Roots p) (ℓ : σ → ℚ_[p]) (n : ℕ) : IsOfFinOrder (z.θ ℓ n) := by
  obtain ⟨k, hk⟩ := (eventually_all.2 fun s => (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (Padic.norm_p_lt_one (p := p))).mul_const (ℓ s / p ^ n)).norm.eventually_le_const (u := 1) (by simp))).exists
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨p ^ k, pow_pos hp.out.pos _, ContinuousMonoidHom.ext fun g => ?_⟩
  rw [ContinuousMonoidHom.pow_apply]
  change z.e (.ofAdd ((∑ i, ℓ i * (g.toAdd i : ℚ_[p])) / (p : ℚ_[p]) ^ n)) ^ _ = 1
  rw [← map_pow, ← ofAdd_nsmul, z.ker, Finset.sum_div, Finset.smul_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  convert norm_mul_le_of_le (hk s) (g.toAdd s).2 using 1
  · congr 1; simp only [nsmul_eq_mul, Nat.cast_pow]; ring
  · simp

theorem Disc.coord_lt (χ : Chars p σ) (i : σ) : ‖coord χ i‖ < 1 := by
  classical
  exact norm_addChar_lt ⟨fun a => (χ (.ofAdd (Pi.single i a))).1, by simp, by simp [Pi.single_add]⟩
    (Units.continuous_val.comp (χ.continuous.comp (continuous_ofAdd.comp (continuous_single (A := fun _ => ℤ_[p]) i))))

theorem Disc.unique_char (t : σ → PadicAlgCl p) (h : ∀ i, ‖t i‖ < 1) : ∃! χ : Chars p σ, coord χ = t := by
  classical
  refine existsUnique_of_exists_of_unique ?_ fun χ χ' h h' => ContinuousMonoidHom.ext fun g => Units.ext
    (congr_fun (dense_ofNat.equalizer (g := fun g => (χ g).1) (h := fun g => (χ' g).1) (by fun_prop) (by fun_prop)
      (funext fun n => by simp [apply_ofNat, h, h'])) g)
  have H (s : σ) : ∃ κ : AddChar ℤ_[p] (PadicAlgCl p), Continuous κ ∧ κ 1 = 1 + t s := by
    let E := IntermediateField.adjoin ℚ_[p] {t s}
    have : FiniteDimensional ℚ_[p] E := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    have := FiniteDimensional.complete ℚ_[p] E
    obtain ⟨κ, h1, h2⟩ := exists_addChar (p := p) (K := E) (t := ⟨t s, IntermediateField.mem_adjoin_simple_self _ _⟩) (h s)
    exact ⟨E.val.toMonoidHom.compAddChar κ, continuous_subtype_val.comp h1, congrArg Subtype.val h2⟩
  choose κ h1 h2 using H
  let f : Multiplicative (σ → ℤ_[p]) →* PadicAlgCl p :=
    ⟨⟨fun g => ∏ s, κ s (g.toAdd s), by simp⟩, by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]⟩
  have hf : Continuous f := continuous_finsetProd _ fun s _ => (h1 s).comp ((continuous_apply s).comp continuous_toAdd)
  refine ⟨⟨f.toHomUnits, Units.continuous_iff.2 ⟨hf, hf.comp continuous_inv⟩⟩, funext fun s => ?_⟩
  change ∏ i, κ i ((Pi.single s 1 : σ → ℤ_[p]) i) - 1 = _
  rw [Fintype.prod_eq_single s (by simp +contextual)]
  simp [h2]

end ArtinSoluble.P
