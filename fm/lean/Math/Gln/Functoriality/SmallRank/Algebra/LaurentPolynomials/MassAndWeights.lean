import Gln.Functoriality.SmallRank.Statements.SatoTate.Defs
section
open Equiv
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

theorem HasNonnegCoeffs.add {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (f + g) := fun w => by
  simpa using add_nonneg (hf w) (hg w)

theorem HasNonnegCoeffs.zero : HasNonnegCoeffs (0 : IntLaurentPolynomialRing n) := fun w => by simp

theorem HasNonnegCoeffs.monomial_hasNonnegCoeffs (a : W n) : HasNonnegCoeffs (laurentMonomial₃ a) := fun w => by
  rw [coeff_laurentMonomial]; split_ifs <;> simp

theorem HasNonnegCoeffs.one : HasNonnegCoeffs (1 : IntLaurentPolynomialRing n) := by simpa using HasNonnegCoeffs.monomial_hasNonnegCoeffs (0 : W n)

theorem HasNonnegCoeffs.mul {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) : HasNonnegCoeffs (f * g) := fun w => by
  rw [AddMonoidAlgebra.coeff_mul]
  refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => ?_
  dsimp only
  split_ifs
  · exact mul_nonneg (hf a) (hg b)
  · exact le_rfl

theorem HasNonnegCoeffs.sum {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (h : ∀ i ∈ s, HasNonnegCoeffs (f i)) :
    HasNonnegCoeffs (∑ i ∈ s, f i) := fun w => by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun i hi => h i hi w

theorem HasNonnegCoeffs.prod {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (h : ∀ i ∈ s, HasNonnegCoeffs (f i)) :
    HasNonnegCoeffs (∏ i ∈ s, f i) :=
  Finset.prod_induction f HasNonnegCoeffs (fun _ _ => HasNonnegCoeffs.mul) HasNonnegCoeffs.one h

theorem HasNonnegCoeffs.pow {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (k : ℕ) : HasNonnegCoeffs (f ^ k) := by
  induction k with
  | zero => simpa using HasNonnegCoeffs.one
  | succ k ih => simpa [pow_succ] using ih.mul h

theorem HasNonnegCoeffs.act {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (s : Perm (Fin n)) : HasNonnegCoeffs (act s f) := fun w => by
  rw [coeff_act]; exact h _

theorem HasNonnegCoeffs.bar {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) : HasNonnegCoeffs (bar f) := fun w => by
  rw [coeff_bar]; exact h _

theorem HasNonnegCoeffs.e1 : HasNonnegCoeffs (e1 n) := HasNonnegCoeffs.sum _ _ fun _ _ => HasNonnegCoeffs.monomial_hasNonnegCoeffs _

theorem HasNonnegCoeffs.mul_ne_zero {f g : IntLaurentPolynomialRing n} (hf : f ≠ 0) (hg : g ≠ 0) : f * g ≠ 0 := _root_.mul_ne_zero hf hg

theorem HasNonnegCoeffs.prod_ne_zero {ι : Type*} (s : Finset ι) (f : ι → IntLaurentPolynomialRing n) (h : ∀ i ∈ s, f i ≠ 0) :
    ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.2 h

theorem exists_coeff_ne {f : IntLaurentPolynomialRing n} (h : f ≠ 0) : ∃ w, f.coeff w ≠ 0 := by
  by_contra hc
  exact h (AddMonoidAlgebra.ext (Finsupp.ext fun w => not_not.1 fun hw => hc ⟨w, hw⟩))

theorem HasNonnegCoeffs.add_ne_zero {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) (h : f ≠ 0) : f + g ≠ 0 := by
  obtain ⟨w, hw⟩ := exists_coeff_ne h
  intro h0
  have h1 : (f + g).coeff w = 0 := by simp [h0]
  have h2 := hf w
  have h3 := hg w
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at h1
  omega

theorem HasNonnegCoeffs.sum_ne_zero {ι : Type*} {s : Finset ι} {f : ι → IntLaurentPolynomialRing n} (h : ∀ i ∈ s, HasNonnegCoeffs (f i)) {i : ι}
    (hi : i ∈ s) (h0 : f i ≠ 0) : ∑ j ∈ s, f j ≠ 0 := by
  rw [← Finset.add_sum_erase s f hi]
  exact (h i hi).add_ne_zero (HasNonnegCoeffs.sum _ _ fun j hj => h j (Finset.mem_of_mem_erase hj)) h0

def massHom : IntLaurentPolynomialRing n →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (W n) 1).toRingHom

theorem mass_eq (f : IntLaurentPolynomialRing n) : mass f = massHom f := by
  simp [mass, massHom, AddMonoidAlgebra.lift_apply, Finsupp.sum]

@[simp] theorem mass_monomial₂ (w : W n) : mass (laurentMonomial₃ w) = 1 := by
  simp [mass_eq, massHom, laurentMonomial₃, AddMonoidAlgebra.lift_single]

@[simp] theorem mass_add (f g : IntLaurentPolynomialRing n) : mass (f + g) = mass f + mass g := by simp [mass_eq]
@[simp] theorem mass_mul (f g : IntLaurentPolynomialRing n) : mass (f * g) = mass f * mass g := by simp [mass_eq]
@[simp] theorem mass_one : mass (1 : IntLaurentPolynomialRing n) = 1 := by simp [mass_eq]
@[simp] theorem mass_zero : mass (0 : IntLaurentPolynomialRing n) = 0 := by simp [mass_eq]

theorem coeff_le_mass {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (w : W n) : f.coeff w ≤ mass f := by
  unfold mass Finsupp.sum
  by_cases hw : w ∈ f.coeff.support
  · exact Finset.single_le_sum (f := fun v => f.coeff v) (fun v _ => h v) hw
  · rw [Finsupp.notMem_support_iff.1 hw]
    exact Finset.sum_nonneg fun v _ => h v

theorem mass_pos {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (h0 : f ≠ 0) : 0 < mass f := by
  obtain ⟨w, hw⟩ := exists_coeff_ne h0
  have := h w
  have := coeff_le_mass h w
  omega

theorem count_weights_eq_toNat_coeff (f : IntLaurentPolynomialRing n) (w : W n) : (weightMultiset₂ f).count w = (f.coeff w).toNat := by
  unfold weightMultiset₂ Finsupp.sum
  rw [Multiset.count_sum']
  simp only [Multiset.count_nsmul, Multiset.count_singleton]
  by_cases hw : w ∈ f.coeff.support
  · rw [Finset.sum_eq_single w]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · exact fun h => absurd hw h
  · rw [Finsupp.notMem_support_iff.1 hw, Finset.sum_eq_zero]
    · simp
    · intro b hb
      have : w ≠ b := fun h => hw (h ▸ hb)
      simp [this]

def ms (S : Multiset (W n)) : IntLaurentPolynomialRing n := (S.map laurentMonomial₃).sum

@[simp] theorem monomialSum_zero : ms (0 : Multiset (W n)) = 0 := by simp [ms]
@[simp] theorem monomialSum_cons (a : W n) (S : Multiset (W n)) : ms (a ::ₘ S) = laurentMonomial₃ a + ms S := by simp [ms]
@[simp] theorem monomialSum_add (S S' : Multiset (W n)) : ms (S + S') = ms S + ms S' := by simp [ms]

theorem coeff_monomialSum (S : Multiset (W n)) (w : W n) : (ms S).coeff w = S.count w := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [monomialSum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, coeff_laurentMonomial,
      Multiset.count_cons]
    by_cases h : a = w
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

theorem HasNonnegCoeffs.ms (S : Multiset (W n)) : HasNonnegCoeffs (ms S) := fun w => by rw [coeff_monomialSum]; positivity

theorem weights_monomialSum (S : Multiset (W n)) : weightMultiset₂ (ms S) = S := by
  ext w
  rw [count_weights_eq_toNat_coeff, coeff_monomialSum]
  simp

theorem eq_sum_monomial_weights {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) : f = ((weightMultiset₂ f).map laurentMonomial₃).sum := by
  change f = SchurFunctorLifts.ms (weightMultiset₂ f)
  refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
  rw [coeff_monomialSum, count_weights_eq_toNat_coeff, Int.toNat_of_nonneg (h w)]

theorem mass_monomialSum (S : Multiset (W n)) : mass (ms S) = Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih => simp [ih, add_comm]

theorem card_weights_eq_mass {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) : ((weightMultiset₂ f).card : ℤ) = mass f := by
  conv_rhs => rw [show f = SchurFunctorLifts.ms (weightMultiset₂ f) from eq_sum_monomial_weights h]
  rw [mass_monomialSum]

theorem weightMultiset_add {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) : weightMultiset₂ (f + g) = weightMultiset₂ f + weightMultiset₂ g := by
  rw [show f = SchurFunctorLifts.ms (weightMultiset₂ f) from eq_sum_monomial_weights hf, show g = SchurFunctorLifts.ms (weightMultiset₂ g) from eq_sum_monomial_weights hg, ← monomialSum_add]
  simp only [weights_monomialSum]

@[simp] theorem weightMultiset_zero : weightMultiset₂ (0 : IntLaurentPolynomialRing n) = 0 := by
  simpa using weights_monomialSum (0 : Multiset (W n))

@[simp] theorem weights_monomial (a : W n) : weightMultiset₂ (laurentMonomial₃ a) = {a} := by
  have := weights_monomialSum ({a} : Multiset (W n))
  rwa [show ms ({a} : Multiset (W n)) = laurentMonomial₃ a by simp [ms]] at this

theorem monomialSum_map_add (a : W n) (S : Multiset (W n)) : ms (S.map (a + ·)) = laurentMonomial₃ a * ms S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons b S ih => simp [ih, mul_add, laurentMonomial_add]

theorem monomialSum_bind_add (A B : Multiset (W n)) : ms (A.bind fun a => B.map (a + ·)) = ms A * ms B := by
  induction A using Multiset.induction_on with
  | empty => simp
  | cons a A ih => simp [ih, add_mul, monomialSum_map_add]

theorem weightMultiset_mul {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) :
    weightMultiset₂ (f * g) = (weightMultiset₂ f).bind fun a => (weightMultiset₂ g).map (a + ·) := by
  conv_lhs => rw [show f = SchurFunctorLifts.ms (weightMultiset₂ f) from eq_sum_monomial_weights hf, show g = SchurFunctorLifts.ms (weightMultiset₂ g) from eq_sum_monomial_weights hg,
    ← monomialSum_bind_add, weights_monomialSum]

end SchurFunctorLifts
end
end
section
open Equiv
open scoped Classical ComplexConjugate
noncomputable section
namespace SchurFunctorLifts
variable {n : ℕ}

theorem evalUnits_monomial (x : Fin n → ℂˣ) (w : W n) : evC x (laurentMonomial₃ w) = ((∏ i, x i ^ w i : ℂˣ) : ℂ) := by
  simp [evC, laurentMonomial₃, AddMonoidAlgebra.lift_single]

theorem evalUnits_perm_act (x : Fin n → ℂˣ) (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) :
    evC x (act s f) = evC (x ∘ s) f := by
  have : (evC x).comp (act s) = evC (x ∘ s) := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, act_laurentMonomial, evalUnits_monomial, permWeight_apply₂, Function.comp]
    congr 1
    simpa using (Equiv.prod_comp s fun i => x i ^ (w (s⁻¹ i))).symm
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* ℂ => φ f) this

theorem evalUnits_bar (x : Fin n → ℂˣ) (f : IntLaurentPolynomialRing n) : evC x (bar f) = evC x⁻¹ f := by
  have : (evC x).comp bar = evC x⁻¹ := laurent_ringHom_ext_monomial fun w => by
    simp [evalUnits_monomial, Pi.inv_apply]
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* ℂ => φ f) this

theorem evalTorus_monomial (t : T n) (w : W n) : ev t (laurentMonomial₃ w) = UnitAddTorus.mFourier w t := by
  simp [ev, laurentMonomial₃, AddMonoidAlgebra.lift_single]

theorem ev_bar (t : T n) (f : IntLaurentPolynomialRing n) : ev t (bar f) = conj (ev t f) := by
  have : (ev t).comp bar = (starRingEnd ℂ).comp (ev t) := laurent_ringHom_ext_monomial fun w => by
    simp [evalTorus_monomial, UnitAddTorus.mFourier_neg]
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* ℂ => φ f) this

theorem ev_act (t : T n) (s : Perm (Fin n)) (f : IntLaurentPolynomialRing n) : ev t (act s f) = ev (t ∘ s) f := by
  have : (ev t).comp (act s) = ev (t ∘ s) := laurent_ringHom_ext_monomial fun w => by
    simp only [RingHom.comp_apply, act_laurentMonomial, evalTorus_monomial, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      permWeight_apply₂, Function.comp]
    simpa using (Equiv.prod_comp s fun i => fourier (w (s⁻¹ i)) (t i)).symm
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* ℂ => φ f) this

theorem norm_evalTorus_monomial (t : T n) (w : W n) : ‖ev t (laurentMonomial₃ w)‖ = 1 := by
  simp only [evalTorus_monomial, UnitAddTorus.mFourier, fourier_apply, ContinuousMap.coe_mk, norm_prod,
    Circle.norm_coe, Finset.prod_const_one]

def tc (t : T n) : Fin n → ℂˣ := fun i => Circle.toUnits (AddCircle.toCircle (t i))

theorem norm_torusCoord (t : T n) (i : Fin n) : ‖(tc t i : ℂ)‖ = 1 := by
  simp only [tc, Circle.toUnits_apply, Units.val_mk0]
  exact Circle.norm_coe _

theorem evalTorus_eq_evalUnits (t : T n) (f : IntLaurentPolynomialRing n) : ev t f = evC (tc t) f := by
  have : ev t = evC (tc t) := laurent_ringHom_ext_monomial fun w => by
    simp only [evalTorus_monomial, evalUnits_monomial, UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_apply, tc]
    simp [AddCircle.toCircle_zsmul]
  exact congrArg (fun φ : IntLaurentPolynomialRing n →+* ℂ => φ f) this

theorem norm_evalTorus_monomialSum_le (t : T n) (S : Multiset (W n)) : ‖ev t (ms S)‖ ≤ Multiset.card S := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [monomialSum_cons, map_add, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_evalTorus_monomial]
    linarith

theorem norm_ev_le_mass {f : IntLaurentPolynomialRing n} (h : HasNonnegCoeffs f) (t : T n) : ‖ev t f‖ ≤ mass f := by
  have h1 := norm_evalTorus_monomialSum_le t (weightMultiset₂ f)
  rw [show ms (weightMultiset₂ f) = f from (eq_sum_monomial_weights h).symm] at h1
  have h2 := card_weights_eq_mass h
  calc ‖ev t f‖ ≤ ((Multiset.card (weightMultiset₂ f) : ℕ) : ℝ) := h1
    _ = ((((Multiset.card (weightMultiset₂ f) : ℕ) : ℤ)) : ℝ) := by simp
    _ = mass f := by rw [h2]

theorem continuous_ev (f : IntLaurentPolynomialRing n) : Continuous fun t : T n => ev t f := by
  induction f using IntLaurentPolynomialRing.ind with
  | h0 => simpa using continuous_const
  | hadd f g hf hg => simp only [map_add]; exact hf.add hg
  | hm w c =>
    simp only [map_zsmul, evalTorus_monomial]
    exact (UnitAddTorus.mFourier w).continuous.const_smul c

theorem Del_ne_zero : Del n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_
  exact (Finset.mem_offDiag.1 hp).2.2 (basisWeight_injective (laurentMonomial_injective h))

end SchurFunctorLifts
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace BasedRingUnitWeight
variable {n : ℕ}

theorem coeff_one (w : W n) : (1 : IntLaurentPolynomialRing n).coeff w = if w = 0 then 1 else 0 := by
  rw [← laurentMonomial_zero₄, coeff_laurentMonomial]; split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem multiplicity_unit_eq_ite (L : Lv0 n) (w : W n) : L.bt L.𝓑.o w = if w = 0 then 1 else 0 := by
  simp only [Lv0.bt, L.𝓑.bo, map_one, coeff_one]; split_ifs <;> rfl

theorem N_o (L : Lv0 n) (a v : L.B) : L.N L.𝓑.o a v = if v = a then 1 else 0 := by
  simp only [Lv0.N, L.𝓑.bo, one_mul, Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all [eq_comm]

theorem unitWeight_apply (i x : Fin n) : er i x = if x = i then 1 else 0 := by
  simp [er, Pi.single_apply]

theorem eb_o_eq_sum_indicator (L : Lv0 n) (d : W n) :
    L.eb L.𝓑.o d = ∑ i ∈ L.I, if d = er i then 1 else 0 := by
  simp only [Lv0.eb, multiplicity_unit_eq_ite, sub_eq_zero]

theorem eb_o_le_indicator (L : Lv0 n) (d : W n) : L.eb L.𝓑.o d ≤ if ∃ i ∈ L.I, d = er i then 1 else 0 := by
  rw [eb_o_eq_sum_indicator]
  split_ifs with h
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp
    · intro j _ hj; simp [basisWeight_injective.eq_iff, Ne.symm hj]
  · simp only [not_exists, not_and] at h
    exact le_of_eq (Finset.sum_eq_zero fun i hi => by simp [h i hi])

theorem eb_o_basisWeight_eq_one (L : Lv0 n) {i : Fin n} (hi : i ∈ L.I) : L.eb L.𝓑.o (er i) = 1 := by
  rw [eb_o_eq_sum_indicator, Finset.sum_eq_single_of_mem i hi]
  · simp
  · intro j _ hj; simp [basisWeight_injective.eq_iff, Ne.symm hj]

theorem tsum_N_o (L : Lv0 n) (f : L.B → ℝ≥0∞) (a : L.B) :
    ∑' v, (L.N L.𝓑.o a v : ℝ≥0∞) * f v = f a := by
  rw [tsum_eq_single a]
  · simp [N_o]
  · intro v hv; simp [N_o, hv]

theorem coeff_sub_le_coeff_mul {f g : IntLaurentPolynomialRing n} (hf : HasNonnegCoeffs f) (hg : HasNonnegCoeffs g) {w : W n} (h1 : 1 ≤ f.coeff w) (d : W n) :
    g.coeff (d - w) ≤ (f * g).coeff d := by
  have hn : HasNonnegCoeffs (f - laurentMonomial₃ w) := fun v => by
    by_cases hv : w = v
    · subst hv; simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_laurentMonomial_self]; linarith
    · simp only [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, coeff_laurentMonomial, hv, if_false, sub_zero]; exact hf v
  have he : f * g = laurentMonomial₃ w * g + (f - laurentMonomial₃ w) * g := by ring
  rw [he, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_laurentMonomial_mul]
  have := (hn.mul hg) d
  linarith

end BasedRingUnitWeight
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
namespace BasedRingUnitWeight
variable {n : ℕ}

theorem cancel_tsum {ι : Type} (F G : ι → ℝ≥0∞) (w : ι) (hGF : ∀ c, G c ≤ F c)
    (hFG : ∑' c, F c ≤ ∑' c, G c) (hfin : ∑' c, G c ≠ ∞) : F w ≤ G w := by
  have eF := ENNReal.tsum_eq_add_tsum_ite (f := F) w
  have eG := ENNReal.tsum_eq_add_tsum_ite (f := G) w
  have hR : (∑' c, ite (c = w) 0 (G c)) ≤ ∑' c, ite (c = w) 0 (F c) :=
    ENNReal.tsum_le_tsum fun c => by split_ifs <;> simp [hGF c]
  have hRfin : (∑' c, ite (c = w) 0 (G c)) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (ENNReal.tsum_le_tsum fun c => by split_ifs <;> simp)
  have h : F w + ∑' c, ite (c = w) 0 (G c) ≤ G w + ∑' c, ite (c = w) 0 (G c) :=
    calc F w + ∑' c, ite (c = w) 0 (G c) ≤ F w + ∑' c, ite (c = w) 0 (F c) := by gcongr
      _ = ∑' c, F c := eF.symm
      _ ≤ ∑' c, G c := hFG
      _ = _ := eG
  exact (ENNReal.add_le_add_iff_right hRfin).mp h

theorem bar_monomial₃ (w : W n) : bar (laurentMonomial₃ w) = laurentMonomial₃ (-w) := by
  ext v; rw [coeff_bar, coeff_laurentMonomial, coeff_laurentMonomial]
  congr 1; apply propext; constructor <;> intro h <;> subst h <;> simp

theorem repr_nonneg (L : Lv0 n) (c e : L.B) : 0 ≤ L.𝓑.b.repr (L.p * L.𝓑.b c) e := by
  conv_rhs => rw [← L.𝓑.b.linearCombination_repr L.p]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_nonneg fun f _ => ?_
  rw [smul_mul_assoc, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  exact mul_nonneg (L.pp f) (L.𝓑.pos _ _ _)

theorem beta_eq (L : Lv0 n) (q : L.R) :
    L.β q = ∑ e ∈ (L.𝓑.b.repr q).support, L.𝓑.b.repr q e • L.β (L.𝓑.b e) := by
  conv_lhs => rw [← L.𝓑.b.linearCombination_repr q]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  simp only [map_zsmul]

theorem T_o_wt (L : Lv0 n) (c : L.B) (hc : 0 < L.T L.𝓑.o c) : ∃ i ∈ L.I, 1 ≤ L.bt c (er i) := by
  have hpos : 0 < L.𝓑.b.repr (L.p * L.𝓑.b c) L.𝓑.o := by
    simp only [Lv0.T] at hc; omega
  have h1 : (L.β (L.p * L.𝓑.b c)).coeff 0 = ∑ i ∈ L.I, (L.β (L.𝓑.b c)).coeff (er i) := by
    rw [map_mul, L.βp, map_sum, Finset.sum_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [bar_monomial₃, coeff_laurentMonomial_mul]; simp
  have h2 : L.𝓑.b.repr (L.p * L.𝓑.b c) L.𝓑.o ≤ (L.β (L.p * L.𝓑.b c)).coeff 0 := by
    rw [beta_eq, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    have hmem : L.𝓑.o ∈ (L.𝓑.b.repr (L.p * L.𝓑.b c)).support := Finsupp.mem_support_iff.mpr hpos.ne'
    refine le_trans ?_ (Finset.single_le_sum (f := fun e => ((L.𝓑.b.repr (L.p * L.𝓑.b c) e •
      L.β (L.𝓑.b e)).coeff 0)) (fun e _ => ?_) hmem)
    · rw [L.𝓑.bo, map_one, AddMonoidAlgebra.coeff_smul_apply, coeff_one]; simp
    · simp only [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
      exact mul_nonneg (repr_nonneg L c e) ((L.βn e).1 0)
  by_contra hne
  simp only [not_exists, not_and, not_le] at hne
  have h3 : ∑ i ∈ L.I, (L.β (L.𝓑.b c)).coeff (er i) ≤ 0 :=
    Finset.sum_nonpos fun i hi => by have := hne i hi; simp only [Lv0.bt] at this; omega
  omega

end BasedRingUnitWeight
end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical ENNReal
noncomputable section
namespace SchurFunctorLifts.LL
variable {n : ℕ}

theorem bas1 (h0 : LevelHeightBasicFacts) : LevelSaturationBase := by
  intro n L x y hx hy hyx
  obtain ⟨-, hh, hprod, -, -, -⟩ := h0 n L.toLv0 x
  have hTy : 1 ≤ L.Tb L.𝓑.o y := le_trans (by exact_mod_cast hy) (L.ha _ _)
  have hby : ∀ d, L.bt y d ≤ if ∃ i ∈ L.I, d = er i then 1 else 0 := by
    intro d
    have h1 : L.Tb L.𝓑.o y * L.bt y d ≤ L.eb L.𝓑.o d :=
      le_trans (ENNReal.le_tsum (f := fun c => L.Tb L.𝓑.o c * L.bt c d) y) (L.hb _ _)
    have h2 : (L.bt y d : ℝ≥0∞) ≤ L.eb L.𝓑.o d :=
      le_trans (by calc (L.bt y d : ℝ≥0∞) = 1 * L.bt y d := (one_mul _).symm
                      _ ≤ _ := by gcongr) h1
    exact le_trans (by exact_mod_cast h2) (BasedRingUnitWeight.eb_o_le_indicator _ d)
  have hyx1 : L.bt y (er x) = 1 := by
    have := hby (er x)
    rw [if_pos ⟨x, hx, rfl⟩] at this
    omega
  have hhy : L.h x y = 1 := by
    obtain ⟨⟨w, hw, hwx⟩, hle⟩ := hh y
    have h1 := hle (er x) hyx
    have h2 := hby w
    split_ifs at h2 with hw'
    · obtain ⟨i, -, rfl⟩ := hw'
      rw [BasedRingUnitWeight.unitWeight_apply] at hwx h1
      simp only [if_true] at h1
      split_ifs at hwx <;> omega
    · omega
  have hNT : ∀ a w, (L.N y a w : ℝ≥0∞) ≤ L.Tb a w := by
    intro a w
    have h1 := L.hc L.𝓑.o a w
    have e := BasedRingUnitWeight.tsum_N_o L.toLv0 (fun v => L.Tb v w) a
    rw [e] at h1
    calc (L.N y a w : ℝ≥0∞) = 1 * L.N y a w := (one_mul _).symm
      _ ≤ L.Tb L.𝓑.o y * L.N y a w := by gcongr
      _ ≤ _ := ENNReal.le_tsum (f := fun c => L.Tb L.𝓑.o c * L.N c a w) y
      _ ≤ _ := h1
  have hS : ∀ a d, ∑' c, (L.N y a c : ℝ≥0∞) * L.bt c d =
      (((L.β (L.𝓑.b y) * L.β (L.𝓑.b a)).coeff d).toNat : ℝ≥0∞) := by
    intro a d
    have hp := hprod y a d
    rw [tsum_eq_sum (s := (L.𝓑.b.repr (L.𝓑.b y * L.𝓑.b a)).support)
      (fun e he => by simp [Lv0.N, Finsupp.notMem_support_iff.mp he]), ← hp]
    have e1 : (∑ e ∈ (L.𝓑.b.repr (L.𝓑.b y * L.𝓑.b a)).support, (L.N y a e : ℤ) * L.bt e d) =
        ((∑ e ∈ (L.𝓑.b.repr (L.𝓑.b y * L.𝓑.b a)).support, L.N y a e * L.bt e d : ℕ) : ℤ) := by
      push_cast; rfl
    rw [e1, Int.toNat_natCast]
    push_cast
    rfl
  have hE : ∀ a d, d x = L.h x a + 1 →
      L.eb a d ≤ ((L.β (L.𝓑.b y) * L.β (L.𝓑.b a)).coeff d).toNat := by
    intro a d hd
    have heb : L.eb a d = L.bt a (d - er x) := by
      unfold Lv0.eb
      refine Finset.sum_eq_single_of_mem x hx fun i _ hi => ?_
      by_contra hne
      have := (hh a).2 _ hne
      rw [Pi.sub_apply, BasedRingUnitWeight.unitWeight_apply, if_neg (Ne.symm hi)] at this
      omega
    have h1 : 1 ≤ (L.β (L.𝓑.b y)).coeff (er x) := by
      simp only [Lv0.bt] at hyx1; omega
    have h2 := BasedRingUnitWeight.coeff_sub_le_coeff_mul (L.βn y).1 (L.βn a).1 h1 d
    rw [heb]
    simp only [Lv0.bt]
    omega
  have hFG : ∀ a d, d x = L.h x a + 1 →
      ∑' c, L.Tb a c * L.bt c d ≤ ∑' c, (L.N y a c : ℝ≥0∞) * L.bt c d := fun a d hd =>
    le_trans (L.hb a d) (by rw [hS]; exact_mod_cast hE a d hd)
  have hge : ∀ a d, d x = L.h x a + 1 → (L.eb a d : ℝ≥0∞) ≤ L.mTb a d := by
    intro a d hd
    calc (L.eb a d : ℝ≥0∞) ≤ ∑' c, (L.N y a c : ℝ≥0∞) * L.bt c d := by
          rw [hS]; exact_mod_cast hE a d hd
      _ ≤ _ := ENNReal.tsum_le_tsum fun c => by have := hNT a c; gcongr
  have i4 : ∀ a w, L.h x a + 1 < L.h x w → L.Tb a w = 0 := by
    intro a w hlt
    obtain ⟨⟨d, hd, hdx⟩, -⟩ := hh w
    have heb : L.eb a d = 0 := Finset.sum_eq_zero fun i _ => by
      by_contra hne
      have := (hh a).2 _ hne
      rw [Pi.sub_apply, BasedRingUnitWeight.unitWeight_apply] at this
      split_ifs at this <;> omega
    have h1 : L.Tb a w * L.bt w d ≤ 0 := by
      have := le_trans (ENNReal.le_tsum (f := fun c => L.Tb a c * L.bt c d) w) (L.hb a d)
      simpa [heb] using this
    have hb0 : (L.bt w d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
    simpa [hb0] using h1
  have i5 : ∀ a w, L.h x w = L.h x a + 1 → L.Tb a w = L.N y a w := by
    intro a w hw
    refine le_antisymm ?_ (hNT a w)
    obtain ⟨⟨d, hd, hdx⟩, -⟩ := hh w
    have hdx' : d x = L.h x a + 1 := by omega
    have hb0 : (L.bt w d : ℝ≥0∞) ≠ 0 := by exact_mod_cast hd
    have h1 := BasedRingUnitWeight.cancel_tsum (fun c => L.Tb a c * L.bt c d)
      (fun c => (L.N y a c : ℝ≥0∞) * L.bt c d) w
      (fun c => by have := hNT a c; gcongr) (hFG a d hdx')
      (by rw [hS]; exact ENNReal.natCast_ne_top _)
    exact (ENNReal.mul_le_mul_iff_left hb0 (ENNReal.natCast_ne_top _)).mp h1
  exact ⟨hhy, hyx1, hby, i4, i5, fun a d hd => tsub_eq_zero_of_le (hge a d hd)⟩

theorem covO : UnitElementCovered := by
  intro n L c hc
  obtain ⟨i, hi, h1⟩ := BasedRingUnitWeight.T_o_wt L.toLv0 c hc
  refine ⟨er i, h1, le_antisymm ?_ ?_⟩
  · calc L.mT L.𝓑.o (er i) ≤ ∑' c, L.Tb L.𝓑.o c * L.bt c (er i) :=
          ENNReal.tsum_le_tsum fun c => by have := L.ha L.𝓑.o c; gcongr
      _ ≤ _ := L.hb _ _
  · rw [BasedRingUnitWeight.eb_o_basisWeight_eq_one _ hi]
    have h2 : 1 ≤ L.T L.𝓑.o c * L.bt c (er i) := Nat.mul_pos hc h1
    calc ((1 : ℕ) : ℝ≥0∞) ≤ (L.T L.𝓑.o c : ℝ≥0∞) * L.bt c (er i) := by exact_mod_cast h2
      _ ≤ _ := ENNReal.le_tsum (f := fun c => (L.T L.𝓑.o c : ℝ≥0∞) * L.bt c (er i)) c

end SchurFunctorLifts.LL
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.BasedRingNonnegClasses
variable {n : ℕ} {R B : Type} [CommRing R] (𝓑 : Based R B)

def Nng (x : R) : Prop := ∀ e, 0 ≤ 𝓑.b.repr x e

def cnt : R →ₗ[ℤ] ℤ := (Finsupp.linearCombination ℤ fun _ : B => (1 : ℤ)) ∘ₗ (𝓑.b.repr : R →ₗ[ℤ] B →₀ ℤ)

theorem cnt_apply (x : R) : cnt 𝓑 x = (𝓑.b.repr x).sum fun _ m => m := by
  simp [cnt, Finsupp.linearCombination_apply]

theorem expand (x : R) : x = (𝓑.b.repr x).sum fun e m => m • 𝓑.b e := by
  conv_lhs => rw [← 𝓑.b.linearCombination_repr x]
  rw [Finsupp.linearCombination_apply]

theorem cnt_mul (z x : R) : cnt 𝓑 (z * x) = (𝓑.b.repr x).sum fun e m => m * cnt 𝓑 (z * 𝓑.b e) := by
  conv_lhs => rw [expand 𝓑 x]
  rw [Finsupp.mul_sum, map_finsuppSum]
  simp only [mul_smul_comm, map_zsmul, smul_eq_mul]

theorem based_nonneg_mul {x z : R} (hx : Nng 𝓑 x) (hz : Nng 𝓑 z) : Nng 𝓑 (x * z) := by
  intro e
  rw [expand 𝓑 x, expand 𝓑 z, Finsupp.sum_mul]
  simp only [Finsupp.mul_sum, smul_mul_assoc, mul_smul_comm, map_finsuppSum, map_zsmul,
    Finsupp.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun c _ =>
    mul_nonneg (hz c) (mul_nonneg (hx a) (𝓑.pos a c e))

theorem nonneg_basis (a : B) : Nng 𝓑 (𝓑.b a) := fun e => by
  rw [𝓑.b.repr_self, Finsupp.single_apply]; split_ifs <;> omega

theorem nonneg_pow_mul_basis (x : R) (hx : Nng 𝓑 x) (a : B) : ∀ m : ℕ, Nng 𝓑 (x ^ m * 𝓑.b a)
  | 0 => by simpa using nonneg_basis 𝓑 a
  | m + 1 => by rw [pow_succ', mul_assoc]; exact based_nonneg_mul 𝓑 hx (nonneg_pow_mul_basis x hx a m)

theorem one_le_cnt {z : R} (hz : Nng 𝓑 z) (h0 : z ≠ 0) : 1 ≤ cnt 𝓑 z := by
  have hne : 𝓑.b.repr z ≠ 0 := fun h => h0 (by simpa using congrArg 𝓑.b.repr.symm h)
  obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.2 hne
  rw [cnt_apply]
  have h1 : 1 ≤ 𝓑.b.repr z t := by
    have := hz t; have := Finsupp.mem_support_iff.1 ht; omega
  exact h1.trans (Finset.single_le_sum (f := fun e => 𝓑.b.repr z e) (fun e _ => hz e) ht)

theorem eq_b_of_cnt {z : R} (hz : Nng 𝓑 z) (h1 : cnt 𝓑 z = 1) : ∃ t, z = 𝓑.b t := by
  rw [cnt_apply] at h1
  have hne : 𝓑.b.repr z ≠ 0 := by rintro h; rw [h] at h1; simp at h1
  obtain ⟨t, htm⟩ := Finsupp.support_nonempty_iff.2 hne
  have hs : 𝓑.b.repr z t + ∑ e ∈ (𝓑.b.repr z).support.erase t, 𝓑.b.repr z e = 1 := by
    rw [Finset.add_sum_erase _ _ htm]; exact h1
  have hrest : 0 ≤ ∑ e ∈ (𝓑.b.repr z).support.erase t, 𝓑.b.repr z e :=
    Finset.sum_nonneg fun e _ => hz e
  have hzt : 1 ≤ 𝓑.b.repr z t := by
    have := hz t; have := Finsupp.mem_support_iff.1 htm; omega
  refine ⟨t, 𝓑.b.repr.injective ?_⟩
  rw [𝓑.b.repr_self]
  ext e
  rw [Finsupp.single_apply]
  by_cases he : t = e
  · subst he; rw [if_pos rfl]; omega
  · rw [if_neg he]
    by_contra hne'
    have hm : e ∈ (𝓑.b.repr z).support.erase t :=
      Finset.mem_erase.2 ⟨fun h => he h.symm, Finsupp.mem_support_iff.2 hne'⟩
    have := Finset.single_le_sum (f := fun e => 𝓑.b.repr z e) (fun e _ => hz e) hm
    have := hz e
    omega

variable {𝓑}
variable {τ : R →+* IntLaurentPolynomialRing n} (hτ : ∀ a, HasNonnegCoeffs (τ (𝓑.b a)) ∧ τ (𝓑.b a) ≠ 0)
include hτ

theorem one_le_mass (a : B) : 1 ≤ massHom (τ (𝓑.b a)) := by
  have := mass_pos (hτ a).1 (hτ a).2; rw [mass_eq] at this; omega

theorem cnt_le_mass {z : R} (hz : Nng 𝓑 z) : cnt 𝓑 z ≤ massHom (τ z) := by
  conv_rhs => rw [expand 𝓑 z]
  rw [map_finsuppSum, map_finsuppSum, cnt_apply]
  simp only [map_zsmul, smul_eq_mul]
  exact Finset.sum_le_sum fun e _ => le_mul_of_one_le_right (hz e) (one_le_mass hτ e)

end SchurFunctorLifts.LL.BasedRingNonnegClasses
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.BasedRingNonnegClasses
variable {n : ℕ} {R B : Type} [CommRing R] (𝓑 : Based R B) (y : B)

def Stab (a : B) : Prop := ∀ m : ℕ, cnt 𝓑 (𝓑.b y ^ m * 𝓑.b a) = 1

def sc (e : B) : B := if h : ∃ t, 𝓑.b y * 𝓑.b e = 𝓑.b t then h.choose else e

def Rel (a a' : B) : Prop := ∃ k k' : ℕ, 𝓑.b y ^ k * 𝓑.b a = 𝓑.b y ^ k' * 𝓑.b a'

def setoid : Setoid {a // Stab 𝓑 y a} where
  r a a' := Rel 𝓑 y a.1 a'.1
  iseqv := ⟨fun _ => ⟨0, 0, rfl⟩, fun ⟨k, k', h⟩ => ⟨k', k, h.symm⟩, fun {a a' a''} ⟨k, k', h⟩ ⟨l, l', h'⟩ =>
    ⟨l + k, l' + k', by
      calc 𝓑.b y ^ (l + k) * 𝓑.b a.1 = 𝓑.b y ^ l * (𝓑.b y ^ k * 𝓑.b a.1) := by rw [pow_add, mul_assoc]
        _ = 𝓑.b y ^ k' * (𝓑.b y ^ l * 𝓑.b a'.1) := by rw [h]; ring
        _ = 𝓑.b y ^ (l' + k') * 𝓑.b a''.1 := by rw [h']; ring⟩⟩

def Cls : Type := Quotient (setoid 𝓑 y)

def cl [Nonempty (Cls 𝓑 y)] (e : B) : Cls 𝓑 y :=
  if h : Stab 𝓑 y e then Quotient.mk (setoid 𝓑 y) ⟨e, h⟩ else Classical.arbitrary _

def StableElementSpan : Submodule ℤ R := Submodule.span ℤ (𝓑.b '' {e | Stab 𝓑 y e})

def Psi [Nonempty (Cls 𝓑 y)] : R →ₗ[ℤ] (Cls 𝓑 y →₀ ℤ) :=
  Finsupp.lmapDomain ℤ ℤ (cl 𝓑 y) ∘ₗ (𝓑.b.repr : R →ₗ[ℤ] B →₀ ℤ)

variable {𝓑 y}

theorem sc_spec {e : B} (he : Stab 𝓑 y e) : 𝓑.b y * 𝓑.b e = 𝓑.b (sc 𝓑 y e) := by
  have h : ∃ t, 𝓑.b y * 𝓑.b e = 𝓑.b t :=
    eq_b_of_cnt 𝓑 (based_nonneg_mul 𝓑 (nonneg_basis 𝓑 y) (nonneg_basis 𝓑 e)) (by simpa using he 1)
  rw [sc, dif_pos h]; exact h.choose_spec

theorem stab_sc {e : B} (he : Stab 𝓑 y e) : Stab 𝓑 y (sc 𝓑 y e) := fun m => by
  rw [← sc_spec he, ← mul_assoc, ← pow_succ]; exact he (m + 1)

theorem iter_spec {e : B} (he : Stab 𝓑 y e) : ∀ k : ℕ,
    Stab 𝓑 y ((sc 𝓑 y)^[k] e) ∧ 𝓑.b y ^ k * 𝓑.b e = 𝓑.b ((sc 𝓑 y)^[k] e)
  | 0 => by simpa using he
  | k + 1 => by
    obtain ⟨h1, h2⟩ := iter_spec he k
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc, h2, sc_spec h1]
    exact ⟨stab_sc h1, rfl⟩

theorem cl_eq [Nonempty (Cls 𝓑 y)] {e : B} (he : Stab 𝓑 y e) :
    cl 𝓑 y e = Quotient.mk (setoid 𝓑 y) ⟨e, he⟩ := dif_pos he

theorem cl_sc [Nonempty (Cls 𝓑 y)] {e : B} (he : Stab 𝓑 y e) : cl 𝓑 y (sc 𝓑 y e) = cl 𝓑 y e := by
  rw [cl_eq he, cl_eq (stab_sc he)]
  exact Quotient.sound ⟨0, 1, by rw [pow_zero, one_mul, pow_one, sc_spec he]⟩

theorem Psi_b [Nonempty (Cls 𝓑 y)] (e : B) :
    Psi 𝓑 y (𝓑.b e) = Finsupp.single (cl 𝓑 y e) 1 := by
  simp [Psi, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem basis_mem_stableSpan {e : B} (he : Stab 𝓑 y e) : 𝓑.b e ∈ StableElementSpan 𝓑 y := Submodule.subset_span ⟨e, he, rfl⟩

theorem basis_mul_mem_stableSpan {z : R} (hz : z ∈ StableElementSpan 𝓑 y) : 𝓑.b y * z ∈ StableElementSpan 𝓑 y := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨e, he, rfl⟩ := hx; rw [sc_spec he]; exact basis_mem_stableSpan (stab_sc he)
  | zero => simp
  | add x z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul r x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

theorem Psi_mul [Nonempty (Cls 𝓑 y)] {z : R} (hz : z ∈ StableElementSpan 𝓑 y) : Psi 𝓑 y (𝓑.b y * z) = Psi 𝓑 y z := by
  induction hz using Submodule.span_induction with
  | mem x hx => obtain ⟨e, he, rfl⟩ := hx; rw [sc_spec he, Psi_b, Psi_b, cl_sc he]
  | zero => simp
  | add x z _ _ h1 h2 => rw [mul_add, map_add, map_add, h1, h2]
  | smul r x _ h => rw [mul_smul_comm, map_zsmul, map_zsmul, h]

theorem basis_pow_mul_mem_stableSpan {z : R} (hz : z ∈ StableElementSpan 𝓑 y) : ∀ m : ℕ, 𝓑.b y ^ m * z ∈ StableElementSpan 𝓑 y
  | 0 => by simpa using hz
  | m + 1 => by rw [pow_succ', mul_assoc]; exact basis_mul_mem_stableSpan (basis_pow_mul_mem_stableSpan hz m)

theorem Psi_pow [Nonempty (Cls 𝓑 y)] {z : R} (hz : z ∈ StableElementSpan 𝓑 y) : ∀ m : ℕ, Psi 𝓑 y (𝓑.b y ^ m * z) = Psi 𝓑 y z
  | 0 => by simp
  | m + 1 => by rw [pow_succ', mul_assoc, Psi_mul (basis_pow_mul_mem_stableSpan hz m), Psi_pow hz m]

section
variable {τ : R →+* IntLaurentPolynomialRing n} (hτ : ∀ a, HasNonnegCoeffs (τ (𝓑.b a)) ∧ τ (𝓑.b a) ≠ 0) (hy : τ (𝓑.b y) = 1)
include hτ hy

theorem ne_zero_pow (m : ℕ) (a : B) : 𝓑.b y ^ m * 𝓑.b a ≠ 0 := by
  intro h
  apply (hτ a).2
  have := congrArg τ h
  simpa [map_mul, map_pow, hy] using this

theorem mass_pow (m : ℕ) (a : B) : massHom (τ (𝓑.b y ^ m * 𝓑.b a)) = massHom (τ (𝓑.b a)) := by
  simp [hy]

theorem exists_stab (a : B) : ∃ K : ℕ, ∀ e ∈ (𝓑.b.repr (𝓑.b y ^ K * 𝓑.b a)).support, Stab 𝓑 y e := by
  obtain ⟨_, ⟨K, rfl⟩, hK⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ k : ℕ, cnt 𝓑 (𝓑.b y ^ k * 𝓑.b a) = z)
    ⟨massHom (τ (𝓑.b a)), by
      rintro _ ⟨k, rfl⟩
      rw [← mass_pow hτ hy k a]
      exact cnt_le_mass hτ (nonneg_pow_mul_basis 𝓑 _ (nonneg_basis 𝓑 y) a k)⟩ ⟨_, 0, rfl⟩
  refine ⟨K, fun e he m => ?_⟩
  have hx : Nng 𝓑 (𝓑.b y ^ K * 𝓑.b a) := nonneg_pow_mul_basis 𝓑 _ (nonneg_basis 𝓑 y) a K
  have h1 := hK _ ⟨m + K, rfl⟩
  rw [pow_add, mul_assoc, cnt_mul, cnt_apply 𝓑 (𝓑.b y ^ K * 𝓑.b a)] at h1
  have hge : ∀ e, 0 ≤ cnt 𝓑 (𝓑.b y ^ m * 𝓑.b e) - 1 := fun e => by
    have := one_le_cnt 𝓑 (nonneg_pow_mul_basis 𝓑 _ (nonneg_basis 𝓑 y) e m) (ne_zero_pow hτ hy m e); omega
  have hs : ∑ e ∈ (𝓑.b.repr (𝓑.b y ^ K * 𝓑.b a)).support,
      𝓑.b.repr (𝓑.b y ^ K * 𝓑.b a) e * (cnt 𝓑 (𝓑.b y ^ m * 𝓑.b e) - 1) = 0 := by
    apply le_antisymm
    · simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      unfold Finsupp.sum at h1
      linarith
    · exact Finset.sum_nonneg fun e _ => mul_nonneg (hx e) (hge e)
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun e _ => mul_nonneg (hx e) (hge e)).1 hs e he
  have h2 := (mul_eq_zero.1 h0).resolve_left (Finsupp.mem_support_iff.1 he)
  omega

theorem exists_unit : ∃ (K : ℕ) (t : B), Stab 𝓑 y t ∧ 𝓑.b y ^ K = 𝓑.b t := by
  obtain ⟨K, hK⟩ := exists_stab hτ hy 𝓑.o
  have hn := nonneg_pow_mul_basis 𝓑 _ (nonneg_basis 𝓑 y) 𝓑.o K
  have h1 := one_le_cnt 𝓑 hn (ne_zero_pow hτ hy K 𝓑.o)
  have hm : massHom (τ (𝓑.b 𝓑.o)) = 1 := by rw [𝓑.bo, map_one, map_one]
  have h2 := cnt_le_mass hτ hn
  rw [mass_pow hτ hy, hm] at h2
  obtain ⟨t, ht⟩ := eq_b_of_cnt 𝓑 hn (le_antisymm h2 h1)
  refine ⟨K, t, hK t ?_, by simpa [𝓑.bo] using ht⟩
  rw [ht, 𝓑.b.repr_self]; simp

theorem nonempty_cls : Nonempty (Cls 𝓑 y) := by
  obtain ⟨_, t, ht, _⟩ := exists_unit hτ hy
  exact ⟨Quotient.mk (setoid 𝓑 y) ⟨t, ht⟩⟩

theorem exists_pow_mem (x : R) : ∃ M : ℕ, 𝓑.b y ^ M * x ∈ StableElementSpan 𝓑 y := by
  have hx : x ∈ Submodule.span ℤ (Set.range 𝓑.b) := 𝓑.b.mem_span x
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨K, hK⟩ := exists_stab hτ hy a
    exact ⟨K, (𝓑.b.mem_span_image).2 fun e he => hK e he⟩
  | zero => exact ⟨0, by simp⟩
  | add x z _ _ h1 h2 =>
    obtain ⟨M, hM⟩ := h1
    obtain ⟨M', hM'⟩ := h2
    refine ⟨M' + M, ?_⟩
    have : 𝓑.b y ^ (M' + M) * (x + z) = 𝓑.b y ^ M' * (𝓑.b y ^ M * x) + 𝓑.b y ^ M * (𝓑.b y ^ M' * z) := by ring
    rw [this]
    exact add_mem (basis_pow_mul_mem_stableSpan hM _) (basis_pow_mul_mem_stableSpan hM' _)
  | smul r x _ h =>
    obtain ⟨M, hM⟩ := h
    exact ⟨M, by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hM⟩

theorem Psi_ker [Nonempty (Cls 𝓑 y)] {z : R} (hz : z ∈ Ideal.span {𝓑.b y - 1}) (hS : z ∈ StableElementSpan 𝓑 y) :
    Psi 𝓑 y z = 0 := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  obtain ⟨M, hM⟩ := exists_pow_mem hτ hy r
  have : 𝓑.b y ^ M * (r * (𝓑.b y - 1)) = 𝓑.b y * (𝓑.b y ^ M * r) - 𝓑.b y ^ M * r := by ring
  rw [← Psi_pow hS M, this, map_sub, Psi_mul hM, sub_self]

end

end SchurFunctorLifts.LL.BasedRingNonnegClasses
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.BasedRingNonnegClasses
variable {n : ℕ} {R B : Type} [CommRing R] {𝓑 : Based R B} {y : B}

def stableClassRep (c : Cls 𝓑 y) : {a // Stab 𝓑 y a} := Quotient.out c

theorem mk_stableClassRep (c : Cls 𝓑 y) : Quotient.mk (setoid 𝓑 y) (stableClassRep c) = c := Quotient.out_eq c

theorem cl_stableClassRep [Nonempty (Cls 𝓑 y)] (c : Cls 𝓑 y) : cl 𝓑 y (stableClassRep c).1 = c :=
  (cl_eq (stableClassRep c).2).trans (mk_stableClassRep c)

theorem rel_stableClassRep [Nonempty (Cls 𝓑 y)] {e : B} (he : Stab 𝓑 y e) : Rel 𝓑 y (stableClassRep (cl 𝓑 y e)).1 e :=
  Quotient.exact ((mk_stableClassRep _).trans (cl_eq he))

def rep (hh : B → ℤ) (c : Cls 𝓑 y) (j : ℤ) : B := (sc 𝓑 y)^[(j - hh (stableClassRep c).1).toNat] (stableClassRep c).1

def HomogeneousSpan (𝓑 : Based R B) (hh : B → ℤ) (d : ℤ) : Submodule ℤ R := Submodule.span ℤ (𝓑.b '' {e | hh e = d})

def SpH (𝓑 : Based R B) (y : B) (hh : B → ℤ) (d : ℤ) : Submodule ℤ R :=
  Submodule.span ℤ (𝓑.b '' {e | Stab 𝓑 y e ∧ hh e = d})

theorem mem_homogeneous_stableSpan {hh : B → ℤ} {d : ℤ} {z : R} (h1 : z ∈ StableElementSpan 𝓑 y) (h2 : z ∈ HomogeneousSpan 𝓑 hh d) : z ∈ SpH 𝓑 y hh d :=
  𝓑.b.mem_span_image.2 fun _ he => ⟨𝓑.b.mem_span_image.1 h1 he, 𝓑.b.mem_span_image.1 h2 he⟩

section deg
variable {hh : B → ℤ} (hg : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → hh e = hh a + hh c) (h1 : hh y = 1)
include hg

theorem basis_mul_basis_mem_homogeneousSpan (a c : B) : 𝓑.b a * 𝓑.b c ∈ HomogeneousSpan 𝓑 hh (hh a + hh c) :=
  𝓑.b.mem_span_image.2 fun e he => hg a c e (Finsupp.mem_support_iff.1 he)

include h1

theorem basis_mul_mem_homogeneousSpan_succ {z : R} {d : ℤ} (hz : z ∈ HomogeneousSpan 𝓑 hh d) : 𝓑.b y * z ∈ HomogeneousSpan 𝓑 hh (d + 1) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    have := basis_mul_basis_mem_homogeneousSpan hg y e
    rwa [h1, add_comm, show hh e = d from he] at this
  | zero => simp
  | add x z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
  | smul r x _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

theorem basis_pow_mul_mem_homogeneousSpan {z : R} {d : ℤ} (hz : z ∈ HomogeneousSpan 𝓑 hh d) : ∀ m : ℕ, 𝓑.b y ^ m * z ∈ HomogeneousSpan 𝓑 hh (d + m)
  | 0 => by simpa using hz
  | m + 1 => by
    rw [pow_succ', mul_assoc, Nat.cast_succ, ← add_assoc]
    exact basis_mul_mem_homogeneousSpan_succ hg h1 (basis_pow_mul_mem_homogeneousSpan hz m)

theorem hh_sc_eq_add_one {e : B} (he : Stab 𝓑 y e) : hh (sc 𝓑 y e) = hh e + 1 := by
  have : 𝓑.b.repr (𝓑.b y * 𝓑.b e) (sc 𝓑 y e) ≠ 0 := by rw [sc_spec he, 𝓑.b.repr_self]; simp
  rw [hg _ _ _ this, h1, add_comm]

theorem hh_iterate_sc_eq_add {e : B} (he : Stab 𝓑 y e) : ∀ k : ℕ, hh ((sc 𝓑 y)^[k] e) = hh e + k
  | 0 => by simp
  | k + 1 => by
    rw [Function.iterate_succ_apply', hh_sc_eq_add_one hg h1 (iter_spec he k).1, hh_iterate_sc_eq_add he k]; push_cast; ring

theorem chain_b [Nonempty (Cls 𝓑 y)] {e : B} (he : Stab 𝓑 y e) :
    ∃ m0 : ℕ, ∀ m ≥ m0, 𝓑.b y ^ m * 𝓑.b e = 𝓑.b (rep hh (cl 𝓑 y e) (hh e + m)) := by
  obtain ⟨k, k', hr⟩ := rel_stableClassRep he
  have ho := (stableClassRep (cl 𝓑 y e)).2
  rw [(iter_spec ho k).2, (iter_spec he k').2] at hr
  have hi := 𝓑.b.injective hr
  have hdeg : hh (stableClassRep (cl 𝓑 y e)).1 + k = hh e + k' := by
    rw [← hh_iterate_sc_eq_add hg h1 ho k, ← hh_iterate_sc_eq_add hg h1 he k', hi]
  refine ⟨k', fun m hm => ?_⟩
  rw [(iter_spec he m).2]
  congr 1
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h3 : (hh e + ((k' + l : ℕ) : ℤ) - hh (stableClassRep (cl 𝓑 y e)).1).toNat = l + k := by
    push_cast; omega
  rw [rep, h3, add_comm k' l, Function.iterate_add_apply, Function.iterate_add_apply, hi]

theorem chain [Nonempty (Cls 𝓑 y)] {d : ℤ} {z : R} (hz : z ∈ SpH 𝓑 y hh d) :
    ∃ m0 : ℕ, ∀ m ≥ m0, 𝓑.b y ^ m * z = (Psi 𝓑 y z).sum fun c k => k • 𝓑.b (rep hh c (d + m)) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, ⟨he, hd⟩, rfl⟩ := hx
    obtain ⟨m0, hm⟩ := chain_b hg h1 he
    refine ⟨m0, fun m hm' => ?_⟩
    rw [hm m hm', Psi_b, Finsupp.sum_single_index (by simp), one_smul, hd]
  | zero => exact ⟨0, fun m _ => by simp⟩
  | add x z _ _ h1 h2 =>
    obtain ⟨m1, hm1⟩ := h1
    obtain ⟨m2, hm2⟩ := h2
    refine ⟨max m1 m2, fun m hm => ?_⟩
    rw [mul_add, hm1 m (le_of_max_le_left hm), hm2 m (le_of_max_le_right hm), map_add,
      Finsupp.sum_add_index' (h := fun c k => k • 𝓑.b (rep hh c (d + m))) (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  | smul r x _ h =>
    obtain ⟨m0, hm⟩ := h
    refine ⟨m0, fun m hm' => ?_⟩
    rw [mul_smul_comm, hm m hm', map_zsmul, Finsupp.sum_smul_index' (h := fun c k => k • 𝓑.b (rep hh c (d + m))) (fun _ => zero_smul _ _), Finsupp.smul_sum]
    simp only [smul_eq_mul, mul_smul]

end deg

end SchurFunctorLifts.LL.BasedRingNonnegClasses
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL.BasedRingNonnegClasses
variable {n : ℕ} {R B R' : Type} [CommRing R] [CommRing R'] {𝓑 : Based R B} {y : B}

theorem nonneg_basis_pow_mul {x : R} (hx : Nng 𝓑 x) : ∀ m : ℕ, Nng 𝓑 (𝓑.b y ^ m * x)
  | 0 => by simpa using hx
  | m + 1 => by rw [pow_succ', mul_assoc]; exact based_nonneg_mul 𝓑 (nonneg_basis 𝓑 y) (nonneg_basis_pow_mul hx m)

theorem psi_nonneg_of_based_nonneg [Nonempty (Cls 𝓑 y)] {z : R} (hz : Nng 𝓑 z) (c : Cls 𝓑 y) : 0 ≤ Psi 𝓑 y z c := by
  simp only [Psi, LinearMap.comp_apply, Finsupp.lmapDomain_apply, LinearEquiv.coe_coe, Finsupp.mapDomain,
    Finsupp.sum_apply]
  refine Finset.sum_nonneg fun e _ => ?_
  beta_reduce
  rw [Finsupp.single_apply]
  split_ifs
  · exact hz e
  · exact le_rfl

def vv (f : R →+* R') (c : Cls 𝓑 y) : R' := f (𝓑.b (stableClassRep c).1)

section
variable (f : R →+* R') (hfy : f (𝓑.b y) = 1)
include hfy

theorem f_pow (m : ℕ) (x : R) : f (𝓑.b y ^ m * x) = f x := by simp [hfy]

theorem f_rel {a a' : B} (r : Rel 𝓑 y a a') : f (𝓑.b a) = f (𝓑.b a') := by
  obtain ⟨k, k', e⟩ := r
  have := congrArg f e
  rwa [f_pow f hfy, f_pow f hfy] at this

theorem f_b [Nonempty (Cls 𝓑 y)] {e : B} (he : Stab 𝓑 y e) : f (𝓑.b e) = vv f (cl 𝓑 y e) :=
  (f_rel f hfy (rel_stableClassRep he)).symm

theorem f_mem_span [Nonempty (Cls 𝓑 y)] {z : R} (hz : z ∈ StableElementSpan 𝓑 y) :
    f z ∈ Submodule.span ℤ (Set.range (vv (𝓑 := 𝓑) (y := y) f)) := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    rw [f_b f hfy he]
    exact Submodule.subset_span ⟨_, rfl⟩
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul r x _ h => rw [map_zsmul]; exact Submodule.smul_mem _ r h

theorem repr_f [Nonempty (Cls 𝓑 y)] (bb : Module.Basis (Cls 𝓑 y) ℤ R') (hbb : ∀ c, bb c = vv f c)
    {z : R} (hz : z ∈ StableElementSpan 𝓑 y) : bb.repr (f z) = Psi 𝓑 y z := by
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e, he, rfl⟩ := hx
    rw [f_b f hfy he, ← hbb, bb.repr_self, Psi_b]
  | zero => simp
  | add x z _ _ h1 h2 => rw [map_add, map_add, map_add, h1, h2]
  | smul r x _ h => rw [map_zsmul, map_zsmul, map_zsmul, h]

end

section
variable {τ : R →+* IntLaurentPolynomialRing n} (hτ : ∀ a, HasNonnegCoeffs (τ (𝓑.b a)) ∧ τ (𝓑.b a) ≠ 0) (hy : τ (𝓑.b y) = 1)
  (f : R →+* R') (hfy : f (𝓑.b y) = 1)
include hτ hy hfy

theorem top_le_span_range_of_surjective [Nonempty (Cls 𝓑 y)] (hf : Function.Surjective f) :
    ⊤ ≤ Submodule.span ℤ (Set.range (vv (𝓑 := 𝓑) (y := y) f)) := by
  intro x _
  obtain ⟨r, rfl⟩ := hf x
  obtain ⟨M, hM⟩ := exists_pow_mem hτ hy r
  rw [← f_pow f hfy M r]
  exact f_mem_span f hfy hM

theorem li [Nonempty (Cls 𝓑 y)] (hk : ∀ x, f x = 0 → x ∈ Ideal.span {𝓑.b y - 1}) :
    LinearIndependent ℤ (vv (𝓑 := 𝓑) (y := y) f) := by
  rw [linearIndependent_iff']
  intro s g hs i hi
  have hS : (∑ c ∈ s, g c • 𝓑.b (stableClassRep c).1) ∈ StableElementSpan 𝓑 y :=
    sum_mem fun c _ => Submodule.smul_mem _ _ (basis_mem_stableSpan (stableClassRep c).2)
  have hI : (∑ c ∈ s, g c • 𝓑.b (stableClassRep c).1) ∈ Ideal.span {𝓑.b y - 1} :=
    hk _ (by simpa [vv, map_sum, map_zsmul] using hs)
  have h0 := Psi_ker hτ hy hI hS
  have h2 : Psi 𝓑 y (∑ c ∈ s, g c • 𝓑.b (stableClassRep c).1) = ∑ c ∈ s, g c • Finsupp.single c (1 : ℤ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_zsmul, Psi_b, cl_stableClassRep]
  rw [h2] at h0
  have h1 := DFunLike.congr_fun h0 i
  rw [Finsupp.finset_sum_apply] at h1
  simpa [Finsupp.single_apply, hi] using h1

theorem pos_f [Nonempty (Cls 𝓑 y)] (bb : Module.Basis (Cls 𝓑 y) ℤ R') (hbb : ∀ c, bb c = vv f c)
    {x : R} (hx : Nng 𝓑 x) (c : Cls 𝓑 y) : 0 ≤ bb.repr (f x) c := by
  obtain ⟨M, hM⟩ := exists_pow_mem hτ hy x
  rw [← f_pow f hfy M x, repr_f f hfy bb hbb hM]
  exact psi_nonneg_of_based_nonneg (nonneg_basis_pow_mul hx M) c

end

end SchurFunctorLifts.LL.BasedRingNonnegClasses
end
end
section
open Filter
open scoped Classical
noncomputable section
namespace SchurFunctorLifts.LL
namespace BasedRingNonnegClasses
variable {n : ℕ} {R B R' : Type} [CommRing R] [CommRing R'] {𝓑 : Based R B} {y : B}

theorem aux {hh : B → ℤ} {τ : R →+* IntLaurentPolynomialRing n}
    (hg : ∀ a c e, 𝓑.b.repr (𝓑.b a * 𝓑.b c) e ≠ 0 → hh e = hh a + hh c)
    (hτ : ∀ a, HasNonnegCoeffs (τ (𝓑.b a)) ∧ τ (𝓑.b a) ≠ 0) (h1 : hh y = 1) (hy : τ (𝓑.b y) = 1)
    (f : R →+* R') (hf : Function.Surjective f) (hfy : f (𝓑.b y) = 1)
    (hk : ∀ x, f x = 0 → x ∈ Ideal.span {𝓑.b y - 1})
    (τ' : R' →+* IntLaurentPolynomialRing n) (hτ' : ∀ x, τ' (f x) = τ x) :
    ∃ 𝓑' : Based R' (Cls 𝓑 y), (∀ a c, 0 ≤ 𝓑'.b.repr (f (𝓑.b a)) c) ∧
      (∀ a, HasNonnegCoeffs (τ' (𝓑'.b a)) ∧ τ' (𝓑'.b a) ≠ 0) ∧
      (∀ c, ∀ᶠ j in atTop, hh (rep hh c j) = j ∧ f (𝓑.b (rep hh c j)) = 𝓑'.b c ∧
        𝓑.b y * 𝓑.b (rep hh c j) = 𝓑.b (rep hh c (j + 1))) ∧
      ∀ a' b, ∀ᶠ j in atTop, 𝓑.b (rep hh a' j) * 𝓑.b b =
        (𝓑'.b.repr (𝓑'.b a' * f (𝓑.b b))).sum fun c m => m • 𝓑.b (rep hh c (j + hh b)) := by
  haveI := nonempty_cls hτ hy
  let bb : Module.Basis (Cls 𝓑 y) ℤ R' := Module.Basis.mk (li hτ hy f hfy hk) (top_le_span_range_of_surjective hτ hy f hfy hf)
  have hbb : ∀ c, bb c = vv f c := fun c => Module.Basis.mk_apply _ _ c
  obtain ⟨K, t, ht, hKt⟩ := exists_unit hτ hy
  have hone : bb (cl 𝓑 y t) = 1 := by
    rw [hbb, ← f_b f hfy ht, ← hKt, map_pow, hfy, one_pow]
  have hpos : ∀ a c e, 0 ≤ bb.repr (bb a * bb c) e := fun a c e => by
    rw [hbb, hbb, vv, vv, ← map_mul]
    exact pos_f hτ hy f hfy bb hbb (based_nonneg_mul 𝓑 (nonneg_basis 𝓑 _) (nonneg_basis 𝓑 _)) e
  refine ⟨⟨bb, cl 𝓑 y t, hone, hpos⟩, fun a c => pos_f hτ hy f hfy bb hbb (nonneg_basis 𝓑 a) c, fun a => ?_, fun c => ?_, fun a' b => ?_⟩
  · show HasNonnegCoeffs (τ' (bb a)) ∧ τ' (bb a) ≠ 0
    rw [hbb, vv, hτ']
    exact hτ _
  · filter_upwards [eventually_ge_atTop (hh (stableClassRep c).1)] with j hj
    show _ ∧ _ = bb c ∧ _
    have ho := (stableClassRep c).2
    have hs := iter_spec ho (j - hh (stableClassRep c).1).toNat
    have h3 : (j + 1 - hh (stableClassRep c).1).toNat = (j - hh (stableClassRep c).1).toNat + 1 := by omega
    refine ⟨?_, ?_, ?_⟩
    · rw [rep, hh_iterate_sc_eq_add hg h1 ho]; omega
    · rw [rep, ← hs.2, f_pow f hfy, hbb, vv]
    · rw [rep, rep, h3, Function.iterate_succ_apply', sc_spec hs.1]
  · have ho := (stableClassRep a').2
    obtain ⟨M, hM⟩ := exists_pow_mem hτ hy (𝓑.b (stableClassRep a').1 * 𝓑.b b)
    have hH := basis_pow_mul_mem_homogeneousSpan hg h1 (basis_mul_basis_mem_homogeneousSpan hg (stableClassRep a').1 b) M
    obtain ⟨m0, hm⟩ := chain hg h1 (mem_homogeneous_stableSpan hM hH)
    have hr : bb.repr (bb a' * f (𝓑.b b)) =
        Psi 𝓑 y (𝓑.b y ^ M * (𝓑.b (stableClassRep a').1 * 𝓑.b b)) := by
      rw [← repr_f f hfy bb hbb hM, f_pow f hfy, hbb, vv, map_mul f]
    filter_upwards [eventually_ge_atTop (hh (stableClassRep a').1 + M + m0)] with j hj
    show _ = (bb.repr (bb a' * f (𝓑.b b))).sum _
    obtain ⟨m, hmj⟩ : ∃ m : ℕ, j = hh (stableClassRep a').1 + M + m := ⟨(j - hh (stableClassRep a').1 - M).toNat, by omega⟩
    have hmm : m0 ≤ m := by omega
    have h4 : (j - hh (stableClassRep a').1).toNat = m + M := by omega
    have h5 : j + hh b = hh (stableClassRep a').1 + hh b + M + m := by omega
    rw [hr, rep, h4, ← (iter_spec ho (m + M)).2, h5]
    have h6 : 𝓑.b y ^ (m + M) * 𝓑.b (stableClassRep a').1 * 𝓑.b b =
        𝓑.b y ^ m * (𝓑.b y ^ M * (𝓑.b (stableClassRep a').1 * 𝓑.b b)) := by ring
    rw [h6, hm m hmm]

end BasedRingNonnegClasses

theorem chn : ChainQuotientBased := by
  intro n R B _ 𝓑 hh τ y hg hτ h1 hy
  have hI : ∀ a ∈ Ideal.span {𝓑.b y - 1}, τ a = 0 := fun a ha => by
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp [hy]
  have hfy : Ideal.Quotient.mk (Ideal.span {𝓑.b y - 1}) (𝓑.b y) = 1 := by
    rw [← map_one (Ideal.Quotient.mk _)]
    exact Ideal.Quotient.eq.2 (Ideal.subset_span rfl)
  obtain ⟨𝓑', h2, h3, h4, h5⟩ := BasedRingNonnegClasses.aux hg hτ h1 hy (Ideal.Quotient.mk (Ideal.span {𝓑.b y - 1}))
    Ideal.Quotient.mk_surjective hfy (fun x hx => Ideal.Quotient.eq_zero_iff_mem.1 hx)
    (Ideal.Quotient.lift _ τ hI) (fun x => Ideal.Quotient.lift_mk _ _ _)
  exact ⟨_, _, _, 𝓑', Ideal.Quotient.mk _, Ideal.Quotient.lift _ τ hI, BasedRingNonnegClasses.rep hh, hfy, h2,
    fun x => Ideal.Quotient.lift_mk _ _ _, h3, h4, h5⟩

end SchurFunctorLifts.LL
end
end
