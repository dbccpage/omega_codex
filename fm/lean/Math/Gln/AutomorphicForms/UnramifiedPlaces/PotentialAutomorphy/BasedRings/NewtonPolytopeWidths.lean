import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology MeasureTheory Matrix
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace Width

theorem top_mul {n : ℕ} (l : (Fin n → ℤ) →+ ℤ) (f g : LaurentPolynomialRing n) {μ ν : Fin n → ℤ} (hμ : f.coeff μ ≠ 0) (hν : g.coeff ν ≠ 0) :
    ∃ ρ, (f * g).coeff ρ ≠ 0 ∧ l μ + l ν ≤ l ρ := by
  obtain ⟨a, ha, hA⟩ := f.coeff.support.exists_max_image l ⟨μ, Finsupp.mem_support_iff.2 hμ⟩
  obtain ⟨b, hb, hB⟩ := g.coeff.support.exists_max_image l ⟨ν, Finsupp.mem_support_iff.2 hν⟩
  obtain ⟨a0, ha0, b0, hb0, hu⟩ := UniqueSums.uniqueAdd_of_nonempty
    (A := f.coeff.support.filter fun x => l x = l a) (B := g.coeff.support.filter fun x => l x = l b)
    ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩ ⟨b, Finset.mem_filter.2 ⟨hb, rfl⟩⟩
  rw [Finset.mem_filter] at ha0 hb0
  have hu' : UniqueAdd f.coeff.support g.coeff.support a0 b0 := by
    intro x y hx hy e
    have e' := congrArg l e
    rw [map_add, map_add, ha0.2, hb0.2] at e'
    have h1 := hA x hx
    have h2 := hB y hy
    exact hu (Finset.mem_filter.2 ⟨hx, by omega⟩) (Finset.mem_filter.2 ⟨hy, by omega⟩) e
  refine ⟨a0 + b0, ?_, ?_⟩
  · rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu']
    exact mul_ne_zero (Finsupp.mem_support_iff.1 ha0.1) (Finsupp.mem_support_iff.1 hb0.1)
  · have h1 := hA μ (Finsupp.mem_support_iff.2 hμ)
    have h2 := hB ν (Finsupp.mem_support_iff.2 hν)
    rw [map_add, ha0.2, hb0.2]
    omega

theorem vandermonde_ne_zero₂ (n : ℕ) : torusVandermondeDet n ≠ 0 := by
  refine Matrix.det_vandermonde_ne_zero_iff.2 fun i j h => ?_
  have h1 := (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℂ))).1 h
  by_contra hij
  have h2 := congrFun h1 i
  simp [hij] at h2

theorem exists_coeff {n : ℕ} {f : LaurentPolynomialRing n} (h : f ≠ 0) : ∃ μ, f.coeff μ ≠ 0 := by
  by_contra h'
  refine h (AddMonoidAlgebra.coeff_eq_zero.1 (Finsupp.ext fun μ => ?_))
  by_contra h2
  exact h' ⟨μ, h2⟩

theorem alt_deg {n : ℕ} (l : (Fin n → ℤ) →+ ℤ) (Γ : Subgroup (Equiv.Perm (Fin n))) (hl : ∀ γ ∈ Γ, ∀ μ, l (μ ∘ γ.symm) = l μ)
    (H : LaurentPolynomialRing n) (a ρ : Fin n → ℤ)
    (h : (∑ γ : Γ, (Equiv.Perm.sign γ.1 : ℤ) • permuteVariables γ.1 (H * AddMonoidAlgebra.single a 1)).coeff ρ ≠ 0) :
    ∃ η, H.coeff η ≠ 0 ∧ l ρ = l η + l a := by
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply] at h
  obtain ⟨γ, -, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h2 : (permuteVariables γ.1 (H * AddMonoidAlgebra.single a 1)).coeff ρ ≠ 0 := by
    intro h0
    apply h1
    rcases Int.units_eq_one_or (Equiv.Perm.sign γ.1) with e | e <;> simp [e, h0]
  have h3 := Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 h2)
  obtain ⟨σ, h4, rfl⟩ := Finset.mem_image.1 h3
  obtain ⟨η, h5, rfl⟩ := Finset.mem_image.1 (AddMonoidAlgebra.support_coeff_mul_single_subset H 1 a h4)
  exact ⟨η, Finsupp.mem_support_iff.1 h5, by rw [hl γ.1 γ.2, map_add]⟩

theorem deg_le {n : ℕ} (l : (Fin n → ℤ) →+ ℤ) (Γ : Subgroup (Equiv.Perm (Fin n))) (hl : ∀ γ ∈ Γ, ∀ μ, l (μ ∘ γ.symm) = l μ)
    (H g P : LaurentPolynomialRing n) (hH : H ≠ 0) (a : Fin n → ℤ)
    (h : g * H * P = ∑ γ : Γ, (Equiv.Perm.sign γ.1 : ℤ) • permuteVariables γ.1 (H * AddMonoidAlgebra.single a 1))
    {μ p : Fin n → ℤ} (hμ : g.coeff μ ≠ 0) (hp : P.coeff p ≠ 0) : l μ + l p ≤ l a := by
  obtain ⟨η₀, h0⟩ := exists_coeff hH
  obtain ⟨η, hη, hm⟩ := H.coeff.support.exists_max_image l ⟨η₀, Finsupp.mem_support_iff.2 h0⟩
  obtain ⟨v, hv, h1⟩ := top_mul l g H hμ (Finsupp.mem_support_iff.1 hη)
  obtain ⟨ρ, hρ, h2⟩ := top_mul l (g * H) P hv hp
  rw [h] at hρ
  obtain ⟨η', h3, h4⟩ := alt_deg l Γ hl H a ρ hρ
  have h5 := hm η' (Finsupp.mem_support_iff.2 h3)
  omega

theorem deg_eq {n : ℕ} (l : (Fin n → ℤ) →+ ℤ) (Γ : Subgroup (Equiv.Perm (Fin n))) (hl : ∀ γ ∈ Γ, ∀ μ, l (μ ∘ γ.symm) = l μ)
    (H g P : LaurentPolynomialRing n) (hH : H ≠ 0) (a : Fin n → ℤ)
    (h : g * H * P = ∑ γ : Γ, (Equiv.Perm.sign γ.1 : ℤ) • permuteVariables γ.1 (H * AddMonoidAlgebra.single a 1))
    {μ p : Fin n → ℤ} (hμ : g.coeff μ ≠ 0) (hp : P.coeff p ≠ 0) : l μ + l p = l a := by
  have h1 := deg_le l Γ hl H g P hH a h hμ hp
  have h2 := deg_le (-l) Γ (fun γ hγ ν => by simp [hl γ hγ ν]) H g P hH a h hμ hp
  simp only [AddMonoidHom.neg_apply] at h2
  omega

theorem coeff_sum_map_single_eq_count {T : Type} (s : Multiset T) (μ : T) :
    (s.map fun t => AddMonoidAlgebra.single t (1 : ℂ)).sum.coeff μ = (s.count μ : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_cons,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : a = μ
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

variable {n : ℕ} {D : Based n} {T : Type} [AddCommGroup T]

theorem coeff_b (Ψ : D.Map T) (o : D.O) (μ : T) : (Ψ.φ (D.b o)).coeff μ = ((Ψ.wt o).count μ : ℂ) := by
  rw [Ψ.φ_b, coeff_sum_map_single_eq_count]

theorem coeff_b_ne (Ψ : D.Map T) (o : D.O) (μ : T) : (Ψ.φ (D.b o)).coeff μ ≠ 0 ↔ μ ∈ Ψ.wt o := by
  rw [coeff_b, Nat.cast_ne_zero, Multiset.count_ne_zero]

theorem expand (r : D.A) : r = ∑ o ∈ (D.b.repr r).support, D.b.repr r o • D.b o := by
  conv_lhs => rw [← D.b.linearCombination_repr r]
  rw [Finsupp.linearCombination_apply, Finsupp.sum]

theorem frob (r : D.A) (o : D.O) : D.b.repr (r * D.b (D.du o)) D.one = D.b.repr r o := by
  conv_lhs => rw [expand r]
  rw [Finset.sum_mul, map_sum, Finsupp.finset_sum_apply]
  simp only [smul_mul_assoc, map_smul, Finsupp.smul_apply, D.adj, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Finsupp.notMem_support_iff.1 h).symm

theorem coeff_phi (Ψ : D.Map T) (r : D.A) (μ : T) :
    (Ψ.φ r).coeff μ = ((∑ o ∈ (D.b.repr r).support, D.b.repr r o * ((Ψ.wt o).count μ : ℤ) : ℤ) : ℂ) := by
  conv_lhs => rw [expand r]
  rw [map_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h := map_zsmul ((Finsupp.applyAddHom μ).comp (AddMonoidAlgebra.coeffAddEquiv (R := ℂ) (M := T)).toAddMonoidHom)
    (D.b.repr r o) (Ψ.φ (D.b o))
  rw [map_zsmul]
  refine h.trans ?_
  change (D.b.repr r o) • (Ψ.φ (D.b o)).coeff μ = _
  rw [coeff_b, zsmul_eq_mul]
  simp

theorem wt_mul (Ψ : D.Map T) {o o' y : D.O} (h : D.b.repr (D.b o * D.b o') y ≠ 0) {μ : T} (hμ : μ ∈ Ψ.wt y) :
    ∃ p ∈ Ψ.wt o, ∃ q ∈ Ψ.wt o', p + q = μ := by
  have h1 : (Ψ.φ (D.b o * D.b o')).coeff μ ≠ 0 := by
    rw [coeff_phi, Int.cast_ne_zero]
    refine (Finset.sum_pos' (fun z _ => mul_nonneg (D.nonneg _ _ _) (Int.natCast_nonneg _)) ⟨y, Finsupp.mem_support_iff.2 h, ?_⟩).ne'
    exact mul_pos (lt_of_le_of_ne (D.nonneg _ _ _) h.symm) (Int.natCast_pos.2 (Multiset.count_pos.2 hμ))
  rw [map_mul] at h1
  have h2 := AddMonoidAlgebra.support_coeff_mul_subset _ _ (Finsupp.mem_support_iff.2 h1)
  obtain ⟨p, hp, q, hq, e⟩ := Finset.mem_add.1 h2
  exact ⟨p, (coeff_b_ne Ψ o p).1 (Finsupp.mem_support_iff.1 hp), q, (coeff_b_ne Ψ o' q).1 (Finsupp.mem_support_iff.1 hq), e⟩

def dg (κ : Fin n → ℤ) : (Fin n → ℤ) →+ ℤ where
  toFun μ := ∑ i, κ i * μ i
  map_zero' := by simp
  map_add' μ ν := by simp [mul_add, Finset.sum_add_distrib]

theorem degree_pi_single (κ : Fin n → ℤ) (i : Fin n) : dg κ (Pi.single i 1) = κ i := by
  simp [dg, Pi.single_apply]

theorem degree_comp_perm (κ : Fin n → ℤ) (γ : Equiv.Perm (Fin n)) (h : κ ∘ γ.symm = κ) (μ : Fin n → ℤ) : dg κ (μ ∘ γ.symm) = dg κ μ := by
  change ∑ i, κ i * μ (γ.symm i) = ∑ i, κ i * μ i
  rw [← Equiv.sum_comp γ.symm fun i => κ i * μ i]
  exact Finset.sum_congr rfl fun i _ => by rw [← congrFun h i]; rfl

theorem occurs {a : D.O} {o : Fin n → D.O} (h : D.b D.x * D.b a = ∑ i, D.b (o i)) (i : Fin n) :
    D.b.repr (D.b a * D.b (D.du (o i))) (D.du D.x) ≠ 0 := by
  rw [← frob, D.dualDual₃, mul_right_comm, frob, mul_comm, h, map_sum, Finsupp.finset_sum_apply]
  refine (Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ _, by simp⟩).ne'
  rw [D.b.repr_self, Finsupp.single_apply]
  split_ifs <;> simp

structure IsUnitaryCharacter₄ (χ : T → ℂ) : Prop where
  zero : χ 0 = 1
  add : ∀ s t, χ (s + t) = χ s * χ t
  neg : ∀ t, χ (-t) = conj (χ t)

def IsUnitaryCharacter₄.hom {χ : T → ℂ} (h : IsUnitaryCharacter₄ χ) : AddMonoidAlgebra ℂ T →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ T { toFun := fun t => χ t.toAdd, map_one' := h.zero, map_mul' := fun _ _ => h.add _ _ }

theorem IsUnitaryCharacter₄.hom_apply {χ : T → ℂ} (h : IsUnitaryCharacter₄ χ) (f : AddMonoidAlgebra ℂ T) : h.hom f = ev χ f := by
  rw [IsUnitaryCharacter₄.hom, AddMonoidAlgebra.lift_apply]; rfl

theorem IsUnitaryCharacter₄.hom_single {χ : T → ℂ} (h : IsUnitaryCharacter₄ χ) (t : T) : h.hom (AddMonoidAlgebra.single t 1) = χ t := by
  rw [IsUnitaryCharacter₄.hom, AddMonoidAlgebra.lift_single, one_smul]; rfl

theorem IsUnitaryCharacter₄.hom_b {χ : T → ℂ} (h : IsUnitaryCharacter₄ χ) (Ψ : D.Map T) (o : D.O) : h.hom (Ψ.φ (D.b o)) = ((Ψ.wt o).map χ).sum := by
  rw [Ψ.φ_b, map_multiset_sum, Multiset.map_map]
  exact congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => h.hom_single t)

theorem IsUnitaryCharacter₄.ev_pow {χ : T → ℂ} (h : IsUnitaryCharacter₄ χ) (Ψ : D.Map T) (o : D.O) (j : ℕ) :
    (ev χ (Ψ.φ ((D.b o * D.b (D.du o)) ^ j))).re = ‖((Ψ.wt o).map χ).sum‖ ^ (2 * j) := by
  have e : ((Ψ.wt (D.du o)).map χ).sum = conj ((Ψ.wt o).map χ).sum := by
    rw [Ψ.dual, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    exact congrArg Multiset.sum (Multiset.map_congr rfl fun t _ => h.neg t)
  rw [← h.hom_apply, map_pow, map_pow, map_mul, map_mul, h.hom_b, h.hom_b, e, Complex.mul_conj', ← pow_mul,
    ← Complex.ofReal_pow, Complex.ofReal_re]

theorem circlePoint_inv_eq_conj (t : UnitAddCircle) : (circlePoint₂ t)⁻¹ = conj (circlePoint₂ t) := by
  rw [circlePoint₂, ← Circle.coe_inv, Circle.coe_inv_eq_conj]

theorem circlePoint_ne_zero₂ (t : UnitAddCircle) : circlePoint₂ t ≠ 0 := Circle.coe_ne_zero _

theorem Ch_cir_holds : IsUnitaryCharacter₄ circlePoint₂ where
  zero := by simp [circlePoint₂]
  add s t := by simp [circlePoint₂, AddCircle.toCircle_add]
  neg t := by rw [← circlePoint_inv_eq_conj, circlePoint₂, circlePoint₂, AddCircle.toCircle_neg, Circle.coe_inv]

theorem Ch_mon_cir (t : Fin n → UnitAddCircle) : IsUnitaryCharacter₄ (mon fun i => circlePoint₂ (t i)) where
  zero := by simp [mon]
  add κ μ := by
    rw [mon, mon, mon, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => zpow_add₀ (circlePoint_ne_zero₂ _) _ _
  neg κ := by
    rw [mon, mon, map_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [map_zpow₀, ← circlePoint_inv_eq_conj, Pi.neg_apply, _root_.zpow_neg, _root_.inv_zpow]

theorem mon_single (α : Fin n → ℂ) (i : Fin n) : mon α (Pi.single i 1) = α i := by
  rw [mon, Finset.prod_eq_single i]
  · simp
  · intro j _ h
    simp [h]
  · simp

theorem circlePoint_continuous : Continuous circlePoint₂ := continuous_subtype_val.comp AddCircle.continuous_toCircle

theorem cont_ev (f : LaurentPolynomialRing n) : Continuous fun t : Fin n → UnitAddCircle => ev (mon fun i => circlePoint₂ (t i)) f := by
  unfold ev mon Finsupp.sum
  refine continuous_finset_sum _ fun κ _ => continuous_const.mul (continuous_finset_prod _ fun i _ => ?_)
  exact (circlePoint_continuous.comp (continuous_apply i)).zpow₀ _ fun t => Or.inl (circlePoint_ne_zero₂ _)

theorem cont_sum : Continuous fun t : Fin n → UnitAddCircle => ‖∑ i, circlePoint₂ (t i)‖ :=
  (continuous_finset_sum _ fun i _ => circlePoint_continuous.comp (continuous_apply i)).norm

theorem eval_vandermonde_ne_zero_of_injective (t : Fin n → UnitAddCircle) (ht : Function.Injective t) : (Ch_mon_cir t).hom (torusVandermondeDet n) ≠ 0 := by
  have e : (Ch_mon_cir t).hom (torusVandermondeDet n) = (Matrix.vandermonde fun i => circlePoint₂ (t i)).det := by
    rw [torusVandermondeDet, Matrix.det_vandermonde, Matrix.det_vandermonde, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sub, tX, tX, IsUnitaryCharacter₄.hom_single, IsUnitaryCharacter₄.hom_single, mon_single, mon_single]
  rw [e]
  exact Matrix.det_vandermonde_ne_zero_iff.2 fun i j h => ht (AddCircle.injective_toCircle one_ne_zero (Circle.ext h))

theorem exists_point (n : ℕ) : ∃ t : Fin n → UnitAddCircle, Function.Injective t ∧ (n : ℝ) - 1 / 4 < ‖∑ i, circlePoint₂ (t i)‖ := by
  have hc : Continuous fun (e : ℝ) (i : Fin n) => ((((i : ℕ) : ℝ) * e : ℝ) : UnitAddCircle) :=
    continuous_pi fun i => (AddCircle.continuous_mk' 1).comp (continuous_const.mul continuous_id)
  have h1 : ∀ᶠ e : ℝ in 𝓝 0, (n : ℝ) - 1 / 4 < ‖∑ i : Fin n, circlePoint₂ ((((i : ℕ) : ℝ) * e : ℝ) : UnitAddCircle)‖ := by
    refine continuous_const.continuousAt.eventually_lt (cont_sum.comp hc).continuousAt ?_
    simp [Ch_cir_holds.zero]
  have h2 : ∀ᶠ e : ℝ in 𝓝 0, (n : ℝ) * e < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuous_const.continuousAt (by simp)
  obtain ⟨e, ⟨h3, h4⟩, h5⟩ := (((h1.and h2).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))).and self_mem_nhdsWithin).exists
  have h6 : (0 : ℝ) < e := h5
  refine ⟨_, fun i j h => ?_, h3⟩
  have hm : ∀ i : Fin n, ((i : ℕ) : ℝ) * e ∈ Set.Ico (0 : ℝ) (0 + 1) := fun i => by
    have : ((i : ℕ) : ℝ) ≤ n := by exact_mod_cast i.2.le
    exact ⟨by positivity, by nlinarith⟩
  have h7 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hm i) (hm j)).1 h
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ h6.ne' h7)

theorem moment_ge {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (w S : X → ℝ) (hw : Continuous w) (hS : Continuous S) (w0 : ∀ t, 0 ≤ w t)
    (S0 : ∀ t, 0 ≤ S t) {a : ℝ} (ha : 0 ≤ a) {x : X} (hx : w x ≠ 0) (hx' : a < S x) :
    ∃ c > (0 : ℝ), ∀ k : ℕ, c * a ^ k ≤ ∫ t, w t * S t ^ k ∂μ := by
  have hψ : Continuous fun t => w t * max 0 (min 1 (S t - a)) := by fun_prop
  refine ⟨∫ t, w t * max 0 (min 1 (S t - a)) ∂μ, ?_, fun k => ?_⟩
  · refine hψ.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := x) (HasCompactSupport.of_compactSpace _)
      (fun t => mul_nonneg (w0 t) (le_max_left _ _)) (mul_ne_zero hx (lt_max_of_lt_right (lt_min one_pos (by linarith))).ne')
  · rw [← integral_mul_const]
    refine integral_mono ((hψ.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hw.mul (hS.pow k)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun t => ?_
    change w t * max 0 (min 1 (S t - a)) * a ^ k ≤ w t * S t ^ k
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (w0 t)
    rcases le_total (S t) a with h | h
    · rw [max_eq_left (min_le_of_right_le (by linarith)), zero_mul]
      exact pow_nonneg (S0 t) k
    · exact (mul_le_of_le_one_left (pow_nonneg ha k) (max_le zero_le_one (min_le_left _ _))).trans (pow_le_pow_left₀ ha h k)

theorem exists_pow {a b c N : ℝ} (hb : 0 < b) (hab : b < a) (hc : 0 < c) : ∃ j : ℕ, N * b ^ (2 * j) ≤ c * a ^ (2 * j) := by
  have h1 : 1 < (a / b) ^ 2 := one_lt_pow₀ ((one_lt_div hb).2 hab) two_ne_zero
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (N / c) h1
  rw [← pow_mul, div_pow, div_lt_div_iff₀ hc (pow_pos hb _)] at hj
  exact ⟨j, by linarith⟩

end Width
open Width

theorem s_width : St_width := by
  intro n D 𝒬 Ψ Γ H g W u κ hu i j
  have hl : ∀ γ ∈ Γ, ∀ μ, dg κ (μ ∘ γ.symm) = dg κ μ := fun γ hγ => degree_comp_perm κ γ (by
    have h := W.inv γ hγ (D.b u)
    rw [Ψ.φ_b, hu, Multiset.map_singleton, Multiset.sum_singleton, permuteVariables, AddMonoidAlgebra.mapDomain_single] at h
    exact (AddMonoidAlgebra.single_left_inj (one_ne_zero (α := ℂ))).1 h)
  have hV := vandermonde_ne_zero₂ n
  obtain ⟨a, o, h1, h2⟩ := W.char
  rw [W.fac] at hV h2
  obtain ⟨μ, hμ⟩ := exists_coeff (left_ne_zero_of_mul hV)
  have hj : -Pi.single j 1 ∈ Ψ.wt (D.du D.x) := by
    rw [Ψ.dual, W.generic]
    exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ_val j))
  obtain ⟨p, hp, q, hq, e⟩ := wt_mul Ψ (occurs h1 i) hj
  rw [Ψ.dual] at hq
  obtain ⟨q', hq', rfl⟩ := Multiset.mem_map.1 hq
  have e1 := deg_eq _ Γ hl H g _ (right_ne_zero_of_mul hV) _ (h2 a (Or.inl rfl)) hμ ((coeff_b_ne Ψ _ _).2 hp)
  have e2 := deg_eq _ Γ hl H g _ (right_ne_zero_of_mul hV) _ (h2 _ (Or.inr ⟨i, rfl⟩)) hμ ((coeff_b_ne Ψ _ _).2 hq')
  have e3 := congrArg (dg κ) e
  rw [map_add, map_neg, map_neg, degree_pi_single] at e3
  rw [map_add, degree_pi_single] at e2
  omega

theorem s_moment : St_moment := by
  intro n hn D 𝒬 Ψ Γ H g W
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨x, hx, hx'⟩ := exists_point n
  have hg : ‖ev (mon fun i => circlePoint₂ (x i)) g‖ ^ 2 ≠ 0 := by
    have h := eval_vandermonde_ne_zero_of_injective x hx
    rw [W.fac, map_mul, IsUnitaryCharacter₄.hom_apply] at h
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (left_ne_zero_of_mul h))
  obtain ⟨c, hc, hm⟩ := moment_ge (volume : Measure (Fin n → UnitAddCircle)) _ _ ((cont_ev g).norm.pow 2) cont_sum
    (fun t => sq_nonneg _) (fun t => norm_nonneg _) (a := (n : ℝ) - 1 / 4) (by linarith) hg hx'
  obtain ⟨j, hj⟩ := exists_pow (a := (n : ℝ) - 1 / 4) (b := (n : ℝ) - 1 / 2) (N := Nat.card Γ * 2) (by linarith) (by linarith) hc
  refine ⟨j, ?_⟩
  have h1 := W.int ((D.b D.x * D.b (D.du D.x)) ^ j) fun Q _ => by
    rw [Based.Map.tr, Ch_cir_holds.ev_pow]
    positivity
  have h2 : ∀ t : Fin n → UnitAddCircle, (ev (mon fun i => circlePoint₂ (t i)) (Ψ.φ ((D.b D.x * D.b (D.du D.x)) ^ j))).re
      = ‖∑ i, circlePoint₂ (t i)‖ ^ (2 * j) := fun t => by
    rw [(Ch_mon_cir t).ev_pow, W.generic, Multiset.map_map]
    simp only [Function.comp_def, mon_single]
    rfl
  simp only [h2] at h1
  have h3 : (0 : ℝ) < Nat.card Γ := by exact_mod_cast Nat.card_pos
  refine le_of_mul_le_mul_left ?_ h3
  rw [← mul_assoc]
  exact hj.trans ((hm (2 * j)).trans h1)

end UnramifiedPlaces.PotentialAutomorphy
