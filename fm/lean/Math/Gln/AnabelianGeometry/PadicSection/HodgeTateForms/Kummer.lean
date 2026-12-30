import Gln.AnabelianGeometry.PadicSection.Basic.Ultrametric
import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Expansion

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Forms
open SectionsAndComplements.FunctionField₂ Curve
open scoped Pointwise
open PowerSeries (coeff)

variable {p : ℕ} [Fact p.Prime] {X : Curve p} {Y W : X.Cover} {c c' : X.Galois → ℚ_[p]} {j : ℕ}
  {s s' : X.Ω} {σ : X.Galois}

structure IsLogarithmicLimit (z : ValuationSubring X.Ω) (t : X.Ω) (P : PowerSeries ℂ_[p]) : Prop where
  integral : ∀ i, ‖coeff i P‖ ≤ 1
  approx : ∀ j : ℕ, ∃ s ∈ X.universalCover, s - 1 ∈ z.nonunits ∧
    ∀ i, ‖coeff i P - p ^ j * coeff i (expansion z t (logDerivative t s))‖ ≤ ‖(p : ℂ_[p])‖ ^ j

variable (X) in
def conjugation : Representation ℚ_[p] X.Galois (X.Galois → ℚ_[p]) where
  toFun σ := LinearMap.funLeft _ _ fun τ => σ⁻¹ * τ * σ
  map_one' := by ext; simp
  map_mul' σ τ := by ext; simp [mul_assoc]

theorem conjugation_apply (σ τ : X.Galois) : conjugation X σ c τ = c (σ⁻¹ * τ * σ) := rfl

namespace Kummer

theorem conj_mem_iff (hσ : ∀ f ∈ W, σ f ∈ W) {τ : X.Galois} :
    σ⁻¹ * τ * σ ∈ W.fixingSubgroup ↔ τ ∈ W.fixingSubgroup := by
  simp only [IntermediateField.mem_fixingSubgroup_iff, AlgEquiv.mul_apply, AlgEquiv.aut_inv,
    AlgEquiv.symm_apply_eq]
  refine ⟨fun h f hf => ?_, fun h f hf => h _ (hσ f hf)⟩
  let φ : W →ₐ[X.F] W := (σ.toAlgHom.comp W.val).codRestrict W.toSubalgebra fun g => hσ g g.2
  obtain ⟨g, hg⟩ := (Algebra.IsAlgebraic.algHom_bijective φ).2 ⟨f, hf⟩
  obtain rfl : σ g = f := congrArg Subtype.val hg
  exact h g g.2

theorem exists_eigenvector {G : Subgroup X.Galois} (χ : G →* X.Ωˣ) (hχ : ∀ σ τ : G, σ.1 (χ τ) = χ τ)
    {U : Set X.Galois} (hU : U ∈ nhds 1) (h : ∀ σ : G, σ.1 ∈ U → χ σ = 1) :
    ∃ s ≠ 0, ∀ σ : G, σ.1 s = χ σ * s := by
  classical
  obtain ⟨N, _, _, hN⟩ := (krullTopology_mem_nhds_one_iff_of_normal X.F X.Ω U).1 hU
  let r : G →* N ≃ₐ[X.F] N := (AlgEquiv.restrictNormalHom N).comp G.subtype
  have hker : r.rangeRestrict.ker ≤ χ.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    exact fun σ hσ => h σ (hN (N.restrictNormalHom_ker.le hσ))
  obtain ⟨ψ, hψ⟩ : ∃ ψ : r.range →* X.Ωˣ, ∀ σ, ψ (r.rangeRestrict σ) = χ σ :=
    ⟨r.rangeRestrict.liftOfSurjective r.rangeRestrict_surjective ⟨χ, hker⟩,
      r.rangeRestrict.liftOfRightInverse_comp_apply _ _ _⟩
  have hr (σ : G) (x : N) : ((r.rangeRestrict σ).1 x : X.Ω) = σ.1 x :=
    AlgEquiv.restrictNormalHom_apply N σ.1 x
  have hind : LinearIndependent X.Ω fun (g : r.range) (x : N) => (g.1 x : X.Ω) :=
    (linearIndependent_monoidHom N X.Ω).comp (fun g : r.range => (N.val.comp g.1.toAlgHom).toMonoidHom)
      fun g g' e => Subtype.ext (AlgEquiv.ext fun x => Subtype.ext (DFunLike.congr_fun e x))
  obtain ⟨x, hx⟩ : ∃ x : N, ∑ g : r.range, (ψ g : X.Ω)⁻¹ * g.1 x ≠ 0 := by
    by_contra! h₀
    exact inv_ne_zero (ψ 1).ne_zero <| Fintype.linearIndependent_iff.1 hind (fun g => (ψ g : X.Ω)⁻¹)
      (funext fun x => (Finset.sum_apply _ _ _).trans (h₀ x)) 1
  refine ⟨_, hx, fun σ => ?_⟩
  rw [map_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (.mulLeft (r.rangeRestrict σ)) _ _ fun g => ?_
  obtain ⟨τ, rfl⟩ := r.rangeRestrict_surjective g
  rw [show Equiv.mulLeft (r.rangeRestrict σ) (r.rangeRestrict τ) = r.rangeRestrict (σ * τ) from
    (r.rangeRestrict.map_mul σ τ).symm, hψ, hψ, hr, hr, map_mul, map_inv₀, hχ, χ.map_mul, Units.val_mul,
    mul_inv, mul_assoc, mul_inv_cancel_left₀ (χ σ).ne_zero]
  rfl

theorem norm_sub_le {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r :=
  sub_eq_add_neg a b ▸ norm_add_le_of_both ha ((norm_neg b).trans_le hb)

theorem norm_mul_sub_le {a b : ℚ_[p]} {m n : ℤ} (ha : ‖a - m‖ ≤ ‖(p : ℚ_[p])‖ ^ j)
    (hb : ‖b - n‖ ≤ ‖(p : ℚ_[p])‖ ^ j) : ‖a * b - (m * n : ℤ)‖ ≤ ‖(p : ℚ_[p])‖ ^ j := by
  rw [show a * b - (m * n : ℤ) = (a - m + m) * (b - n) + n * (a - m) by push_cast; ring]
  refine norm_add_le_of_both ((norm_mul_le_of_le ?_ hb).trans (one_mul _).le)
    ((norm_mul_le_of_le (Padic.norm_int_le_one n) ha).trans (one_mul _).le)
  exact norm_add_le_of_both (ha.trans (pow_le_one₀ (norm_nonneg _) Padic.norm_p_lt_one.le))
    (Padic.norm_int_le_one m)

theorem norm_sub_val_le (a : ℤ_[p]) (j : ℕ) :
    ‖(a : ℚ_[p]) - ((a.toZModPow j).val : ℤ)‖ ≤ ‖(p : ℚ_[p])‖ ^ j := by
  rw [← norm_pow, Padic.norm_p_pow, Int.cast_natCast]
  refine (PadicInt.norm_le_pow_iff_mem_span_pow (a - ((PadicInt.toZModPow j a).val : ℤ_[p])) j).2 ?_
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]

variable (X) in
theorem exists_rootsOfUnity : ∃ ζ : ℕ → X.Ω, ∀ j, IsPrimitiveRoot (ζ j) (p ^ j) ∧ ζ (j + 1) ^ p = ζ j := by
  have hp : p.Prime := Fact.out
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot X.Ω p
  choose root hroot using fun a : X.Ω => IsAlgClosed.exists_pow_nat_eq a hp.pos
  have hpow (j : ℕ) : root^[j] ζ ^ p ^ j = ζ := by
    induction j with
    | zero => simp
    | succ j ih => rwa [Function.iterate_succ_apply', pow_succ', pow_mul, hroot]
  refine ⟨fun j => root^[j] ζ ^ p, fun j => ⟨?_, by simp only [Function.iterate_succ_apply', hroot]⟩⟩
  refine (IsPrimitiveRoot.iff_orderOf.2 (orderOf_eq_prime_pow (p := p) (n := j) ?_ ?_)).pow
    (pow_pos hp.pos _) (pow_succ' p j)
  · rw [hpow]; exact hζ.ne_one hp.one_lt
  · rw [pow_succ, pow_mul, hpow, hζ.pow_eq_one]

end Kummer

theorem apply_mem_sup_geometric (hσ : ∀ f ∈ Y, σ f ∈ Y) :
    ∀ f ∈ Y ⊔ X.geometric, σ f ∈ Y ⊔ X.geometric := by
  have : Y ⊔ X.geometric ≤ (Y ⊔ X.geometric).comap σ.toAlgHom :=
    sup_le (fun f hf => (le_sup_left : Y ≤ Y ⊔ X.geometric) (hσ f hf))
      fun f hf => (le_sup_right : X.geometric ≤ Y ⊔ X.geometric) (apply_mem_of_normal σ hf)
  exact fun f hf => this hf

theorem conjugation_mem (hσ : ∀ f ∈ W, σ f ∈ W) (hc : c ∈ X.cohomology p W) :
    conjugation X σ c ∈ X.cohomology p W := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hc
  have h {τ : X.Galois} := Kummer.conj_mem_iff hσ (τ := τ)
  refine ⟨h₁.comp (f := fun τ => σ⁻¹ * τ * σ) (by fun_prop) fun τ => h.2, fun τ hτ => h₂ _ (mt h.1 hτ),
    fun τ hτ τ' hτ' => ?_, fun w τ hw hτ => h₄ _ _ ((isPlace_smul_iff σ⁻¹).2 hw) ?_⟩
  · simpa [conjugation_apply, mul_assoc] using h₃ _ (h.2 hτ) _ (h.2 hτ')
  · simpa using inertial_conj hτ σ⁻¹

theorem conjugation_eq_self (hσ : σ ∈ W.fixingSubgroup) (hc : c ∈ X.cohomology p W) :
    conjugation X σ c = c := by
  obtain ⟨-, h₂, h₃, -⟩ := hc
  ext τ
  have h : σ⁻¹ * τ * σ ∈ W.fixingSubgroup ↔ τ ∈ W.fixingSubgroup := by
    rw [mul_mem_cancel_right hσ, mul_mem_cancel_left (inv_mem hσ)]
  rw [conjugation_apply]
  by_cases hτ : τ ∈ W.fixingSubgroup
  · refine add_left_cancel (a := c σ) ?_
    rw [← h₃ _ hσ _ (h.2 hτ), mul_assoc, mul_inv_cancel_left, h₃ _ hτ _ hσ, add_comm]
  · rw [h₂ _ hτ, h₂ _ (mt h.1 hτ)]

theorem exists_pow_smul_integral (hc : c ∈ X.cohomology p W) :
    ∃ n : ℕ, ∀ σ, ‖((p : ℚ_[p]) ^ n • c) σ‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := (InfiniteGalois.fixingSubgroup_isClosed W).isCompact.exists_bound_of_continuousOn hc.1
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
    Padic.norm_p_lt_one).mul_const M).eventually_le_const (u := 1) (by simp)).exists
  refine ⟨n, fun σ => ?_⟩
  by_cases hσ : σ ∈ W.fixingSubgroup
  · exact (norm_mul_le_of_le (norm_pow _ n).le (hM σ hσ)).trans hn
  · simp [hc.2.1 σ hσ]

variable (X) in
def rootOfUnity (j : ℕ) : X.Ω := (Kummer.exists_rootsOfUnity X).choose j

theorem isPrimitiveRoot_rootOfUnity (j : ℕ) : IsPrimitiveRoot (rootOfUnity X j) (p ^ j) :=
  ((Kummer.exists_rootsOfUnity X).choose_spec j).1

theorem rootOfUnity_pow (j i : ℕ) : rootOfUnity X (j + i) ^ p ^ i = rootOfUnity X j := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_mul, ← ih]
    exact congrArg (· ^ p ^ i) ((Kummer.exists_rootsOfUnity X).choose_spec (j + i)).2

theorem rootOfUnity_ne_zero (j : ℕ) : rootOfUnity X j ≠ 0 :=
  (isPrimitiveRoot_rootOfUnity j).ne_zero (NeZero.ne _)

theorem rootOfUnity_zpow_eq_iff {a : ℚ_[p]} {m n : ℤ} (h : ‖a - m‖ ≤ ‖(p : ℚ_[p])‖ ^ j) :
    rootOfUnity X j ^ m = rootOfUnity X j ^ n ↔ ‖a - n‖ ≤ ‖(p : ℚ_[p])‖ ^ j := by
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ (rootOfUnity_ne_zero j)), ← zpow_sub₀ (rootOfUnity_ne_zero j),
    (isPrimitiveRoot_rootOfUnity j).zpow_eq_one_iff_dvd, Nat.cast_pow, ← Padic.norm_int_le_pow_iff_dvd,
    ← Padic.norm_p_pow, norm_pow, Int.cast_sub]
  exact ⟨fun h' => by simpa using norm_add_le_of_both h h', fun h' => by simpa using Kummer.norm_sub_le h' h⟩

variable (X) in
def cyclotomic : X.Galois →* ℚ_[p] :=
  PadicInt.Coe.ringHom.toMonoidHom.comp <| (Units.coeHom ℤ_[p]).comp <|
    (cyclotomicCharacter X.Ω p).comp (MulSemiringAction.toRingAut X.Galois X.Ω)

theorem apply_rootOfUnity (σ : X.Galois) (j : ℕ) :
    ∃ m : ℤ, ‖cyclotomic X σ - m‖ ≤ ‖(p : ℚ_[p])‖ ^ j ∧ σ (rootOfUnity X j) = rootOfUnity X j ^ m :=
  ⟨_, Kummer.norm_sub_val_le (cyclotomicCharacter X.Ω p σ.toRingEquiv).1 j,
    (cyclotomicCharacter.spec p σ.toRingEquiv _ (isPrimitiveRoot_rootOfUnity j).pow_eq_one).trans
      (zpow_natCast _ _).symm⟩

theorem norm_cyclotomic (σ : X.Galois) : ‖cyclotomic X σ‖ = 1 :=
  PadicInt.norm_units (cyclotomicCharacter X.Ω p σ.toRingEquiv)

theorem cyclotomic_eq_one (hσ : ∀ (n : ℕ) (ζ : X.Ω), n ≠ 0 → ζ ^ n = 1 → σ ζ = ζ) :
    cyclotomic X σ = 1 := by
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℚ_[p]))
    Padic.norm_p_lt_one) fun j => ?_
  obtain ⟨m, hm, h⟩ := apply_rootOfUnity σ j
  rw [← Int.cast_one, ← rootOfUnity_zpow_eq_iff (X := X) hm, ← h, zpow_one]
  exact hσ _ _ (NeZero.ne _) (isPrimitiveRoot_rootOfUnity j).pow_eq_one

structure IsKummer (Y : X.Cover) (c : X.Galois → ℚ_[p]) (j : ℕ) (s : X.Ω) : Prop where
  ne_zero : s ≠ 0
  mem : s ∈ X.universalCover
  apply_eq : ∀ σ ∈ (Y ⊔ X.geometric).fixingSubgroup,
    ∃ m : ℤ, ‖c σ - m‖ ≤ ‖(p : ℚ_[p])‖ ^ j ∧ σ s = rootOfUnity X j ^ m * s

theorem exists_isKummer (hY : X.IsEtale Y) (hc : c ∈ X.cohomology p (Y ⊔ X.geometric))
    (h : ∀ σ, ‖c σ‖ ≤ 1) (j : ℕ) : ∃ s, IsKummer Y c j s := by
  obtain ⟨h₁, -, h₃, h₄⟩ := hc
  have (σ : X.Galois) : ∃ m : ℤ, ‖c σ - m‖ ≤ ‖(p : ℚ_[p])‖ ^ j := ⟨_, Kummer.norm_sub_val_le ⟨_, h σ⟩ j⟩
  choose m hm using this
  have hone (σ : X.Galois) (hσ : ‖c σ‖ ≤ ‖(p : ℚ_[p])‖ ^ j) : rootOfUnity X j ^ m σ = 1 := by
    rwa [← zpow_zero (rootOfUnity X j), rootOfUnity_zpow_eq_iff (hm σ), Int.cast_zero, sub_zero]
  let χ : (Y ⊔ X.geometric).fixingSubgroup →* X.Ωˣ :=
    .mk' (fun σ => .mk0 _ (zpow_ne_zero (m σ) (rootOfUnity_ne_zero j))) fun σ τ => Units.ext <| by
      simp only [Units.val_mul, Units.val_mk0, Subgroup.coe_mul]
      rw [← zpow_add₀ (rootOfUnity_ne_zero j), rootOfUnity_zpow_eq_iff (hm _), h₃ _ σ.2 _ τ.2,
        Int.cast_add, add_sub_add_comm]
      exact norm_add_le_of_both (hm _) (hm _)
  have hχ (σ) : (χ σ : X.Ω) = rootOfUnity X j ^ m σ.1 := rfl
  have hc₁ : c 1 = 0 := by simpa using h₃ 1 (one_mem _) 1 (one_mem _)
  have hpos : ‖c 1‖ < ‖(p : ℚ_[p])‖ ^ j := by
    rw [hc₁, norm_zero]
    exact pow_pos (norm_pos_iff.2 (NeZero.ne _)) j
  obtain ⟨s, hs₀, hs⟩ := Kummer.exists_eigenvector χ (fun σ τ => by
      rw [hχ, map_zpow₀, mem_fixingSubgroup_geometric.1 (mem_fixingSubgroup_sup.1 σ.2).2 _
        (isAlgebraic_of_pow_eq_one (NeZero.ne _) (isPrimitiveRoot_rootOfUnity j).pow_eq_one)])
    (eventually_nhdsWithin_iff.1 ((h₁ 1 (one_mem _)).norm.tendsto.eventually_le_const hpos))
    fun σ hσ => Units.ext (hone σ (hσ σ.2))
  refine ⟨s, hs₀, mem_universalCover_iff.2 fun w σ hw hσ => ?_, fun σ hσ => ⟨m σ, hm σ, hs ⟨σ, hσ⟩⟩⟩
  rw [hs ⟨σ, le_universalCover_iff.1 (sup_le hY.le X.geometric_le_universalCover) w σ hw hσ⟩, hχ,
    hone σ (by simp [h₄ w σ hw hσ]), one_mul]

namespace IsKummer

theorem pow_mem (h : IsKummer Y c j s) : s ^ p ^ j ∈ Y ⊔ X.geometric := by
  refine mem_iff_forall_fixed.2 fun σ hσ => ?_
  obtain ⟨m, -, e⟩ := h.apply_eq σ hσ
  rw [map_pow, e, mul_pow, ← zpow_natCast (_ ^ m), zpow_comm, (isPrimitiveRoot_rootOfUnity j).zpow_eq_one,
    one_zpow, one_mul]

theorem div_mem (h : IsKummer Y c j s) (h' : IsKummer Y c j s') : s / s' ∈ Y ⊔ X.geometric := by
  refine mem_iff_forall_fixed.2 fun σ hσ => ?_
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  obtain ⟨m', hm', e'⟩ := h'.apply_eq σ hσ
  rw [map_div₀, e, e', (rootOfUnity_zpow_eq_iff hm).2 hm',
    mul_div_mul_left _ _ (zpow_ne_zero _ (rootOfUnity_ne_zero j))]

theorem apply_eq_self_iff (h : IsKummer Y c j s) (hσ : σ ∈ (Y ⊔ X.geometric).fixingSubgroup) :
    σ s = s ↔ ‖c σ‖ ≤ ‖(p : ℚ_[p])‖ ^ j := by
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  rw [e, mul_eq_right₀ h.ne_zero, ← zpow_zero (rootOfUnity X j), rootOfUnity_zpow_eq_iff hm,
    Int.cast_zero, sub_zero]

theorem mul_of_mem (h : IsKummer Y c j s) (hY : X.IsEtale Y) {f : X.Ω} (hf : f ∈ Y ⊔ X.geometric)
    (h₀ : f ≠ 0) : IsKummer Y c j (s * f) := by
  refine ⟨mul_ne_zero h.ne_zero h₀, mul_mem h.mem (sup_le hY.le X.geometric_le_universalCover hf),
    fun σ hσ => ?_⟩
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  exact ⟨m, hm, by rw [map_mul, e, mem_iff_forall_fixed.1 hf σ hσ, mul_assoc]⟩

theorem mul (h : IsKummer Y c j s) (h' : IsKummer Y c' j s') : IsKummer Y (c + c') j (s * s') := by
  refine ⟨mul_ne_zero h.ne_zero h'.ne_zero, mul_mem h.mem h'.mem, fun σ hσ => ?_⟩
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  obtain ⟨m', hm', e'⟩ := h'.apply_eq σ hσ
  refine ⟨m + m', ?_, by rw [map_mul, e, e', zpow_add₀ (rootOfUnity_ne_zero j), mul_mul_mul_comm]⟩
  rw [Pi.add_apply, Int.cast_add, add_sub_add_comm]
  exact norm_add_le_of_both hm hm'

theorem div (h : IsKummer Y c j s) (h' : IsKummer Y c' j s') : IsKummer Y (c - c') j (s / s') := by
  refine ⟨div_ne_zero h.ne_zero h'.ne_zero, _root_.div_mem h.mem h'.mem, fun σ hσ => ?_⟩
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  obtain ⟨m', hm', e'⟩ := h'.apply_eq σ hσ
  refine ⟨m - m', ?_, by rw [map_div₀, e, e', zpow_sub₀ (rootOfUnity_ne_zero j), mul_div_mul_comm]⟩
  rw [Pi.sub_apply, Int.cast_sub, sub_sub_sub_comm]
  exact Kummer.norm_sub_le hm hm'

theorem smul (h : IsKummer Y c j s) {a : ℚ_[p]} {n : ℕ} (ha : ‖a - n‖ ≤ ‖(p : ℚ_[p])‖ ^ j) :
    IsKummer Y (a • c) j (s ^ n) := by
  refine ⟨pow_ne_zero _ h.ne_zero, _root_.pow_mem h.mem _, fun σ hσ => ?_⟩
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  exact ⟨n * m, Kummer.norm_mul_sub_le (by rwa [Int.cast_natCast]) hm,
    by rw [map_pow, e, mul_pow, zpow_mul', zpow_natCast]⟩

theorem pow {i : ℕ} (h : IsKummer Y c (j + i) s) : IsKummer Y c j (s ^ p ^ i) := by
  refine ⟨pow_ne_zero _ h.ne_zero, _root_.pow_mem h.mem _, fun σ hσ => ?_⟩
  obtain ⟨m, hm, e⟩ := h.apply_eq σ hσ
  refine ⟨m, hm.trans (pow_le_pow_of_le_one (norm_nonneg _) Padic.norm_p_lt_one.le (j.le_add_right i)), ?_⟩
  rw [map_pow, e, mul_pow, ← zpow_natCast (_ ^ m), zpow_comm, zpow_natCast, rootOfUnity_pow]

theorem conjugate (h : IsKummer Y c j s) (hσ : ∀ f ∈ Y, σ f ∈ Y) :
    IsKummer Y (cyclotomic X σ • conjugation X σ c) j (σ s) := by
  refine ⟨(map_ne_zero σ).2 h.ne_zero, apply_mem_of_normal σ h.mem, fun τ hτ => ?_⟩
  obtain ⟨m, hm, e⟩ := h.apply_eq _ ((Kummer.conj_mem_iff (apply_mem_sup_geometric hσ)).2 hτ)
  obtain ⟨n, hn, e'⟩ := apply_rootOfUnity σ j
  refine ⟨n * m, Kummer.norm_mul_sub_le hn hm, ?_⟩
  rw [zpow_mul, ← e', ← map_zpow₀, ← map_mul, ← e]
  simp

end IsKummer

end MainClauses.AnabelianReciprocity.PadicSection.Forms
