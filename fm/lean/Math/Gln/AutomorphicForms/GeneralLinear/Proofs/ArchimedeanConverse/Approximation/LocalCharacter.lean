import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FactorisableVectors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LocalCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.ArchimedeanConverse GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

def eQ : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ)) (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom (by
    intro q hq
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hq
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨j, by simp⟩)

theorem eQ_inj : Function.Injective eQ := by
  rw [injective_iff_map_eq_zero]
  intro a
  induction a using QuotientAddGroup.induction_on with
  | H q =>
    intro h
    have h' : (((q : ℚ) : ℝ) : AddCircle (1 : ℝ)) = 0 := h
    rw [QuotientAddGroup.eq_zero_iff] at h' ⊢
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 h'
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨j, ?_⟩
    have : ((j : ℚ) : ℝ) = (q : ℝ) := by simpa using hj
    simpa using Rat.cast_injective this

theorem sep {Q : Type} [CommGroup Q] {y : Q} (hy : y ≠ 1) : ∃ θ : Q →* ℂˣ, (∀ x, ‖(θ x : ℂ)‖ = 1) ∧ θ y ≠ 1 := by
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero (A := Additive Q) (a := Additive.ofMul y) (fun h => hy h)
  let θ : Q →* ℂˣ :=
    { toFun := fun x => Circle.toUnits (AddCircle.toCircle (eQ (c (Additive.ofMul x))))
      map_one' := by rw [ofMul_one, map_zero, map_zero, AddCircle.toCircle_zero, map_one]
      map_mul' := fun x z => by rw [ofMul_mul, map_add, map_add, AddCircle.toCircle_add, map_mul] }
  refine ⟨θ, fun x => Circle.norm_coe _, fun h => hc ?_⟩
  have h1 : AddCircle.toCircle (eQ (c (Additive.ofMul y))) = 1 := by
    have : Circle.toUnits (AddCircle.toCircle (eQ (c (Additive.ofMul y)))) = Circle.toUnits 1 := by rw [map_one]; exact h
    exact Circle.ext (congrArg Units.val this)
  rw [← AddCircle.toCircle_zero] at h1
  have h2 := AddCircle.injective_toCircle one_ne_zero h1
  rw [← map_zero eQ] at h2
  exact eQ_inj h2

section
variable {K : Type} [NormedField K]

theorem n1 (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) {x : K} (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  refine le_antisymm ?_ ?_
  · have := hu (x - 1) 1
    rw [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  · have := hu x (1 - x)
    rw [add_sub_cancel, norm_one, norm_sub_rev 1 x] at this
    rcases le_max_iff.1 this with h' | h'
    · exact h'
    · linarith

def UnitsNearOne₂ (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (e : ℝ) (h0 : 0 ≤ e) (h1 : e < 1) : Subgroup Kˣ where
  carrier := {x | ‖x.val - 1‖ ≤ e}
  one_mem' := by simpa using h0
  mul_mem' := fun {x y} hx hy => by
    have hx' : ‖x.val - 1‖ ≤ e := hx
    have hy' : ‖y.val - 1‖ ≤ e := hy
    show ‖(x * y).val - 1‖ ≤ e
    have e1 : (x * y).val - 1 = (x.val - 1) * y.val + (y.val - 1) := by rw [Units.val_mul]; ring
    rw [e1]
    refine (hu _ _).trans (max_le ?_ hy')
    rw [norm_mul, n1 hu (hy'.trans_lt h1), mul_one]; exact hx'
  inv_mem' := fun {x} hx => by
    have hx' : ‖x.val - 1‖ ≤ e := hx
    show ‖(x⁻¹).val - 1‖ ≤ e
    have e1 : (x⁻¹).val - 1 = (1 - x.val) * (x⁻¹).val := by rw [sub_mul, one_mul, Units.mul_inv]
    have e2 : ‖(x⁻¹).val‖ = 1 := by rw [Units.val_inv_eq_inv_val, norm_inv, n1 hu (hx'.trans_lt h1), inv_one]
    rw [e1, norm_mul, e2, mul_one, norm_sub_rev]; exact hx'

theorem pure [CharZero K] (hu : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖) (hs : ∀ δ : ℝ, 0 < δ → ∃ s : K, s ≠ 0 ∧ ‖s‖ < δ) (ε : ℝ) (m : ℕ) (hε : 0 < ε) :
    ∃ θ : Kˣ →* ℂˣ, (∀ x, ‖(θ x : ℂ)‖ = 1) ∧ (∃ ε' : ℝ, 0 < ε' ∧ ∀ x : Kˣ, ‖x.val - 1‖ ≤ ε' → θ x = 1) ∧
      ∀ i, 0 < i → i ≤ m → ∃ x : Kˣ, ‖x.val - 1‖ ≤ ε ∧ θ x ^ i ≠ 1 := by
  set N := m.factorial with hN
  have N0 : (N : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
  let f : K → K := fun x => ∑ i ∈ Finset.range N, x ^ i
  have fc : Continuous f := continuous_finsetSum _ fun i _ => continuous_pow i
  have f1 : f 1 ≠ 0 := by simpa [f] using N0
  have hop : {x | f x ≠ 0} ∈ 𝓝 (1 : K) := (isOpen_ne.preimage fc).mem_nhds f1
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hop
  obtain ⟨s, s0, sl⟩ := hs (min δ (min ε 1)) (lt_min hδ (lt_min hε one_pos))
  have s1 : ‖s‖ < δ := sl.trans_le (min_le_left _ _)
  have s2 : ‖s‖ < ε := sl.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have s3 : ‖s‖ < 1 := sl.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have x0 : (1 + s : K) ≠ 0 := fun h => by
    have : ‖(1 + s : K)‖ = 1 := n1 hu (by simpa using s3)
    rw [h, norm_zero] at this; exact zero_ne_one this
  let x := Units.mk0 (1 + s) x0
  have xv : x.val - 1 = s := by simp [x]
  have fx : f x.val ≠ 0 := hb (by rw [Metric.mem_ball, dist_eq_norm, xv]; exact s1)
  have yv : ((x ^ N : Kˣ) : K) - 1 ≠ 0 := by
    rw [Units.val_pow_eq_pow_val, ← mul_geom_sum, xv]; exact mul_ne_zero s0 fx
  have yp := norm_pos_iff.2 yv
  set e := min (‖((x ^ N : Kˣ) : K) - 1‖ / 2) (1 / 2) with he
  have e0 : 0 < e := lt_min (by linarith) (by norm_num)
  have e1 : e < 1 := (min_le_right _ _).trans_lt (by norm_num)
  let U := UnitsNearOne₂ hu e e0.le e1
  have hy : (QuotientGroup.mk (x ^ N) : Kˣ ⧸ U) ≠ 1 := fun h => by
    have h' : ‖((x ^ N : Kˣ) : K) - 1‖ ≤ e := (QuotientGroup.eq_one_iff _).1 h
    have := h'.trans (min_le_left _ _)
    linarith
  obtain ⟨θ, t1, t2⟩ := sep hy
  refine ⟨θ.comp (QuotientGroup.mk' U), fun z => t1 _, ⟨e, e0, fun z hz => ?_⟩, fun i i0 im => ⟨x, by rw [xv]; exact s2.le, fun h => t2 ?_⟩⟩
  · have : (QuotientGroup.mk' U z) = 1 := (QuotientGroup.eq_one_iff _).2 hz
    rw [MonoidHom.comp_apply, this, map_one]
  · obtain ⟨d, hd⟩ := Nat.dvd_factorial i0 im
    have h' : θ (QuotientGroup.mk x) ^ i = 1 := h
    rw [QuotientGroup.mk_pow, map_pow, hN, hd, pow_mul, h', one_pow]

end

theorem main : AdelicAnalysis.St_bas → ExistsCharacterWithNontrivialPowers := by
  intro hb k _ _ u ε m hε
  haveI : CharZero (u.adicCompletion k) := charZero_of_injective_algebraMap (algebraMap k (u.adicCompletion k)).injective
  obtain ⟨π, hπ⟩ := u.valuation_exists_uniformizer k
  have hπ' : Valued.v (algebraMap k (u.adicCompletion k) π) = WithZero.exp (-1 : ℤ) := by
    rw [← hπ]; exact u.valuedAdicCompletion_eq_valuation' π
  set ϖ := algebraMap k (u.adicCompletion k) π with hϖ
  have hne : ϖ ≠ 0 := by
    intro h; rw [h, map_zero] at hπ'; exact WithZero.exp_ne_zero hπ'.symm
  have hlt : ‖ϖ‖ < 1 := by
    by_contra h
    have h1 : ‖(1 : u.adicCompletion k)‖ ≤ ‖ϖ‖ := by rw [norm_one]; exact not_lt.1 h
    have h2 := ((((hb k).nrm u 1).2.2 ϖ).1).1 h1
    rw [map_one, hπ', ← WithZero.exp_zero, WithZero.exp_le_exp] at h2
    omega
  refine pure (fun x y => (((hb k).nrm u x).2.2 y).2) (fun δ hδ => ?_) ε m hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hδ hlt
  exact ⟨ϖ ^ j, pow_ne_zero _ hne, by rw [norm_pow]; exact hj⟩

end GeneralLinearForms.Proofs₂.LocalCharacter
