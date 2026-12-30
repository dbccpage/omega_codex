import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.CosetConvolution
import Gln.AnabelianGeometry.Foundations.TraceFormula.HeckeRelations.WeightedSumLemmas
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.MobiusSum
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open Cv.WhittakerUnfolding Finset.HasAntidiagonal
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}

def ColengthIndicator (V : P ka K) (t : Kˣ) (n : ℕ) (c : GL (Fin k) K) : Om := if Lo.Len V.1 t c n then 1 else 0
def SignedHeckeWeight (V : P ka K) (t : Kˣ) (n : ℕ) (c : GL (Fin k) K) : Om :=
  if Lo.Len V.1 t c n ∧ Lo.Int V.1 (Lo.pw t 1 * c⁻¹) then (-1) ^ n * (Nat.card (Lo.κ V.1) : Om) ^ n.choose 2 else 0
def HeckeWeightOfPosIndex (V : P ka K) (n : ℕ) (c : GL (Fin k) K) : Om := if n = 0 then 0 else fj V n c

variable {V : P ka K} {t : Kˣ} {c d m : GL (Fin k) K} {i j n : ℕ}

theorem colength_mul₂ (a : Lo.Len V.1 t c i) (b : Lo.Len V.1 t d j) : Lo.Len V.1 t (c * d) (i + j) :=
  ⟨isIntegralAtPlace_mul a.1 b.1, by rw [Units.val_mul, det_mul, map_mul, a.2, b.2, pow_add]⟩

theorem colength_zero_iff_mem_maximalCompact : Lo.Len V.1 t c 0 ↔ c ∈ Kx k V := by
  refine ⟨fun h => ?_, fun h => ⟨(mem_Kg_iff_integral_and_inv_integral.1 h).1, by simpa using valuation_det_eq_one_of_mem_Kg h⟩⟩
  let M : Matrix (Fin k) (Fin k) V.1 := fun a b => ⟨_, h.1 a b⟩
  have : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).2 ((V.1.valuation_eq_one_iff _).2
    ((congrArg V.1.valuation (V.1.subtype.map_det M)).trans (h.2.trans (pow_zero _))))
  exact ⟨this.unit, Units.ext rfl⟩

theorem colengthIndicator_biinvariant (y h : GL (Fin k) K) (hh : h ∈ Kx k V) :
    (ColengthIndicator V t n (h * y) : Om) = ColengthIndicator V t n y ∧ (ColengthIndicator V t n (y * h) : Om) = ColengthIndicator V t n y := by
  have a := (colength_zero_iff_mem_maximalCompact (t := t)).2 hh
  have b := (colength_zero_iff_mem_maximalCompact (t := t)).2 (inv_mem hh)
  refine ⟨if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl, if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl⟩
  · simpa using colength_mul₂ b e
  · simpa using colength_mul₂ a e
  · simpa using colength_mul₂ e b
  · simpa using colength_mul₂ e a

theorem positiveHeckeWeight_biinvariant (y h : GL (Fin k) K) (hh : h ∈ Kx k V) :
    (HeckeWeightOfPosIndex V n (h * y) : Om) = HeckeWeightOfPosIndex V n y ∧ (HeckeWeightOfPosIndex V n (y * h) : Om) = HeckeWeightOfPosIndex V n y := by
  have h3 := fj_biinvariant (Om := Om) (j := n) (c := y) hh (one_mem _)
  have h4 := fj_biinvariant (Om := Om) (j := n) (c := y) (one_mem _) hh
  rw [mul_one] at h3
  rw [one_mul] at h4
  simp only [HeckeWeightOfPosIndex, h3, h4, and_self]

theorem colength_of_weight_mul_indicator_ne_zero (h : (SignedHeckeWeight V t i c * ColengthIndicator V t j (c⁻¹ * m) : Om) ≠ 0) :
    (Lo.Len V.1 t c i ∧ Lo.Int V.1 (Lo.pw t 1 * c⁻¹)) ∧ Lo.Len V.1 t (c⁻¹ * m) j ∧ Lo.Len V.1 t m (i + j) := by
  have a : Lo.Len V.1 t c i ∧ Lo.Int V.1 (Lo.pw t 1 * c⁻¹) := by by_contra e; exact left_ne_zero_of_mul h (if_neg e)
  have b : Lo.Len V.1 t (c⁻¹ * m) j := by by_contra e; exact right_ne_zero_of_mul h (if_neg e)
  exact ⟨a, b, by simpa using colength_mul₂ a.1 b⟩

variable (ht : B.IsUnif V (t : K))
include ht

theorem len_of_positiveHeckeWeight_ne_zero (h : (HeckeWeightOfPosIndex V n c : Om) ≠ 0) : Lo.Len V.1 t c n := by
  have : (fp V n c : Om) ≠ 0 := fun e => h (by simp [HeckeWeightOfPosIndex, fj, e])
  obtain ⟨M, a, b⟩ := exists_integral_matrix_of_fp_ne_zero this
  exact ⟨fun x y => a ▸ (M x y).2, by simpa using b t ht⟩

theorem len_unique_at_place (a : Lo.Len V.1 t c i) (b : Lo.Len V.1 t c j) : i = j :=
  pow_right_injective₀ (valuation_unif_pos₃ ht) ht.1.ne (a.2.symm.trans b.2)

variable (hF : B.IsFunField ka K)
include hF

theorem colength_length_quotient_columnLattice (h : IsIntegralMatrixAtPlace V c) :
    Lo.Len V.1 t c (Module.length V.1 (ColumnLattice V (1 : GL (Fin k) K) ⧸ (ColumnLattice V c).submoduleOf (ColumnLattice V 1))).toNat := by
  obtain ⟨r, hr⟩ := IdeleDivisorExistence.ord_ex hF V _ (Matrix.isUnits_det_units c).ne_zero
  refine ⟨h, ?_⟩
  rw [← zpow_natCast, length_columnLattice_quotient_eq hF ht (by simpa using h) r (by simpa using hr t ht), hr t ht]

theorem sum_weight_mul_indicator_eq_mobius_mul_length (hm : Lo.Len V.1 t m n) (φ : (Fin k → K) ≃+ (Fin k → K)) (hφ : ∀ v, φ v = m.val *ᵥ v) (L L' : Lo.Lat V.1 φ)
    (hL : L.1 = ColumnLattice V 1) (hL' : L'.1 = ColumnLattice V c) :
    ∑ p ∈ antidiagonal n, p.1 • (SignedHeckeWeight V t p.1 c * ColengthIndicator V t p.2 (c⁻¹ * m) : Om) =
      (Lo.mu V.1 t φ L' L * (Module.length V.1 (L.1 ⧸ L'.1.submoduleOf L.1)).toNat : ℤ) := by
  obtain ⟨L, h1⟩ := L
  obtain ⟨L', h2⟩ := L'
  obtain rfl : L = _ := hL
  obtain rfl : L' = _ := hL'
  have e1 : ∀ v : Fin k → K, (t : K) • v = (Lo.pw t (1 : Fin k → ℤ)).val *ᵥ v := fun v => by
    ext i; simp [uniformizerDiagonal_val₃, mulVec_diagonal]
  have e : (ColumnLattice V c ≤ ColumnLattice V 1 ∧ ∀ x ∈ ColumnLattice V (1 : GL (Fin k) K), φ x ∈ ColumnLattice V c ∧ (t : K) • x ∈ ColumnLattice V c) ↔
      IsIntegralMatrixAtPlace V c ∧ IsIntegralMatrixAtPlace V (c⁻¹ * m) ∧ Lo.Int V.1 (Lo.pw t 1 * c⁻¹) := by
    simp only [hφ, e1, imp_and, forall_and, mulVec_mem_columnLattice_iff_isIntegralAtPlace, columnLattice_le_iff_isIntegralAtPlace, inv_one, one_mul, mul_one]
    rw [show Lo.pw t 1 * c⁻¹ = _ from pw_const_mul_eq_mul_pw_const 1 _]; rfl
  unfold Lo.mu
  split_ifs with h
  · obtain ⟨a, b, d⟩ := e.1 h
    have a := colength_length_quotient_columnLattice ht hF a
    have b := colength_length_quotient_columnLattice ht hF b
    dsimp only
    generalize ENat.toNat _ = j at b
    generalize ENat.toNat _ = i at a ⊢
    have s := len_unique_at_place ht (by simpa using colength_mul₂ a b) hm
    rw [Finset.sum_eq_single_of_mem (i, j) (mem_antidiagonal.2 s), SignedHeckeWeight, ColengthIndicator, if_pos ⟨a, d⟩, if_pos b]
    · simp [mul_comm]
    · intro p _ hp
      by_contra e
      have := colength_of_weight_mul_indicator_ne_zero (right_ne_zero_of_smul e)
      exact hp (Prod.ext (len_unique_at_place ht this.1.1 a) (len_unique_at_place ht this.2.1 b))
  · rw [Finset.sum_eq_zero, zero_mul, Int.cast_zero]
    intro p _
    by_contra e'
    have := colength_of_weight_mul_indicator_ne_zero (right_ne_zero_of_smul e')
    exact h (e.2 ⟨this.1.1.1, this.2.1.1, this.1.2⟩)

theorem positiveHeckeWeight_eq_neg_sum_antidiagonal [CharZero Om] (hQ : OrbitSumCombinatorics.SubspaceSumOverFiniteField) [Finite (Lo.κ V.1)] (hq : Nat.card (Lo.κ V.1) = Nat.card ka ^ V.deg)
    (hf : ∀ n, {c : GL (Fin k) K ⧸ Kx k V | Lo.Len V.1 t c.out n}.Finite) (n : ℕ) (m : GL (Fin k) K) : (HeckeWeightOfPosIndex V n m : Om) =
      -∑ p ∈ antidiagonal n, p.1 • ∑ᶠ c : GL (Fin k) K ⧸ Kx k V, SignedHeckeWeight V t p.1 c.out * ColengthIndicator V t p.2 (c.out⁻¹ * m) := by
  by_cases hm : ¬ Lo.Len V.1 t m n
  · rw [Finset.sum_eq_zero, neg_zero]
    · by_contra e; exact hm (len_of_positiveHeckeWeight_ne_zero ht e)
    · intro p hp
      rw [finsum_eq_zero_of_forall_eq_zero, smul_zero]
      intro c
      by_contra e; exact hm (mem_antidiagonal.1 hp ▸ (colength_of_weight_mul_indicator_ne_zero e).2.2)
  rw [not_not] at hm
  by_cases hn : n = 0
  · simp [hn, HeckeWeightOfPosIndex]
  let M : Matrix (Fin k) (Fin k) V.1 := fun a b => ⟨_, hm.1 a b⟩
  let φ := (Matrix.GeneralLinearGroup.toLin m).toLinearEquiv.toAddEquiv
  have hφ : ∀ v, φ v = m.val *ᵥ v := fun v => rfl
  let L : ∀ c, IsIntegralMatrixAtPlace V (c⁻¹ * m * c) → Lo.Lat V.1 φ := fun c h => ⟨ColumnLattice V c, columnLattice_fg, span_columnLattice_eq_top, mulVec_mem_columnLattice_iff_isIntegralAtPlace.2 h⟩
  have := moebius_sum_lattices_eq_prod hQ hF t ht φ (L 1 (by rw [inv_one, one_mul, mul_one]; exact hm.1)) 1 m rfl M rfl
    (hm.2 ▸ pow_lt_one₀ zero_le ht.1 hn) fun N => ⟨fun h v hv => ?_, fun h v hv => h ?_⟩
  rotate_left
  · obtain ⟨v, rfl⟩ := φ.surjective v
    rw [one_mul, ← mul_one m] at hv
    exact h _ (mulVec_mem_columnLattice_mul_iff.1 hv)
  · have := (mulVec_mem_columnLattice_mul_iff (h := m)).2 hv
    rw [mul_one] at this
    rw [one_mul]; exact this
  have h2 := congrArg (Int.castRingHom Om) this
  rw [map_neg, show Int.castRingHom Om _ = _ from (Int.castAddHom Om).map_finsum_of_injective Int.cast_injective _] at h2
  rw [HeckeWeightOfPosIndex, if_neg hn, fj, if_pos (by positivity), fp_eq_prod_of_residue_rank M rfl fun s hs => by rw [hm.2, unif_eq ht hs, zpow_natCast]]
  refine Eq.trans (Eq.trans ?_ h2.symm) (congrArg _ ?_)
  · simp [hq, pow_mul]
  have : ∀ L' : Lo.Lat V.1 φ, ∃ c : GL (Fin k) K ⧸ Kx k V, L'.1 = ColumnLattice V c.out := fun L' => by
    obtain ⟨g, e⟩ := exists_eq_columnLattice_of_fg_of_span_eq_top hF L'.1 L'.2.1 L'.2.2.1
    exact ⟨g, e.trans (columnLattice_eq_of_inv_mul_mem (QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm))⟩
  choose e he using this
  have h1 : Function.Injective e := fun a b h => Subtype.ext (by rw [he, he, h])
  simp only [nsmul_eq_mul, mul_finsum]
  rw [← finsum_sum_comm,
    ← finsum_mem_univ (α := GL (Fin k) K ⧸ Kx k V), finsum_mem_inter_support_eq _ _ (Set.range e), finsum_mem_range h1]
  · refine finsum_congr fun L' => Eq.symm ?_
    simp only [← nsmul_eq_mul]
    exact sum_weight_mul_indicator_eq_mobius_mul_length ht hF hm φ hφ _ L' rfl (he L')
  · ext c
    refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨trivial, h.2⟩⟩
    obtain ⟨p, -, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.2
    have h := colength_of_weight_mul_indicator_ne_zero (right_ne_zero_of_mul h)
    have h3 := he (L c.out (isIntegralAtPlace_mul h.2.1.1 h.1.1.1))
    refine ⟨_, Eq.symm ((c.out_eq.symm.trans (QuotientGroup.eq.2 (mem_kx_iff_isIntegralAtPlace.2 ⟨columnLattice_le_iff_isIntegralAtPlace.1 h3.ge, ?_⟩))).trans (Quotient.out_eq _))⟩
    simpa using columnLattice_le_iff_isIntegralAtPlace.1 h3.le
  · exact fun p _ => (hf p.1).subset fun c hc => (colength_of_weight_mul_indicator_ne_zero (right_ne_zero_of_mul hc)).1.1
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
