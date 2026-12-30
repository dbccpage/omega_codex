import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.FrobeniusInvariants
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.PeriodRings.PartialExponential
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Weights
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SpecialFibre
open PadicHodge Filter Topology
open scoped TensorProduct

noncomputable section
namespace ArtinAllFieldsProofs.CoefficientFieldUniformity
variable {p : ℕ} [hp : Fact p.Prime]

variable (p) in
abbrev UnramifiedQuadraticField : ArtinSoluble.L.PField p := IntermediateField.adjoin ℚ_[p] {x : PadicAlgCl p | x ^ (p ^ 2 - 1) = 1}

theorem res_ex : ∃ (O : ValuationSubring (Qp p)) (k : Type) (_ : Field k) (_ : CharP k p) (r : O →+* k),
    (∀ x : Qp p, ‖x‖ ≤ 1 → ∃ y : O, y = x) ∧ ∀ x y : O, r x = r y ↔ ‖x.1 - y‖ < 1 := by
  refine ⟨(NormedField.valuation (K := Qp p)).valuationSubring, _, inferInstance, ?_, IsLocalRing.residue _,
    fun x h => ⟨⟨x, h⟩, rfl⟩, fun x y => Ideal.Quotient.eq.trans (Valuation.mem_maximalIdeal_iff (Qp p) _)⟩
  refine (CharP.charP_iff_prime_eq_zero hp.out).2 ?_
  rw [← map_natCast (IsLocalRing.residue _), IsLocalRing.residue_eq_zero_iff]
  refine (Valuation.mem_maximalIdeal_iff (Qp p) _).2 ?_
  change ‖((p : ℕ) : Qp p)‖ < 1
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p))]
  exact (PadicAlgCl.norm_extends p _).trans_lt Padic.norm_p_lt_one

theorem near_int {q : ℚ_[p]} (h : ‖q‖ ≤ 1) : ∃ n : ℕ, ‖algebraMap ℚ_[p] (Qp p) q - n‖ < 1 := by
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range (⟨q, h⟩ : ℤ_[p])
  refine ⟨n, ?_⟩
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), ← map_sub]
  exact (PadicAlgCl.norm_extends p _).trans_lt (PadicInt.mem_nonunits.1 hn)

theorem two_le_p : 2 ≤ p := hp.out.two_le

theorem n_pos : 0 < p ^ 2 - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow two_ne_zero hp.out.one_lt)

theorem root_norm {x : Qp p} {n : ℕ} (h0 : n ≠ 0) (h : x ^ n = 1) : ‖x‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) h0).1 (by rw [← norm_pow, h, norm_one])

theorem root_sep {x y : Qp p} (hx : x ^ (p ^ 2 - 1) = 1) (hy : y ^ (p ^ 2 - 1) = 1) (h : ‖x - y‖ < 1) : x = y := by
  by_contra e
  obtain ⟨O, k, _, _, r, m, eq⟩ := res_ex (p := p)
  have ny := root_norm n_pos.ne' hy
  have y0 : y ≠ 0 := fun z => by simp [z] at ny
  obtain ⟨w, hw⟩ := m (x / y) (by rw [norm_div, root_norm n_pos.ne' hx, ny, div_one])
  have w1 : w.1 ^ (p ^ 2 - 1) = 1 := by rw [hw, div_pow, hx, hy, div_one]
  have wne : w.1 ≠ 1 := fun z => e ((div_eq_one_iff_eq y0).1 (hw ▸ z))
  have r1 : r w = 1 := by
    rw [← map_one r]
    refine (eq w 1).2 ?_
    show ‖w.1 - 1‖ < 1
    rw [hw, div_sub_one y0, norm_div, ny, div_one]
    exact h
  have s : ∑ i ∈ Finset.range (p ^ 2 - 1), w.1 ^ i = 0 := by
    have := mul_geom_sum w.1 (p ^ 2 - 1)
    rw [w1, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 wne)
  have s' : ∑ i ∈ Finset.range (p ^ 2 - 1), w ^ i = 0 := Subtype.ext (by simpa using s)
  have t := congrArg r s'
  simp only [map_sum, map_pow, r1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, map_zero] at t
  rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.out.pos), Nat.cast_pow, CharP.cast_eq_zero, zero_pow two_ne_zero] at t
  simp at t

theorem prim_ex : ∃ ζ : Qp p, IsPrimitiveRoot ζ (p ^ 2 - 1) := by
  have : NeZero (p ^ 2 - 1) := ⟨n_pos.ne'⟩
  have : NeZero ((p ^ 2 - 1 : ℕ) : Qp p) := ⟨Nat.cast_ne_zero.2 n_pos.ne'⟩
  exact HasEnoughRootsOfUnity.exists_primitiveRoot _ _

section
variable {ζ : Qp p} (hz : IsPrimitiveRoot ζ (p ^ 2 - 1))
include hz

theorem pow_p_ne : ζ ^ p ≠ ζ := fun h => by
  have h1 : ζ ^ (p - 1) * ζ = 1 * ζ := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos, h, one_mul]
  have h3 : p ^ 2 - 1 ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.out.one_lt)
    (hz.dvd_of_pow_eq_one _ (mul_right_cancel₀ (hz.ne_zero n_pos.ne') h1))
  have h2 : p < p ^ 2 := by nlinarith [two_le_p (p := p)]
  have h4 := Nat.sub_add_cancel (Nat.one_le_pow 2 p hp.out.pos)
  have h5 := Nat.sub_add_cancel hp.out.one_le
  linarith

theorem pow_p2 : (ζ ^ p) ^ p = ζ := by
  rw [← pow_mul, ← sq, show p ^ 2 = (p ^ 2 - 1) + 1 from (Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos)).symm,
    pow_add, hz.pow_eq_one, one_mul, pow_one]

theorem pow_root (i : ℕ) : (ζ ^ i) ^ (p ^ 2 - 1) = 1 := by rw [← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]

theorem gal_root (g : Γ p) : g ζ = ζ ∨ g ζ = ζ ^ p := by
  obtain ⟨O, k, _, _, r, m, eq⟩ := res_ex (p := p)
  have : Fact p.Prime := hp
  obtain ⟨a, rfl⟩ := m ζ (root_norm n_pos.ne' hz.pow_eq_one).le
  have hb1 : (g a.1) ^ (p ^ 2 - 1) = 1 := by rw [← map_pow, hz.pow_eq_one, map_one]
  obtain ⟨b, hb⟩ := m (g a.1) (root_norm n_pos.ne' hb1).le
  have fa : (r a ^ p) ^ p = r a := by rw [← map_pow, ← map_pow]; exact congrArg r (Subtype.ext (pow_p2 hz))
  have int : ∀ z : k, z ^ p = z → ∃ n : ℤ, (n : k) = z := fun z h =>
    (mem_bot_iff_intCast p _).1 ((Subfield.mem_bot_iff_pow_eq_self k p).2 h)
  obtain ⟨n, hn⟩ := int (r a + r a ^ p) (by rw [add_pow_char, fa, add_comm])
  obtain ⟨l, hl⟩ := int (r a * r a ^ p) (by rw [mul_pow, fa, mul_comm])
  have tr : ∀ (z z' : O) (n : ℤ), z'.1 = g z.1 → (n : k) = r z → (n : k) = r z' := by
    intro z z' n h e
    rw [← map_intCast r, eq] at e ⊢
    rw [h, show ((n : O) : Qp p) - g z.1 = g (((n : O) : Qp p) - z.1) by simp, norm_gal]
    exact e
  have h1 : (n : k) = r b + r b ^ p := by
    rw [← map_pow r, ← map_add r]
    exact tr (a + a ^ p) (b + b ^ p) n (by simp [hb]) (by rw [hn, map_add, map_pow])
  have h2 : (l : k) = r b * r b ^ p := by
    rw [← map_pow r, ← map_mul r]
    exact tr (a * a ^ p) (b * b ^ p) l (by simp [hb]) (by rw [hl, map_mul, map_pow])
  have : (r b - r a) * (r b - r a ^ p) = 0 := by linear_combination r b * hn - r b * h1 - hl + h2
  rw [← hb]
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (root_sep (hb.symm ▸ hb1) hz.pow_eq_one ((eq _ _).1 (sub_eq_zero.1 h)))
  · refine .inr (root_sep (hb.symm ▸ hb1) (pow_root hz p) ?_)
    have := (eq b (a ^ p)).1 (by rw [map_pow]; exact sub_eq_zero.1 h)
    simpa using this

omit hz in
theorem fixed_bot {x : Qp p} (h : ∀ g : Γ p, g x = x) : x ∈ (algebraMap ℚ_[p] (Qp p)).range :=
  IntermediateField.mem_bot.1 ((InfiniteGalois.mem_bot_iff_fixed x).2 h)

theorem quad : ∃ s q : ℚ_[p], ζ ^ 2 = algebraMap _ (Qp p) s * ζ - algebraMap _ (Qp p) q := by
  have perm : ∀ g : Γ p, (g ζ = ζ ∧ g (ζ ^ p) = ζ ^ p) ∨ (g ζ = ζ ^ p ∧ g (ζ ^ p) = ζ) := fun g =>
    (gal_root hz g).imp (fun h => ⟨h, by rw [map_pow, h]⟩) (fun h => ⟨h, by rw [map_pow, h, pow_p2 hz]⟩)
  obtain ⟨s, hs⟩ := fixed_bot (x := ζ + ζ ^ p) fun g => by
    rw [map_add]; obtain ⟨a, b⟩ | ⟨a, b⟩ := perm g <;> rw [a, b]; rw [add_comm]
  obtain ⟨q, hq⟩ := fixed_bot (x := ζ * ζ ^ p) fun g => by
    rw [map_mul]; obtain ⟨a, b⟩ | ⟨a, b⟩ := perm g <;> rw [a, b]; rw [mul_comm]
  exact ⟨s, q, by rw [hs, hq]; ring⟩

theorem unramifiedQuadraticField_le_adjoin : UnramifiedQuadraticField p ≤ IntermediateField.adjoin ℚ_[p] {ζ} := by
  refine IntermediateField.adjoin_le_iff.2 fun x hx => ?_
  have : NeZero (p ^ 2 - 1) := ⟨n_pos.ne'⟩
  obtain ⟨i, -, rfl⟩ := hz.eq_pow_of_pow_eq_one (show x ^ (p ^ 2 - 1) = 1 from hx)
  exact pow_mem (IntermediateField.mem_adjoin_simple_self _ ζ) i

theorem coords {x : Qp p} (h : x ∈ UnramifiedQuadraticField p) :
    ∃ u v : ℚ_[p], x = algebraMap _ (Qp p) u + algebraMap _ (Qp p) v * ζ := by
  obtain ⟨s, q, e⟩ := quad hz
  have h' : x ∈ (IntermediateField.adjoin ℚ_[p] {ζ}).toSubalgebra := unramifiedQuadraticField_le_adjoin hz h
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic ζ)] at h'
  clear h
  induction h' using Algebra.adjoin_induction with
  | mem y hy => exact ⟨0, 1, by simp [Set.mem_singleton_iff.1 hy]⟩
  | algebraMap r => exact ⟨r, 0, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨u, v, rfl⟩ := ha; obtain ⟨u', v', rfl⟩ := hb
    exact ⟨u + u', v + v', by simp only [map_add]; ring⟩
  | mul a b _ _ ha hb =>
    obtain ⟨u, v, rfl⟩ := ha; obtain ⟨u', v', rfl⟩ := hb
    exact ⟨u * u' - v * v' * q, u * v' + v * u' + v * v' * s, by
      simp only [map_add, map_sub, map_mul]; linear_combination algebraMap _ (Qp p) v * algebraMap _ _ v' * e⟩

theorem coord_norm (u v : ℚ_[p]) :
    ‖v‖ ≤ ‖algebraMap _ (Qp p) u + algebraMap _ (Qp p) v * ζ‖ ∧
    ‖u‖ ≤ ‖algebraMap _ (Qp p) u + algebraMap _ (Qp p) v * ζ‖ := by
  have nζ := root_norm n_pos.ne' hz.pow_eq_one
  have key : ‖v‖ ≤ ‖algebraMap _ (Qp p) u + algebraMap _ (Qp p) v * ζ‖ := not_lt.1 fun lt => by
    have v0 : v ≠ 0 := fun z => by simp [z] at lt; exact (norm_nonneg _).not_gt lt
    have d : ‖algebraMap _ (Qp p) (u / v) + ζ‖ < 1 := by
      have v0' : algebraMap _ (Qp p) v ≠ 0 := (map_ne_zero _).2 v0
      rw [show algebraMap _ (Qp p) (u / v) + ζ = (algebraMap _ (Qp p) u + algebraMap _ (Qp p) v * ζ) / algebraMap _ (Qp p) v by
        rw [map_div₀]; field_simp, norm_div, norm_algebraMap', div_lt_one (norm_pos_iff.2 v0)]
      exact lt
    have q1 : ‖-(u / v)‖ ≤ 1 := by
      rw [← norm_algebraMap' (Qp p) (-(u / v)), map_neg, show -algebraMap _ (Qp p) (u / v) = ζ + -(algebraMap _ (Qp p) (u / v) + ζ) by ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nζ.le (by rw [norm_neg]; exact d.le))
    obtain ⟨n, hn⟩ := near_int q1
    have c : ‖ζ - n‖ < 1 := by
      rw [show ζ - (n : Qp p) = (algebraMap _ (Qp p) (u / v) + ζ) + (algebraMap _ (Qp p) (-(u / v)) - n) by rw [map_neg]; ring]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt d hn)
    obtain ⟨O, k, _, _, r, m, eq⟩ := res_ex (p := p)
    obtain ⟨a, rfl⟩ := m ζ nζ.le
    have : Fact p.Prime := hp
    have ra : r a = n := by rw [← map_natCast r]; exact (eq a n).2 (by simpa using c)
    refine pow_p_ne hz (root_sep (pow_root hz p) hz.pow_eq_one ?_)
    have := (eq (a ^ p) a).1 (by rw [map_pow, ra, ← frobenius_def, map_natCast])
    simpa using this
  refine ⟨key, ?_⟩
  have m1 := IsUltrametricDist.norm_add_le_max (algebraMap _ (Qp p) u + algebraMap _ (Qp p) v * ζ) (-(algebraMap _ (Qp p) v * ζ))
  rw [add_neg_cancel_right, norm_algebraMap', norm_neg, norm_mul, norm_algebraMap', nζ, mul_one] at m1
  exact m1.trans (max_le le_rfl key)

end

theorem finiteDimensional_unramifiedQuadraticField : FiniteDimensional ℚ_[p] (UnramifiedQuadraticField p) := by
  obtain ⟨ζ, hz⟩ := prim_ex (p := p)
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (x := ζ) (Algebra.IsIntegral.isIntegral ζ)
  exact Module.Finite.of_injective (IntermediateField.inclusion (unramifiedQuadraticField_le_adjoin hz)).toLinearMap
    (IntermediateField.inclusion_injective (unramifiedQuadraticField_le_adjoin hz))

variable (p) in
abbrev UnramifiedQuadraticFixingSubgroup : Subgroup (Γ p) := (UnramifiedQuadraticField p).fixingSubgroup

theorem isOpen_unramifiedQuadraticFixingSubgroup : IsOpen (UnramifiedQuadraticFixingSubgroup p : Set (Γ p)) := by
  have := finiteDimensional_unramifiedQuadraticField (p := p)
  exact IntermediateField.fixingSubgroup_isOpen _

theorem isCompact_unramifiedQuadraticFixingSubgroup : IsCompact (UnramifiedQuadraticFixingSubgroup p : Set (Γ p)) :=
  ((UnramifiedQuadraticFixingSubgroup p).isClosed_of_isOpen isOpen_unramifiedQuadraticFixingSubgroup).isCompact

theorem unramifiedQuadraticFixingSubgroup_apply_eq {g : Γ p} (hg : g ∈ UnramifiedQuadraticFixingSubgroup p) {x : Qp p} (hx : x ∈ UnramifiedQuadraticField p) : g x = x :=
  (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg x hx

theorem conj_mem_unramifiedQuadraticFixingSubgroup {g : Γ p} (hg : g ∈ UnramifiedQuadraticFixingSubgroup p) (s : Γ p) : s * g * s⁻¹ ∈ UnramifiedQuadraticFixingSubgroup p := by
  refine (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => ?_
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    have hs : s⁻¹ x ∈ UnramifiedQuadraticField p := IntermediateField.subset_adjoin _ _ (show (s⁻¹ x) ^ (p ^ 2 - 1) = 1 by
      rw [← map_pow, show x ^ (p ^ 2 - 1) = 1 from hx, map_one])
    change s (g (s⁻¹ x)) = x
    rw [unramifiedQuadraticFixingSubgroup_apply_eq hg hs]
    exact s.apply_symm_apply x
  | algebraMap a => exact AlgEquiv.commutes _ a
  | add x y _ _ a b => rw [map_add, a, b]
  | inv x _ a => rw [map_inv₀, a]
  | mul x y _ _ a b => rw [map_mul, a, b]

theorem inv_conj_mem_unramifiedQuadraticFixingSubgroup {g : Γ p} (hg : g ∈ UnramifiedQuadraticFixingSubgroup p) (s : Γ p) : s⁻¹ * g * s ∈ UnramifiedQuadraticFixingSubgroup p := by simpa using conj_mem_unramifiedQuadraticFixingSubgroup hg s⁻¹

theorem norm_pow_sub_one_lt_one_of_mem_unramifiedQuadratic {x : Qp p} (hx : x ∈ UnramifiedQuadraticField p) (h1 : ‖x‖ = 1) : ‖x ^ (p ^ 2 - 1) - 1‖ < 1 := by
  obtain ⟨ζ, hz⟩ := prim_ex (p := p)
  obtain ⟨u, v, e⟩ := coords hz hx
  obtain ⟨hv, hu⟩ := coord_norm hz u v
  rw [← e, h1] at hu hv
  obtain ⟨i, hi⟩ := near_int hu
  obtain ⟨j, hj⟩ := near_int hv
  obtain ⟨O, k, _, _, r, m, eq⟩ := res_ex (p := p)
  have : Fact p.Prime := hp
  obtain ⟨a, ha⟩ := m ζ (root_norm n_pos.ne' hz.pow_eq_one).le
  obtain ⟨U, hU⟩ := m (algebraMap _ (Qp p) u) (by rwa [norm_algebraMap'])
  obtain ⟨V, hV⟩ := m (algebraMap _ (Qp p) v) (by rwa [norm_algebraMap'])
  obtain ⟨X, hX⟩ := m x h1.le
  have rU : r U = i := by rw [← map_natCast r]; exact (eq U i).2 (by simpa [hU] using hi)
  have rV : r V = j := by rw [← map_natCast r]; exact (eq V j).2 (by simpa [hV] using hj)
  have eX : X = U + V * a := Subtype.ext (by simp [hX, hU, hV, ha, e])
  have fa : (r a ^ p) ^ p = r a := by
    rw [← map_pow, ← map_pow]; exact congrArg r (Subtype.ext (by simp [ha, pow_p2 hz]))
  have fX : r X ^ (p ^ 2) = r X := by
    rw [eX, map_add, map_mul, rU, rV, sq, pow_mul, add_pow_char, add_pow_char, mul_pow, mul_pow, fa]
    simp [← frobenius_def]
  have X0 : r X ≠ 0 := fun z => by
    rw [← map_zero r, eq] at z
    simp [hX, h1] at z
  have r1 : r (X ^ (p ^ 2 - 1)) = r 1 := by
    rw [map_pow, map_one]
    refine mul_right_cancel₀ X0 ?_
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), fX, one_mul]
  simpa [hX] using (eq _ _).1 r1

theorem p_dvd {q : ℚ_[p]} (hq : ‖q‖ < 1) : ∃ c : ℤ_[p], q = p * (c : ℚ_[p]) := by
  obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd (⟨q, hq.le⟩ : ℤ_[p])).1 hq
  exact ⟨c, by simpa using congrArg Subtype.val hc⟩

theorem exists_pow_eq_one_add_prime_mul {x : Qp p} (hx : x ∈ UnramifiedQuadraticField p) (h1 : ‖x‖ = 1) :
    ∃ y : Qp p, ‖y‖ ≤ 1 ∧ x ^ (p ^ 2 - 1) = 1 + p * y := by
  have small := norm_pow_sub_one_lt_one_of_mem_unramifiedQuadratic hx h1
  obtain ⟨ζ, hz⟩ := prim_ex (p := p)
  obtain ⟨u', v', e'⟩ := coords hz (x := x ^ (p ^ 2 - 1) - 1) (sub_mem (pow_mem hx _) (one_mem _))
  obtain ⟨hv', hu'⟩ := coord_norm hz u' v'
  rw [← e'] at hu' hv'
  obtain ⟨c, hc⟩ := p_dvd (hu'.trans_lt small)
  obtain ⟨d, hd⟩ := p_dvd (hv'.trans_lt small)
  refine ⟨algebraMap _ (Qp p) (c : ℚ_[p]) + algebraMap _ (Qp p) (d : ℚ_[p]) * ζ,
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [norm_algebraMap']; exact c.2
  · rw [norm_mul, norm_algebraMap', root_norm n_pos.ne' hz.pow_eq_one, mul_one]; exact d.2
  · rw [hc, hd, map_mul, map_mul, map_natCast] at e'
    linear_combination e'

theorem norm_pow_sub_one_le_of_mem_unramifiedQuadratic {x : Qp p} (hx : x ∈ UnramifiedQuadraticField p) (h1 : ‖x‖ = 1) {n m : ℕ} (hn : p ^ 2 - 1 ∣ n) (hm : p ^ m ∣ n) :
    ‖x ^ n - 1‖ ≤ ((p : ℝ) ^ (m + 1))⁻¹ := by
  have co : Nat.Coprime (p ^ 2 - 1) (p ^ m) := by
    refine Nat.Coprime.pow_right m ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun d => ?_).symm
    have h2 : p ∣ p ^ 2 := dvd_pow_self p two_ne_zero
    exact hp.out.not_dvd_one ((Nat.dvd_sub h2 d).trans (dvd_of_eq (Nat.sub_sub_self (Nat.one_le_pow _ _ hp.out.pos))))
  obtain ⟨l, rfl⟩ := co.mul_dvd_of_dvd_of_dvd hn hm
  obtain ⟨y, hy, e⟩ := exists_pow_eq_one_add_prime_mul hx h1
  let O := (NormedField.valuation (K := Qp p)).valuationSubring
  have leO : ∀ z : O, ‖(z : Qp p)‖ ≤ 1 := fun z => z.2
  have m' : ∀ z : Qp p, ‖z‖ ≤ 1 → ∃ w : O, w = z := fun z h => ⟨⟨z, h⟩, rfl⟩
  obtain ⟨Y, rfl⟩ := m' y hy
  obtain ⟨Z, hZ⟩ := m' (x ^ (p ^ 2 - 1)) (by rw [norm_pow, h1, one_pow])
  have hd : (p : O) ∣ Z - 1 := ⟨Y, Subtype.ext (by simp [hZ, e])⟩
  obtain ⟨c, hc⟩ := (dvd_sub_pow_of_dvd_sub hd m).trans (sub_dvd_pow_sub_pow _ _ l)
  have := congrArg Subtype.val hc
  simp at this
  rw [pow_mul, pow_mul, ← hZ, this, norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (leO c)).trans (le_of_eq ?_)
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)), norm_algebraMap', Padic.norm_p, inv_pow]

structure Good (χ : Γ p → (Qp p)ˣ) : Prop where
  ch : ArtinSoluble.P.IsChar (UnramifiedQuadraticFixingSubgroup p) χ
  val : ∀ g ∈ UnramifiedQuadraticFixingSubgroup p, (χ g : Qp p) ∈ UnramifiedQuadraticField p

namespace Good
variable {χ ν : Γ p → (Qp p)ˣ}

theorem of_rep (h : IsRepL (UnramifiedQuadraticFixingSubgroup p) (dgL fun _ : Fin 1 => χ)) (v : ∀ g ∈ UnramifiedQuadraticFixingSubgroup p, (χ g : Qp p) ∈ UnramifiedQuadraticField p) : Good χ := by
  refine ⟨⟨fun a ha b hb => Units.ext ?_, ?_⟩, v⟩
  · have := congrArg (fun M : GL (Fin 1) (Qp p) => M.val 0 0) (h.2.1 a ha b hb)
    simpa [dgL, Matrix.mul_apply] using this
  · refine ((continuous_apply_apply (0 : Fin 1) (0 : Fin 1)).comp_continuousOn h.2.2).congr fun g _ => ?_
    simp [dgL, Function.comp]

theorem eps : Good (epsL : Γ p → (Qp p)ˣ) := by
  refine ⟨ArtinSoluble.P.DeRhamPeriods₂.char_mono (ArtinSoluble.P.PadicPeriodWeights.isChar_eps (H := ⊤)) le_top, fun g _ => ?_⟩
  exact IntermediateField.algebraMap_mem _ _

theorem mul (a : Good χ) (b : Good ν) : Good fun g => χ g * ν g :=
  ⟨ArtinSoluble.P.DeRhamPeriods₂.char_mul a.ch b.ch, fun g hg => by simpa using mul_mem (a.val g hg) (b.val g hg)⟩

theorem inv (a : Good χ) : Good fun g => (χ g)⁻¹ :=
  ⟨ArtinSoluble.P.DeRhamPeriods₂.char_inv a.ch, fun g hg => by simpa using inv_mem (a.val g hg)⟩

theorem zpow (a : Good χ) (n : ℤ) : Good fun g => χ g ^ n :=
  ⟨ArtinSoluble.P.DeRhamPeriods₂.char_zpow a.ch n, fun g hg => by simpa using zpow_mem (a.val g hg) n⟩

theorem pow (a : Good χ) (n : ℕ) : Good fun g => χ g ^ n := by simpa using a.zpow n

theorem one : Good (fun _ : Γ p => (1 : (Qp p)ˣ)) := ⟨ArtinSoluble.P.DeRhamPeriods₂.char_triv, fun _ _ => by simp⟩

theorem conj (a : Good χ) (s : Γ p) : Good fun g => χ (s⁻¹ * g * s) := by
  refine ⟨⟨fun x hx y hy => ?_, a.ch.2.comp (by fun_prop) fun g hg => inv_conj_mem_unramifiedQuadraticFixingSubgroup hg s⟩, fun g hg => a.val _ (inv_conj_mem_unramifiedQuadraticFixingSubgroup hg s)⟩
  change χ (s⁻¹ * (x * y) * s) = _
  rw [show s⁻¹ * (x * y) * s = (s⁻¹ * x * s) * (s⁻¹ * y * s) by group, a.ch.1 _ (inv_conj_mem_unramifiedQuadraticFixingSubgroup hx s) _ (inv_conj_mem_unramifiedQuadraticFixingSubgroup hy s)]

theorem norm_eq (a : Good χ) {g : Γ p} (hg : g ∈ UnramifiedQuadraticFixingSubgroup p) : ‖(χ g : Qp p)‖ = 1 := by
  obtain ⟨C, hC⟩ := isCompact_unramifiedQuadraticFixingSubgroup.exists_bound_of_continuousOn a.ch.2
  have le : ∀ g ∈ UnramifiedQuadraticFixingSubgroup p, ‖(χ g : Qp p)‖ ≤ 1 := fun g hg => not_lt.1 fun lt => by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C lt
    have pw : ∀ n : ℕ, χ (g ^ n) = χ g ^ n := fun n => by
      induction n with
      | zero => simpa using ArtinSoluble.P.DeRhamPeriods₂.char_one a.ch
      | succ n ih => rw [pow_succ, a.ch.1 _ (pow_mem hg n) _ hg, ih, pow_succ]
    have := hC (g ^ n) (pow_mem hg n)
    rw [pw, Units.val_pow_eq_pow_val, norm_pow] at this
    exact this.not_gt hn
  refine (le g hg).antisymm ?_
  have e : (χ g : Qp p) * χ g⁻¹ = 1 := by
    rw [← Units.val_mul, ← a.ch.1 g hg _ (inv_mem hg), mul_inv_cancel, ArtinSoluble.P.DeRhamPeriods₂.char_one a.ch, Units.val_one]
  have e' := congrArg norm e
  rw [norm_mul, norm_one] at e'
  nlinarith [le _ (inv_mem hg), norm_nonneg (χ g : Qp p)]

end Good

abbrev InCoefficientSpan (x : ArtinSoluble.P.BdRScalarExtension p) : Prop :=
  x ∈ Submodule.span ℤ_[p] {y : ArtinSoluble.P.BdRScalarExtension p | ∃ (a : Qp p) (b : BdR p), a ∈ UnramifiedQuadraticField p ∧ y = a ⊗ₜ b}

theorem inCoefficientSpan_smul {x : ArtinSoluble.P.BdRScalarExtension p} (hx : InCoefficientSpan x) {a : Qp p} (ha : a ∈ UnramifiedQuadraticField p) : InCoefficientSpan (a • x) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨c, d, hc, rfl⟩ := hy
    exact Submodule.subset_span ⟨a * c, d, mul_mem ha hc, by rw [TensorProduct.smul_tmul', smul_eq_mul]⟩
  | zero => simp
  | add y z _ _ hy hz => rw [smul_add]; exact add_mem hy hz
  | smul r y _ hy => rw [smul_comm]; exact Submodule.smul_mem _ r hy

theorem inCoefficientSpan_const {a : Qp p} (ha : a ∈ UnramifiedQuadraticField p) : InCoefficientSpan (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a) :=
  Submodule.subset_span ⟨a, 1, ha, Algebra.TensorProduct.algebraMap_apply a⟩

theorem cp_mul_of_inCoefficientSpan {h : Γ p} (hh : h ∈ UnramifiedQuadraticFixingSubgroup p) (s : Γ p) {x : ArtinSoluble.P.BdRScalarExtension p} (hx : InCoefficientSpan x) :
    ArtinSoluble.P.DeRhamPeriods₂.cp (h * s) x = σD h (ArtinSoluble.P.DeRhamPeriods₂.cp s x) := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, b, ha, rfl⟩ := hy
    simp [PadicHodge.W.sD_mul, unramifiedQuadraticFixingSubgroup_apply_eq hh ha]
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, hy, hz]
  | smul r y _ hy =>
    have e : r • y = algebraMap ℤ_[p] (Qp p) r • y := (algebraMap_smul (Qp p) r y).symm
    rw [e, ArtinSoluble.P.DeRhamPeriods₂.component_smul, ArtinSoluble.P.DeRhamPeriods₂.component_smul, map_mul, ArtinSoluble.P.DeRhamPeriods₂.galois_al, hy,
      unramifiedQuadraticFixingSubgroup_apply_eq hh (show algebraMap ℤ_[p] (Qp p) r ∈ UnramifiedQuadraticField p from IntermediateField.algebraMap_mem _ (r : ℚ_[p]))]

open ArtinSoluble.P.DeRhamPeriods₂ in
theorem normalize {η : Γ p → (Qp p)ˣ} (G : Good η) {g₀ : Γ p} (hg₀ : g₀ ∈ UnramifiedQuadraticFixingSubgroup p) (e : η g₀ ≠ 1) {n : ℤ}
    {b : ArtinSoluble.P.BdRScalarExtension p} {c : Γ p → Qp p} {Ω : ℂ_[p]} (P : Pole (UnramifiedQuadraticFixingSubgroup p) η 1 n b c Ω) (k0 : InCoefficientSpan b)
    (hc : ∀ g ∈ UnramifiedQuadraticFixingSubgroup p, c g ∈ UnramifiedQuadraticField p) (nb : c ∉ ArtinSoluble.P.B1 (UnramifiedQuadraticFixingSubgroup p) (ArtinSoluble.P.ofChar η)) :
    ∃ (b' : ArtinSoluble.P.BdRScalarExtension p) (c' : Γ p → Qp p) (Ω' : ℂ_[p]),
      Pole (UnramifiedQuadraticFixingSubgroup p) η 1 n b' c' Ω' ∧ InCoefficientSpan b' ∧ (∀ g ∈ UnramifiedQuadraticFixingSubgroup p, c' g ∈ UnramifiedQuadraticField p) ∧
        c' g₀ = 0 ∧ (∀ g ∈ UnramifiedQuadraticFixingSubgroup p, ‖c' g‖ ≤ 1) ∧ ∃ g ∈ UnramifiedQuadraticFixingSubgroup p, ‖c' g‖ = 1 := by
  have e0 : (η g₀ : Qp p) - 1 ≠ 0 := sub_ne_zero.2 fun z => e (Units.ext z)
  set a := -c g₀ / ((η g₀ : Qp p) - 1) with hadef
  have aK : a ∈ UnramifiedQuadraticField p := div_mem (neg_mem (hc g₀ hg₀)) (sub_mem (G.val g₀ hg₀) (one_mem _))
  set d : Γ p → Qp p := fun g => c g + ((η g : Qp p) * a - a) with hddef
  have dK : ∀ g ∈ UnramifiedQuadraticFixingSubgroup p, d g ∈ UnramifiedQuadraticField p := fun g hg => add_mem (hc g hg) (sub_mem (mul_mem (G.val g hg) aK) aK)
  have d0 : d g₀ = 0 := by
    simp only [hddef, hadef]
    field_simp
    ring
  have exA : IsBeCoboundary (UnramifiedQuadraticFixingSubgroup p) η (algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a) (fun g => (η g : Qp p) * a - a) :=
    ⟨algebraMap_mem _ a, fun g _ s => by simp⟩
  have exD : IsBeCoboundary (UnramifiedQuadraticFixingSubgroup p) η (b + algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a) d := P.ex.add exA
  have hcont : ContinuousOn (fun g => ‖d g‖) (UnramifiedQuadraticFixingSubgroup p) := (mem_cocycles_ofChar_iff.1 (exD.z1 isOpen_unramifiedQuadraticFixingSubgroup G.ch)).2.norm
  obtain ⟨g₁, hg₁, hmax⟩ := isCompact_unramifiedQuadraticFixingSubgroup.exists_isMaxOn ⟨1, (UnramifiedQuadraticFixingSubgroup p).one_mem⟩ hcont
  have dne : d g₁ ≠ 0 := fun z => nb ⟨-a, fun g hg => by
    have l : ‖d g‖ ≤ ‖d g₁‖ := hmax hg
    rw [z, norm_zero, norm_le_zero_iff] at l
    simp only [hddef] at l
    rw [ofChar_apply]
    linear_combination l⟩
  refine ⟨(d g₁)⁻¹ • (b + algebraMap (Qp p) (ArtinSoluble.P.BdRScalarExtension p) a), (d g₁)⁻¹ • d, ArtinSoluble.P.toPadicComplex₂ (d g₁)⁻¹ * Ω,
    ⟨exD.smul _, P.neg, ?_, mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero dne)) P.ne, fun t ht => ?_⟩,
    inCoefficientSpan_smul (add_mem k0 (inCoefficientSpan_const aK)) (inv_mem (dK g₁ hg₁)), fun g hg => ?_, by simp [d0],
    fun g hg => ?_, g₁, hg₁, ?_⟩
  · refine (P.ld.smul (d g₁)⁻¹).congr ?_ P.neg
    rw [component_smul, map_add, component_algebraMap]
    have := fil_smul (d g₁)⁻¹ ((leadingTerm_zero_al a).mem)
    exact mem_of_eq this (by ring)
  · rw [component_smul, map_add, component_algebraMap]
    exact fil_smul _ (add_mem (P.only t ht) (leadingTerm_zero_al a).mem)
  · exact mul_mem (inv_mem (dK g₁ hg₁)) (dK g hg)
  · simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ (norm_pos_iff.2 dne)).2 (hmax hg)
  · simp only [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ dne, norm_one]

theorem Good.eta {χ a b : Γ p → (Qp p)ˣ} (C : Good χ) (A : Good a) (B : Good b) (s : Γ p) (k m₁ m₂ : ℤ) (w : ℕ) :
    Good fun g => (χ g * (χ (s⁻¹ * g * s))⁻¹) ^ k * (epsL g ^ m₁ * a g * χ g ^ w) * (epsL g ^ m₂ * b g * 1)⁻¹ :=
  (((C.mul (C.conj s).inv).zpow k).mul (((Good.eps.zpow m₁).mul A).mul (C.pow w))).mul
    (((Good.eps.zpow m₂).mul B).mul Good.one).inv

theorem uniform {χ ν : Γ p → (Qp p)ˣ} (C : Good χ) (N : Good ν) {w : ℕ → ℕ} (hi : ∀ n, p ^ 2 - 1 ∣ w n)
    (hl : ∀ m : ℕ, ∀ᶠ n in atTop, p ^ m ∣ w n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g ∈ UnramifiedQuadraticFixingSubgroup p, ‖(ν g : Qp p) * (χ g : Qp p) ^ w n - (ν g : Qp p)‖ < ε := by
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt : (1 : ℝ) < p))
  filter_upwards [hl m] with n hn g hg
  rw [show (ν g : Qp p) * (χ g : Qp p) ^ w n - ν g = (ν g : Qp p) * ((χ g : Qp p) ^ w n - 1) by ring,
    norm_mul, N.norm_eq hg, one_mul]
  refine (norm_pow_sub_one_le_of_mem_unramifiedQuadratic (C.val g hg) (C.norm_eq hg) (hi n) hn).trans_lt (lt_of_le_of_lt ?_ hm)
  rw [← inv_pow]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_le)) (Nat.le_succ m)

open ArtinSoluble.P.DeRhamPeriods₂ in
theorem fil_mono {m n : ℤ} (h : m ≤ n) {x : BdR p} (hx : x ∈ Fil p n) : x ∈ Fil p m := fil_le hx h

end ArtinAllFieldsProofs.CoefficientFieldUniformity
