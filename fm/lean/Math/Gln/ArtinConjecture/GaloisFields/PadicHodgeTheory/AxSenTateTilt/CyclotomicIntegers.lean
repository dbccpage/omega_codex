import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTate
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Blocks.Tilt.CyclotomicIntegers
set_option autoImplicit false
open PadicHodge ArtinSoluble.L.Blk.Tilt
namespace ArtinGaloisProofs.AxSenTateTilt
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

theorem norm_intCast_eq_padic_norm₂ (k : ℤ) : ‖(k : Qp p)‖ = ‖(k : ℚ_[p])‖ := by
  rw [← PadicAlgCl.norm_extends p (k : ℚ_[p])]; simp

theorem norm_intCast_le_one₂ (k : ℤ) : ‖(k : Qp p)‖ ≤ 1 := by rw [norm_intCast_eq_padic_norm₂]; exact Padic.norm_int_le_one k

theorem norm_intCast_lt_one_iff_dvd (k : ℤ) : ‖(k : Qp p)‖ < 1 ↔ (p : ℤ) ∣ k := by
  rw [norm_intCast_eq_padic_norm₂]; exact Padic.norm_intCast_lt_one_iff

def PadicIntAdjoinSubring (l : Qp p) : Subring (Qp p) := Subring.closure (Set.range (algebraMap ℤ_[p] (Qp p)) ∪ {l})

theorem l_mem (l : Qp p) : l ∈ PadicIntAdjoinSubring l := Subring.subset_closure (.inr rfl)

theorem norm_le_one_of_mem_Al {l : Qp p} (u : Unif l) {a : Qp p} (ha : a ∈ PadicIntAdjoinSubring l) : ‖a‖ ≤ 1 := by
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨z, rfl⟩ | rfl
    exacts [(norm_algebraMap_padicInt₆ z).le.trans z.2, u.lt.le]
  | zero => simp
  | one => simp
  | add x y _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
  | neg x _ a => simpa
  | mul x y _ _ a b => rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b

theorem p_eq {l : Qp p} (u : Unif l) : ∃ c ∈ PadicIntAdjoinSubring l, (p : Qp p) = l * c := by
  obtain ⟨c, hc⟩ := u.dvd (PadicIntAdjoinSubring l) (l_mem l)
  exact ⟨c.1, c.2, by simpa using congrArg Subtype.val hc⟩

theorem exists_eq_natCast_add_mul_of_mem_Al {l : Qp p} (u : Unif l) {a : Qp p} (ha : a ∈ PadicIntAdjoinSubring l) : ∃ m : ℕ, ∃ a' ∈ PadicIntAdjoinSubring l, a = m + l * a' := by
  obtain ⟨c, cA, hc⟩ := p_eq u
  induction ha using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨z, rfl⟩ | rfl
    · obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (z.appr_spec 1)
      refine ⟨z.appr 1, c * algebraMap ℤ_[p] (Qp p) w,
        mul_mem cA (Subring.subset_closure (.inl ⟨w, rfl⟩)), ?_⟩
      have e : z = (z.appr 1 : ℤ_[p]) + w * p := by rw [pow_one] at hw; linear_combination -hw
      have e2 : algebraMap ℤ_[p] (Qp p) z = (z.appr 1 : Qp p) + algebraMap ℤ_[p] (Qp p) w * p := by
        have := congrArg (algebraMap ℤ_[p] (Qp p)) e
        simpa only [map_add, map_mul, map_natCast] using this
      linear_combination e2 + (algebraMap ℤ_[p] (Qp p) w) * hc
    · exact ⟨0, 1, one_mem _, by simp⟩
  | zero => exact ⟨0, 0, zero_mem _, by simp⟩
  | one => exact ⟨1, 0, zero_mem _, by simp⟩
  | add x y _ _ a b =>
    obtain ⟨m, a', ha', rfl⟩ := a
    obtain ⟨n, b', hb', rfl⟩ := b
    exact ⟨m + n, a' + b', add_mem ha' hb', by push_cast; ring⟩
  | neg x _ a =>
    obtain ⟨m, a', ha', rfl⟩ := a
    refine ⟨(p - 1) * m, -(c * m) - a', sub_mem (neg_mem (mul_mem cA (natCast_mem _ _))) ha', ?_⟩
    have h1 : 1 ≤ p := hp.out.one_lt.le
    rw [Nat.cast_mul, Nat.cast_sub h1]
    linear_combination (-(m : Qp p)) * hc
  | mul x y _ _ a b =>
    obtain ⟨m, a', ha', rfl⟩ := a
    obtain ⟨n, b', hb', rfl⟩ := b
    refine ⟨m * n, a' * n + m * b' + l * a' * b', ?_, by push_cast; ring⟩
    exact add_mem (add_mem (mul_mem ha' (natCast_mem _ _)) (mul_mem (natCast_mem _ _) hb'))
      (mul_mem (mul_mem (l_mem l) ha') hb')

theorem unit_or_divisible_of_mem_Al {l : Qp p} (u : Unif l) {a : Qp p} (ha : a ∈ PadicIntAdjoinSubring l) :
    (∃ m : ℕ, ∃ a' ∈ PadicIntAdjoinSubring l, a = m + l * a' ∧ ¬ (p : ℤ) ∣ m ∧ ‖a‖ = 1) ∨ ∃ a' ∈ PadicIntAdjoinSubring l, a = l * a' := by
  obtain ⟨c, cA, hc⟩ := p_eq u
  obtain ⟨m, a', ha', rfl⟩ := exists_eq_natCast_add_mul_of_mem_Al u ha
  by_cases d : (p : ℤ) ∣ m
  · right
    obtain ⟨k, hk⟩ := d
    refine ⟨c * k + a', add_mem (mul_mem cA (intCast_mem _ _)) ha', ?_⟩
    have : (m : Qp p) = p * k := by exact_mod_cast congrArg (Int.cast (R := Qp p)) hk
    rw [this, hc]; ring
  · left
    refine ⟨m, a', ha', rfl, d, ?_⟩
    have n1 : ‖(m : Qp p)‖ = 1 := le_antisymm (by exact_mod_cast norm_intCast_le_one₂ (m : ℤ))
      (not_lt.1 fun h => d ((norm_intCast_lt_one_iff_dvd (m : ℤ)).1 (by exact_mod_cast h)))
    have n2 : ‖l * a'‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_Al u ha')).trans_lt u.lt
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [n1]; exact n2.ne'), n1]
    exact max_eq_left n2.le

theorem res_unit {l : Qp p} (u : Unif l) {x y : Qp p} (hx : x ∈ PadicIntAdjoinSubring l) (hy : y ∈ PadicIntAdjoinSubring l) (y1 : ‖y‖ = 1) :
    ∃ m : ℕ, ‖x - m * y‖ < 1 := by
  rcases unit_or_divisible_of_mem_Al u hy with ⟨n, y', hy', rfl, d, -⟩ | ⟨y', hy', rfl⟩
  · obtain ⟨m0, x', hx', rfl⟩ := exists_eq_natCast_add_mul_of_mem_Al u hx
    have n0 : (n : ZMod p) ≠ 0 := by
      rw [Ne, ← Int.cast_natCast, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact d
    set m : ℕ := ((m0 : ZMod p) * (n : ZMod p)⁻¹).val
    have e : ((m0 - m * n : ℤ) : ZMod p) = 0 := by
      push_cast
      simp only [m, ZMod.natCast_val, ZMod.cast_id', id]
      rw [mul_assoc, inv_mul_cancel₀ n0]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at e
    refine ⟨m, ?_⟩
    have k1 : ‖((m0 - m * n : ℤ) : Qp p)‖ < 1 := (norm_intCast_lt_one_iff_dvd _).2 e
    have k2 : ‖l * (x' - m * y')‖ < 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_Al u (sub_mem hx' (mul_mem (natCast_mem _ _) hy')))).trans_lt u.lt
    have : (m0 : Qp p) + l * x' - m * (n + l * y') = ((m0 - m * n : ℤ) : Qp p) + l * (x' - m * y') := by
      push_cast; ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt k1 k2)
  · exfalso
    have : ‖l * y'‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_Al u hy')).trans_lt u.lt
    exact this.ne y1

theorem res {l : Qp p} (u : Unif l) (N : ℕ) : ∀ x y : Qp p, x ∈ PadicIntAdjoinSubring l → y ∈ PadicIntAdjoinSubring l → ‖l‖ ^ N < ‖y‖ →
    ‖x‖ ≤ ‖y‖ → ∃ m : ℕ, ‖x - m * y‖ < ‖y‖ := by
  have l0 : 0 < ‖l‖ := norm_pos_iff.2 u.ne
  induction N with
  | zero => intro x y _ hy h _; exact absurd (norm_le_one_of_mem_Al u hy) (by simpa using h)
  | succ N ih =>
    intro x y hx hy hN hxy
    rcases unit_or_divisible_of_mem_Al u hy with ⟨_, _, _, _, _, y1⟩ | ⟨y', hy', rfl⟩
    · obtain ⟨m, hm⟩ := res_unit u hx hy y1; exact ⟨m, y1 ▸ hm⟩
    · have lt1 : ‖l * y'‖ < 1 := by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_mem_Al u hy')).trans_lt u.lt
      rcases unit_or_divisible_of_mem_Al u hx with ⟨_, _, _, _, _, x1⟩ | ⟨x', hx', rfl⟩
      · exact absurd (x1 ▸ hxy) (not_le.2 lt1)
      · rw [norm_mul, norm_mul] at hxy
        rw [norm_mul, pow_succ'] at hN
        obtain ⟨m, hm⟩ := ih x' y' hx' hy' (lt_of_mul_lt_mul_left hN l0.le) (le_of_mul_le_mul_left hxy l0)
        refine ⟨m, ?_⟩
        rw [show l * x' - m * (l * y') = l * (x' - m * y') by ring, norm_mul, norm_mul]
        exact mul_lt_mul_of_pos_left hm l0

theorem frac {l : Qp p} {b : Qp p} (hb : b ∈ IntermediateField.adjoin ℚ_[p] ({l} : Set (Qp p))) :
    ∃ x ∈ PadicIntAdjoinSubring l, ∃ y ∈ PadicIntAdjoinSubring l, b = x / y := by
  have : b ∈ Subfield.closure (Set.range (algebraMap ℤ_[p] (Qp p)) ∪ {l}) := by
    refine (Subfield.closure_le (t := .closure _)).2 ?_ hb
    rintro x (⟨z, rfl⟩ | h)
    · obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) z
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact div_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩)) (Subfield.subset_closure (.inl ⟨_, rfl⟩))
    · exact Subfield.subset_closure (.inr h)
  obtain ⟨x, hx, y, hy, rfl⟩ := Subfield.mem_closure_iff.1 this
  exact ⟨x, hx, y, hy, rfl⟩

theorem res_int {l : Qp p} (u : Unif l) {b : Qp p} (hb : b ∈ IntermediateField.adjoin ℚ_[p] ({l} : Set (Qp p)))
    (b1 : ‖b‖ ≤ 1) : ∃ m : ℕ, ‖b - m‖ < 1 := by
  obtain ⟨x, hx, y, hy, rfl⟩ := frac hb
  by_cases y0 : y = 0
  · exact ⟨0, by simp [y0]⟩
  have ypos : 0 < ‖y‖ := norm_pos_iff.2 y0
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one ypos u.lt
  have xy : ‖x‖ ≤ ‖y‖ := by rw [norm_div, div_le_one ypos] at b1; exact b1
  obtain ⟨m, hm⟩ := res u N x y hx hy hN xy
  refine ⟨m, ?_⟩
  rw [show x / y - m = (x - m * y) / y by field_simp, norm_div, div_lt_one ypos]; exact hm

theorem approxR {l : Qp p} (u : Unif l) (R : Subring (Qp p)) (hl : l ∈ R) (N : ℕ) :
    ∀ b ∈ IntermediateField.adjoin ℚ_[p] ({l} : Set (Qp p)), ‖b‖ ≤ 1 → ∃ a ∈ R, ‖b - a‖ ≤ ‖l‖ ^ N := by
  induction N with
  | zero => exact fun b _ h => ⟨0, zero_mem _, by simpa⟩
  | succ N ih =>
    intro b hb b1
    obtain ⟨t, t2⟩ := res_int u hb b1
    have lm : l ∈ IntermediateField.adjoin ℚ_[p] ({l} : Set (Qp p)) := IntermediateField.subset_adjoin _ _ rfl
    have m : b - t ∈ IntermediateField.adjoin ℚ_[p] ({l} : Set (Qp p)) := sub_mem hb (natCast_mem _ _)
    have fl : IntermediateField.adjoin ℚ_[p] ({l} : Set (Qp p)) ≤ fld l :=
      IntermediateField.adjoin.mono _ _ _ (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
    obtain ⟨a, ha, h⟩ := ih ((b - t) / l) (div_mem m lm)
      (by rw [norm_div]; exact div_le_one_of_le₀ (u.norm_le (fl m) t2) (norm_nonneg _))
    refine ⟨t + a * l, add_mem (natCast_mem _ _) (mul_mem ha hl), ?_⟩
    rw [show b - (t + a * l) = ((b - t) / l - a) * l by have := u.ne; field_simp; ring, norm_mul, pow_succ]
    gcongr

theorem mem_adj (z : ℕ → Qp p) (hz : ∀ n, IsPrimitiveRoot (z n) (p ^ (n + 1))) {b : Qp p}
    (h : ∀ g : Γ p, chi g = 1 → g b = b) : ∃ n, b ∈ IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p)) := by
  have m : ∀ n, z n ∈ IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p)) := fun n => by
    have : 1 - z n ∈ IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p)) :=
      IntermediateField.subset_adjoin _ _ rfl
    convert sub_mem (one_mem _) this using 1; ring
  have mono : Monotone fun n => IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p)) := fun i j hij =>
    IntermediateField.adjoin_le_iff.2 <| by
      rintro x rfl
      obtain ⟨k, -, hk⟩ := (hz j).eq_pow_of_pow_eq_one
        (((hz i).pow_eq_one_iff_dvd _).2 (pow_dvd_pow p (by omega)))
      exact sub_mem (one_mem _) (hk ▸ pow_mem (m j) k)
  have : b ∈ ⨆ n, IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p)) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, _)]
    intro g
    have fx : ∀ n, ∀ x ∈ IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p)), g.1 x = x := fun n x hx =>
      g.2 ⟨x, le_iSup (fun n => IntermediateField.adjoin ℚ_[p] ({1 - z n} : Set (Qp p))) n hx⟩
    refine h g ?_
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (prime_inv_pos (p := p)).le prime_inv_lt_one).comp (Filter.tendsto_add_atTop_nat 1)) fun n => ?_))
    have := (fix_iff (hz n) g.1).1 (fx n _ (m n))
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at this
  exact this

end
end ArtinGaloisProofs.AxSenTateTilt
