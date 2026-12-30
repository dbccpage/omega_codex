import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.AinfCompleteness
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PeriodRings.DeRhamCoefficients
open PadicHodge Polynomial
noncomputable section
namespace ArtinSoluble.L.Blk.Tilt
variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem per_mul {R : Type} [Monoid R] {x : R} {n : ℕ} (h : x ^ p ^ n = x) (m : ℕ) : x ^ p ^ (n * m) = x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, h]

variable (p) in
def per (R : Type) [CommMonoid R] : Submonoid R where
  carrier := {x | ∃ n, 0 < n ∧ x ^ p ^ n = x}
  one_mem' := ⟨1, one_pos, one_pow _⟩
  mul_mem' := fun ⟨n, n0, a⟩ ⟨m, m0, b⟩ => ⟨n * m, mul_pos n0 m0, by rw [mul_pow, per_mul a, mul_comm n, per_mul b]⟩

variable (p) in
def perRing (R : Type) [CommRing R] [CharP R p] : Subring R where
  __ := per p R
  zero_mem' := ⟨1, one_pos, by simp [hp.out.ne_zero]⟩
  add_mem' := fun ⟨n, n0, a⟩ ⟨m, m0, b⟩ =>
    ⟨n * m, mul_pos n0 m0, by rw [add_pow_char_pow, per_mul a, mul_comm n, per_mul b]⟩
  neg_mem' := fun {x} ⟨n, n0, a⟩ => ⟨n, n0, (map_neg (iterateFrobenius R p n) x).trans (congrArg _ a)⟩

theorem norm_per {F : Type} [NormedField F] {x : F} (h : x ∈ per p F) (x0 : x ≠ 0) : ‖x‖ = 1 := by
  obtain ⟨n, n0, h⟩ := h
  by_contra c
  refine (Nat.one_lt_pow n0.ne' hp.out.one_lt).ne' (pow_right_injective₀ (norm_pos_iff.2 x0) c ?_)
  simpa using congrArg norm h

theorem norm_per_le {F : Type} [NormedField F] {x : F} (h : x ∈ per p F) : ‖x‖ ≤ 1 := by
  by_cases x0 : x = 0
  · simp [x0]
  · exact (norm_per h x0).le

theorem norm_sub_le_max_ultrametric₃ {F : Type} [SeminormedAddCommGroup F] [IsUltrametricDist F] (x y : F) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  simpa [sub_eq_add_neg] using IsUltrametricDist.norm_add_le_max x (-y)

theorem exists_teich {a : Qp p} (h : ‖a‖ ≤ 1) : ∃ t ∈ per p (Qp p), ‖a - t‖ < 1 := by
  obtain ⟨x, hx⟩ := untilt_surj (⟨a, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (by rwa [PadicComplex.norm_extends])⟩ : PadicComplexIntegers₃ p)
  obtain ⟨r, ⟨n, n0, hr⟩, h⟩ := exists_residue_rep_tiltNorm_sub_lt_one x
  have e : (r.untilt : ℂ_[p]) ^ p ^ n = r.untilt := by
    simpa using congrArg (fun x : Fl p => (x.untilt : ℂ_[p])) hr
  obtain ⟨t, ht⟩ := exists_padicAlgClosure_coe_eq_of_isIntegral (a := (r.untilt : ℂ_[p])) (IsAlgebraic.isIntegral
    ⟨X ^ p ^ n - X, FiniteField.X_pow_card_pow_sub_X_ne_zero _ n0.ne' hp.out.one_lt, by simp [e]⟩)
  rw [tiltNorm_sub_lt_one_iff_untilt, hx, ← ht] at h
  rw [← ht] at e
  refine ⟨t, ⟨n, n0, (algebraMap (Qp p) ℂ_[p]).injective ((map_pow _ _ _).trans e)⟩, ?_⟩
  rwa [← PadicComplex.norm_extends, UniformSpace.Completion.coe_sub]

structure Unif (l : Qp p) : Prop where
  ne : l ≠ 0
  lt : ‖l‖ < 1
  dvd : ∀ (A : Subring (Qp p)) (h : l ∈ A), (⟨l, h⟩ : A) ∣ p

def fld (l : Qp p) : IntermediateField ℚ_[p] (Qp p) := .adjoin _ (insert l (per p (Qp p)))

theorem Unif.norm_le {l : Qp p} (u : Unif l) {b : Qp p} (hb : b ∈ fld l) (b1 : ‖b‖ < 1) : ‖b‖ ≤ ‖l‖ := by
  let S : Set (Qp p) := Set.range (algebraMap ℤ_[p] (Qp p)) ∪ insert l (per p (Qp p))
  let A := Subring.closure S
  have l0 := norm_pos_iff.2 u.ne
  have lA : l ∈ A := Subring.subset_closure (.inr (.inl rfl))
  have le : ∀ a ∈ A, ‖a‖ ≤ 1 := fun a ha => by
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨z, rfl⟩ | rfl | h
      exacts [(norm_algebraMap_padicInt₆ z).le.trans z.2, u.lt.le, norm_per_le h]
    | zero => simp
    | one => simp
    | add x y _ _ a b => exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le a b)
    | neg x _ a => simpa
    | mul x y _ _ a b => rw [norm_mul]; exact mul_le_one₀ a (norm_nonneg _) b
  let I : Ideal A := .span {⟨l, lA⟩}
  have pr : ∀ a (ha : a ∈ A), Ideal.Quotient.mk I ⟨a, ha⟩ ∈ per p (A ⧸ I) := fun a ha => by
    rcases subsingleton_or_nontrivial (A ⧸ I) with _ | _
    · exact ⟨1, one_pos, Subsingleton.elim _ _⟩
    have : CharP (A ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).2
      (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (u.dvd A lA)))
    change _ ∈ perRing p (A ⧸ I)
    induction ha using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨z, rfl⟩ | rfl | ⟨n, n0, h⟩
      · let f : ℤ_[p] →+* A ⧸ I := (Ideal.Quotient.mk I).comp
          ((algebraMap ℤ_[p] (Qp p)).codRestrict A fun z => Subring.subset_closure (.inl ⟨z, rfl⟩))
        change f z ∈ _
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1 (z.appr_spec 1)
        rw [sub_eq_iff_eq_add.1 hw]
        simp
      · rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)]; exact zero_mem _
      · exact ⟨n, n0, by rw [← map_pow]; exact congrArg _ (Subtype.ext h)⟩
    | zero => exact (perRing p (A ⧸ I)).zero_mem
    | one => exact (perRing p (A ⧸ I)).one_mem
    | add x y _ _ a b => exact (perRing p (A ⧸ I)).add_mem a b
    | neg x _ a => exact (perRing p (A ⧸ I)).neg_mem a
    | mul x y _ _ a b => exact (perRing p (A ⧸ I)).mul_mem a b
  have val : ∀ a ∈ A, a ≠ 0 → ∃ k : ℕ, ‖a‖ = ‖l‖ ^ k := fun a ha a0 => by
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 a0) u.lt
    clear a0
    induction N generalizing a with
    | zero => exact absurd (le a ha) (by simpa using hN)
    | succ N ih =>
      rcases (le a ha).eq_or_lt with h | h
      · exact ⟨0, by simpa⟩
      obtain ⟨n, n0, e⟩ := pr a ha
      rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton'] at e
      obtain ⟨c, hc⟩ := e
      have e : (c : Qp p) * l = a ^ p ^ n - a := congrArg Subtype.val hc
      have lt : ‖a ^ p ^ n‖ < ‖-a‖ := by
        rw [norm_pow, norm_neg]
        exact pow_lt_self_of_lt_one₀ ((pow_pos l0 _).trans hN) h (Nat.one_lt_pow n0.ne' hp.out.one_lt)
      have e2 : ‖a‖ = ‖(c : Qp p)‖ * ‖l‖ := by
        rw [← norm_mul, e, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm lt.ne, max_eq_right lt.le, norm_neg]
      obtain ⟨k, hk⟩ := ih c c.2 (by rw [e2, pow_succ] at hN; exact lt_of_mul_lt_mul_right hN l0.le)
      exact ⟨k + 1, by rw [e2, hk, pow_succ]⟩
  have : b ∈ Subfield.closure S := by
    refine (Subfield.closure_le (t := .closure S)).2 ?_ hb
    rintro x (⟨z, rfl⟩ | h)
    · obtain ⟨a, c, -, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) z
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact div_mem (Subfield.subset_closure (.inl ⟨_, rfl⟩)) (Subfield.subset_closure (.inl ⟨_, rfl⟩))
    · exact Subfield.subset_closure (.inr h)
  obtain ⟨x, hx, y, hy, rfl⟩ := Subfield.mem_closure_iff.1 this
  by_cases x0 : x = 0
  · simp [x0]
  by_cases y0 : y = 0
  · simp [y0]
  obtain ⟨i, hi⟩ := val x hx x0
  obtain ⟨j, hj⟩ := val y hy y0
  rw [norm_div, hi, hj] at b1 ⊢
  rw [div_lt_one (pow_pos l0 _), pow_lt_pow_iff_right_of_lt_one₀ l0 u.lt] at b1
  rw [div_le_iff₀ (pow_pos l0 _), ← pow_succ']
  exact pow_le_pow_of_le_one l0.le u.lt.le b1

theorem Unif.approx {l : Qp p} (u : Unif l) (R : Subring (Qp p)) (hl : l ∈ R) (ht : ∀ t ∈ per p (Qp p), t ∈ R) (N : ℕ) :
    ∀ b ∈ fld l, ‖b‖ ≤ 1 → ∃ a ∈ R, ‖b - a‖ ≤ ‖l‖ ^ N := by
  induction N with
  | zero => exact fun b _ h => ⟨0, zero_mem _, by simpa⟩
  | succ N ih =>
    intro b hb b1
    obtain ⟨t, t1, t2⟩ := exists_teich b1
    have m : b - t ∈ fld l := sub_mem hb (IntermediateField.subset_adjoin _ _ (.inr t1))
    obtain ⟨a, ha, h⟩ := ih ((b - t) / l) (div_mem m (IntermediateField.subset_adjoin _ _ (.inl rfl)))
      (by rw [norm_div]; exact div_le_one_of_le₀ (u.norm_le m t2) (norm_nonneg _))
    refine ⟨t + a * l, add_mem (ht t t1) (mul_mem ha hl), ?_⟩
    rw [show b - (t + a * l) = ((b - t) / l - a) * l by have := u.ne; field_simp; ring, norm_mul, pow_succ]
    gcongr

theorem prime_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := by have := hp.out.pos; positivity
theorem prime_inv_lt_one : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

theorem unif_root {z : Qp p} {n : ℕ} (h : IsPrimitiveRoot z (p ^ (n + 1))) : Unif (1 - z) where
  ne := sub_ne_zero.2 (h.ne_one (Nat.one_lt_pow n.succ_ne_zero hp.out.one_lt)).symm
  lt := not_le.1 fun c => (prime_inv_lt_one (p := p)).not_ge (norm_pi h ▸ one_le_pow₀ c)
  dvd A hA := by
    have zA : z ∈ A := by simpa using sub_mem A.one_mem hA
    have h' : IsPrimitiveRoot (⟨z, zA⟩ : A) (p ^ (n + 1)) := .of_map_of_injective (f := A.subtype) h Subtype.val_injective
    have := sub_dvd_eval_sub (1 : A) ⟨z, zA⟩ (cyclotomic (p ^ (n + 1)) A)
    rwa [eval_one_cyclotomic_prime_pow, h'.isRoot_cyclotomic (pow_pos hp.out.pos _), sub_zero] at this

def Inert (g : Γ p) : Prop := ∀ t ∈ per p (Qp p), g t = t

theorem norm_le_of_unramified {b : Qp p} (h : ∀ g, Inert g → g b = b) (b1 : ‖b‖ < 1) : ‖b‖ ≤ (p : ℝ)⁻¹ := by
  have e : ‖(p : Qp p)‖ = (p : ℝ)⁻¹ := by rw [norm_natCast_padicAlgClosure, Padic.norm_p]
  refine e ▸ Unif.norm_le ⟨by simp [hp.out.ne_zero], e ▸ prime_inv_lt_one, fun A _ => dvd_refl (p : A)⟩ ?_ b1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (fld _)]
  exact fun g => h g (fun t ht => g.2 ⟨t, IntermediateField.subset_adjoin _ _ (.inr ht)⟩)

theorem approx_cyclo (R : Subring (Qp p)) (hz : ∀ n, ∃ z ∈ R, IsPrimitiveRoot z (p ^ (n + 1))) (ht : ∀ t ∈ per p (Qp p), t ∈ R)
    {b : Qp p} (h : ∀ g, Inert g → chi g = 1 → g b = b) (b1 : ‖b‖ ≤ 1) {ε : ℝ} (e0 : 0 < ε) : ∃ a ∈ R, ‖b - a‖ ≤ ε := by
  choose z zR hz using hz
  have m : ∀ n, z n ∈ fld (1 - z n) := fun n => by
    have : 1 - z n ∈ fld (1 - z n) := IntermediateField.subset_adjoin _ _ (.inl rfl)
    convert sub_mem (one_mem _) this using 1; ring
  have mono : Monotone fun n => fld (1 - z n) := fun i j hij => IntermediateField.adjoin_le_iff.2 <| by
    rintro x (rfl | hx)
    · obtain ⟨k, -, hk⟩ := (hz j).eq_pow_of_pow_eq_one (((hz i).pow_eq_one_iff_dvd _).2 (pow_dvd_pow p (by omega)))
      exact sub_mem (one_mem _) (hk ▸ pow_mem (m j) k)
    · exact IntermediateField.subset_adjoin _ _ (.inr hx)
  have : b ∈ ⨆ n, fld (1 - z n) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (⨆ n, _)]
    intro g
    have fx : ∀ n, ∀ x ∈ fld (1 - z n), g.1 x = x := fun n x hx => g.2 ⟨x, le_iSup (fun n => fld (1 - z n)) n hx⟩
    refine h g (fun t ht => fx 0 t (IntermediateField.subset_adjoin _ _ (.inr ht))) ?_
    refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (prime_inv_pos (p := p)).le prime_inv_lt_one).comp (Filter.tendsto_add_atTop_nat 1)) fun n => ?_))
    have := (fix_iff (hz n) g.1).1 (fx n _ (m n))
    rwa [zpow_neg, zpow_natCast, ← inv_pow] at this
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed mono.directed_le, Set.mem_iUnion] at this
  obtain ⟨n, hn⟩ := this
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one e0 (unif_root (hz n)).lt
  obtain ⟨a, ha, h⟩ := (unif_root (hz n)).approx R (sub_mem (one_mem _) (zR n)) ht N b hn b1
  exact ⟨a, ha, h.trans hN.le⟩

end ArtinSoluble.L.Blk.Tilt
