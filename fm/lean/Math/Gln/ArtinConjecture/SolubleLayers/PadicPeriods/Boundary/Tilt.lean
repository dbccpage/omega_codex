import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Boundary.TeichmullerDigits

open Filter Topology

set_option linter.unusedSectionVars false
namespace ArtinSoluble.P.Bdry.Tilting
open Phase
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {C : Type} [NormedField C] [IsUltrametricDist C]

section
variable {k l : Type} [CommRing k] [CharP k p] [PerfectRing k p] [CommRing l] [CharP l p] [PerfectRing l p]

variable (p) in
def rt (n : ℕ) : k ≃+* k := (iterateFrobeniusEquiv k p n).symm

theorem root_eq_iff_eq_pow {n : ℕ} {x y : k} : rt p n x = y ↔ x = y ^ p ^ n := (iterateFrobeniusEquiv k p n).symm_apply_eq
theorem root_pow_prime_pow (n : ℕ) (x : k) : rt p n x ^ p ^ n = x := (root_eq_iff_eq_pow.1 rfl).symm
@[simp] theorem root_zero_eq_self (x : k) : rt p 0 x = x := by simp [root_eq_iff_eq_pow]
theorem root_succ_pow₂ (n : ℕ) (x : k) : rt p (n + 1) x ^ p = rt p n x := (root_eq_iff_eq_pow.2 (by rw [← pow_mul, ← pow_succ', root_pow_prime_pow])).symm
theorem root_map_ringHom (f : k →+* l) (n : ℕ) (x : k) : rt p n (f x) = f (rt p n x) := root_eq_iff_eq_pow.2 (by rw [← map_pow, root_pow_prime_pow])

variable (p) in
def AddMod (m : k →*₀ C) : Prop := ∀ x y, ‖m (x + y) - m x - m y‖ ≤ (p : ℝ)⁻¹ * max ‖m x‖ ‖m y‖

variable (p) in
def Surj (m : k →*₀ C) : Prop := ∀ u : ℕ → C, (∀ n, u (n + 1) ^ p = u n) → ∃ x, ∀ n, m (rt p n x) = u n

variable (p C) in
def small : AddSubgroup (ℕ → C) where
  carrier := {u | ∃ M, ∀ n, (p * ‖u n‖) ^ p ^ n ≤ M}
  zero_mem' := ⟨0, fun n => by simp [hp.out.ne_zero]⟩
  neg_mem' := by simp
  add_mem' := fun {u v} ⟨M, h⟩ ⟨N, h'⟩ => ⟨max M N, fun n => le_max_iff.2 <|
    (le_max_iff.1 (IsUltrametricDist.norm_add_le_max (u n) (v n))).imp
      (fun l => le_trans (by gcongr; exact l) (h n)) (fun l => le_trans (by gcongr; exact l) (h' n))⟩

def AddMod.hom {m : k →*₀ C} (h : AddMod p m) : k →+ (ℕ → C) ⧸ small p C :=
  .mk' (fun x => QuotientAddGroup.mk fun n => m (rt p n x)) fun x y => by
    rw [← QuotientAddGroup.mk_add, QuotientAddGroup.eq_iff_sub_mem]
    refine ⟨max ‖m x‖ ‖m y‖, fun n => le_max_iff.2 ?_⟩
    have := h (rt p n x) (rt p n y)
    rw [le_inv_mul_iff₀ pR0, le_max_iff, sub_sub, ← map_add] at this
    refine this.imp ?_ ?_ <;>
      exact fun l => (pow_le_pow_left₀ (by positivity) l _).trans (by rw [← norm_pow, ← map_pow, root_pow_prime_pow])

variable {T : Type} [Field T] [CharP T p] [PerfectRing T p] {s : T →*₀ C}

theorem AddMod.injective (h : AddMod p s) : Function.Injective h.hom := (injective_iff_map_eq_zero _).2 fun x hx => by
  obtain ⟨M, hM⟩ := (QuotientAddGroup.eq_zero_iff _).1 hx
  simp only [mul_pow, ← norm_pow, ← map_pow s, root_pow_prime_pow] at hM
  by_contra n
  obtain ⟨n, hn⟩ := ((((tendsto_pow_atTop_atTop_of_one_lt (pR (p := p))).comp
    (tendsto_pow_atTop_atTop_of_one_lt hp.out.one_lt)).atTop_mul_const (norm_pos_iff.2 ((map_ne_zero s).2 n))).eventually_gt_atTop M).exists
  exact hn.not_ge (hM n)

theorem AddMod.ext (h : AddMod p s) {x y : T} (e : ∀ n, s (rt p n x) = s (rt p n y)) : x = y :=
  h.injective (congrArg QuotientAddGroup.mk (funext e))

theorem AddMod.lift (h : AddMod p s) (hs : Surj p s) {m : k →*₀ C} (hm : AddMod p m) : ∃ g : k →+* T, ∀ x, s (g x) = m x := by
  choose g hg using fun x => hs (fun n => m (rt p n x)) fun n => by rw [← map_pow, root_succ_pow₂]
  have e : ∀ x, h.hom (g x) = hm.hom x := fun x => congrArg QuotientAddGroup.mk (funext (hg x))
  exact ⟨.mk' ⟨⟨g, h.ext (by simp [hg])⟩, fun x y => h.ext (by simp [hg])⟩ fun x y => h.injective (by simp [e]),
    fun x => show s (g x) = m x by simpa using hg x 0⟩

theorem AddMod.exists_equiv (h : AddMod p s) (hs : Surj p s) (σ : C ≃+* C) (hσ : ∀ c, ‖σ c‖ = ‖c‖) :
    ∃ g : T ≃+* T, ∀ x, s (g x) = σ (s x) := by
  have H : ∀ σ : C ≃+* C, (∀ c, ‖σ c‖ = ‖c‖) → ∃ g : T →+* T, ∀ x, s (g x) = σ (s x) := fun σ hσ =>
    h.lift hs (m := σ.toRingHom.toMonoidWithZeroHom.comp s) fun x y => by
      change ‖σ (s _) - σ (s _) - σ (s _)‖ ≤ _ * max ‖σ (s _)‖ ‖σ (s _)‖
      simpa only [← map_sub, hσ] using h x y
  obtain ⟨g, hg⟩ := H σ hσ
  obtain ⟨f, hf⟩ := H σ.symm fun c => by rw [← hσ, σ.apply_symm_apply]
  exact ⟨.ofBijective g ⟨g.injective, fun x => ⟨f x, h.ext fun n => by simp [root_map_ringHom, hg, hf]⟩⟩, hg⟩
end

variable [CompleteSpace C] (np : ‖(p : C)‖ = (p : ℝ)⁻¹)
include np

theorem ball_dvd (n : ℕ) (a : unitBall C) : (p : unitBall C) ^ n ∣ a ↔ ‖(a : C)‖ ≤ (p : ℝ)⁻¹ ^ n := by
  rw [← np, ← norm_pow]
  refine ⟨by rintro ⟨b, rfl⟩; exact nmul' le_rfl b.2, fun h => ⟨⟨a / (p : C) ^ n, ?_⟩, Subtype.ext ?_⟩⟩
  · exact (norm_div _ _).trans_le (div_le_one_of_le₀ h (norm_nonneg _))
  · exact (mul_div_cancel₀ (a : C) (pow_ne_zero n (norm_pos_iff.1 (np ▸ q0)))).symm

theorem ball_complete : IsAdicComplete (Ideal.span {(p : unitBall C)}) (unitBall C) := by
  have md : ∀ n (a b : unitBall C), a ≡ b [SMOD (Ideal.span {(p : unitBall C)} ^ n • ⊤ : Ideal (unitBall C))] ↔
      dist (a : C) b ≤ (p : ℝ)⁻¹ ^ n := fun n a b => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ball_dvd np, dist_eq_norm]; rfl
  refine { haus' := fun x h => Subtype.ext (dist_le_zero.1 (ge_of_tendsto' (tendsto_inv_prime_pow_zero₃ (p := p)) fun n => (md _ _ _).1 (h n))), prec' := fun f h => ?_ }
  simp only [md] at h ⊢
  obtain ⟨a, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_tendsto_0' (s := fun n => (f n : C)) _ (fun _ _ l => h l) (tendsto_inv_prime_pow_zero₃ (p := p)))
  exact ⟨⟨a, le_of_tendsto' t.norm fun n => (f n).2⟩, fun n =>
    le_of_tendsto (tendsto_const_nhds.dist t) ((eventually_ge_atTop n).mono fun _ l => h l)⟩

theorem exists_pretilt : ∃ (P : Type) (_ : CommRing P) (_ : CharP P p) (_ : PerfectRing P p) (s : P →*₀ C),
    (∀ x y, ‖s (x + y) - s x - s y‖ ≤ (p : ℝ)⁻¹) ∧ (∀ x y, (∀ n, s (rt p n x) = s (rt p n y)) → x = y) ∧
    ∀ u : ℕ → C, (∀ n, u (n + 1) ^ p = u n) → ‖u 0‖ ≤ 1 → ∃ x, ∀ n, s (rt p n x) = u n := by
  have := ball_complete np
  have d := ball_dvd np 1
  simp only [pow_one] at d
  have : CharP (unitBall C ⧸ Ideal.span {(p : unitBall C)}) p := CharP.quotient _ p fun u =>
    (q1 (p := p)).not_ge (by simpa using (d 1).1 u.dvd)
  simp only [← Ideal.mem_span_singleton] at d
  generalize Ideal.span {(p : unitBall C)} = I at *
  let e := Perfection.quotientMulEquiv p I
  let t := Perfection.teichmuller₀ p I
  have key : ∀ n x, t (rt p n x) = Perfection.coeffMonoidHom _ p n (e.symm x) := fun n x => by
    conv_rhs => rw [← root_pow_prime_pow (p := p) n x]
    rw [map_pow, map_pow, Perfection.coeffMonoidHom_pow_p_pow_self, Perfection.coeff_zero_symm_quotientMulEquiv]
  refine ⟨Perfection (unitBall C ⧸ I) p, inferInstance, inferInstance, inferInstance, (unitBall C).subtype.toMonoidWithZeroHom.comp t,
    fun x y => (d (t (x + y) - t x - t y)).1 ?_, fun x y h => e.symm.injective (Perfection.extMonoid fun n => ?_), fun u hu h => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem]; simp [t]
  · rw [← key, ← key]; exact Subtype.ext (h n)
  · have l : ∀ n, ‖u n‖ ≤ 1 := fun n => by
      induction n with
      | zero => exact h
      | succ n ih => rwa [← hu, norm_pow, pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero] at ih
    let v : Perfection (unitBall C) p := ⟨fun n => ⟨u n, l n⟩, fun n => Subtype.ext (hu n)⟩
    exact ⟨e v, fun n => show (t _ : C) = _ by rw [key, e.symm_apply_apply]; rfl⟩

theorem exists_field : ∃ (T : Type) (_ : Field T) (_ : CharP T p) (_ : PerfectRing T p) (s : T →*₀ C), AddMod p s ∧ Surj p s := by
  obtain ⟨P, _, _, _, s, ha, he, hs⟩ := exists_pretilt np
  have z : ∀ x, s x = 0 → x = 0 := fun x h => he _ _ fun n => by
    rw [← root_pow_prime_pow (p := p) n x, map_pow] at h; simp [eq_zero_of_pow_eq_zero h]
  have : Nontrivial P := domain_nontrivial s s.map_zero s.map_one
  have : NoZeroDivisors P := ⟨fun {a b} h => (mul_eq_zero.1 (by rw [← map_mul, h, map_zero])).imp (z a) (z b)⟩
  have := NoZeroDivisors.to_isDomain P
  obtain ⟨T, _, _, _⟩ : ∃ (T : Type) (_ : Field T) (_ : Algebra P T), IsFractionRing P T := ⟨FractionRing P, inferInstance, inferInstance, inferInstance⟩
  have c : CharP T p := charP_of_injective_algebraMap (IsFractionRing.injective P T) p
  have pf : PerfectRing T p := .ofSurjective _ _ fun t => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := P) t
    exact ⟨algebraMap P T (rt p 1 a) / algebraMap P T (rt p 1 b), by simp only [frobenius_def, div_pow, ← map_pow (algebraMap P T), root_succ_pow₂, root_zero_eq_self]⟩
  obtain ⟨S, hS⟩ : ∃ S : T →*₀ C, ∀ x, S (algebraMap P T x) = s x :=
    have u : ∀ y : nonZeroDivisors P, IsUnit (s y) := fun y => Ne.isUnit (mt (z _) (nonZeroDivisors.coe_ne_zero y))
    ⟨(IsLocalization.toLocalizationMap (nonZeroDivisors P) T).lift₀ s u, (IsLocalization.toLocalizationMap (nonZeroDivisors P) T).lift_eq (g := s.toMonoidHom) u⟩
  have int : ∀ t, ‖S t‖ ≤ 1 → ∃ x, algebraMap P T x = t := fun t l => by
    obtain ⟨x, hx⟩ := hs (fun n => S (rt p n t)) (fun n => by rw [← map_pow, root_succ_pow₂]) (by simpa using l)
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := P) t
    have b0 := nonZeroDivisors.ne_zero hb
    refine ⟨x, eq_div_of_mul_eq (by simpa using b0) ?_⟩
    rw [← map_mul, he (x * b) a fun n => ?_]
    simp only [map_mul, hx, map_div₀, root_map_ringHom, hS]
    exact div_mul_cancel₀ _ (mt (z _) (by simpa using b0))
  refine ⟨T, _, c, pf, S, fun x y => ?_, fun u hu => ?_⟩
  · wlog l : ‖S x‖ ≤ ‖S y‖ generalizing x y
    · rw [add_comm, max_comm, sub_right_comm]; exact this y x (le_of_not_ge l)
    obtain rfl | y0 := eq_or_ne y 0
    · simp only [add_zero, sub_self, map_zero, norm_zero]; positivity
    rw [max_eq_right l]
    obtain ⟨a, h⟩ := int (x / y) (by rw [map_div₀, norm_div]; exact div_le_one_of_le₀ l (norm_nonneg _))
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (ha a 1) (norm_nonneg _))
    simp only [← norm_mul, ← hS, sub_mul, ← map_mul S, map_add, h, (algebraMap P T).map_one, add_mul, one_mul, div_mul_cancel₀ _ y0]
  · obtain l | l := le_total ‖u 0‖ 1
    · obtain ⟨x, h⟩ := hs u hu l
      exact ⟨algebraMap P T x, by simp [root_map_ringHom, hS, h]⟩
    · obtain ⟨x, h⟩ := hs u⁻¹ (by simp [hu]) (by simpa using inv_le_one_of_one_le₀ l)
      exact ⟨(algebraMap P T x)⁻¹, by simp [root_map_ringHom, hS, h]⟩

theorem exists_tilt : ∃ (T : Type) (_ : NormedField T) (_ : CharP T p) (_ : PerfectRing T p) (s : T →*₀ C),
    (∀ x, ‖s x‖ = ‖x‖) ∧ AddMod p s ∧ Surj p s := by
  obtain ⟨T, _, c, pf, s, a, h⟩ := exists_field np
  let v : AbsoluteValue T ℝ := ⟨⟨fun x => ‖s x‖, by simp⟩, fun _ => norm_nonneg _, by simp, fun x y =>
    (nle (a := s (x + y)) (by rw [← sub_sub]; exact (a x y).trans (mul_le_of_le_one_left (by positivity) q1.le))
      (IsUltrametricDist.norm_add_le_max (s x) (s y))).trans (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))⟩
  exact ⟨T, v.toNormedField, c, pf, s, fun _ => rfl, a, h⟩

end
end ArtinSoluble.P.Bdry.Tilting
