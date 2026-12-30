import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.EllipticFunctions.PowerSeriesConvergence
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Witt
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.ClassFieldTheory.ReciprocityMap
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Tower.Tilt
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.Polydiscs.HolomorphicFunctions
noncomputable section
open Filter Topology PowerSeries NumberField IsDedekindDomain
open scoped Real ComplexConjugate
namespace ArtinSoluble.L.Op.EllipticFunctions
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime]

namespace DworkCongruence
open Ser
variable {r : ℝ} {x y : ℂ_[p]}

theorem pow_near (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) : ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  rw [← geom_sum₂_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((C.Rec.padicComplexIntegers₄ p).sum_mem fun _ _ => mul_mem (Subring.pow_mem _ hx _) (Subring.pow_mem _ hy _))

theorem pow_p (hr : ‖(p : ℂ_[p])‖ ≤ r) (r1 : r ≤ 1) (a b : C.Rec.padicComplexIntegers₄ p) (h : ‖a - b‖ ≤ r) (n : ℕ) : ‖a ^ p ^ n - b ^ p ^ n‖ ≤ r ^ n * ‖a - b‖ := by
  have r0 := (norm_nonneg _).trans hr
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, e⟩ := sq_dvd_add_pow_sub_sub (a - b) b p
    rw [add_sub_cancel] at e
    have : ‖a ^ p - b ^ p‖ ≤ r * ‖a - b‖ := by
      rw [show a ^ p - b ^ p = (p * b ^ (p - 1) + (a - b) * c) * (a - b) by linear_combination e]
      exact norm_mul_le_of_le ((add_le' (norm_mul_le_of_le hr (b ^ (p - 1)).2) (norm_mul_le_of_le (a₁ := (a - b).1) h c.2)).trans (mul_one r).le) le_rfl
    rw [pow_succ' p, pow_mul, pow_mul, pow_succ, mul_assoc]
    exact (ih _ _ (this.trans (mul_le_of_le_one_right r0 (h.trans r1)))).trans (by gcongr)

theorem witt_le (h : x ∈ Witt p) : ‖x‖ ≤ 1 := Z.wittSubring_le_integers h

theorem frob_mem {ς : ℂ_[p] ≃+* ℂ_[p]} (F : IsFrob ς) (h : x ∈ Witt p) : ς x ∈ Witt p :=
  Subring.topologicalClosure_minimal (.closure {x : ℂ_[p] | ∃ n : ℕ, ¬ p ∣ n ∧ x ^ n = 1})
    (t := (Witt p).comap (ς : ℂ_[p] →+* ℂ_[p])) (Subring.closure_le.2 fun _ ⟨n, d, e⟩ => Subring.mem_comap.2 <|
    Subring.le_topologicalClosure _ (Subring.subset_closure ⟨n, d, by rw [← map_pow, e, map_one]⟩))
    (Z.WittSubring.isClosed.preimage (AddMonoidHomClass.isometry_of_norm ς F.norm).continuous) h

theorem exists_near (h : ‖x‖ ≤ 1) : ∃ w ∈ Witt p, ‖x - w‖ < 1 := by
  obtain ⟨ω, m, l⟩ := Tower₄.exists_residue h
  obtain ⟨n, e⟩ := Eventually.exists (f := atTop) m
  refine ⟨_, ?_, l⟩
  obtain rfl | z := eq_or_ne ω 0
  · rw [map_zero]; exact zero_mem _
  rw [← pow_sub_one_mul (NeZero.ne _), mul_eq_right₀ z] at e
  exact Subring.le_topologicalClosure _ (Subring.subset_closure ⟨p ^ n.factorial - 1, by
    rw [Nat.dvd_sub_iff_right NeZero.one_le (dvd_pow_self p n.factorial_ne_zero)]; exact Nat.Prime.not_dvd_one Fact.out, by rw [← map_pow, e, map_one]⟩)

variable (p) in
def near (h0 : 0 ≤ r) (h1 : r ≤ 1) : Subalgebra (Witt p) ℂ_[p] where
  carrier := {x | ∃ w ∈ Witt p, ‖x - w‖ ≤ r}
  algebraMap_mem' w := ⟨w, w.2, show ‖w.1 - w‖ ≤ r by simpa⟩
  add_mem' := fun ⟨u, hu, a⟩ ⟨v, hv, b⟩ => ⟨_, add_mem hu hv, by rw [add_sub_add_comm]; exact add_le' a b⟩
  mul_mem' := fun ⟨u, hu, a⟩ ⟨v, hv, b⟩ => ⟨_, mul_mem hu hv, (congrArg norm (by ring)).trans_le
    ((add_le' (norm_mul_le_of_le a (add_le' (b.trans h1) (witt_le hv))) (norm_mul_le_of_le b (witt_le hu))).trans (mul_one r).le)⟩

theorem ghost {R : Type} [CommRing R] (N : ℕ) (P : R⟦X⟧ → Prop) (zero : ∀ V, X ^ N ∣ V → P V)
    (step : ∀ V (a : R) (d : ℕ), d ≠ 0 → P V → P (V + .mk fun m => if m ≠ 0 ∧ d ∣ m then d * a ^ (m / d) else 0)) (n : ℕ) :
    ∀ (d : ℕ) (U V : R⟦X⟧), N ≤ d + n → X ^ (d + 1) ∣ U - 1 → X * CompatibilityTheory.PowerSeries.derivative R U = V * U → P V := by
  induction n with
  | zero =>
    rintro d U V l ⟨A, h⟩ e
    obtain rfl := sub_eq_iff_eq_add.1 h
    refine zero _ ((pow_dvd_pow _ l).trans (((isUnit_iff_constantCoeff (φ := X ^ (d + 1) * A + 1)).2 (by simp)).dvd_mul_right.1 ?_))
    exact ⟨X * (X * CompatibilityTheory.PowerSeries.derivative R A + ((d : R⟦X⟧) + 1) * A), by simp [← e]; ring⟩
  | succ n ih =>
    rintro d U V l ⟨A, h⟩ e
    obtain ⟨B, a, rfl⟩ : ∃ B a, A = X * B + PowerSeries.C a := ⟨_, _, A.eq_X_mul_shift_add_const⟩
    let G : R⟦X⟧ := .mk fun m => if m ≠ 0 ∧ d + 1 ∣ m then (d + 1 : ℕ) * a ^ (m / (d + 1)) else 0
    have g : G = X ^ (d + 1) * (PowerSeries.C a * (G + PowerSeries.C ((d : R) + 1))) := by
      ext m
      rw [coeff_X_pow_mul', coeff_C_mul, map_add, coeff_C, coeff_mk, coeff_mk]
      obtain l | l := lt_or_ge m (d + 1)
      · rw [if_neg l.not_ge, if_neg fun h => h.1 (Nat.eq_zero_of_dvd_of_lt h.2 l)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' l
      by_cases z : m = 0 <;> by_cases v : d + 1 ∣ m <;> simp [z, v] <;> ring
    rw [map_add, map_natCast, map_one] at g
    rw [← sub_add_cancel V G]
    refine step _ a _ d.succ_ne_zero (ih (d + 1) (U * (1 - PowerSeries.C a * X ^ (d + 1))) _ (by omega)
      ⟨B - X ^ d * PowerSeries.C a * (X * B + PowerSeries.C a), by rw [sub_eq_iff_eq_add.1 h]; ring⟩ ?_)
    simp; linear_combination (1 - PowerSeries.C a * X ^ (d + 1)) * e + U * g

variable (r x y) in
def Good : Prop := (∃ w ∈ Witt p, ‖x - w‖ ≤ r) ∧ ∀ ς, IsFrob ς → ‖y - ς x‖ ≤ r

theorem Good.small (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : Good r x y := ⟨⟨0, zero_mem _, by simpa⟩, fun _ F => sub_le' b ((F.norm x).trans_le a)⟩

theorem Good.add {x' y' : ℂ_[p]} : Good r x y → Good r x' y' → Good r (x + x') (y + y') := fun ⟨⟨_, u, a⟩, f⟩ ⟨⟨_, v, b⟩, g⟩ =>
  ⟨⟨_, add_mem u v, by rw [add_sub_add_comm]; exact add_le' a b⟩, fun ς F => by rw [map_add, add_sub_add_comm]; exact add_le' (f ς F) (g ς F)⟩

theorem good_term (hr : ‖(p : ℂ_[p])‖ ≤ r) (r1 : r ≤ 1) (hy : y ∈ Witt p) (h : ‖x - y‖ ≤ r) {n m d : ℕ} {ε : ℝ} (l : r ^ n ≤ ε) (d0 : d ≠ 0)
    (v : p ^ (2 * n) ∣ m) : Good (p := p) ε (if d ∣ m then d * x ^ (m / d) else 0) (if d ∣ p * m then d * x ^ (p * m / d) else 0) := by
  have hp : p.Prime := Fact.out
  have r0 := pow_nonneg ((norm_nonneg _).trans hr) n
  have x1 : ‖x‖ ≤ 1 := by simpa using add_le' (h.trans r1) (witt_le hy)
  have mul {a b : ℂ_[p]} (u : ‖a‖ ≤ ε) (v : b ∈ C.Rec.padicComplexIntegers₄ p) : ‖a * b‖ ≤ ε := (norm_mul_le_of_le u v).trans (mul_one _).le
  have z : ‖(0 : ℂ_[p])‖ ≤ ε := by simpa using r0.trans l
  by_cases s : p ^ n ∣ d
  · have : ‖(d : ℂ_[p])‖ ≤ ε := by
      obtain ⟨c, rfl⟩ := s
      push_cast; exact mul (le_trans (by rw [norm_pow]; gcongr) l) (natCast_mem _ c)
    apply Good.small <;> split_ifs <;> first | exact mul this (Subring.pow_mem _ x1 _) | exact z
  by_cases t : d ∣ p * m
  swap
  · rw [if_neg t, if_neg fun h => t (h.mul_left p)]; exact .small z z
  obtain ⟨c, rfl⟩ : ∃ c, m = d * (p ^ n * c) := by
    obtain ⟨e, h⟩ := t
    obtain ⟨a, b, ha, hb, k⟩ := exists_dvd_and_dvd_of_dvd_mul (show p ^ (2 * n + 1) ∣ d * e by rw [← h, pow_succ']; exact mul_dvd_mul_left p v)
    obtain ⟨i, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 ⟨_, k⟩
    obtain ⟨j, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (Dvd.intro_left _ k.symm)
    rw [← pow_add, Nat.pow_right_inj hp.one_lt] at k
    have : ¬ n ≤ i := fun l => s ((pow_dvd_pow p l).trans ha)
    obtain ⟨c, rfl⟩ := (pow_dvd_pow p (show n + 1 ≤ j by omega)).trans hb
    exact ⟨c, mul_left_cancel₀ hp.ne_zero (by rw [h]; ring)⟩
  rw [if_pos t, if_pos (dvd_mul_right _ _), mul_left_comm p, mul_div_cancel_left₀ _ d0, mul_div_cancel_left₀ _ d0, pow_mul x p]
  have k {a b : ℂ_[p]} (ha : a ∈ C.Rec.padicComplexIntegers₄ p) (hb : b ∈ C.Rec.padicComplexIntegers₄ p) (h : ‖a - b‖ ≤ r) : ‖d * a ^ (p ^ n * c) - d * b ^ (p ^ n * c)‖ ≤ ε := by
    rw [← mul_sub, mul_comm, pow_mul, pow_mul]
    exact mul (((pow_near (pow_mem ha _) (pow_mem hb _) c).trans (pow_p hr r1 ⟨a, ha⟩ ⟨b, hb⟩ h n)).trans
      ((mul_le_of_le_one_right r0 (h.trans r1)).trans l)) (natCast_mem _ d)
  refine ⟨⟨_, mul_mem (natCast_mem _ d) (pow_mem hy _), k x1 (witt_le hy) h⟩, fun ς F => ?_⟩
  rw [map_mul, map_natCast, map_pow]
  have w : ‖ς y - y ^ p‖ ≤ r :=
    (Z.WittSubring.norm_le_of_dvd ((Z.WittSubring.dvd_iff (x := ⟨_, sub_mem (frob_mem F hy) (pow_mem hy p)⟩)).2 (F.pow y (witt_le hy)))).trans hr
  exact k (Subring.pow_mem _ x1 p) ((F.norm x).trans_le x1) (by
    simpa using sub_le' (sub_le' ((pow_near x1 (witt_le hy) p).trans h) w) ((F.norm _).trans_le h))

variable (p) in
theorem exists_frob : ∃ (ς : ℂ_[p] ≃+* ℂ_[p]) (g : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), IsFrob ς ∧ ∀ a, ς (algebraMap _ _ a) = algebraMap _ _ (g a) := by
  obtain ⟨g, h⟩ : ∃ g : PadicHodge.Γ p, ∀ z, ‖z‖ ≤ 1 → ‖g z - z ^ p‖ < 1 := by
    obtain ⟨K, _, r⟩ : ∃ K : IntermediateField ℚ_[p] (PadicAlgCl p), FiniteDimensional ℚ_[p] K ∧ Module.finrank ℚ_[p] K = 1 :=
      ⟨⊥, inferInstance, IntermediateField.finrank_bot⟩
    obtain ⟨U⟩ : Nonempty (Unif p K) := inferInstance
    obtain ⟨M⟩ : Nonempty (C.Rec.Model K) := inferInstance
    obtain ⟨F, hF⟩ := M.surj (.mk0 U.π U.ne)
    have p1 : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
    have a := U.norm_pow
    have b := U.max p
    rw [r, pow_one] at a
    rw [LF.norm_p p K, eq_inv_of_mul_eq_one_left a, inv_le_inv₀ (by positivity) (by positivity)] at b
    have f : U.f = 1 := le_antisymm ((pow_le_pow_iff_right₀ p1).1 (by simpa using b (inv_lt_one_of_one_lt₀ p1))) U.f_pos
    exact ⟨F⁻¹.1, by simpa only [M.q_eq U, f, pow_one] using (M.isFrob_iff (g := F⁻¹)).1 ((M.frob_iff U).2 (M.isSymbol U hF).frob)⟩
  refine ⟨.ofBijective (PadicHodge.σC g) ⟨RingHom.injective _, fun x => ⟨PadicHodge.σC g⁻¹ x, by rw [← PadicHodge.σC_mul, mul_inv_cancel, PadicHodge.σC_one]⟩⟩, g,
    ⟨PadicHodge.norm_σC g, fun x x1 => ?_⟩, PadicHodge.σC_coe g⟩
  obtain ⟨a, l⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt x one_pos
  rw [dist_eq_norm] at l
  have a1 := sub_le' x1 l.le
  rw [sub_sub_cancel] at a1
  have h := h a (by simpa using a1)
  rw [← norm_algebraMap' ℂ_[p], map_sub, map_pow, ← PadicComplex.coe_eq, ← PadicComplex.coe_eq, ← PadicHodge.σC_coe] at h
  change ‖PadicHodge.σC g x - x ^ p‖ < 1
  simpa using sub_lt' (add_lt' ((PadicHodge.norm_σC g _).trans_lt l) h) ((pow_near x1 a1 p).trans_lt l)

end DworkCongruence

theorem exists_isFrob : ∃ ς : ℂ_[p] ≃+* ℂ_[p], IsFrob ς := let ⟨ς, _, h, _⟩ := DworkCongruence.exists_frob p; ⟨ς, h⟩

theorem dwork {U : ℂ_[p]⟦X⟧} (hW : IsDefinedOverWitt U) (h : SeriesBoundedBy U 1) (h0 : constantCoeff U = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ m, p ^ n ∣ m → (∃ w ∈ Witt p, ‖coeff m (X * CompatibilityTheory.PowerSeries.derivative ℂ_[p] U * U⁻¹) - w‖ ≤ ε) ∧
      ∀ ς, IsFrob ς → ‖coeff (p * m) (X * CompatibilityTheory.PowerSeries.derivative ℂ_[p] U * U⁻¹) - ς (coeff m (X * CompatibilityTheory.PowerSeries.derivative ℂ_[p] U * U⁻¹))‖ ≤ ε := by
  obtain ⟨N, fg, m⟩ : ∃ N : Submodule (Witt p) ℂ_[p], N.FG ∧ ∀ n, coeff n U ∈ N := by
    obtain ⟨n, c, g, rfl⟩ := Submodule.mem_span_set'.1 hW
    refine ⟨_, Submodule.fg_span (Set.finite_range c), fun n => ?_⟩
    rw [map_sum]
    exact sum_mem fun i _ => by
      rw [coeff_smul, smul_eq_mul, mul_comm]; exact Submodule.smul_mem _ (⟨_, (g i).2 n⟩ : Witt p) (Submodule.subset_span ⟨i, rfl⟩)
  have : IsNoetherianRing (Witt p) := inferInstanceAs (IsNoetherianRing (Z.WittSubring p))
  obtain ⟨S, sub, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 (fg.of_le (Submodule.span_le.2 (Set.range_subset_iff.2 m)))
  obtain ⟨r, r1, hr, k⟩ := ((eventually_ge_nhds (Ser.norm_p_lt (p := p))).and ((S.eventually_all (p := fun x r => ∃ w ∈ Witt p, ‖x - w‖ ≤ r)).2 fun x hx => by
    obtain ⟨n, rfl⟩ := sub hx
    obtain ⟨w, m, l⟩ := DworkCongruence.exists_near (h n)
    exact (eventually_ge_nhds l).mono fun _ l => ⟨w, m, l⟩)).exists_lt
  obtain ⟨R, _, f, inj, nr, U, rfl⟩ : ∃ (R : Type) (_ : CommRing R) (f : R →+* ℂ_[p]), Function.Injective f ∧ (∀ a, ∃ w ∈ Witt p, ‖f a - w‖ ≤ r) ∧
      ∃ V : R⟦X⟧, V.map f = U :=
    let R := DworkCongruence.near p ((norm_nonneg _).trans hr) r1.le
    ⟨R, inferInstance, R.val, Subtype.val_injective, (·.2), .mk fun n =>
      ⟨coeff n U, (Submodule.span_le (p := R.toSubmodule)).2 k (e ▸ Submodule.subset_span ⟨n, rfl⟩)⟩, by ext; rw [coeff_map, coeff_mk]; rfl⟩
  have u : constantCoeff U = 1 := inj (h0.trans f.map_one.symm)
  obtain ⟨V, hV⟩ := exists_eq_mul_left_of_dvd ((isUnit_iff_constantCoeff.2 (u ▸ isUnit_one)).dvd (a := X * CompatibilityTheory.PowerSeries.derivative R U))
  have D : CompatibilityTheory.PowerSeries.derivative ℂ_[p] (U.map f) = (CompatibilityTheory.PowerSeries.derivative R U).map f := by ext; simp [coeff_derivative]
  rw [D, ← map_X f, ← map_mul, hV, map_mul, mul_assoc, PowerSeries.mul_inv_cancel _ (h0 ▸ one_ne_zero), mul_one]
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one hε r1
  refine ⟨2 * n, fun m v => DworkCongruence.ghost (m + p * m + 1) (fun V => DworkCongruence.Good ε (f (coeff m V)) (f (coeff (p * m) V))) (fun V h => ?_) (fun V a d d0 g => ?_)
    _ 0 U V le_add_self (by simp [X_dvd_iff, u]) hV⟩
  · apply DworkCongruence.Good.small <;> rw [X_pow_dvd_iff.1 h _ (by omega)] <;> simpa using hε.le
  obtain rfl | m0 := eq_or_ne m 0
  · simpa using g
  obtain ⟨w, hw, h⟩ := nr a
  simpa [m0, NeZero.ne p, apply_ite f] using g.add (DworkCongruence.good_term hr r1.le hw h l.le d0 v)

end ArtinSoluble.L.Op.EllipticFunctions
