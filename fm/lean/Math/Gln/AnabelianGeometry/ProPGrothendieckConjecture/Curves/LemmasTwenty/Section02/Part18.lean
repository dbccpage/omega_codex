import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Section12.Lemmas
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part06.Part26

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.B
open IntermediateField Polynomial ProPGrothendieck.SurfaceActionLimitTower.A ProPGrothendieck.FinitelyGeneratedFields
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {V : ValuationSubring F} {s : F}
theorem eq_zero_of_valuation_lt_one_of_Pl (h : IsPlaceTrivialOnConstants k V) {a : F} {c : k} (l : V.valuation a < 1) (l' : V.valuation (a - algebraMap k F c) < 1) : c = 0 :=
  place_residue_unique h (d := 0) l' (by simpa using l)
theorem valuation_mul_lt_one_of_mem₂ (l : V.valuation s < 1) {a : F} (m : a ∈ V) : V.valuation (s * a) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 m)).trans_lt l
theorem exists_mul_pow_mem_place [IsAlgClosed k] (t : F) [Algebra.IsAlgebraic k⟮t⟯ F] (h : IsPlaceTrivialOnConstants k V) (l : V.valuation s < 1) (s0 : s ≠ 0) (a : F) : ∃ N : ℕ, a * s ^ N ∈ V := by
  have m : s ∈ V := (V.valuation_le_one_iff _).1 l.le
  let S : ValuationSubring F :=
    { carrier := {x | ∃ N : ℕ, x * s ^ N ∈ V}
      mul_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert mul_mem a b using 1; ring⟩
      one_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨i, a⟩ ⟨j, b⟩ => ⟨i + j, by convert add_mem (mul_mem a (pow_mem m j)) (mul_mem b (pow_mem m i)) using 1; ring⟩
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨i, a⟩ => ⟨i, by convert neg_mem a using 1; ring⟩
      mem_or_inv_mem' := fun x => (V.mem_or_inv_mem x).imp (fun o => ⟨0, by simpa using o⟩) fun o => ⟨0, by simpa using o⟩ }
  have le : ∀ x ∈ V, x ∈ S := fun x o => ⟨0, by simpa using o⟩
  by_contra n
  obtain ⟨c, o⟩ := place_exists_residue (V := S) t ⟨fun e => n (show a ∈ S by rw [e]; trivial), fun x a => le x (h.2 x a)⟩ (le s m)
  rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂] at o
  obtain rfl := eq_zero_of_valuation_lt_one_of_Pl h l ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (o.imp id (mt (le _))))
  rw [map_zero, sub_zero] at o
  exact o.elim s0 fun o => o ⟨1, by simp [s0]⟩
theorem mem_place_of_mul_mem_of_div_mem [IsAlgClosed k] (t : F) [Algebra.IsAlgebraic k⟮t⟯ F] (h : IsPlaceTrivialOnConstants k V) (l : V.valuation s < 1) (s0 : s ≠ 0) (A : Subring F) (hA : ∀ x ∈ A, x ∈ V) {a : F}
    (H : ∀ b ∈ A, a * b ∈ A → V.valuation b < 1 → b / s ∈ A ∧ a * b / s ∈ A) {b : F} (m : b ∈ A) (b0 : b ≠ 0) (m' : a * b ∈ A) : a ∈ V := by
  obtain ⟨N, o⟩ := exists_mul_pow_mem_place t h l s0 b⁻¹
  have u : ∀ b ≠ 0, a * b ∈ A → b⁻¹ ∈ V → a ∈ V := fun b b0 m' o => by simpa [b0] using mul_mem (hA _ m') o
  induction N generalizing b with
  | zero => exact u b b0 m' (by simpa using o)
  | succ N ih =>
    by_contra n
    obtain ⟨x, y⟩ := H b m m' ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr (mt (u b b0 m') n)))
    exact n (ih x (div_ne_zero b0 s0) (by rwa [← mul_div_assoc]) (by convert o using 1; field))
def huG (h : IsPlaceTrivialOnConstants k V) (l : V.valuation s < 1) : Subring (F × PowerSeries k) where
  carrier := {x | ∀ n : ℕ, ∃ P : k[X], PowerSeries.X ^ n ∣ x.2 - (P : PowerSeries k) ∧ ∃ r ∈ V, x.1 = aeval s P + s ^ n * r}
  mul_mem' := fun {x y} a b n => by
    have m : s ∈ V := (V.valuation_le_one_iff _).1 l.le
    obtain ⟨P, p1, r, p2, p3⟩ := a n
    obtain ⟨Q, q1, r', q2, q3⟩ := b n
    refine ⟨P * Q, ?_, _, add_mem (add_mem (mul_mem p2 (place_aeval_mem h m Q)) (mul_mem q2 (place_aeval_mem h m P))) (mul_mem (pow_mem m n) (mul_mem p2 q2)), ?_⟩
    · convert (p1.mul_right y.2).add (q1.mul_left P) using 1
      simp only [Prod.snd_mul, Polynomial.coe_mul]; ring
    · rw [Prod.fst_mul, p3, q3, map_mul]; ring
  one_mem' := fun n => ⟨1, by simp, 0, zero_mem _, by simp⟩
  add_mem' := fun {x y} a b n => by
    obtain ⟨P, p1, r, p2, p3⟩ := a n
    obtain ⟨Q, q1, r', q2, q3⟩ := b n
    refine ⟨P + Q, ?_, _, add_mem p2 q2, ?_⟩
    · convert p1.add q1 using 1
      simp only [Prod.snd_add, Polynomial.coe_add]; ring
    · rw [Prod.fst_add, p3, q3, map_add]; ring
  zero_mem' := fun n => ⟨0, by simp, 0, zero_mem _, by simp⟩
  neg_mem' := fun {x} a n => by
    obtain ⟨P, p1, r, p2, p3⟩ := a n
    refine ⟨-P, ?_, _, neg_mem p2, ?_⟩
    · convert p1.neg_right using 1
      simp only [Prod.snd_neg, Polynomial.coe_neg]; ring
    · rw [Prod.fst_neg, p3, map_neg]; ring
variable (h : IsPlaceTrivialOnConstants k V) (l : V.valuation s < 1)
theorem algebraMap_C_mem_huG (c : k) : (algebraMap k F c, PowerSeries.C c) ∈ huG h l := fun _ => ⟨C c, by simp, 0, zero_mem _, by simp⟩
theorem div_algebraMap_mem_huG (c : k) {a f} (m : (a, f) ∈ huG h l) : (a / algebraMap k F c, f * PowerSeries.C c⁻¹) ∈ huG h l := by
  rw [div_eq_mul_inv, ← map_inv₀]
  exact mul_mem m (algebraMap_C_mem_huG h l c⁻¹)
theorem eq_zero_of_zero_mem_huG (s0 : s ≠ 0) {f : PowerSeries k} (m : ((0 : F), f) ∈ huG h l) : f = 0 := by
  have sV : s ∈ V := (V.valuation_le_one_iff _).1 l.le
  have key : ∀ (n : ℕ) (P : k[X]) r, r ∈ V → 0 = aeval s P + s ^ n * r → ∀ d < n, P.coeff d = 0 := fun n => by
    induction n with
    | zero => intro _ _ _ _ d o; omega
    | succ n ih =>
      intro P r m e d o
      have e' : s * (aeval s P.divX + s ^ n * r) - algebraMap k F (-P.coeff 0) = 0 := by
        conv at e => rw [← X_mul_divX_add P]
        simp only [map_add, map_mul, aeval_X, aeval_C, map_neg] at e ⊢
        linear_combination -e
      have c0 := eq_zero_of_valuation_lt_one_of_Pl h (valuation_mul_lt_one_of_mem₂ l (add_mem (place_aeval_mem h sV P.divX) (mul_mem (pow_mem sV n) m))) (by rw [e']; simp)
      rw [c0, map_zero, sub_zero] at e'
      rcases d with _ | d
      · exact neg_eq_zero.1 c0
      · rw [← coeff_divX]
        exact ih _ r m ((mul_eq_zero.1 e').resolve_left s0).symm d (by omega)
  ext n
  obtain ⟨P, p1, r, p2, p3⟩ := m (n + 1)
  simpa [key _ P r p2 p3 n n.lt_succ_self] using PowerSeries.X_pow_dvd_iff.1 p1 n n.lt_succ_self
theorem ringHom_apply_mem_huG (s0 : s ≠ 0) (A : Subring F) (hA : ∀ x ∈ A, x ∈ V) (m : s ∈ A) (φ : A →+* PowerSeries k) (e : φ ⟨s, m⟩ = PowerSeries.X) (ec : ∀ (a : A) c, a.1 = algebraMap _ _ c → φ a = PowerSeries.C c)
    (H : ∀ a : A, ∃ b, (a.1 - algebraMap k F b) / s ∈ A) (a : A) : (a.1, φ a) ∈ huG h l := fun n => by
  induction n generalizing a with
  | zero => exact ⟨0, by simp, a, hA _ a.2, by simp⟩
  | succ n ih =>
    obtain ⟨b, o⟩ := H a
    obtain ⟨P, ⟨q, p1⟩, r, p2, p3⟩ := ih ⟨_, o⟩
    have := ec (a - ⟨s, m⟩ * ⟨_, o⟩) b (by simp [mul_div_cancel₀, s0])
    rw [map_sub, map_mul, e] at this
    simp only [div_eq_iff s0] at p1 p3
    refine ⟨C b + X * P, ⟨q, ?_⟩, r, p2, ?_⟩
    · simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
      linear_combination this + PowerSeries.X * p1
    · simp only [map_add, map_mul, aeval_X, aeval_C]
      linear_combination p3
theorem map_mem_huG (ρ : F →+* F) (g : k →+* k) (e : ∀ c, ρ (algebraMap k F c) = algebraMap k F (g c)) (es : ρ s = s) (eV : ∀ a ∈ V, ρ a ∈ V) {a f} (m : (a, f) ∈ huG h l) :
    (ρ a, PowerSeries.map g f) ∈ huG h l := fun n => by
  obtain ⟨P, p1, r, p2, p3⟩ := m n
  refine ⟨P.map g, ?_, _, eV r p2, ?_⟩
  · simpa [Polynomial.polynomial_map_coe] using map_dvd (PowerSeries.map g) p1
  · simp only at p3 ⊢
    rw [p3, map_add, map_mul, map_pow, map_aeval_eq_aeval_map (φ := g) (RingHom.ext fun c => (e c).symm), es]
end
theorem exists_scaling_coeff_norm_le_one {k : Type} [NormedField k] {f : PowerSeries k} {r : ℝ} (r0 : 0 < r) (h : IsGreatest (Set.range fun n => ‖PowerSeries.coeff n f‖) r) :
    ∃ c : k, c ≠ 0 ∧ ‖c‖ = r ∧ (∀ n, ‖PowerSeries.coeff n (f * PowerSeries.C c⁻¹)‖ ≤ 1) ∧ ∃ n, ‖PowerSeries.coeff n (f * PowerSeries.C c⁻¹)‖ = 1 := by
  obtain ⟨⟨n, e⟩, u⟩ := h
  have e : ‖PowerSeries.coeff n f‖ = r := e
  refine ⟨PowerSeries.coeff n f, norm_pos_iff.1 (by rwa [e]), e, fun i => ?_, n, ?_⟩ <;> rw [PowerSeries.coeff_mul_C, norm_mul, norm_inv, e]
  · exact mul_inv_le_one_of_le₀ (u ⟨i, rfl⟩) r0.le
  · exact mul_inv_cancel₀ r0.ne'
theorem exists_valuationSubring_centered_at_prime {C F : Type} [CommRing C] [Field F] (P : Ideal C) [P.IsPrime] (f : C →+* F) (h : ∀ x ∉ P, f x ≠ 0) :
    ∃ R : ValuationSubring F, ∀ x, f x ∈ R ∧ (x ∉ P → (f x)⁻¹ ∈ R) ∧ (x ∈ P → f x ≠ 0 → (f x)⁻¹ ∉ R) := by
  let f' := IsLocalization.lift (S := Localization.AtPrime P) (M := P.primeCompl) (g := f) fun y => IsUnit.mk0 _ (h y y.2)
  have e : ∀ x, f' (algebraMap _ _ x) = f x := IsLocalization.lift_eq _
  obtain ⟨R, m, lo⟩ := IsLocalRing.exists_factor_valuationRing f'
  refine ⟨R, fun x => ⟨e x ▸ m _, fun o => ?_, fun o x0 i => ?_⟩⟩
  · obtain ⟨y, hy⟩ := ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P x).2 o).exists_right_inv
    have := congrArg f' hy
    rw [map_mul, e, map_one] at this
    exact eq_inv_of_mul_eq_one_right this ▸ m y
  · refine (IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime P) P x).1 (lo.1 _ (IsUnit.of_mul_eq_one ⟨_, i⟩ (Subtype.ext ?_))) o
    show f' _ * (f x)⁻¹ = 1
    rw [e, mul_inv_cancel₀ x0]
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {V : ValuationSubring F} {s : F} (h : IsPlaceTrivialOnConstants (Qb p) V) (l : V.valuation s < 1)
def huD (R : ValuationSubring F) : Prop := (∀ c : Qb p, algebraMap _ F c ∈ R ↔ ‖c‖ ≤ 1) ∧ ∀ a f, (a, f) ∈ huG h l → (∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) → a ∈ R ∧ ∀ n, ‖PowerSeries.coeff n f‖ = 1 → a⁻¹ ∈ R
theorem exists_huD (s0 : s ≠ 0) (O : ValuationSubring (Qb p)) (hO : ∀ c, c ∈ O ↔ ‖c‖ ≤ 1) : ∃ R, huD h l R := by
  let C := (huG h l).comap (RingHom.prodMap (RingHom.id F) (PowerSeries.map O.subtype))
  let π : C →+* PowerSeries (IsLocalRing.ResidueField O) := (PowerSeries.map (IsLocalRing.residue O)).comp ((RingHom.snd _ _).comp C.subtype)
  have := RingHom.ker_isPrime π
  have kr : ∀ x : C, x ∈ RingHom.ker π ↔ ∀ n, ‖(PowerSeries.coeff n x.1.2).1‖ < 1 := fun x => by
    rw [RingHom.mem_ker, PowerSeries.ext_iff]
    refine forall_congr' fun n => ?_
    show IsLocalRing.residue O (PowerSeries.coeff n x.1.2) = 0 ↔ _
    rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, hO, norm_inv, not_le, one_lt_inv_iff₀, norm_pos_iff]
    exact ⟨fun o => o.elim (fun o => by simp [o]) And.right, fun o => or_iff_not_imp_left.2 fun n => ⟨n, o⟩⟩
  obtain ⟨R, hR⟩ := exists_valuationSubring_centered_at_prime (RingHom.ker π) ((RingHom.fst _ _).comp C.subtype) fun x o e => o ((kr x).2 fun n => by
    have m : (x.1.1, PowerSeries.map O.subtype x.1.2) ∈ huG h l := x.2
    have e : x.1.1 = 0 := e
    rw [e] at m
    have : (PowerSeries.coeff n x.1.2).1 = 0 := by simpa using congrArg (PowerSeries.coeff n) (eq_zero_of_zero_mem_huG h l s0 m)
    simp [this])
  have key : ∀ a f, (a, f) ∈ huG h l → (∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) → a ∈ R ∧ (∀ n, ‖PowerSeries.coeff n f‖ = 1 → a⁻¹ ∈ R) ∧ ((∀ n, ‖PowerSeries.coeff n f‖ < 1) → a ≠ 0 → a⁻¹ ∉ R) := fun a f m o => by
    let f' : PowerSeries O := PowerSeries.mk fun n => ⟨_, (hO _).2 (o n)⟩
    have e : PowerSeries.map O.subtype f' = f := by ext n; simp [f']
    obtain ⟨a1, a2, a3⟩ := hR ⟨(a, f'), show (a, PowerSeries.map O.subtype f') ∈ huG h l from e ▸ m⟩
    rw [kr] at a2 a3
    simp only [f', PowerSeries.coeff_mk] at a2 a3
    exact ⟨a1, fun n u => a2 fun w => (w n).ne u, a3⟩
  have cc : ∀ (c : Qb p) n, ‖PowerSeries.coeff n (PowerSeries.C c)‖ ≤ ‖c‖ := fun c n => by rw [PowerSeries.coeff_C]; split_ifs <;> simp
  refine ⟨R, fun c => ⟨fun m => not_lt.1 fun o => ?_, fun o => (key _ _ (algebraMap_C_mem_huG h l c) fun n => (cc c n).trans o).1⟩, fun a f m o => ⟨(key a f m o).1, (key a f m o).2.1⟩⟩
  have u : ∀ n, _ < (1 : ℝ) := fun n => (cc c⁻¹ n).trans_lt (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ o)
  exact (key _ _ (algebraMap_C_mem_huG h l c⁻¹) fun n => (u n).le).2.2 u (by simpa using norm_pos_iff.1 (one_pos.trans o)) (by simpa using m)
theorem mem_iff_abv_le_one_of_mul_mem {R} (d : huD h l R) (v : AbsoluteValue F ℝ) (A : Subring F) (H : ∀ a ∈ A, ∃ f, (a, f) ∈ huG h l ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n f‖) (v a))
    {a b : F} (m : b ∈ A) (b0 : b ≠ 0) (m' : a * b ∈ A) : a ∈ R ↔ v a ≤ 1 := by
  have key : ∀ x ∈ A, x ≠ 0 → ∃ c : Qb p, c ≠ 0 ∧ ‖c‖ = v x ∧ x / algebraMap _ F c ∈ R ∧ algebraMap _ F c / x ∈ R := fun x m x0 => by
    obtain ⟨f, f1, f2⟩ := H x m
    obtain ⟨c, c0, c1, c2, n, c3⟩ := exists_scaling_coeff_norm_le_one (v.pos x0) f2
    have := d.2 _ _ (div_algebraMap_mem_huG h l c f1) c2
    exact ⟨c, c0, c1, this.1, inv_div x _ ▸ this.2 n c3⟩
  by_cases a0 : a = 0
  · simp [a0]
  obtain ⟨c, c0, c1, c2, c3⟩ := key b m b0
  obtain ⟨e, e0, e1, e2, e3⟩ := key _ m' (mul_ne_zero a0 b0)
  have c0' := (_root_.map_ne_zero (algebraMap _ F)).2 c0
  have e0' := (_root_.map_ne_zero (algebraMap _ F)).2 e0
  have : v a = ‖e / c‖ := by rw [norm_div, e1, c1, map_mul, mul_div_cancel_right₀ _ (v.pos b0).ne']
  rw [this, ← d.1, map_div₀]
  exact ⟨fun o => by convert mul_mem o (mul_mem c2 e3) using 1; field, fun o => by convert mul_mem o (mul_mem e2 c3) using 1; field⟩
omit h l in
theorem mem_disc_of_series_coeff_le_one (t : F) [Algebra.IsAlgebraic (Qb p)⟮t⟯ F] {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {M W} (dk : L.IsDiscParameter₂ v D M W s) : ∃ (V : ValuationSubring F) (h : IsPlaceTrivialOnConstants (Qb p) V) (l : V.valuation s < 1), s ≠ 0 ∧ (∀ a ∈ W.A, a ∈ V) ∧
    (∀ a ∈ W.A, ∃ b, (a - algebraMap (Qb p) F b) / s ∈ W.A) ∧ (∀ a ∈ W.A, ∃ f, (a, f) ∈ huG h l ∧ IsGreatest (Set.range fun n => ‖PowerSeries.coeff n f‖) (v a) ∧ ∀ c, ‖c‖ < 1 → Summable fun n => PowerSeries.coeff n f * c ^ n) ∧
    ∀ a ∈ M, v a ≤ 1 → ∀ f, (a, f) ∈ huG h l → (∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) → (∀ c, ‖c‖ < 1 → Summable fun n => PowerSeries.coeff n f * c ^ n) → a ∈ W.A := by
  obtain ⟨-, un, mem, -, fr, m, φ, e, k1, k2, k3⟩ := dk
  have sc : ∀ c, s - algebraMap (Qb p) F c ≠ 0 := fun c o => by
    simpa [e, PowerSeries.coeff_C] using congrArg (PowerSeries.coeff 1) ((k1 ⟨s, m⟩).1 c (sub_eq_zero.1 o))
  obtain ⟨V, sz, l⟩ := k2 0 (by simp)
  have k0 := (k3 V 0 sz l).2
  have s0 := sc 0
  rw [map_zero, sub_zero] at l k0 s0
  have aV : ∀ V, L.PlaceLiesInLocalDisc p W V → ∀ a ∈ W.A, a ∈ V := fun V sz a o => ((mem a).1 o).2.2 V sz
  have ex := ringHom_apply_mem_huG sz.1 l s0 W.A (aV V sz) m φ e (fun a => (k1 a).1) fun a => (k0 a).imp fun _ o => o.2.2
  refine ⟨V, sz.1, l, s0, aV V sz, fun a o => (k0 ⟨a, o⟩).imp fun _ o => o.2.2, fun a o => ⟨_, ex ⟨a, o⟩, (k1 ⟨a, o⟩).2.1, fun c c1 => ?_⟩, fun a o a1 f f1 f2 f3 => (mem a).2 ⟨o, a1, fun V' sz' => ?_⟩⟩
  · obtain ⟨V', a1, a2⟩ := k2 c c1
    obtain ⟨b, a3, -⟩ := (k3 V' c a1 a2).2 ⟨a, o⟩
    exact a3.summable
  obtain ⟨c, c1, c2⟩ := sz'.2 s m
  have c2 := c2 un.2.1
  obtain ⟨b, b1, b2, b3⟩ := (fr a o).1
  refine mem_place_of_mul_mem_of_div_mem t sz'.1 c1 (sc c) W.A (aV V' sz') (fun b b1 b3 b4 => ?_) b1 b2 b3
  obtain ⟨x, x1, x2, x3⟩ := (k3 V' c sz' c1).2 ⟨b, b1⟩
  obtain ⟨y, y1, -, y3⟩ := (k3 V' c sz' c1).2 ⟨_, b3⟩
  obtain rfl := eq_zero_of_valuation_lt_one_of_Pl sz'.1 b4 x2
  have q : (a * b - a * b, φ ⟨_, b3⟩ - f * φ ⟨b, b1⟩) ∈ huG sz.1 l := sub_mem (ex ⟨_, b3⟩) (mul_mem f1 (ex ⟨b, b1⟩))
  rw [sub_self] at q
  have ns : ∀ f : PowerSeries (Qb p), (∀ n, ‖PowerSeries.coeff n f‖ ≤ 1) → Summable fun n => ‖PowerSeries.coeff n f * c ^ n‖ := fun f o =>
    .of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [norm_mul, norm_pow]; exact mul_le_of_le_one_left (by positivity) (o n)) (summable_geometric_of_lt_one (norm_nonneg c) c2)
  have pr := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm' (ns f f2) (f3 c c2) (ns _ fun n => ((k1 ⟨b, b1⟩).2.1.2 ⟨n, rfl⟩).trans ((mem b).1 b1).2.1) x1.summable
  obtain rfl : y = 0 := by
    rw [x1.tsum_eq, mul_zero] at pr
    rw [← y1.tsum_eq, pr, sub_eq_zero.1 (eq_zero_of_zero_mem_huG sz.1 l s0 q)]
    refine tsum_congr fun n => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x o => by rw [← show x.1 + x.2 = n by simpa using o]; ring
  exact ⟨by simpa using x3, by simpa using y3⟩
end ProPGrothendieck.CurveTowers.T.B
