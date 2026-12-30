import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwenty.Part08
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part09.Part58

noncomputable section
namespace ProPGrothendieck.CurveTowers.T.L
open ProPGrothendieck.CurveTowers.O
open AbsoluteGrothendieck.L0 (Qb)
section
open Polynomial
open scoped PowerSeries
variable {p : ℕ} [hp : Fact p.Prime] {K k : Type} [Field K] [Algebra (Qb p) K] [Field k] {Γ : Subring (K × k⟦X⟧)} {B : Set K}
theorem valuation_map_map_sub_lt_one [CharP k p] (p2 : p ≠ 2) (fn : ∀ G, (0, G) ∈ Γ → G = 0) (N : tlN p Γ B) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → ∃ γ, (algebraMap _ K c, .C γ) ∈ Γ ∧ (‖c‖ < 1 → γ = 0))
    (hs : ∀ γ, ∃ c : Qb p, ‖c‖ ≤ 1 ∧ (algebraMap _ K c, .C γ) ∈ Γ) {r w : K} {W : k⟦X⟧} {l : Qb p} (hr : (r, .X) ∈ Γ) (hw : (w, W) ∈ Γ) (hW : W ^ p - W = .X ^ 2) (hl : ‖l‖ < 1)
    {E : Set K} (hE : ∀ e ∈ E, ∃ b ∈ B, b ≠ 0 ∧ ∃ a : Fin p → K, (∀ i, a i ∈ B) ∧ b * e = ∑ i, a i * w ^ i.1) {δ : RingAut K} (dB : ∀ (c : Qb p), ∀ b ∈ B, δ (c • b) = c • b)
    (dw : δ w = 1 + w + algebraMap _ K l * w) : ∃ U : ValuationSubring K, (∀ a G, (a, G) ∈ Γ → a ∈ U ∧ (U.valuation a < 1 ↔ G = 0)) ∧
    (∀ c : Qb p, (algebraMap _ K c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ K c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ U.valuation (δ w - w - 1) < 1 ∧
    (∀ a ∈ E, a ∈ U → δ a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
    ∀ (τ : RingAut K) (α : k) (β : K), (∀ a G, (a, G) ∈ Γ → (τ a, .rescale α G) ∈ Γ) → (∃ b ∈ B, b ≠ 0 ∧ b * β ∈ B) → τ w = w + β * (1 + algebraMap _ K l * w) →
      ∀ z ∈ E, z ∈ U → U.valuation (τ (τ z) - z) < 1 := by
  obtain ⟨U, hU⟩ := exists_valuationSubring_of_subring_prod Γ fn
  have un : ∀ a G, (a, G) ∈ Γ → G ≠ 0 → U.valuation a = 1 := fun a G m o => le_antisymm ((U.valuation_le_one_iff _).2 (hU a G m).1) (not_lt.1 (mt (hU a G m).2.1 o))
  have lw : (algebraMap _ K l * w, 0) ∈ Γ := by
    obtain ⟨γ, m, o⟩ := hc l hl.le
    simpa [o hl] using Γ.mul_mem m hw
  have rep : ∀ e ∈ E, e ∈ U → ∃ (b : K) (a : Fin p → K) (Q : k[X]) (P : Fin p → k[X]), Q ≠ 0 ∧ (b, (Q : k⟦X⟧)) ∈ Γ ∧ (∀ i, (a i, (P i : k⟦X⟧)) ∈ Γ) ∧ (b * e, ∑ i, P i * W ^ i.1) ∈ Γ ∧
      b * δ e = ∑ i, a i * δ w ^ i.1 := fun e m eU => by
    obtain ⟨b, hb, b0, a, ha, h⟩ := hE e m
    obtain ⟨c, Q, P, h1, h2, h3, h4⟩ := exists_polynomial_reductions_smul_mem hU N (fun i : Fin p => Γ.pow_mem hw i.1) (eq_zero_of_sum_mul_artinSchreier_root_pow p2 hW) hb b0 ha h eU
    refine ⟨_, _, Q, P, h1, h2, h3, h4, ?_⟩
    rw [← dB c b hb, ← map_mul, smul_mul_assoc, h, Finset.smul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← smul_mul_assoc, map_mul, dB c _ (ha i), map_pow]
  refine ⟨U, hU, fun c => ⟨⟨fun m => not_lt.1 fun o => ?_, fun o => ?_⟩, fun o => ?_⟩, (hU _ _ hw).1, ?_, ?_, fun e m eU => ?_, fun τ α β ht ⟨b, hb, b0, hβ⟩ tw e m eU => ?_⟩
  · have i : ‖c⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ o
    obtain ⟨γ, g, o'⟩ := hc _ i.le
    have := AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U ((hU _ _ g).2.2 (by simp [o' i])) m
    rw [← map_mul, inv_mul_cancel₀ (norm_pos_iff.1 (one_pos.trans o))] at this
    simp at this
  · obtain ⟨γ, g, -⟩ := hc c o
    exact (hU _ _ g).1
  · obtain ⟨γ, g, -⟩ := hc c o
    refine un _ _ (Γ.sub_mem hr g) fun e => ?_
    have := congrArg (PowerSeries.coeff 1) e
    simp at this
  · exact (hU _ _ (Γ.sub_mem (Γ.sub_mem (Γ.pow_mem hw p) hw) (Γ.pow_mem hr 2))).2.2 (sub_eq_zero.2 hW)
  · rw [dw, show 1 + w + algebraMap _ K l * w - w - 1 = algebraMap _ K l * w by ring]
    exact (hU _ _ lw).2.2 rfl
  · obtain ⟨b, a, Q, P, Q0, h2, h3, h4, h5⟩ := rep e m eU
    have Q1 : (Q : k⟦X⟧) ≠ 0 := by simpa using Q0
    constructor
    · have : b * δ e ∈ U := h5 ▸ sum_mem fun i _ => mul_mem (hU _ _ (h3 i)).1 (pow_mem (dw ▸ add_mem (add_mem (one_mem _) (hU _ _ hw).1) (hU _ _ lw).1) _)
      rwa [← U.valuation_le_one_iff, map_mul, un _ _ h2 Q1, one_mul, U.valuation_le_one_iff] at this
    rintro A rfl
    set A := Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1})
    let T := (Γ ⊓ A.comap (RingHom.fst K k⟦X⟧)).map (RingHom.snd _ _)
    have pT : ∀ P : k[X], (P : k⟦X⟧) ∈ T := fun P => by
      induction P using Polynomial.induction_on' with
      | add P Q h h' => rw [Polynomial.coe_add]; exact add_mem h h'
      | monomial n γ =>
        obtain ⟨c, o, g⟩ := hs γ
        rw [← C_mul_X_pow_eq_monomial, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X]
        exact T.mul_mem ⟨_, ⟨g, Subring.subset_closure (.inr ⟨c, o, rfl⟩)⟩, rfl⟩ (T.pow_mem ⟨_, ⟨hr, Subring.subset_closure (.inl (.inl rfl))⟩, rfl⟩ _)
    have wT : W ∈ T := ⟨_, ⟨hw, Subring.subset_closure (.inl (.inr rfl))⟩, rfl⟩
    obtain ⟨⟨b1, Q'⟩, ⟨g1, a1⟩, e1⟩ := pT Q
    obtain ⟨⟨b2, Q''⟩, ⟨g2, a2⟩, e2⟩ := (sum_mem fun i _ => mul_mem (pT (P i)) (pow_mem wT i.1) : ∑ i, P i * W ^ i.1 ∈ T)
    obtain rfl : Q' = _ := e1
    obtain rfl : Q'' = _ := e2
    refine ⟨b1, a1, b2, a2, un _ _ g1 Q1, ?_⟩
    rw [show e * b1 - b2 = (b1 - b) * e + (b * e - b2) by ring]
    exact Valuation.map_add_lt _ (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U ((hU _ _ (Γ.sub_mem g1 h2)).2.2 (sub_self _)) eU) ((hU _ _ (Γ.sub_mem h4 g2)).2.2 (sub_self _))
  have l1 : (1 + algebraMap _ K l * w, 1) ∈ Γ := by simpa using Γ.add_mem (x := (1, 1)) Γ.one_mem lw
  have tm : (β * (1 + algebraMap _ K l * w), .rescale α W - W) ∈ Γ := by
    have := Γ.sub_mem (ht _ _ hw) hw
    rwa [tw, Prod.mk_sub_mk, add_sub_cancel_left] at this
  have βU : β ∈ U := by
    have := (hU _ _ tm).1
    rwa [← U.valuation_le_one_iff, map_mul, un _ _ l1 one_ne_zero, mul_one, U.valuation_le_one_iff] at this
  obtain ⟨c, Q, P, Q0, h2, -, h4⟩ := exists_polynomial_reductions_smul_mem hU N (ι := Unit) (x := fun _ => 1) (ξ := fun _ => 1) (a := fun _ => b * β) (fun _ => Γ.one_mem)
    (fun P o => funext fun i => by simpa using o) hb b0 (fun _ => hβ) (by simp) βU
  have e1 : (P () : k⟦X⟧) = Q * (.rescale α W - W) := by
    have := Γ.sub_mem (Γ.mul_mem h4 l1) (Γ.mul_mem h2 tm)
    simp only [Prod.mk_mul_mk, Prod.mk_sub_mk, mul_assoc, sub_self] at this
    simpa [sub_eq_zero] using fn _ this
  have : CharP k⟦X⟧ p := charP_of_injective_ringHom (PowerSeries.C_injective (R := k)) p
  have e2 := congrArg (PowerSeries.rescale α) hW
  rw [map_sub, map_pow, map_pow, PowerSeries.rescale_X] at e2
  have a2 := eq_zero_of_artinSchreier_rational_solution hp.1 p2 (P := P ()) (c := α ^ 2 - 1) Q0 (Polynomial.coe_injective k (by
    have q : (Q : k⟦X⟧) ^ p = Q * Q ^ (p - 1) := by rw [← pow_succ', Nat.sub_add_cancel hp.1.pos]
    simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_X, e1, mul_pow, sub_pow_char, q, map_sub, map_pow, map_one, Polynomial.coe_one]
    linear_combination (Q * Q ^ (p - 1) : k⟦X⟧) * (e2 - hW)))
  have t2 : ∀ a G, (a, G) ∈ Γ → (τ (τ a), G) ∈ Γ := fun a G m => by
    have := ht _ _ (ht _ _ m)
    rwa [PowerSeries.rescale_rescale, ← sq, sub_eq_zero.1 a2, PowerSeries.rescale_one, RingHom.id_apply] at this
  obtain ⟨b, a, Q, P, Q0, h2, -, h4, -⟩ := rep e m eU
  have Q1 : (Q : k⟦X⟧) ≠ 0 := by simpa using Q0
  have := (hU _ _ (Γ.sub_mem (Γ.mul_mem h2 (t2 _ _ h4)) (Γ.mul_mem (t2 _ _ h2) h4))).2.2 (sub_self _)
  simp only [Prod.mk_mul_mk, map_mul τ] at this
  rwa [show b * (τ (τ b) * τ (τ e)) - τ (τ b) * (b * e) = b * τ (τ b) * (τ (τ e) - e) by ring, map_mul, map_mul, un _ _ h2 Q1, un _ _ (t2 _ _ h2) Q1, one_mul, one_mul] at this
end
open PowerSeries Finset IntermediateField AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [Algebra (Qb p) K] {R : Subalgebra (Qb p) K} {d : Derivation (Qb p) K K} {z : K → ℂ_[p]} {r : K}
theorem exists_seriesExpansion_approx (h : tlP R d z r) {ε : ℝ} (e : 0 < ε) (n : ℕ) : ∀ f : ℂ_[p]⟦X⟧, (∀ i ≥ n, ‖coeff i f‖ ≤ ε) → ∃ a ∈ R, a ∈ (Qb p)⟮r⟯ ∧ ∀ i, ‖coeff i (f - seriesExpansionOfElement d z a)‖ ≤ ε := by
  induction n with
  | zero => exact fun f o => ⟨0, zero_mem _, zero_mem _, fun i => by rw [show seriesExpansionOfElement d z 0 = 0 from map_zero h.hom, sub_zero]; exact o i i.zero_le⟩
  | succ n ih =>
    intro f o
    obtain ⟨c, hc⟩ := exists_algebraic_norm_sub_lt (coeff n f) e
    have m := R.smul_mem (pow_mem h.rm n) c
    obtain ⟨a, aR, ar, ha⟩ := ih (f - seriesExpansionOfElement d z (c • r ^ n)) fun i l => by
      have : seriesExpansionOfElement d z r ^ n = ((Polynomial.X + Polynomial.C (z r)) ^ n : Polynomial _) := by rw [h.par, add_comm]; simp
      rw [h.smul (pow_mem h.rm n), h.pow h.rm, this, map_sub, coeff_C_mul, Polynomial.coeff_coe, Polynomial.coeff_X_add_C_pow]
      rcases l.eq_or_lt with rfl | l
      · simpa using hc.le
      · simpa [Nat.choose_eq_zero_of_lt l] using o i l
    exact ⟨_, add_mem m aR, add_mem (smul_mem _ (pow_mem (mem_adjoin_simple_self _ r) n)) ar, fun i => by rw [h.add m aR, ← sub_sub]; exact ha i⟩
theorem tlP_powerSeries_derivative_property (h : tlP R d z r) (p2 : p ≠ 2) (zr : ‖z r‖ < 1) {Y : K} (mY : Y ∈ R) {l : Qb p} (l0 : l ≠ 0) (hl : (1 + l) ^ p = 1) {η : ℂ_[p]⟦X⟧} (hf : derivative (R := _) (seriesExpansionOfElement d z Y) = η * seriesExpansionOfElement d z Y)
    (f0 : ‖z Y - 1‖ < ‖(p : ℂ_[p]) * l‖) (h1 : ‖coeff 1 η + 2 * l‖ < ‖(l : ℂ_[p])‖) (hn : ∀ n ≠ 1, ‖coeff n η‖ * 3 ^ (n + 1) < ‖(l : ℂ_[p])‖) {L : IntermediateField (Qb p) K} (rL : r ∈ L)
    (hL : ∀ a ∈ R, a ∈ L → ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z a)) {δ : RingAut K} (dL : ∀ a ∈ L, δ a = a) (dY : δ Y = (1 + algebraMap _ K l) * Y) {E : Set K}
    (hE : ∀ e ∈ E, ∃ (N : ℕ) (c : ℕ → K), (∀ j, c j ∈ L) ∧ e = ∑ j ∈ range N, c j * Y ^ j) {w : K} (hw : w = l⁻¹ • (Y - 1)) : ∃ U : ValuationSubring K, (∀ g ∈ L, g ≠ 0 → ∀ c : Qb p, c ≠ 0 → ∃ g' ∈ (Qb p)⟮r⟯, c⁻¹ • (g' / g - 1) ∈ U) ∧
    (∀ c : Qb p, (algebraMap _ K c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ K c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ U.valuation (δ w - w - 1) < 1 ∧
    (∀ a ∈ E, a ∈ U → δ a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
    ∀ (τ : RingAut K) (g : padicAbsGaloisGroup p) (M : ℝ), (∀ a ∈ R, τ a ∈ R) → (∀ c, τ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∀ a ∈ R, z (τ a) = g • z a) → (∀ c, ‖c‖ ≤ 1 → ‖g c - c‖ < 1) →
      (∀ n, ‖coeff 1 (seriesExpansionOfElement d z (τ^[n] r))‖ ≤ M) → (∀ n ≥ 2, ‖coeff n (seriesExpansionOfElement d z (τ r))‖ < 1) → g l = l → (∃ b ∈ L, τ Y = b * Y) → ∀ a ∈ E, a ∈ U → U.valuation (τ (τ a) - a) < 1 := by
  obtain ⟨k, _, _, Γ, fn, N, hc, hs, hr, gi, g2, gt⟩ := h.gam zr
  have l1 := AbsoluteGenusZero.N.norm_lt_one_of_one_add_pow_prime_eq_one hl
  have lc : (l : ℂ_[p]) ≠ 0 := (map_ne_zero (algebraMap (Qb p) ℂ_[p])).2 l0
  have lK : algebraMap _ K l ≠ 0 := (map_ne_zero _).2 l0
  have l1' : ‖(l : ℂ_[p])‖ < 1 := by rwa [PadicComplex.norm_extends]
  have hlK : (1 + algebraMap _ K l) ^ p = 1 := by simpa using congrArg (algebraMap _ K) hl
  obtain ⟨s1, s2, s3⟩ := series_estimate_of_derivative_eq p2 l1' (norm_pow_pred_eq_inv_of_one_add_pow_eq_one lc l1' (by simpa [PadicComplex.coe_eq] using congrArg (algebraMap _ ℂ_[p]) hl)) hf (by rwa [constantCoeff_seriesExpansionOfElement]) h1 hn
  have Yw : Y = 1 + algebraMap _ K l * w := by rw [hw, Algebra.smul_def, map_inv₀]; field_simp; ring
  have mw : w ∈ R := hw ▸ R.smul_mem (sub_mem mY (one_mem _)) _
  obtain ⟨W, hW⟩ := gi w mw fun n => by
    rw [hw, h.smul (sub_mem mY (one_mem _)), h.sub mY (one_mem _), h.one, coeff_C_mul, norm_mul, PadicComplex.norm_extends, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 l0)]
    simpa using s1 n
  have p0 : (p : Qb p) ≠ 0 := Nat.cast_ne_zero.2 hp.1.ne_zero
  have eW : W ^ p - W = X ^ 2 := by
    have m1 := sub_mem (one_mem _) (pow_mem mY p)
    have m := g2 _ (R.smul_mem m1 (p * l)⁻¹) fun n => by
      have o : (p : ℂ_[p]) * l ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 hp.1.ne_zero) lc
      have := s3 n
      rw [← div_lt_one (norm_pos_iff.2 o), ← norm_div, ← norm_neg] at this
      refine (congrArg norm ?_).trans_lt this
      rw [h.smul m1, h.sub (one_mem _) (pow_mem mY p), h.one, h.pow mY, PadicComplex.coe_eq, map_inv₀, map_mul, map_natCast, ← PadicComplex.coe_eq]
      simp only [map_sub, map_add, coeff_C_mul]
      have := left_ne_zero_of_mul o
      field_simp
      ring
    obtain ⟨γ, ml, o⟩ := hc l l1.le
    rw [o l1, map_zero] at ml
    obtain ⟨q, hq⟩ := AbsoluteGenusZero.N.exists_one_add_mul_pow_prime_pow_eq₂ hp.1 (l := (⟨_, ml⟩ : Γ)) (Subtype.ext (Prod.ext (by simpa using hlK) (by simp))) ⟨_, hW⟩ 0
    replace hq := congrArg (fun x : Γ => x.1.1) hq
    simp at hq
    have := Γ.sub_mem (Γ.add_mem (Γ.sub_mem (Γ.pow_mem hW p) hW) (Γ.mul_mem ml q.2)) m
    refine sub_eq_zero.1 (fn _ ?_)
    convert this using 1
    refine Prod.ext ?_ (by simp)
    have : (p : K) ≠ 0 := by simpa using (map_ne_zero (algebraMap _ K)).2 p0
    simp [Yw, hq, Algebra.smul_def]
    field_simp
    ring
  let B : Subalgebra (Qb p) K :=
    { carrier := {b | (b ∈ R ∧ ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z b)) ∧ δ b = b}
      mul_mem' := fun ⟨⟨m, _, o⟩, e⟩ ⟨⟨m', _, o'⟩, e'⟩ => ⟨⟨mul_mem m m', _, h.mul m m' ▸ o.mul (by norm_num) o'⟩, by rw [map_mul, e, e']⟩
      add_mem' := fun ⟨⟨m, _, o⟩, e⟩ ⟨⟨m', _, o'⟩, e'⟩ => ⟨⟨add_mem m m', _, h.add m m' ▸ (o.mono (le_max_left _ _)).add (by norm_num) (o'.mono (le_max_right _ _))⟩, by rw [map_add, e, e']⟩
      algebraMap_mem' := fun c => ⟨⟨R.algebraMap_mem c, _, h.con c ▸ isBoundedOnDisc_C _⟩, dL _ (L.algebraMap_mem c)⟩ }
  have LB : ∀ e ∈ L, ∃ b ∈ B, b ≠ 0 ∧ b * e ∈ B := fun e m => by
    obtain ⟨q, q0, hq⟩ := h.den e
    have qL : Polynomial.aeval r q ∈ L := Algebra.adjoin_le (S := L.toSubalgebra) (Set.singleton_subset_iff.2 rL) (Polynomial.aeval_mem_adjoin_singleton _ _)
    exact ⟨_, ⟨⟨(h.nz q0).1, hL _ (h.nz q0).1 qL⟩, dL _ qL⟩, fun o => (h.nz q0).2 (o ▸ map_zero h.hom), ⟨hq, hL _ hq (mul_mem qL m)⟩, dL _ (mul_mem qL m)⟩
  have YB : Y ^ p ∈ B := ⟨⟨pow_mem mY p, _, h.pow mY p ▸ s2⟩, by rw [map_pow, dY, mul_pow, hlK, one_mul]⟩
  obtain ⟨U, hU, u1, u2, u3, u4, u5, u6⟩ := valuation_map_map_sub_lt_one (B := B) (E := E) (δ := δ) p2 fn (fun ι _ a ha => N ι a fun i => (ha i).1) hc hs hr hW eW l1 (fun e m => by
    obtain ⟨n, c, hc, rfl⟩ := hE e m
    let S := Submodule.span B (Set.range fun i : Fin p => w ^ i.1)
    have : ∃ b ∈ B, b ≠ 0 ∧ b * ∑ j ∈ range n, c j * Y ^ j ∈ S := by
      refine sum_induction _ (fun e => ∃ b ∈ B, b ≠ 0 ∧ b * e ∈ S) (fun x y ⟨b, m, o, e⟩ ⟨b', m', o', e'⟩ => ⟨_, mul_mem m m', mul_ne_zero o o', ?_⟩) ⟨1, one_mem _, one_ne_zero, by simp⟩ fun j _ => ?_
      · convert S.add_mem (S.smul_mem ⟨_, m'⟩ e) (S.smul_mem ⟨_, m⟩ e') using 1
        simp only [Subalgebra.smul_def, smul_eq_mul]; ring
      obtain ⟨b, m, o, e⟩ := LB _ (hc j)
      have : Y ^ (j % p) ∈ S := by
        rw [Yw, add_comm, add_pow]
        refine sum_mem fun i hi => ?_
        convert S.smul_mem (algebraMap _ B l ^ i * (j % p).choose i) (Submodule.subset_span ⟨⟨i, (Nat.lt_succ_iff.1 (mem_range.1 hi)).trans_lt (Nat.mod_lt _ hp.1.pos)⟩, rfl⟩) using 1
        simp [Subalgebra.smul_def]; ring
      refine ⟨b, m, o, ?_⟩
      convert S.smul_mem ⟨_, mul_mem e (pow_mem YB (j / p))⟩ this using 1
      simp only [Subalgebra.smul_def, smul_eq_mul]
      rw [mul_assoc (b * c j), ← pow_mul, ← pow_add, Nat.div_add_mod, mul_assoc]
    obtain ⟨b, m, o, e⟩ := this
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 e
    exact ⟨b, m, o, fun i => a i, fun i => (a i).2, ha.symm⟩) (fun c b m => (B.smul_mem m c).2) (by
    apply mul_left_cancel₀ lK
    rw [Yw, map_add, map_mul, map_one, dL _ (L.algebraMap_mem l)] at dY
    linear_combination dY)
  refine ⟨U, fun g m g0 c c0 => ?_, u1, u2, u3, u4, u5, fun τ g M tR tc tz ig t1 t2 gl ⟨b, bL, hb⟩ => ?_⟩
  · obtain ⟨q, q0, hq⟩ := h.den g
    have qr : Polynomial.aeval r q ∈ (Qb p)⟮r⟯ := algebra_adjoin_le_adjoin _ _ (Polynomial.aeval_mem_adjoin_singleton _ _)
    have q1 : Polynomial.aeval r q ≠ 0 := fun o => (h.nz q0).2 (o ▸ map_zero h.hom)
    generalize Polynomial.aeval r q = b at qr q1 hq
    obtain ⟨M, hM⟩ := hL _ hq (mul_mem (adjoin_simple_le_iff.2 rL qr) m)
    obtain ⟨e, e0, P, P0, hP⟩ := N Unit (fun _ => b * g) (fun _ => ⟨hq, M, hM⟩) fun o => mul_ne_zero q1 g0 (congrFun o ())
    have v1 : U.valuation (e • (b * g)) = 1 := le_antisymm ((U.valuation_le_one_iff _).2 (hU _ _ (hP ())).1) (not_lt.1 fun o => P0 (funext fun _ => by simpa using (hU _ _ (hP ())).2.1 o))
    have n0 : 0 < ‖c / e‖ := norm_pos_iff.2 (div_ne_zero c0 e0)
    obtain ⟨n, hn⟩ := hM.ev n0
    obtain ⟨a, aR, ar, ha⟩ := exists_seriesExpansion_approx h n0 n _ fun i o => (hn i o).le
    obtain ⟨G, mG⟩ := gi _ (R.smul_mem (sub_mem hq aR) (c / e)⁻¹) fun i => by
      rw [h.smul (sub_mem hq aR), h.sub hq aR, coeff_C_mul, norm_mul, PadicComplex.norm_extends, norm_inv, inv_mul_le_iff₀ n0, mul_one]
      exact ha i
    refine ⟨a / b, div_mem ar qr, ?_⟩
    have e1 : c⁻¹ • (a / b / g - 1) * e • (b * g) = -((c / e)⁻¹ • (b * g - a)) := by
      have := (map_ne_zero (algebraMap _ K)).2 c0
      have := (map_ne_zero (algebraMap _ K)).2 e0
      simp only [Algebra.smul_def, map_inv₀, map_div₀]
      field_simp
      ring
    rw [← U.valuation_le_one_iff, ← mul_one (U.valuation _), ← v1, ← map_mul, e1, v1, U.valuation_le_one_iff]
    exact neg_mem (hU _ _ mG).1
  obtain ⟨α, ha⟩ := gt τ g tR tc tz ig (h.t1 tR tc tz t1) t2
  refine u6 τ α ((b - 1) / algebraMap _ K l) ha (LB _ (div_mem (sub_mem bL (one_mem _)) (L.algebraMap_mem l))) ?_
  rw [Yw, map_add, map_mul, map_one, tc, gl] at hb
  field_simp
  linear_combination hb
theorem seriesDerivative_mid (h : tlP R d z r) (p2 : p ≠ 2) (zr : ‖z r‖ < 1) {Y : K} (mY : Y ∈ R) {l : Qb p} (l0 : l ≠ 0) (hl : (1 + l) ^ p = 1) {η : ℂ_[p]⟦X⟧} (hf : derivative (R := _) (seriesExpansionOfElement d z Y) = η * seriesExpansionOfElement d z Y)
    (f0 : ‖z Y - 1‖ < ‖(p : ℂ_[p]) * l‖) (h1 : ‖coeff 1 η + 2 * l‖ < ‖(l : ℂ_[p])‖) (hn : ∀ n ≠ 1, ‖coeff n η‖ * 3 ^ (n + 1) < ‖(l : ℂ_[p])‖) {L : IntermediateField (Qb p) K} (rL : r ∈ L)
    (hL : ∀ a ∈ R, a ∈ L → ∃ M, isBoundedOnDisc (3 / 2) M (seriesExpansionOfElement d z a)) {δ : RingAut K} (dL : ∀ a ∈ L, δ a = a) (dY : δ Y = (1 + algebraMap _ K l) * Y) {E : Set K}
    (hE : ∀ e ∈ E, ∃ (N : ℕ) (c : ℕ → K), (∀ j, c j ∈ L) ∧ e = ∑ j ∈ range N, c j * Y ^ j) {g : K} (gL : g ∈ L) (g0 : g ≠ 0) : ∃ g' ∈ (Qb p)⟮r⟯, ∃ w, w = l⁻¹ • (g' / g * Y - 1) ∧ ∃ U : ValuationSubring K,
    (∀ c : Qb p, (algebraMap _ K c ∈ U ↔ ‖c‖ ≤ 1) ∧ (‖c‖ ≤ 1 → U.valuation (r - algebraMap _ K c) = 1)) ∧ w ∈ U ∧ U.valuation (w ^ p - w - r ^ 2) < 1 ∧ U.valuation (δ w - w - 1) < 1 ∧
    (∀ a ∈ E, a ∈ U → δ a ∈ U ∧ ∀ A, A = Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}) → ∃ b ∈ A, ∃ b' ∈ A, U.valuation b = 1 ∧ U.valuation (a * b - b') < 1) ∧
    ∀ (τ : RingAut K) (g : padicAbsGaloisGroup p) (M : ℝ), (∀ a ∈ R, τ a ∈ R) → (∀ c, τ (algebraMap _ _ c) = algebraMap _ _ (g c)) → (∀ a ∈ R, z (τ a) = g • z a) → (∀ c, ‖c‖ ≤ 1 → ‖g c - c‖ < 1) →
      (∀ n, ‖coeff 1 (seriesExpansionOfElement d z (τ^[n] r))‖ ≤ M) → (∀ n ≥ 2, ‖coeff n (seriesExpansionOfElement d z (τ r))‖ < 1) → g l = l → (∃ b ∈ L, τ Y = b * Y) → ∀ a ∈ E, a ∈ U → U.valuation (τ (τ a) - a) < 1 := by
  obtain ⟨U, ap, u1, u2, u3, u4, u5, u6⟩ := tlP_powerSeries_derivative_property h p2 zr mY l0 hl hf f0 h1 hn rL hL dL dY hE rfl
  obtain ⟨g', m, hu⟩ := ap g gL g0 (l * l) (mul_ne_zero l0 l0)
  have l1 := AbsoluteGenusZero.N.norm_lt_one_of_one_add_pow_prime_eq_one hl
  have lK : algebraMap _ K l ≠ 0 := (map_ne_zero _).2 l0
  have lU := (u1 l).1.2 l1.le
  have ls : U.valuation (algebraMap _ K l) < 1 := (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 (.inr fun o => by
    rw [← map_inv₀, (u1 _).1, norm_inv] at o
    exact o.not_gt ((one_lt_inv₀ (norm_pos_iff.2 l0)).2 l1))
  have du := dL _ (smul_mem (x := (l * l)⁻¹) L (sub_mem (div_mem (adjoin_simple_le_iff.2 rL m) gL) (one_mem _)))
  have ew : l⁻¹ • (g' / g * Y - 1) = l⁻¹ • (Y - 1) + algebraMap _ K l * ((l * l)⁻¹ • (g' / g - 1) * Y) := by
    simp only [Algebra.smul_def, map_inv₀, map_mul]
    field_simp
    ring
  have YU : Y ∈ U := by
    rw [show Y = 1 + algebraMap _ K l * l⁻¹ • (Y - 1) by rw [Algebra.smul_def, map_inv₀]; field_simp; ring]
    exact add_mem (one_mem _) (mul_mem lU u2)
  generalize (l * l)⁻¹ • (g' / g - 1) = u at hu du ew
  generalize l⁻¹ • (Y - 1) = w at *
  have s1 := AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U ls (mul_mem hu YU)
  have rU : r ∈ U := by simpa using ((u1 0).2 (by simp)).le
  have sw : ∀ b ∈ Subring.closure ({r, w} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}), b ∈ U ∧ ∃ b' ∈ Subring.closure ({r, w + algebraMap _ K l * (u * Y)} ∪ algebraMap (Qb p) K '' {c | ‖c‖ ≤ 1}), U.valuation (b' - b) < 1 := fun b o => by
    induction o using Subring.closure_induction with
    | mem x o =>
      rcases o with (rfl | rfl) | ⟨c, o, rfl⟩
      · exact ⟨rU, _, Subring.subset_closure (.inl (.inl rfl)), by simp⟩
      · exact ⟨u2, _, Subring.subset_closure (.inl (.inr rfl)), by rwa [add_sub_cancel_left]⟩
      · exact ⟨(u1 c).1.2 o, _, Subring.subset_closure (.inr ⟨c, o, rfl⟩), by simp⟩
    | zero => exact ⟨zero_mem _, 0, zero_mem _, by simp⟩
    | one => exact ⟨one_mem _, 1, one_mem _, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, x', a1, a2⟩ := a
      obtain ⟨b, y', b1, b2⟩ := b
      exact ⟨add_mem a b, _, add_mem a1 b1, by rw [add_sub_add_comm]; exact Valuation.map_add_lt _ a2 b2⟩
    | neg x _ a =>
      obtain ⟨a, x', a1, a2⟩ := a
      exact ⟨neg_mem a, _, neg_mem a1, by rwa [neg_sub_neg, Valuation.map_sub_swap]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, x', a1, a2⟩ := a
      obtain ⟨b, y', b1, b2⟩ := b
      refine ⟨mul_mem a b, _, mul_mem a1 b1, ?_⟩
      rw [show x' * y' - x * y = (x' - x) * ((y' - y) + y) + (y' - y) * x by ring]
      exact Valuation.map_add_lt _ (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U a2 (add_mem ((U.valuation_le_one_iff _).1 b2.le) b)) (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U b2 a)
  have wU := add_mem u2 (mul_mem lU (mul_mem hu YU))
  refine ⟨g', m, _, ew.symm, U, u1, wU, ?_, ?_, fun a o aU => ⟨(u5 a o aU).1, ?_⟩, u6⟩
  · obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (⟨_, wU⟩ : U) ⟨w, u2⟩ p
    have := congrArg Subtype.val hq
    push_cast at this
    rw [show (w + algebraMap _ K l * (u * Y)) ^ p - (w + algebraMap _ K l * (u * Y)) - r ^ 2 = (w ^ p - w - r ^ 2) + algebraMap _ K l * (u * Y) * (q - 1) by linear_combination this]
    exact Valuation.map_add_lt _ u3 (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U s1 (sub_mem q.2 (one_mem _)))
  · rw [map_add, map_mul, map_mul, du, dY, dL _ (L.algebraMap_mem l), show δ w + algebraMap _ K l * (u * ((1 + algebraMap _ K l) * Y)) - (w + algebraMap _ K l * (u * Y)) - 1 =
      (δ w - w - 1) + algebraMap _ K l * (u * Y) * algebraMap _ K l by ring]
    exact Valuation.map_add_lt _ u4 (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U s1 lU)
  rintro _ rfl
  obtain ⟨b, mb, b', mb', v1, v2⟩ := (u5 a o aU).2 _ rfl
  obtain ⟨-, c, mc, hc⟩ := sw b mb
  obtain ⟨-, c', mc', hc'⟩ := sw b' mb'
  refine ⟨c, mc, c', mc', v1 ▸ Valuation.map_eq_of_sub_lt _ (v1 ▸ hc), ?_⟩
  rw [show a * c - c' = (c - b) * a + (a * b - b') - (c' - b') by ring]
  exact Valuation.map_sub_lt _ (Valuation.map_add_lt _ (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U hc aU) v2) hc'
end ProPGrothendieck.CurveTowers.T.L
