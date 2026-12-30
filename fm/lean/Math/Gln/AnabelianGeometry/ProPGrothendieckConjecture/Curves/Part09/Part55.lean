import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part09
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.KummerCoveringDisc.RootOfUnityNorm

noncomputable section
namespace ProPGrothendieck.CurveTowers.O
open Polynomial
open scoped PowerSeries
open AbsoluteGrothendieck.L0 (Qb)
section
variable {k : Type} [Field k] {p : ℕ}
theorem eq_zero_of_artinSchreier_rational_solution (hp : p.Prime) (p2 : p ≠ 2) {P Q : k[X]} {c : k} (Q0 : Q ≠ 0) (h : P ^ p - P * Q ^ (p - 1) = C c * X ^ 2 * Q ^ p) : c = 0 := by
  by_contra c0
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.pos; omega⟩
  have n0 : 0 < n := by have := hp.two_le; omega
  have d := congrArg natDegree h
  rw [natDegree_mul (by simpa using c0) (pow_ne_zero _ Q0), natDegree_C_mul_X_pow _ _ c0, natDegree_pow, Nat.add_sub_cancel] at d
  have e : (P * Q ^ n).natDegree ≤ P.natDegree + n * Q.natDegree := natDegree_mul_le.trans (by rw [natDegree_pow])
  rcases le_or_gt P.natDegree Q.natDegree with l | l
  · have := natDegree_sub_le (P ^ (n + 1)) (P * Q ^ n)
    rw [d, natDegree_pow, le_max_iff] at this
    rcases this with o | o <;> nlinarith
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_pow]; nlinarith), natDegree_pow] at d
    have : n + 1 ∣ 2 := (Nat.dvd_add_left (Dvd.intro _ rfl)).1 (d ▸ Dvd.intro _ rfl)
    exact p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
theorem eq_zero_of_sum_mul_artinSchreier_root_pow [hp : Fact p.Prime] [CharP k p] (p2 : p ≠ 2) {W : k⟦X⟧} (hW : W ^ p - W = .X ^ 2) (P : Fin p → k[X]) (h : ∑ i, (P i : k⟦X⟧) * W ^ i.1 = 0) : P = 0 := by
  classical
  by_contra P0
  have am : ∀ a : k[X], algebraMap k[X] k⟦X⟧ a = a := fun a => by simp [PowerSeries.algebraMap_apply']
  have : FaithfulSMul k[X] k⟦X⟧ := (faithfulSMul_iff_algebraMap_injective _ _).2 fun a b e => Polynomial.coe_injective k (by rw [← am, ← am, e])
  have mo : (X ^ p - (X + C (X ^ 2)) : k[X][X]).Monic := monic_X_pow_sub (by rw [degree_X_add_C]; exact_mod_cast hp.1.one_lt)
  have ev : aeval W (X ^ p - (X + C (X ^ 2)) : k[X][X]) = 0 := by
    simp only [map_sub, map_add, map_pow, aeval_X, aeval_C, am, Polynomial.coe_X]; linear_combination hW
  have i : IsIntegral k[X] W := ⟨_, mo, ev⟩
  have d1 := minpoly.isIntegrallyClosed_dvd i ev
  have R0 : ofFn p P ≠ 0 := fun e => P0 (injective_ofFn p (by simpa using e))
  have d2 : minpoly k[X] W ∣ ofFn p P := minpoly.isIntegrallyClosed_dvd i (by
    rw [ofFn_eq_sum_monomial, map_sum]
    simpa [am] using h)
  have l : (minpoly k[X] W).natDegree < p := (natDegree_le_of_dvd d2 R0).trans_lt (ofFn_natDegree_lt hp.1.pos P)
  have l0 := minpoly.natDegree_pos i
  have m := minpoly.monic i
  generalize minpoly k[X] W = Q at *
  let E := AlgebraicClosure (FractionRing k[X])
  have ij : Function.Injective (algebraMap k[X] E) := by
    rw [IsScalarTower.algebraMap_eq k[X] (FractionRing k[X]) E]
    exact (algebraMap (FractionRing k[X]) E).injective.comp (IsFractionRing.injective _ _)
  have : CharP E p := charP_of_injective_algebraMap' k p
  have sp := IsAlgClosed.splits (Q.map (algebraMap k[X] E))
  have nc := sp.nextCoeff_eq_neg_sum_roots_of_monic (m.map _)
  have cd := sp.natDegree_eq_card_roots
  rw [nextCoeff_map ij] at nc
  rw [natDegree_map_eq_of_injective ij] at cd
  have rt : ∀ x ∈ (Q.map (algebraMap k[X] E)).roots, frobenius E p x = x + algebraMap k[X] E (X ^ 2) := fun x hx => by
    have := aeval_eq_zero_of_dvd_aeval_eq_zero d1 (show aeval x Q = 0 by rw [← eval_map_algebraMap]; exact isRoot_of_mem_roots hx)
    simp only [map_sub, map_add, aeval_X, aeval_C, map_pow (aeval x)] at this
    rw [frobenius_def]; linear_combination this
  have f := congrArg (frobenius E p) nc
  rw [map_neg, map_multiset_sum, Multiset.map_congr rfl rt, Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, ← cd, frobenius_def] at f
  have := eq_zero_of_artinSchreier_rational_solution hp.1 p2 (P := Q.nextCoeff) (c := -Q.natDegree) one_ne_zero (ij (by
    simp only [one_pow, mul_one, map_sub, map_mul, map_pow (algebraMap k[X] E) Q.nextCoeff, map_neg, map_natCast]
    rw [f, nc, nsmul_eq_mul]; ring))
  rw [neg_eq_zero, CharP.cast_eq_zero_iff k p] at this
  exact absurd (Nat.le_of_dvd l0 this) l.not_ge
end
theorem exists_valuationSubring_of_subring_prod {K S : Type} [Field K] [CommRing S] [IsDomain S] (Γ : Subring (K × S)) (fn : ∀ G, (0, G) ∈ Γ → G = 0) :
    ∃ U : ValuationSubring K, ∀ a G, (a, G) ∈ Γ → a ∈ U ∧ (U.valuation a < 1 ↔ G = 0) := by
  let f : Γ →+* K := (RingHom.fst _ _).comp Γ.subtype
  let P := RingHom.ker ((RingHom.snd K S).comp Γ.subtype)
  have : P.IsPrime := RingHom.ker_isPrime _
  have u : ∀ y : P.primeCompl, IsUnit (f y) := fun y => Ne.isUnit fun e => y.2 (fn y.1.1.2 (by
    have := y.1.2; rw [← show y.1.1.1 = 0 from e]; exact this))
  obtain ⟨U, h, lh⟩ := IsLocalRing.exists_factor_valuationRing (IsLocalization.lift (S := Localization.AtPrime P) u)
  refine ⟨U, fun a G m => ?_⟩
  have e : IsLocalization.lift (S := Localization.AtPrime P) u (algebraMap _ _ (⟨_, m⟩ : Γ)) = a := IsLocalization.lift_eq u _
  refine ⟨e ▸ h _, ?_⟩
  have := (isUnit_map_iff ((IsLocalization.lift (S := Localization.AtPrime P) u).codRestrict U.toSubring h) (algebraMap _ _ (⟨_, m⟩ : Γ))).trans (IsLocalization.AtPrime.isUnit_to_map_iff _ P _)
  replace this := (U.valuation_eq_one_iff ⟨_, h _⟩).symm.trans this
  simp only [e] at this
  have l : U.valuation a ≤ 1 := (U.valuation_le_one_iff _).2 (e ▸ h _)
  rw [lt_iff_le_and_ne, and_iff_right l, Ne, this]
  exact not_not
section
variable {p : ℕ} [hp : Fact p.Prime] {K k : Type} [Field K] [Algebra (Qb p) K] [Field k] {Γ : Subring (K × k⟦X⟧)} {U : ValuationSubring K} {B : Set K}
variable (p Γ B) in
def tlN : Prop := ∀ (ι : Type) [Fintype ι] (a : ι → K), (∀ i, a i ∈ B) → a ≠ 0 → ∃ c : Qb p, c ≠ 0 ∧ ∃ P : ι → k[X], P ≠ 0 ∧ ∀ i, (c • a i, (P i : k⟦X⟧)) ∈ Γ
omit hp in
theorem sum_mem_subring_prod_powerSeries {ι : Type} [Fintype ι] {a : ι → K} {G : ι → k⟦X⟧} (h : ∀ i, (a i, G i) ∈ Γ) : (∑ i, a i, ∑ i, G i) ∈ Γ := by
  rw [← Prod.mk.eta (p := (∑ i, a i, ∑ i, G i))]
  have := Γ.sum_mem (t := Finset.univ) fun i _ => h i
  convert this using 1
  ext1
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]
theorem exists_polynomial_reductions_smul_mem (hU : ∀ a G, (a, G) ∈ Γ → a ∈ U ∧ (U.valuation a < 1 ↔ G = 0)) (N : tlN p Γ B) {ι : Type} [Fintype ι] {x a : ι → K} {ξ : ι → k⟦X⟧} (hx : ∀ i, (x i, ξ i) ∈ Γ)
    (ind : ∀ P : ι → k[X], ∑ i, P i * ξ i = 0 → P = 0) {e b : K} (hb : b ∈ B) (b0 : b ≠ 0) (ha : ∀ i, a i ∈ B) (h : b * e = ∑ i, a i * x i) (eU : e ∈ U) :
    ∃ (c : Qb p) (Q : k[X]) (P : ι → k[X]), Q ≠ 0 ∧ (c • b, (Q : k⟦X⟧)) ∈ Γ ∧ (∀ i, (c • a i, (P i : k⟦X⟧)) ∈ Γ) ∧ (c • b * e, ∑ i, P i * ξ i) ∈ Γ := by
  obtain ⟨c, -, P, P0, hP⟩ := N (Option ι) (fun o => o.elim b a) (by rintro (_ | i); exacts [hb, ha i]) fun e => b0 (congrFun e none)
  have m : (c • b * e, ∑ i, P (some i) * ξ i) ∈ Γ := by
    rw [smul_mul_assoc, h, Finset.smul_sum]
    exact sum_mem_subring_prod_powerSeries fun i => by rw [← smul_mul_assoc]; exact Γ.mul_mem (hP (some i)) (hx i)
  refine ⟨c, P none, fun i => P (some i), fun Q0 => P0 ?_, hP none, fun i => hP (some i), m⟩
  have := ind _ ((hU _ _ m).2.1 (AbsoluteGenusZero.N.valuation_mul_lt_one_of_mem₇ U ((hU _ _ (hP none)).2.2 (by simp [Q0])) eU))
  funext o
  cases o
  exacts [Q0, congrFun this _]
theorem valuation_apply_apply_sub_lt_one [CharP k p] (p2 : p ≠ 2) (fn : ∀ G, (0, G) ∈ Γ → G = 0) (N : tlN p Γ B) (hc : ∀ c : Qb p, ‖c‖ ≤ 1 → ∃ γ, (algebraMap _ K c, .C γ) ∈ Γ ∧ (‖c‖ < 1 → γ = 0))
    (hs : ∀ γ, ∃ c : Qb p, ‖c‖ ≤ 1 ∧ (algebraMap _ K c, .C γ) ∈ Γ) {r w : K} {W : k⟦X⟧} {l : Qb p} (hr : (r, .X) ∈ Γ) (hw : (w, W) ∈ Γ) (hW : W ^ p - W = .X ^ 2) (hl : ‖l‖ < 1)
    {E : Set K} (hE : ∀ e ∈ E, ∃ b ∈ B, b ≠ 0 ∧ ∃ a : Fin p → K, (∀ i, a i ∈ B) ∧ b * e = ∑ i, a i * w ^ i.1) {δ : RingAut K} (dB : ∀ (c : Qb p), ∀ b ∈ B, δ (c • b) = c • b)
    (dw : δ w = 1 + w + algebraMap _ K l * w) : ∃ U : ValuationSubring K,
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
  refine ⟨U, fun c => ⟨⟨fun m => not_lt.1 fun o => ?_, fun o => ?_⟩, fun o => ?_⟩, (hU _ _ hw).1, ?_, ?_, fun e m eU => ?_, fun τ α β ht ⟨b, hb, b0, hβ⟩ tw e m eU => ?_⟩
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
end ProPGrothendieck.CurveTowers.O
