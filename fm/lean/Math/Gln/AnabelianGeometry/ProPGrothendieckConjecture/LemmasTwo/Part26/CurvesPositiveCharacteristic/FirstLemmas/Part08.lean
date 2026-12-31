import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part14
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part15
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.FirstLemmas.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part04.Part12

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
open ProPGrothendieck.CurveTowers ProPGrothendieck.CurveTowers.F ProPGrothendieck.CurveTowers.G Finset Module
open AbsoluteGrothendieck.L0 (Qb)
section
variable {A B I : Type} [CommMonoid A] [AddCommMonoid B] {P : A → B → Prop} (h1 : P 1 0) (hm : ∀ {a a' b b'}, P a b → P a' b' → P (a * a') (b + b'))
include h1 hm
theorem op_prod (s : Finset I) {f : I → A} {h : I → B} (o : ∀ i, P (f i) (h i)) : P (∏ i ∈ s, f i) (∑ i ∈ s, h i) := by
  induction s using Finset.cons_induction with
  | empty => simpa
  | cons i s _ ih => rw [prod_cons, sum_cons]; exact hm (o i) ih
theorem op_pow {a : A} {b : B} (o : P a b) (n : ℕ) : P (a ^ n) (n • b) := by
  simpa using op_prod h1 hm (range n) fun _ => o
theorem rel_prod_pow_sum_nsmul [Fintype I] {f : I → A} {h : I → B} (o : ∀ i, P (f i) (h i)) (c : I → ℕ) : P (∏ i, f i ^ c i) (∑ i, c i • h i) :=
  op_prod h1 hm _ fun i => op_pow h1 hm (o i) _
end
theorem rel_pow_apply_pow_apply {k k' F E : Type} [Field k] [Field k'] [Field F] [Field E] [Algebra k F] [Algebra k' E] {P : F → E → Prop} {σ : F ≃ₐ[k] F} {γ : E ≃ₐ[k'] E} (hs : ∀ {a b}, P a b → P (σ a) (γ b))
    {a b} (o : P a b) (j : ℕ) : P ((σ ^ j) a) ((γ ^ j) b) := by
  induction j with
  | zero => exact o
  | succ j ih => rw [pow_succ', pow_succ']; exact hs ih

theorem subset_span_range_and_exists_linearIndependent_ker {k k' E V : Type} [Field k] [Field k'] [AddCommGroup E] [Module k E] [Module k' E] [AddCommGroup V] [Module k' V] [FiniteDimensional k' V] {U : Set E} [FiniteDimensional k (Submodule.span k U)]
    (Φ : V →ₗ[k'] E) {m : ℕ} (hm : finrank k (Submodule.span k U) = m) (hV : finrank k' V = 2 * m) (hU : ∀ c, Φ c ∈ U) (h1 : ∀ n (c : Fin n → V), LinearIndependent k' c → (∀ t, Φ (c t) = 0) → n ≤ m)
    (h2 : ∀ n (c : Fin n → V), LinearIndependent k' (Φ ∘ c) → LinearIndependent k (Φ ∘ c)) : U ⊆ Submodule.span k (Set.range Φ) ∧ ∃ c : Fin m → V, LinearIndependent k' c ∧ ∀ t, Φ (c t) = 0 := by
  have a := h1 _ _ ((finBasis k' Φ.ker).linearIndependent.map' _ Φ.ker.ker_subtype) fun t => (finBasis k' Φ.ker t).2
  choose c hc using fun t => (finBasis k' Φ.range t).2
  have b := finrank_span_eq_card (h2 _ c ((funext hc : Φ ∘ c = _) ▸ (finBasis k' Φ.range).linearIndependent.map' _ Φ.range.ker_subtype))
  have l : Submodule.span k (Set.range (Φ ∘ c)) ≤ Submodule.span k U := Submodule.span_mono (Set.range_subset_iff.2 fun t => hU _)
  have l' := Submodule.finrank_mono l
  have s := Φ.finrank_range_add_finrank_ker
  rw [Fintype.card_fin] at b
  refine ⟨Submodule.subset_span.trans ((Submodule.eq_of_le_of_finrank_eq l (by omega)).ge.trans (Submodule.span_mono (Set.range_comp_subset_range _ _))), ?_⟩
  let e := finBasisOfFinrankEq k' Φ.ker (n := m) (by omega)
  exact ⟨_, e.linearIndependent.map' _ Φ.ker.ker_subtype, fun t => (e t).2⟩

section
variable {p : ℕ} [Fact p.Prime] {k F E : Type} [Field k] [Field F] [Algebra (Qb p) F] [Field E] [Algebra k E]
  {v : AbsoluteValue F ℝ} {D : Derivation (Qb p) F F} {L : IntermediateField (Qb p) F} {ρ : Qb p → k} {d : Derivation k E E} {r : F → E} {x a b f f' : F} {h h' : E} {ζ η : Qb p}
  (na : IsNonarchimedean v) (vc : ∀ c : Qb p, v (algebraMap _ F c) = ‖c‖) (re : IsResidueFieldOf v D L ρ d r) (sm : IsSmoothWithCoordinate v D L x) (dx : D x = 1) (z : IsPrimitiveRoot ζ p)
variable (v L r) in
def opP (η : Qb p) (f : F) (h : E) : Prop := ∃ a ∈ L, ∃ G ∈ L, v G ≤ 1 ∧ f = a ^ p * (1 + η ^ p • G) ∧ r G = h
include sm vc in
theorem op_val (m : a ∈ L) (o : a ≠ 0) : ∃ c : Qb p, c ≠ 0 ∧ v a = ‖c‖ ∧ v (c⁻¹ • a) = 1 := by
  obtain ⟨N, ϖ, -, n1, -, n2⟩ := sm.2.1 {⟨a, m⟩}
  obtain ⟨n, hn⟩ := (n2 _ (n1 _ (mem_singleton_self _))).1 o
  rw [← norm_zpow] at hn
  have := hn ▸ v.pos o
  exact ⟨_, norm_pos_iff.1 this, hn, by rw [abv_smul_eq_norm_mul vc, norm_inv, hn, inv_mul_cancel₀ this.ne']⟩
include vc in
theorem abv_pow_smul_le_and_lt_one (l : ‖η‖ < 1) (o : v a ≤ 1) : v (η ^ p • a) ≤ ‖η‖ ^ p ∧ v (η ^ p • a) < 1 :=
  have : v (η ^ p • a) ≤ ‖η‖ ^ p := by rw [abv_smul_eq_norm_mul vc, norm_pow]; exact mul_le_of_le_one_right (by positivity) o
  ⟨this, this.trans_lt (pow_lt_one₀ (norm_nonneg _) l (Fact.out : p.Prime).ne_zero)⟩
include na
theorem op_u (o : v a < 1) : v (1 + a) = 1 := (abv_eq_of_abv_sub_lt₂ na (b := 1) (by simpa using o)).trans v.map_one
include re in
theorem op_eq (a : absValueIntegerSubring v na L) (m : a + b ∈ L) (o : v b < 1) : r (a + b) = absValueResidueHom na re a :=
  ((absValueResidueHom na re).map_add a ⟨b, (add_mem_cancel_left a.2.1).1 m, o.le⟩).trans (add_eq_left.2 ((absValueResidueHom_eq_zero_iff na re _).2 o))
include re in
theorem op_p1 : opP v L r η 1 0 := ⟨1, one_mem _, 0, zero_mem _, by simp, by simp, (absValueResidueHom na re).map_zero⟩
include vc
include re in
theorem reduction_relation_mul (l : ‖η‖ < 1) : opP v L r η f h → opP v L r η f' h' → opP v L r η (f * f') (h + h') := by
  rintro ⟨a, ma, G, mG, G1, rfl, rfl⟩ ⟨a', ma', G', mG', G1', rfl, rfl⟩
  have s := (abv_pow_smul_le_and_lt_one vc l ((integralElementsSubring₂ na).mul_mem G1 G1')).2
  have m := add_mem (add_mem mG mG') (L.smul_mem (mul_mem mG mG') (x := η ^ p))
  exact ⟨_, mul_mem ma ma', _, m, abv_add_le_of_le_of_le na (abv_add_le_of_le_of_le na G1 G1') s.le, by simp only [Algebra.smul_def]; ring, (op_eq na re (⟨G, mG, G1⟩ + ⟨G', mG', G1'⟩) m s).trans (map_add _ _ _)⟩
include z
theorem op_w (o : v a ≤ 1) : ∃ s, v s < 1 ∧ (1 + (ζ - 1) • a) ^ p = 1 + (ζ - 1) ^ p • (a ^ p - a + s) := by
  obtain ⟨κ, k, k1, k2⟩ := exists_smul_p_eq_pow_smul_abv_eq_one na vc z
  have p1 := (norm_sub_one_pos_and_lt_one z).2
  have t : ∀ {a}, v a ≤ 1 → v ((ζ - 1) • a) < 1 := fun o => (abv_smul_eq_norm_mul vc _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) p1 o)
  obtain ⟨c, c1, e⟩ := exists_one_add_pow_prime_eq₂ na (Fact.out : p.Prime) (t o).le
  refine ⟨(κ + 1) * a + (ζ - 1) • (a * a * (κ * c)), abv_add_lt_of_lt_of_lt na ((v.map_mul _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (v.nonneg _) (k2.trans_lt p1) o))
    (t ((integralElementsSubring₂ na).mul_mem (mul_mem o o) (mul_mem k1.le c1))), ?_⟩
  rw [e]
  simp only [Algebra.smul_def, map_pow, mul_pow] at k ⊢
  linear_combination a * (1 + algebraMap (Qb p) F (ζ - 1) * a * c) * k
include re in
theorem exists_reduction_relation_pow_sub (β : E) : ∃ w ∈ L, w ≠ 0 ∧ opP v L r (ζ - 1) (w ^ p) (β ^ p - β) := by
  obtain ⟨e, rfl⟩ := absValueResidueHom_surjective na re β
  obtain ⟨s, s1, k⟩ := op_w na vc z e.2.2
  have m : 1 + (ζ - 1) • e.1 ∈ L := add_mem (one_mem _) (L.smul_mem e.2.1)
  have m' : e.1 ^ p - e + s ∈ L := by
    rw [← inv_smul_smul₀ (pow_ne_zero p (norm_pos_iff.1 (norm_sub_one_pos_and_lt_one z).1)) (_ + s), ← sub_eq_iff_eq_add'.2 k]
    exact L.smul_mem (sub_mem (pow_mem m _) (one_mem _))
  have u := op_u na ((abv_smul_eq_norm_mul vc _ _).trans_lt (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (norm_sub_one_pos_and_lt_one z).2 e.2.2))
  exact ⟨_, m, v.ne_zero_iff.1 (u ▸ one_ne_zero), 1, one_mem _, _, m', abv_add_le_of_le_of_le na (e ^ p - e).2.2 s1.le, by rw [k, one_pow, one_mul], (op_eq na re (e ^ p - e) m' s1).trans (by rw [map_sub, map_pow])⟩
include sm
omit [Field E] in
theorem exists_root_of_reduction_relation_pow (l' : ‖ζ - 1‖ ≤ ‖η‖) (l : ‖η‖ < 1) (m : b ∈ L) (b0 : b ≠ 0) : opP v L r η (b ^ p) h → ∃ G ∈ L, ∃ e : absValueIntegerSubring v na L, r G = h ∧ ∀ H, (1 + η • e.1) ^ p = 1 + η ^ p • H → G = H := by
  rintro ⟨a, ma, G, mG, G1, e, rfl⟩
  have pp := (Fact.out : p.Prime).ne_zero
  have h0 := (norm_sub_one_pos_and_lt_one z).1.trans_le l'
  have a0 : a ^ p ≠ 0 := left_ne_zero_of_mul (e ▸ pow_ne_zero p b0)
  rw [mul_comm, ← div_eq_iff a0, ← div_pow] at e
  have mu := sub_mem (div_mem m ma) (one_mem L)
  generalize b / a = u at *
  have u1 : v u = 1 := (pow_eq_one_iff_of_nonneg (v.nonneg _) pp).1 (by rw [← map_pow, e, op_u na (abv_pow_smul_le_and_lt_one vc l G1).2])
  have : v (u - 1) ≤ ‖η‖ := not_lt.1 fun q => by
    obtain ⟨c, c0, c1, c2⟩ := op_val vc sm mu (v.pos_iff.1 (h0.trans q))
    have c3 := abv_sub_le_of_le_of_le na u1.le v.map_one.le
    rw [c1] at q c3
    obtain ⟨s, k1, k2⟩ := a0_bin na vc z (l'.trans q.le) c3 v.map_one.le c2.le
    replace k2 : v s < 1 := (mul_lt_iff_lt_one_left (h0.trans q)).1 (k2.trans_lt (l'.trans_lt q))
    rw [smul_inv_smul₀ c0, add_sub_cancel, e, one_pow, add_right_inj] at k1
    have := (abv_pow_smul_le_and_lt_one vc l G1).1
    rw [k1, abv_smul_eq_norm_mul vc, abv_eq_of_abv_sub_lt₂ na (a := _ + s) (b := (c⁻¹ • (u - 1)) ^ p) (by simpa [c2] using k2), map_pow, c2, one_pow, mul_one, norm_pow] at this
    exact (pow_lt_pow_left₀ q h0.le pp).not_ge this
  refine ⟨G, mG, ⟨η⁻¹ • (u - 1), L.smul_mem mu, by rwa [abv_smul_eq_norm_mul vc, norm_inv, inv_mul_le_one₀ h0]⟩, rfl, fun H k => ?_⟩
  rw [smul_inv_smul₀ (norm_pos_iff.1 h0), add_sub_cancel, e, add_right_inj] at k
  exact smul_right_injective F (pow_ne_zero p (norm_pos_iff.1 h0)) k
include re
theorem op_st (l' : ‖ζ - 1‖ < ‖η‖) (l : ‖η‖ < 1) (m : b ∈ L) (b0 : b ≠ 0) (o : opP v L r η (b ^ p) h) : ∃ β, h = β ^ p := by
  obtain ⟨G, mG, e, rfl, k⟩ := exists_root_of_reduction_relation_pow na vc sm z l'.le l m b0 o
  obtain ⟨s, k1, k2⟩ := a0_bin na vc z l'.le l.le v.map_one.le e.2.2
  obtain rfl := k _ (one_pow (M := F) p ▸ k1)
  exact ⟨_, (op_eq na re (e ^ p) mG ((mul_lt_iff_lt_one_left ((norm_sub_one_pos_and_lt_one z).1.trans l')).1 (k2.trans_lt l'))).trans (map_pow _ _ _)⟩
theorem op_wp (m : b ∈ L) (b0 : b ≠ 0) (o : opP v L r (ζ - 1) (b ^ p) h) : IsArtinSchreierValue p h := by
  obtain ⟨G, mG, e, rfl, k⟩ := exists_root_of_reduction_relation_pow na vc sm z le_rfl (norm_sub_one_pos_and_lt_one z).2 m b0 o
  obtain ⟨s, s1, k1⟩ := op_w na vc z e.2.2
  obtain rfl := k _ k1
  exact ⟨_, (op_eq na re (e ^ p - e) mG s1).trans (by rw [map_sub, map_pow])⟩
omit z vc re
include dx
theorem logDeriv_mem_absValueIntegerSubring (m : f ∈ L) : D f / f ∈ absValueIntegerSubring v na L := ⟨div_mem (sm.2.2.2.2 f m).1 m, (map_div₀ v _ _).trans_le (div_le_one_of_le₀ (by simpa [dx] using (sm.2.2.2.2 f m).2) (v.nonneg _))⟩
include re
theorem reduction_logDeriv_mul (o : f ∈ L ∧ f ≠ 0 ∧ r (D f / f) = h) (o' : f' ∈ L ∧ f' ≠ 0 ∧ r (D f' / f') = h') : f * f' ∈ L ∧ f * f' ≠ 0 ∧ r (D (f * f') / (f * f')) = h + h' := by
  obtain ⟨m, a, rfl⟩ := o
  obtain ⟨m', a', rfl⟩ := o'
  refine ⟨mul_mem m m', mul_ne_zero a a', (congrArg r ?_).trans ((absValueResidueHom na re).map_add ⟨_, logDeriv_mem_absValueIntegerSubring na sm dx m⟩ ⟨_, logDeriv_mem_absValueIntegerSubring na sm dx m'⟩)⟩
  simp only [D.leibniz, smul_eq_mul, Subring.coe_add]
  field_simp
  ring
theorem residue_logDeriv_eq_logDeriv_residue_smul (m : f ∈ L) {c : Qb p} (c0 : c ≠ 0) (o : v (c • f) = 1) : r (D f / f) = d (r (c • f)) / r (c • f) := by
  have m' := L.smul_mem m (x := c)
  have k := re.1 _ m' _ (logDeriv_mem_absValueIntegerSubring na sm dx m').1 o.le (logDeriv_mem_absValueIntegerSubring na sm dx m').2
  rw [eq_div_iff fun e => (k.2.2.1.1 e).ne o, k.2.2.2, mul_comm, ← mul_div_mul_left _ _ ((map_ne_zero (algebraMap _ F)).2 c0), ← Algebra.smul_def, ← Algebra.smul_def, ← D.map_smul, ← k.2.1,
    mul_div_cancel₀ _ (v.ne_zero_iff.1 (o ▸ one_ne_zero))]
end

theorem isIndependentFamily_prod_pow_of_linearIndependent {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (Qb p) F] {L : IntermediateField (Qb p) F} {m n : ℕ} {f : Fin m → F} (h : IsIndependentFamily L f) {c : Fin n → Fin m → ZMod p}
    (o : LinearIndependent (ZMod p) c) : IsIndependentFamily L fun t => ∏ i, f i ^ (c t i).val := fun a e t => by
  simp only [← prod_pow, ← pow_mul] at e
  rw [prod_comm] at e
  simp only [prod_pow_eq_pow_sum] at e
  refine (ZMod.natCast_eq_zero_iff _ _).1 (Fintype.linearIndependent_iff.1 o (fun t => a t) (funext fun i => ?_) t)
  simpa [mul_comm] using (ZMod.natCast_eq_zero_iff _ _).2 (h _ e i)

theorem op_of (rc : ReductionBasicStatement) (rd : ReductionDivisorsAndGenus) (rp : ReductionPointsAndForms) (ln : LogarithmicFormsIndependent) (zn : NewUnramifiedClassRank) (n1 : N1) (n2 : N2) : NewOrdinaryPart := by
  intro p _ F _ _ v D L p2 na vc g x gn ga dx gd k _ _ ρ Y d r K hρ re kn σ γ l g₀ U Z φ ig fx dU pl sx hσ rt hU nx
  have pp : p.Prime := Fact.out
  have sm := gd.1
  replace rp := rp p F v D L p2 na vc g x gn ga dx gd k ρ Y d r K hρ re kn
  replace n1 := n1 p F v D L p2 na vc g x gn ga dx gd
  obtain ⟨-, _, -⟩ := (rc p).2 k ρ hρ
  have : CharP Y.F p := charP_of_injective_algebraMap (algebraMap k Y.F).injective p
  obtain ⟨ζ, z⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qb p) p
  have dr : ∀ a ∈ L, v a ≤ 1 → d (r a) = r (D a) := fun a m o => (re.1 a m a m o o).2.2.2
  have dx' : d (r x) = 1 := (dr x sm.1.1 sm.1.2.1).trans (dx ▸ (absValueResidueHom na re).map_one)
  have dg : ∀ a, d (γ a) = γ (d a) := fun a => by
    simpa [(hσ x sm.1.1).2.2.2 sm.1.2.1, sx, dx'] using ((hs_holds p k Y d _ dx').2.2.2.1 Y.F).2 γ.toAlgHom d a
  obtain ⟨_, _, _, -⟩ := id gn
  have dm : ∀ {f f'}, DividesOrders L p f → DividesOrders L p f' → DividesOrders L p (f * f') := fun {f f'} ⟨a, m, o⟩ ⟨a', m', o'⟩ => ⟨mul_ne_zero a a', mul_mem m m', fun V =>
    (AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_mul V (f := ⟨f, m⟩) (g := ⟨f', m'⟩) (fun e => a (congrArg Subtype.val e)) fun e => a' (congrArg Subtype.val e)).symm ▸ dvd_add (o V) (o' V)⟩
  have dp : ∀ {b}, b ∈ L → b ≠ 0 → DividesOrders L p (b ^ p) := fun {b} m a => ⟨pow_ne_zero _ a, pow_mem m _, fun V => ⟨_, AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.ord_pow V (⟨b, m⟩ : L) p⟩⟩
  have du : ∀ {a u}, a ∈ L → DividesOrders L p (a ^ p * u) → a ≠ 0 ∧ DividesOrders L p u := fun {a u} m o =>
    have a0 : a ≠ 0 := by rintro rfl; simpa [pp.ne_zero] using o.1
    ⟨a0, by simpa [a0] using dm (dp (inv_mem m) (inv_ne_zero a0)) o⟩
  have nw : ∀ {n} {f : Fin n → F}, (∀ i, IsNormZeroClass L σ l (f i)) → ∀ c : Fin n → ℕ, IsNormZeroClass L σ l (∏ i, f i ^ c i) := fun o => rel_prod_pow_sum_nsmul (P := fun f (_ : ℕ) => IsNormZeroClass L σ l f) (h := 0)
    ⟨by simpa using dp (one_mem L) one_ne_zero, 1, one_mem _, by simp⟩ (fun ⟨a, b, m, e⟩ ⟨a', b', m', e'⟩ => ⟨dm a a', _, mul_mem m m', by simp only [map_mul, prod_mul_distrib, e, e', mul_pow]⟩) o
  have tr : ∀ {f h} (P : F → Y.F → Prop), P 1 0 → (∀ {a a' b b'}, P a b → P a' b' → P (a * a') (b + b')) → (∀ {a b}, P a b → P (σ a) (γ b)) → IsNormZeroClass L σ l f → P f h →
      ∃ b ∈ L, b ≠ 0 ∧ P (b ^ p) (∑ j ∈ range l, (γ ^ j) h) := fun P h1 hm hs ⟨a, b, m, e⟩ o =>
    ⟨b, m, (pow_ne_zero_iff pp.ne_zero).1 (e ▸ prod_ne_zero_iff.2 fun j _ => (map_ne_zero _).2 a.1), e ▸ op_prod h1 hm _ (rel_pow_apply_pow_apply hs o)⟩
  have tp : ∀ {f h η}, ‖η‖ < 1 → IsNormZeroClass L σ l f → opP v L r η f h → ∃ b ∈ L, b ≠ 0 ∧ opP v L r η (b ^ p) (∑ j ∈ range l, (γ ^ j) h) := fun u => tr _ (op_p1 na re) (reduction_relation_mul na vc re u) (by
    rintro _ _ ⟨a, ma, G, mG, G1, rfl, rfl⟩
    exact ⟨_, (hσ a ma).1, _, (hσ G mG).1, (hσ G mG).2.1 ▸ G1, by simp, ((hσ G mG).2.2.2 G1).symm⟩)
  let Q := fun f h => f ∈ L ∧ f ≠ 0 ∧ r (D f / f) = h
  have q1 : Q 1 0 := ⟨one_mem _, one_ne_zero, (congrArg r (by simp)).trans (absValueResidueHom na re).map_zero⟩
  have qp : ∀ {b}, b ∈ L → b ≠ 0 → Q (b ^ p) 0 := fun m o => by simpa using op_pow (P := Q) q1 (reduction_logDeriv_mul na re sm dx) ⟨m, o, rfl⟩ p
  have qa : ∀ {a u}, a ∈ L → DividesOrders L p (a ^ p * u) → (v (D (a ^ p * u) / (a ^ p * u)) < 1 ↔ r (D u / u) = 0) := fun m o => by
    obtain ⟨a0, u0, mu, -⟩ := du m o
    rw [← zero_add (r _), ← (reduction_logDeriv_mul na re sm dx (qp m a0) ⟨mu, u0, rfl⟩).2.2]
    exact (absValueResidueHom_eq_zero_iff na re ⟨_, logDeriv_mem_absValueIntegerSubring na sm dx o.2.1⟩).symm
  have A : ∀ f, IsNormZeroClass L σ l f → r (D f / f) ∈ U ∩ RegularLogarithmicForms d K ∧ (v (D f / f) < 1 ↔ IsUnramifiedClassAt v L f) := fun f w => by
    have ⟨f0, m, _⟩ := w.1
    have ll := ((rp.2.2 _ (logDeriv_mem_absValueIntegerSubring na sm dx m).1).1 (n1 f ζ w.1 z).1).2
    obtain ⟨c, c0, -, c1⟩ := op_val vc sm m f0
    obtain ⟨b, mb, b0, e⟩ := tr Q q1 (reduction_logDeriv_mul na re sm dx) (fun {a _} ⟨m, a0, e⟩ => ⟨(hσ a m).1, (map_ne_zero σ).2 a0, by
      obtain ⟨c, c0, -, c1⟩ := op_val vc sm m a0
      obtain ⟨-, s1, -, s2⟩ := hσ _ (L.smul_mem m (x := c⁻¹))
      rw [map_smul σ] at s1 s2
      rw [← e, residue_logDeriv_eq_logDeriv_residue_smul na re sm dx m (inv_ne_zero c0) c1, residue_logDeriv_eq_logDeriv_residue_smul na re sm dx (hσ a m).1 (inv_ne_zero c0) (s1.trans c1), ← s2 c1.le, dg, map_div₀]⟩) w ⟨m, f0, rfl⟩
    refine ⟨⟨hU ▸ ⟨ll, e.2.2.symm.trans (qp mb b0).2.2⟩, ll, _, residue_logDeriv_eq_logDeriv_residue_smul na re sm dx m (inv_ne_zero c0) c1⟩, fun o ζ z => ?_, fun o => ?_⟩
    · obtain ⟨a, ma, G, mG, η, rfl, G1, rfl | ⟨h1, h2, h3⟩⟩ := kummerNormalForm_of s0_holds p F v D L p2 na vc x ζ sm z f m f0
      · exact ⟨a, ma, G, mG, G1, rfl⟩
      have h4 := (((s0_holds p F v D L p2 na vc x sm).2 G mG).2.1 G1).1 h3
      rw [dx, map_one] at h4
      have u := (du ma w.1).2
      exfalso
      rcases h2.lt_or_eq with h2 | h2
      · have mD := (sm.2.2.2.2 G mG).1
        obtain ⟨b, mb, b0, e⟩ := tp h2 w ⟨a, ma, G, mG, G1, rfl, rfl⟩
        obtain ⟨β, e⟩ := op_st na vc re sm z h1 h2 mb b0 e
        refine ((absValueResidueHom_eq_zero_iff na re ⟨_, mD, h4.le⟩).1 ((dr G mG G1).symm.trans (nx _ (hU ▸ ⟨dr G mG G1 ▸ ((rp.2.2 _ mD).1 (((n1 _ ζ u z).2 G mG η G1 rfl).1 h1 h2)).2, ?_⟩)))).ne h4
        rw [← sum_congr rfl fun j _ => rel_pow_apply_pow_apply (P := fun a b => d a = b) (σ := γ) (fun o => o ▸ dg _) rfl j, ← map_sum, e]
        simp
      · have := (absValueResidueHom_eq_zero_iff na re ⟨_, logDeriv_mem_absValueIntegerSubring na sm dx u.2.1⟩).1 ((qa ma w.1).1 o)
        rw [map_div₀, div_lt_one (v.pos u.1)] at this
        refine (this.trans_le (abv_add_le_of_le_of_le na v.map_one.le ?_)).ne ?_ <;> simp [abv_smul_eq_norm_mul vc, h2, h4, G1]
    · obtain ⟨a, ma, G, mG, G1, rfl⟩ := o ζ z
      have s := (abv_pow_smul_le_and_lt_one vc (norm_sub_one_pos_and_lt_one z).2 G1).2
      have mu := (du ma w.1).2.2.1
      rw [qa ma w.1, residue_logDeriv_eq_logDeriv_residue_smul na re sm dx mu one_ne_zero (by rw [one_smul, op_u na s]), one_smul, show r (1 + _) = 1 from (op_eq na re 1 mu s).trans (map_one _)]
      simp
  have B : ∀ n (f : Fin n → F), (∀ i, IsNormZeroClass L σ l (f i) ∧ IsUnramifiedClassAt v L (f i)) → IsIndependentFamily L f → n ≤ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k U := fun n f w ip => by
    choose a ma G mG G1 e using fun i => (w i).2 ζ z
    have P : ∀ i, opP v L r (ζ - 1) (f i) (r (G i)) := fun i => ⟨_, ma i, _, mG i, G1 i, e i, rfl⟩
    have := zn p k Y d _ dx' Z φ γ l n g₀ g (fun i => r (G i)) ig (rd p F v D L p2 na vc g x gn ga dx gd k ρ Y d r K hρ re kn).1 (fun o => pl ((CharP.cast_eq_zero_iff k p l).1 o))
      (AlgEquiv.ext fun y => ?_) (fun b => (fx _).2 ⟨b, rfl⟩) (fun b => (fx b).1) (fun i => ⟨?_, fun V => ?_⟩) fun c ⟨β, o⟩ => ip c ?_
    · omega
    · obtain ⟨a, m, o⟩ := re.2.2 y
      have := (rel_pow_apply_pow_apply (P := fun a y => a ∈ L ∧ v a ≤ 1 ∧ r a = y) (fun {a _} ⟨m, o, e⟩ => ⟨(hσ a m).1, (hσ a m).2.1 ▸ o, e ▸ ((hσ a m).2.2.2 o).symm⟩) ⟨m, o⟩ l).2.2
      rw [(hσ a m).2.2.1] at this
      exact this.symm.trans o.2
    · obtain ⟨b, mb, b0, e⟩ := tp (norm_sub_one_pos_and_lt_one z).2 (w i).1 (P i)
      exact op_wp na vc re sm z mb b0 e
    · obtain ⟨W, pt, o⟩ := rp.2.1 V
      obtain ⟨b, mb, b1, t⟩ := ((n1 _ ζ (du (ma i) (e i ▸ (w i).1.1)).2 z).2 _ (mG i) _ (G1 i) rfl).2 rfl W pt
      let s : absValueIntegerSubring v na L := ⟨_, mG i, G1 i⟩ - (⟨b, mb, b1⟩ ^ p - ⟨b, mb, b1⟩)
      exact ⟨r b, (show absValueResidueHom na re s = r (G i) - (r b ^ p - r b) by rw [map_sub, map_sub, map_pow]; rfl) ▸ (o _ s.2.1 s.2.2).1 t⟩
    · have u := (nw (fun i => (w i).1) c).1
      obtain ⟨y, hy⟩ := rt _ u
      obtain ⟨t, mt, t0, s⟩ := exists_reduction_relation_pow_sub na vc re z (-β)
      obtain ⟨a, ma, G, mG, G1, e, s⟩ := reduction_relation_mul na vc re (norm_sub_one_pos_and_lt_one z).2 (rel_prod_pow_sum_nsmul (op_p1 na re) (reduction_relation_mul na vc re (norm_sub_one_pos_and_lt_one z).2) P c) s
      simp only [nsmul_eq_mul, o, (pp.odd_of_ne_two p2).neg_pow] at s
      obtain ⟨a0, u'⟩ := du ma (e ▸ dm u (dp mt t0))
      rw [← hy, mul_comm (a ^ p), ← div_eq_iff (pow_ne_zero p a0), ← mul_pow, ← div_pow] at e
      have := n2 p F v D L p2 na vc g x gn ga dx gd _ ζ G (e ▸ u') z ((absValueResidueHom_eq_zero_iff na re ⟨G, mG, G1⟩).1 (s.trans (by ring))) e
      exact ⟨y, by simpa [a0, t0] using div_mem (mul_mem this ma) mt, hy.symm⟩
  refine ⟨A, B, fun f w ip => ?_⟩
  let _ := ZMod.algebra Y.F p
  let Φ := Fintype.linearCombination (ZMod p) fun i => r (D (f i) / f i)
  let N := fun c : _ → ZMod p => ∏ i, f i ^ (c i).val
  have e : ∀ c, Φ c = r (D (N c) / N c) := fun c => ((rel_prod_pow_sum_nsmul (P := Q) q1 (reduction_logDeriv_mul na re sm dx) (fun i => ⟨(w i).1.2.1, (w i).1.1, rfl⟩) _).2.2.trans
    (sum_congr rfl fun i _ => by rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val])).symm
  have et : ∀ c, Φ c = 0 → IsNormZeroClass L σ l (N c) ∧ IsUnramifiedClassAt v L (N c) := fun c o => ⟨nw w _, (A _ (nw w _)).2.1 ((absValueResidueHom_eq_zero_iff na re ⟨_, logDeriv_mem_absValueIntegerSubring na sm dx (nw w _).1.2.1⟩).1 ((e c).symm.trans o))⟩
  have := AbsoluteGrothendieck.ClassGroupPTorsion.C.finiteDimensional_riemannRochSpace₃ K
  have : FiniteDimensional k (Submodule.span k U) := Submodule.finiteDimensional_of_le (Submodule.span_mono (hU ▸ fun _ o => o.1 : U ⊆ AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.LL K))
  obtain ⟨s, c, li, o⟩ := subset_span_range_and_exists_linearIndependent_ker (k := k) (U := U) Φ (m := AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch.dm k U) rfl (by simp) (fun c => e c ▸ (A _ (nw w _)).1.1) (fun n c li o => B n _ (fun t => et _ (o t)) (isIndependentFamily_prod_pow_of_linearIndependent ip li)) fun n c li => by
    choose u hu using fun t => (A _ (nw w fun i => (c t i).val)).1.2.2
    rw [show Φ ∘ c = fun t => d (u t) / u t from funext fun t => (e _).trans (hu t)] at li ⊢
    exact ln p k Y d _ dx' n u fun a o t => (ZMod.natCast_eq_zero_iff _ _).1 (Fintype.linearIndependent_iff.1 li (fun t => a t) (by simpa only [Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using o) t)
  exact ⟨s.trans (Submodule.span_mono (Set.range_subset_iff.2 fun c => ⟨_, nw w _, e c⟩)), _, fun t => et _ (o t), isIndependentFamily_prod_pow_of_linearIndependent ip li⟩
end ProPGrothendieck.MotivicMarkedExtensions.T1.CurvesPositiveChar
