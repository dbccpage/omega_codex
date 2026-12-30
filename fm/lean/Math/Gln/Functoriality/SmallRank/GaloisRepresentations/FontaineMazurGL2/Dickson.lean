import Mathlib
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Defs
import Gln.Functoriality.SmallRank.EllipticCurves.TateModule.TorsionFields
section
open MulAction Finset
open scoped Classical
namespace TotallyRealModularity.PrimeFieldDickson

lemma num {Ω : Type} [Fintype Ω] (a : Ω → ℕ) (N : ℕ) (w : Ω) (h : ∀ v, ∃ s, 2 ≤ s ∧ a v * s = N) (hw : 6 * a w ≤ N)
    (e : ∑ v, a v + 2 * N = Fintype.card Ω * N + 2) : a w ≤ 2 := by
  have two : ∀ v, 2 * a v = N ∨ 3 * a v ≤ N := fun v => by
    obtain ⟨s, a2, b⟩ := h v
    rcases a2.eq_or_lt with rfl | a2
    · omega
    · right; nlinarith
  have mm : ∀ u : ℕ, u * N = 0 ∨ u * N = N ∨ u * N = 2 * N ∨ 3 * N ≤ u * N := fun u => by
    rcases u with _ | _ | _ | u
    · simp
    · simp
    · simp
    · right; right; right; nlinarith
  rw [← add_sum_erase _ _ (mem_univ w), ← card_univ, ← card_erase_add_one (mem_univ w), add_mul] at e
  generalize univ.erase w = T at e
  by_cases k : ∀ v ∈ T, 2 * a v = N
  · have := sum_congr rfl k
    rw [← mul_sum, sum_const, smul_eq_mul] at this
    have := mm #T
    omega
  · push Not at k
    obtain ⟨v, hv, k⟩ := k
    rw [← add_sum_erase _ _ hv, ← card_erase_add_one hv, add_mul] at e
    have := sum_le_card_nsmul (T.erase v) (fun v => 2 * a v) N fun v _ => by have := two v; omega
    rw [← mul_sum, smul_eq_mul] at this
    have := mm #(T.erase v)
    have := two v
    omega

lemma fin {G Z : Type} [Group G] [Fintype G] [Fintype Z] [MulAction G Z] (h2 : ∀ g : G, g ≠ 1 → (fixedBy Z g).ncard = 2)
    (hz : ∀ z : Z, ∃ g : G, g ≠ 1 ∧ g • z = z) (h : G) (x : Z) (hx : h • x = x) (h5 : ∀ m, 0 < m → m ≤ 5 → h ^ m ≠ 1) :
    (stabilizer G x).index ≤ 2 := by
  have B := sum_card_fixedBy_eq_card_orbits_mul_card_group G Z
  rw [← add_sum_erase _ _ (mem_univ 1), sum_congr rfl (g := fun _ => 2) (fun g hg => by
    rw [← h2 g (ne_of_mem_erase hg), Set.ncard_eq_toFinset_card', Set.toFinset_card]), sum_const, card_erase_of_mem (mem_univ _),
    Fintype.card_congr (CompatibilityTheory.Equiv.setCongr (fixedBy_one_eq_univ Z G)), Fintype.card_congr (Equiv.Set.univ Z),
    Fintype.card_congr (selfEquivSigmaOrbits' G Z), Fintype.card_sigma, card_univ, smul_eq_mul] at B
  have I : ∀ z : Z, Fintype.card (orbitRel.Quotient.orbit (G := G) (Quotient.mk'' z)) = (stabilizer G z).index := fun z => by
    rw [index_stabilizer, Set.ncard_eq_toFinset_card', Set.toFinset_card]; rfl
  have p : 0 < Fintype.card G := Fintype.card_pos
  rw [← I]
  refine num (fun v : orbitRel.Quotient G Z => Fintype.card v.orbit) (Fintype.card G) _ (fun v => ?_) ?_ (Eq.trans (by omega) (congrArg (· + 2) B))
  · induction v using Quotient.inductionOn' with | h z => ?_
    obtain ⟨g, a, b⟩ := hz z
    refine ⟨_, ?_, by rw [I, ← Nat.card_eq_fintype_card]; exact Subgroup.index_mul_card _⟩
    exact (Subgroup.one_lt_card_iff_ne_bot _).2 fun e => a (by simpa [e] using (show g ∈ stabilizer G z from b))
  · rw [I, ← Nat.card_eq_fintype_card, ← (stabilizer G x).index_mul_card, mul_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (Nat.le_of_dvd Nat.card_pos (Subgroup.orderOf_dvd_natCard _ (show h ∈ _ from hx))))
    by_contra k
    exact h5 _ (orderOf_pos h) (by omega) (pow_orderOf_eq_one h)

lemma inf {G P : Type} [Group G] [Finite G] [MulAction G P] (h2 : ∀ g : G, g ≠ 1 → (fixedBy P g).ncard = 2)
    (h : G) (x : P) (hx : h • x = x) (h5 : ∀ m, 0 < m → m ≤ 5 → h ^ m ≠ 1) : (stabilizer G x).index ≤ 2 := by
  let Z : SubMulAction G P := ⟨{y | ∃ g : G, g ≠ 1 ∧ g • y = y}, fun c y ⟨g, a, b⟩ =>
    ⟨c * g * c⁻¹, by simpa using a, by simp [mul_smul, b]⟩⟩
  have : Finite Z := Set.Finite.to_subtype (s := {y | ∃ g : G, g ≠ 1 ∧ g • y = y}) (by
    refine (Set.finite_iUnion (f := fun g : {g : G // g ≠ 1} => fixedBy P g.1) fun g =>
      Set.finite_of_ncard_ne_zero (by rw [h2 _ g.2]; simp)).subset fun y ⟨g, a, b⟩ => Set.mem_iUnion.2 ⟨⟨g, a⟩, b⟩)
  have := Fintype.ofFinite G
  have := Fintype.ofFinite Z
  have := fin (G := G) (Z := Z) (fun g a => ?_) (fun ⟨z, g, a, b⟩ => ⟨g, a, Subtype.ext b⟩) h
    ⟨x, h, by simpa using h5 1, hx⟩ (Subtype.ext hx) h5
  · rwa [SubMulAction.stabilizer_of_subMul] at this
  · rw [← h2 g a, ← Set.ncard_image_of_injective _ Subtype.val_injective]
    congr 1
    exact Set.ext fun y => ⟨fun ⟨z, b, c⟩ => c ▸ congrArg Subtype.val b, fun b => ⟨⟨y, g, a, b⟩, Subtype.ext b, rfl⟩⟩

lemma act {G P : Type} [Group G] [Finite G] [MulAction G P] (h2 : ∀ g : G, (∀ y : P, g • y = y) ∨ (fixedBy P g).ncard = 2)
    (h : G) (x : P) (hx : h • x = x) (h5 : ∀ m, 0 < m → m ≤ 5 → ¬ ∀ y : P, h ^ m • y = y) : (stabilizer G x).index ≤ 2 := by
  have s := (toPermHom G P).rangeRestrict_surjective
  have := Finite.of_surjective _ s
  have := inf (G := (toPermHom G P).range) (fun g a => ?_) ((toPermHom G P).rangeRestrict h) x hx fun m a b e => h5 m a b fun y => ?_
  · rwa [← Subgroup.index_comap_of_surjective _ s] at this
  · obtain ⟨g, rfl⟩ := s g
    exact (h2 g).resolve_left fun e => a (Subtype.ext (Equiv.ext e))
  · rw [← map_pow] at e
    exact Equiv.congr_fun (congrArg Subtype.val e) y

open OnePoint Matrix
variable {K : Type} [Field K]

lemma ncard_fixedBy_onePoint_eq_two [IsAlgClosed K] (t : (2 : K) ≠ 0) (g : GL (Fin 2) K) (d : g.val.trace ^ 2 ≠ 4 * g.val.det) :
    (fixedBy (OnePoint K) g).ncard = 2 := by
  rw [trace_fin_two, det_fin_two] at d
  have F : ∀ z : K, g • (z : OnePoint K) = z ↔ g.val 1 0 * z ^ 2 + (g.val 1 1 - g.val 0 0) * z - g.val 0 1 = 0 := fun z => by
    rw [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]; simp [GeneralLinearGroup.fixpointPolynomial]
  have I : g • (∞ : OnePoint K) = ∞ ↔ g.val 1 0 = 0 := smul_infty_eq_self_iff
  generalize g.val 0 0 = p, g.val 0 1 = q, g.val 1 0 = r, g.val 1 1 = s at d F I
  rw [Set.ncard_eq_two]
  by_cases r0 : r = 0
  · have : s - p ≠ 0 := fun e => d (by rw [r0]; linear_combination (s - p) * e)
    refine ⟨∞, (q / (s - p) : K), by simp, Set.ext fun y => ?_⟩
    induction y using OnePoint.rec <;> simp [F, I, r0, eq_div_iff this, sub_eq_zero, mul_comm]
  · obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self ((s - p) ^ 2 + 4 * r * q)
    have w0 : w ≠ 0 := fun e => d (by rw [e] at hw; linear_combination hw)
    have n := mul_ne_zero t r0
    refine ⟨((p - s + w) / (2 * r) : K), ((p - s - w) / (2 * r) : K), ?_, Set.ext fun y => ?_⟩
    · rw [Ne, OnePoint.coe_eq_coe, div_left_inj' n]
      exact fun e => mul_ne_zero t w0 (by linear_combination e)
    induction y using OnePoint.rec with
    | infty => simp [I, r0]
    | coe z =>
      simp only [mem_fixedBy, F, Set.mem_insert_iff, Set.mem_singleton_iff, OnePoint.coe_eq_coe, eq_div_iff n]
      rw [← sub_eq_zero (a := z * _), ← sub_eq_zero (a := z * _) (b := _ - w), ← mul_eq_zero, ← mul_right_inj' (mul_ne_zero t n)]
      constructor <;> intro e
      · linear_combination e + hw
      · linear_combination e - hw

lemma move (x : OnePoint K) : ∃ X : GL (Fin 2) K, X • x = ∞ := by
  induction x using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe z => exact ⟨GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -z] (by simp), by simp [smul_some_eq_ite]⟩

theorem core [IsAlgClosed K] (t : (2 : K) ≠ 0) {Γ : Type} [Group Γ] [Finite Γ] (φ : Γ →* GL (Fin 2) K)
    (hs : ∀ g, ((φ g).val 0 1 = 0 ∧ (φ g).val 1 0 = 0 ∧ (φ g).val 0 0 = (φ g).val 1 1) ∨
      (φ g).val.trace ^ 2 ≠ 4 * (φ g).val.det)
    (h : Γ) (h5 : ∀ m, 0 < m → m ≤ 5 → (φ (h ^ m)).val.trace ^ 2 ≠ 4 * (φ (h ^ m)).val.det) :
    (∃ X : GL (Fin 2) K, ∀ g, (X * φ g * X⁻¹).val 1 0 = 0) ∨
      ∃ Γ₀ : Subgroup Γ, Γ₀.index = 2 ∧ ∀ g ∉ Γ₀, (φ g).val.trace = 0 := by
  let _ := MulAction.compHom (OnePoint K) φ
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := fixedBy (OnePoint K) (φ h))
    (by rw [ncard_fixedBy_onePoint_eq_two t _ (by simpa using h5 1)]; simp)
  have A := act (G := Γ) (P := OnePoint K) (fun g => (hs g).imp (fun ⟨a, b, c⟩ y => ?_) (ncard_fixedBy_onePoint_eq_two t _)) h x hx
    fun m a b e => ?_
  rotate_left 2
  · obtain ⟨X, hX⟩ := move x
    have m : ∀ g, g ∈ stabilizer Γ x ↔ (X * φ g * X⁻¹).val 1 0 = 0 := fun g => by
      rw [← smul_infty_eq_self_iff, ← hX, mul_smul, mul_smul, inv_smul_smul, smul_left_cancel_iff]; rfl
    have := (stabilizer Γ x).index_ne_zero_of_finite
    rcases (by omega : (stabilizer Γ x).index = 1 ∨ (stabilizer Γ x).index = 2) with k | k
    · exact .inl ⟨X, fun g => (m g).1 (Subgroup.index_eq_one.1 k ▸ trivial)⟩
    refine .inr ⟨_, k, fun g a => ?_⟩
    have b := (m _).1 (Subgroup.mul_self_mem_of_index_two k g)
    rw [m] at a
    rw [← trace_units_conj X, ← Units.val_mul, ← Units.val_mul]
    rw [map_mul, show X * (φ g * φ g) * X⁻¹ = (X * φ g * X⁻¹) * (X * φ g * X⁻¹) by group] at b
    generalize X * φ g * X⁻¹ = u at a b
    rw [Units.val_mul, mul_apply, Fin.sum_univ_two] at b
    rw [trace_fin_two]
    exact mul_left_cancel₀ a (by linear_combination b)
  · change φ g • y = y
    induction y using OnePoint.rec with
    | infty => exact smul_infty_eq_self_iff.2 b
    | coe z =>
      rw [← GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]; simp [GeneralLinearGroup.fixpointPolynomial, a, b, c]
  · have := ncard_fixedBy_onePoint_eq_two t _ (h5 m a b)
    rw [Set.eq_univ_of_forall (s := fixedBy (OnePoint K) (φ (h ^ m))) e, Set.infinite_univ.ncard] at this
    omega
end TotallyRealModularity.PrimeFieldDickson
end
section
open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing EllipticTateModule.Se
namespace TotallyRealModularity.PrimeFieldDickson
variable {l : ℕ} [Fact l.Prime] {H : Subgroup (GL (Fin 2) (ZMod l))} {p q r s : ZMod l}

lemma con_of_discriminant_eq_zero (t : (2 : ZMod l) ≠ 0) (a : In H !![p, q; r, s]) (h : q ≠ 0 ∨ r ≠ 0) (e : (p - s) ^ 2 + 4 * q * r = 0) :
    EllipticTateModule.Se.Con H := by
  wlog hq : q ≠ 0 generalizing H p q r s
  · exact Con.cj (X := !![0, 1; 1, 0]) (Y := !![0, 1; 1, 0]) (by simp [Matrix.one_fin_two]) fun H' k =>
      this (p := s) (q := r) (r := q) (s := p) ((k _ a).of (by simp)) h.symm (by linear_combination e) (h.resolve_left hq)
  refine Con.cj (X := !![1, 0; -((s - p) / (2 * q)), 1]) (Y := !![1, 0; (s - p) / (2 * q), 1])
    (by simp [Matrix.one_fin_two]) fun H' k => conU ((p + s) / 2) hq ((k _ a).of ?_)
  simp [Fin.forall_fin_two]; field_simp
  refine ⟨by ring, by linear_combination e, by ring⟩

def IsScalarMatrixZMod (g : GL (Fin 2) (ZMod l)) : Prop := g.val 0 1 = 0 ∧ g.val 1 0 = 0 ∧ g.val 0 0 = g.val 1 1

lemma IsScalarMatrixZMod.of (X g : GL (Fin 2) (ZMod l)) (h : IsScalarMatrixZMod (X * g * X⁻¹)) : IsScalarMatrixZMod g := by
  have e : (X * g * X⁻¹).val = (X * g * X⁻¹).val 0 0 • 1 := by
    obtain ⟨a, b, c⟩ := h
    generalize X * g * X⁻¹ = u at a b c
    rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, a, b, c]
  generalize (X * g * X⁻¹).val 0 0 = c at e
  have : g.val = c • 1 := by
    rw [show g = X⁻¹ * (X * g * X⁻¹) * X by group, Units.val_mul, Units.val_mul, e, mul_smul_comm, mul_one, smul_mul_assoc,
      Units.inv_mul]
  simp [IsScalarMatrixZMod, this]

lemma par (t : (2 : ZMod l) ≠ 0) {g} (a : g ∈ H) (n : ¬ IsScalarMatrixZMod g) (d : g.val.trace ^ 2 = 4 * g.val.det) :
    SL H ∨ ∃ X : GL (Fin 2) (ZMod l), ∀ h ∈ H, (X * h * X⁻¹).val 1 0 = 0 := by
  have e : (g.val 0 0 - g.val 1 1) ^ 2 + 4 * g.val 0 1 * g.val 1 0 = 0 := by
    rw [Matrix.trace_fin_two, Matrix.det_fin_two] at d; linear_combination d
  refine (con_of_discriminant_eq_zero t (In.eta a) (by_contra fun k => ?_) e).imp_right fun ⟨X, k⟩ => ⟨X, k.resolve_right fun k => ?_⟩
  · push Not at k
    exact n ⟨k.1, k.2, by simpa [k.1, sub_eq_zero] using e⟩
  · refine n (.of X g ?_)
    have k := k g a
    rw [← Matrix.trace_units_conj X, ← Matrix.det_units_conj X, ← Units.val_mul, ← Units.val_mul] at d
    generalize X * g * X⁻¹ = u at k d
    have z := (Matrix.isUnits_det_units u).ne_zero
    rw [Matrix.trace_fin_two] at d
    rcases k with ⟨b, c⟩ | ⟨b, c⟩
    · rw [Matrix.det_fin_two, b] at d
      exact ⟨c, b, sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination d))⟩
    · rw [b, c] at d
      exact (mul_ne_zero (mul_ne_zero t t) z (by linear_combination -d)).elim

lemma not_scalar_and_trace_sq_of_orderOf_eq_prime {g : GL (Fin 2) (ZMod l)} (o : orderOf g = l) : ¬ IsScalarMatrixZMod g ∧ g.val.trace ^ 2 = 4 * g.val.det := by
  have l1 := (Fact.out : l.Prime).one_lt
  have e : g.val ^ l = 1 := by rw [← Units.val_pow_eq_pow_val, orderOf_dvd_iff_pow_eq_one.1 o.dvd]; rfl
  constructor
  · rintro ⟨a, b, c⟩
    have k : g.val = g.val 0 0 • 1 := by rw [← Matrix.ext_iff]; simp [Fin.forall_fin_two, a, b, c]
    rw [k, smul_pow, one_pow, ZMod.pow_card, ← k] at e
    rw [show g = 1 from Units.ext e, orderOf_one] at o
    omega
  · have n : IsNilpotent (g.val - 1) := ⟨l, by rw [sub_pow_char_of_commute _ (Commute.one_right _), e, one_pow, sub_self]⟩
    have a := (Matrix.isNilpotent_trace_of_isNilpotent n).eq_zero
    have b : (g.val - 1).det = 0 := by
      obtain ⟨m, n⟩ := n
      exact pow_eq_zero_iff (n := m) (by rintro rfl; simp at n) |>.1 (by rw [← Matrix.det_pow, n, Matrix.det_zero])
    simp [Matrix.trace_fin_two, Matrix.det_fin_two] at a b ⊢
    linear_combination (g.val 0 0 + g.val 1 1 - 2) * a - 4 * b
end TotallyRealModularity.PrimeFieldDickson

namespace TotallyRealModularity.G
open TotallyRealModularity.PrimeFieldDickson
theorem dicksonTrichotomy_holds : DicksonTrichotomy := by
  intro l _ i H hl ⟨h, hh, h5⟩
  have t : (2 : ZMod l) ≠ 0 := fun e => absurd (Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff 2 l).1 e)) (by omega)
  by_cases k : ∃ g ∈ H, ¬ IsScalarMatrixZMod g ∧ g.val.trace ^ 2 = 4 * g.val.det
  · obtain ⟨g, a, b, c⟩ := k
    refine (par t a b c).imp_right fun ⟨X, e⟩ => .inl ⟨Matrix.GeneralLinearGroup.map i X, fun g a => ?_⟩
    rw [← map_inv, ← map_mul, ← map_mul]
    exact (congrArg i (e g a)).trans i.map_zero
  have T : ∀ g : GL (Fin 2) (ZMod l), (Matrix.GeneralLinearGroup.map i g).val.trace = i g.val.trace := fun g => by
    simp [Matrix.trace_fin_two]
  have D : ∀ g : GL (Fin 2) (ZMod l), g.val.trace ^ 2 ≠ 4 * g.val.det → (Matrix.GeneralLinearGroup.map i g).val.trace ^ 2 ≠
      4 * (Matrix.GeneralLinearGroup.map i g).val.det := fun g a e => a (i.injective (by
    simpa [Matrix.trace_fin_two, Matrix.det_fin_two, map_ofNat] using e))
  refine .inr ((core (by simpa [map_ofNat] using (map_ne_zero i).2 t) ((Matrix.GeneralLinearGroup.map i).comp H.subtype)
    (fun g => ?_) ⟨h, hh⟩ fun m a b => D _ (h5 m a b)).imp (fun ⟨X, e⟩ => ⟨X, fun g a => e ⟨g, a⟩⟩) fun ⟨N, a, b⟩ => ?_)
  · by_cases s : IsScalarMatrixZMod g.1
    · exact .inl ⟨(congrArg i s.1).trans i.map_zero, (congrArg i s.2.1).trans i.map_zero, congrArg i s.2.2⟩
    · exact .inr (D _ fun e => k ⟨g, g.2, s, e⟩)
  have c : ∀ g ∈ H, g ∉ N.map H.subtype → g.val.trace = 0 := fun g a n =>
    (map_eq_zero i).1 ((T g).symm.trans (b ⟨g, a⟩ fun e => n ⟨_, e, rfl⟩))
  refine ⟨fun d => ?_, N.map H.subtype, Subgroup.map_subtype_le _, ?_, c, fun g a n => by_contra fun e => n (c g a e)⟩
  · obtain ⟨g, o⟩ := exists_prime_orderOf_dvd_card' l d
    exact k ⟨g, g.2, not_scalar_and_trace_sq_of_orderOf_eq_prime (by simpa using o)⟩
  · rwa [Subgroup.relIndex, Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
end TotallyRealModularity.G
end
