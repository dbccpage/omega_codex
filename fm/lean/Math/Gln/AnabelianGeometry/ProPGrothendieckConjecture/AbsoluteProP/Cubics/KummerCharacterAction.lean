import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.CubicSteps
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.NormQuotient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.Families.KummerAction
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteProP.LocalFields.WildOrbit

noncomputable section
namespace ProPGrothendieck.ForallProSigmaSurfaceQuotients
open Subgroup IntermediateField
variable {p : ℕ} [hp : Fact p.Prime]

theorem exists_lineGaloisGroup_of_apply_coordinate {k : Type} [Field k] (b : CubicJLineGaloisGroup k) (hb : b (tt k) = tt k) : ∃ u : Au k, ∀ z, b z = u z := by
  have : ∀ x ∈ k⟮tt k⟯, b x = x := fun x m => by
    have l : k⟮tt k⟯ ≤ fixedField (zpowers (b.restrictScalars k)) := adjoin_simple_le_iff.2 ((mem_fixedField_iff _ _).2 fun f hf =>
      (zpowers_le (H := MulAction.stabilizer _ (tt k))).2 hb hf)
    exact (mem_fixedField_iff _ _).1 (l m) _ (mem_zpowers _)
  exact ⟨AlgEquiv.ofRingEquiv (f := b.toRingEquiv) fun x => this x x.2, fun _ => rfl⟩

theorem lineGaloisGroup_exists_cubicJLine_eq {k : Type} [Field k] (u : Au k) : ∃ b : CubicJLineGaloisGroup k, ∀ z, b z = u z := by
  have m := mem_adjoin_simple_self k (tt k)
  have l : k⟮jj k⟯ ≤ k⟮tt k⟯ := adjoin_simple_le_iff.2 (div_mem (pow_mem (add_mem (sub_mem (pow_mem m _) m) (one_mem _)) _) (pow_mem (mul_mem m (sub_mem (one_mem _) m)) _))
  exact ⟨AlgEquiv.ofRingEquiv (f := u.toRingEquiv) fun x => u.commutes ⟨x, l x.2⟩, fun _ => rfl⟩

omit hp in
theorem mem_proPResidual_of_pow_eq_one_coprime {E : Type} [Group E] [TopologicalSpace E] {H : Subgroup E} {x : E} (m : x ∈ H) {n : ℕ} (c : n.Coprime p) (h : x ^ n = 1) : x ∈ ProPResidual₃ p H := by
  refine ⟨⟨x, m⟩, Subgroup.mem_sInf.2 ?_, rfl⟩
  rintro U ⟨_, -, e, he⟩
  rw [← QuotientGroup.eq_one_iff, ← orderOf_eq_one_iff]
  refine Nat.eq_one_of_dvd_coprimes (c.pow_right e) (orderOf_dvd_of_pow_eq_one ?_) (he ▸ orderOf_dvd_natCard _)
  rw [← QuotientGroup.mk_pow, show (⟨x, m⟩ : H) ^ n = 1 from Subtype.ext h, QuotientGroup.mk_one]

section
variable {G : Subgroup (G0 p)} {a : Fin 3 → Qb p}
theorem mem_fixingSubgroup_range_iff {g : G0 p} : g ∈ fixingSubgroup (G0 p) (Set.range a) ↔ ∀ i, g (a i) = a i := by
  rw [_root_.mem_fixingSubgroup_iff, Set.forall_mem_range]; rfl

theorem conj_mem_inf_fixingSubgroup_of_tr (t : Tr G a) {g n : G0 p} (m : g ∈ G) (h : n ∈ G ⊓ fixingSubgroup (G0 p) (Set.range a)) : g⁻¹ * n * g ∈ G ⊓ fixingSubgroup (G0 p) (Set.range a) := by
  obtain ⟨σ, e⟩ := t.2 g m
  refine ⟨G.mul_mem (G.mul_mem (G.inv_mem m) h.1) m, mem_fixingSubgroup_range_iff.2 fun i => ?_⟩
  have e : g (a i) = a (σ i) := congrFun e i
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, e, mem_fixingSubgroup_range_iff.1 h.2, ← e]
  exact g.symm_apply_apply _

theorem isOpen_inf_fixingSubgroup_range (o : IsOpen (G : Set (G0 p))) : IsOpen (G ⊓ fixingSubgroup (G0 p) (Set.range a) : Subgroup (G0 p)).carrier := by
  refine o.inter ?_
  convert isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral (K := ℚ_[p]) (a i)
  ext g
  simp [mem_fixingSubgroup_range_iff]

theorem inf_wildInertia_le_fixingSubgroup (l1 : L1) (p2 : p ≠ 2) (p3 : p ≠ 3) (t : Tr G a) : G ⊓ WildInertia₂ p ≤ fixingSubgroup (G0 p) (Set.range a) := fun g m => mem_fixingSubgroup_range_iff.2 fun i => by
  obtain ⟨σ, e⟩ := t.2 g m.1
  have k : ∀ n i, (g ^ n) (a i) = a ((σ ^ n) i) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact fun i => by rw [pow_succ, pow_succ, AlgEquiv.mul_apply, show g (a i) = a (σ i) from congrFun e i, ih]; rfl
  refine l4_fix (l1 p).2.2.1 m.2 (m := 2 * 3) (fun d => ?_) ?_
  · rcases (Nat.Prime.dvd_mul hp.out).1 d with d | d
    · exact p2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1 d)
    · exact p3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).1 d)
  · rw [k, show σ ^ (2 * 3) = 1 from pow_card_eq_one (x := σ)]; rfl

theorem exists_three_cycle_mem_proPResidual (l1 : L1) (bu : BU) (p3 : p ≠ 3) (o : IsOpen (G : Set (G0 p))) (t : Tr G a) (h : ∀ i i', ∃ g ∈ G ⊓ RootsOfUnityFixer p p, g (a i) = a i') :
    ∃ w ∈ ProPResidual₃ p (G ⊓ RootsOfUnityFixer p p), w (a 0) = a 1 ∧ w (a 1) = a 2 ∧ w (a 2) = a 0 := by
  obtain ⟨g, m, e⟩ : ∃ w ∈ G ⊓ RootsOfUnityFixer p p, w (a 0) = a 1 ∧ w (a 1) = a 2 ∧ w (a 2) = a 0 := by
    obtain ⟨g, m, e⟩ := h 0 1
    obtain ⟨g', m', e'⟩ := h 0 2
    obtain ⟨σ, s⟩ := t.2 g m.1
    obtain ⟨τ, s'⟩ := t.2 g' m'.1
    replace s : ∀ i, g (a i) = a (σ i) := congrFun s
    replace s' : ∀ i, g' (a i) = a (τ i) := congrFun s'
    have key : ∀ σ τ : Equiv.Perm (Fin 3), σ 0 = 1 → τ 0 = 2 → (σ 1 = 2 ∧ σ 2 = 0) ∨ (τ (τ 0) = 1 ∧ τ (τ 1) = 2 ∧ τ (τ 2) = 0) ∨ (τ (σ 0) = 1 ∧ τ (σ 1) = 2 ∧ τ (σ 2) = 0) := by decide
    rcases key σ τ (t.1 ((s 0).symm.trans e)) (t.1 ((s' 0).symm.trans e')) with k | k | k
    · exact ⟨g, m, e, by rw [s, k.1], by rw [s, k.2]⟩
    · exact ⟨g' * g', mul_mem m' m', by simp only [AlgEquiv.mul_apply, s', k, and_self]⟩
    · exact ⟨g' * g, mul_mem m' m, by simp only [AlgEquiv.mul_apply, s, s', k, and_self]⟩
  have : CompactSpace G := isCompact_iff_compactSpace.mp (isClosed_of_isOpen _ o).isCompact
  have : Pf G := {}
  obtain ⟨F, _, _, _, r, rc, rk⟩ := exists_profinite_quotient_ker_eq₂ ((G ⊓ fixingSubgroup (G0 p) (Set.range a)).subgroupOf G)
    ⟨fun n hn g => by have := conj_mem_inf_fixingSubgroup_of_tr t (inv_mem g.2) hn; rw [inv_inv] at this; exact this⟩ ((isClosed_of_isOpen _ (isOpen_inf_fixingSubgroup_range o)).preimage continuous_subtype_val)
  have b := (bu p G ((RootsOfUnityFixer p p).subgroupOf G) (((l1 p).2.2.2.2 (RootsOfUnityFixer p p) (.inr ⟨p, rfl⟩)).2.preimage continuous_subtype_val)).2.2.2.2.2.2
  obtain ⟨w, w1, w2⟩ := (b F r rc).1.ge (mem_proPResidual_of_pow_eq_one_coprime (x := r ⟨g, m.1⟩) (n := 3) ⟨_, m.2, rfl⟩ ((Nat.coprime_primes Nat.prime_three hp.out).2 p3.symm) (by
    rw [← map_pow]
    refine rk.ge ⟨(⟨g, m.1⟩ ^ 3 : G).2, mem_fixingSubgroup_range_iff.2 fun i => ?_⟩
    change (g ^ 3) (a i) = a i
    fin_cases i <;> simp [pow_succ, e]))
  have w3 := (b _ G.subtype continuous_subtype_val).1.le ⟨w, w1, rfl⟩
  rw [subgroupOf_map_subtype, inf_comm] at w3
  have w4 : ∀ i, w.1 (a i) = g (a i) := fun i => by
    have := mem_fixingSubgroup_range_iff.1 (rk.le (show (⟨g, m.1⟩ : G)⁻¹ * w ∈ r.ker by rw [MonoidHom.mem_ker, map_mul, map_inv, w2, inv_mul_cancel])).2 i
    exact (g.symm_apply_eq).1 this
  exact ⟨w, w3, by simp only [w4, e, and_self]⟩

theorem crossRatio_ne_zero_and_ne_one (t : a.Injective) : cr a ≠ 0 ∧ cr a ≠ 1 := by
  have h1 : a 1 - a 0 ≠ 0 := sub_ne_zero.2 (t.ne (by decide))
  exact ⟨div_ne_zero (sub_ne_zero.2 (t.ne (by decide))) h1, fun h => t.ne (by decide) (sub_left_injective ((div_eq_one_iff_eq h1).1 h))⟩

theorem dvd_of_crossRatio_pow_mul_eq_pow_mul (p2 : p ≠ 2) (p3 : p ≠ 3) (t : Tr G a) {w : G0 p} (m : w ∈ G) (e : w (a 0) = a 1 ∧ w (a 1) = a 2 ∧ w (a 2) = a 0)
    (fu : ∀ (i i' : ℕ) y, IsFixedBySubgroup₅ (G ⊓ fixingSubgroup _ (Set.range a)) y → cr a ^ i * (1 - cr a) ^ i' = y ^ p → p ∣ i ∧ p ∣ i')
    (i j : ℕ) (y r : Qb p) (hy : IsFixedBySubgroup₅ (G ⊓ fixingSubgroup _ (Set.range a)) y) (hr : w r = r) (h : cr a ^ i * (cr a - 1) ^ j = y ^ p * r) : p ∣ i ∧ p ∣ j := by
  obtain ⟨x0, x1⟩ := crossRatio_ne_zero_and_ne_one t.1
  have wx : w (cr a) = 1 / (1 - cr a) := by
    have h1 : a 1 - a 0 ≠ 0 := sub_ne_zero.2 (t.1.ne (by decide))
    have h2 : a 2 - a 1 ≠ 0 := sub_ne_zero.2 (t.1.ne (by decide))
    rw [eq_div_iff (sub_ne_zero.2 x1.symm)]
    simp only [cr, map_div₀, map_sub, e]
    field_simp
    ring
  have fx : ∀ y, IsFixedBySubgroup₅ (G ⊓ fixingSubgroup _ (Set.range a)) y → IsFixedBySubgroup₅ (G ⊓ fixingSubgroup _ (Set.range a)) (w y) := fun y hy g n =>
    (w.symm_apply_eq).1 (hy _ (conj_mem_inf_fixingSubgroup_of_tr t m n))
  generalize cr a = x at *
  have x2 : 1 - x ≠ 0 := sub_ne_zero.2 x1.symm
  have wx2 : w (w x) = (x - 1) / x := by
    rw [wx, map_div₀, map_sub, map_one, wx, one_sub_div x2, one_div_div, div_eq_div_iff (by simpa using x0) x0]; ring
  have h1 := congrArg w h
  have h2 := congrArg w h1
  simp only [map_mul, map_pow, map_sub, map_one, hr] at h1 h2
  have a1 : x * w x * w (w x) = -1 := by rw [wx2, wx]; field_simp; ring
  have a2 : (x - 1) * (w x - 1) * (w (w x) - 1) = 1 := by rw [wx2, wx]; field_simp; ring
  have a3 : (y * w y * w (w y)) ^ p * r ^ 3 = (-1) ^ i := by
    rw [← mul_one ((-1) ^ i), ← a1, ← one_pow j, ← a2]
    calc _ = (y ^ p * r) * (w y ^ p * r) * (w (w y) ^ p * r) := by ring
      _ = _ := by rw [← h, ← h1, ← h2]; simp only [mul_pow]; ring
  have y0 : (y * w y * w (w y)) ^ p ≠ 0 := left_ne_zero_of_mul (a3 ▸ pow_ne_zero _ (by simp))
  have c3 : p.Coprime 3 := (Nat.coprime_primes hp.out Nat.prime_three).2 p3
  refine (fu (i * 3) (j * 3) ((-1) ^ (i + j * 3) * y ^ 3 / (y * w y * w (w y))) (fun g n => ?_) ?_).imp c3.dvd_of_dvd_mul_right c3.dvd_of_dvd_mul_right
  · simp only [map_div₀, map_mul, map_pow, map_neg, map_one, hy g n, fx _ hy g n, fx _ (fx _ hy) g n]
  · rw [div_pow, eq_div_iff y0, mul_pow (_ ^ _), pow_right_comm (-1 : Qb p), (hp.out.odd_of_ne_two p2).neg_one_pow, pow_add, ← a3, ← neg_sub, neg_pow (x - 1)]
    calc _ = (x ^ i * (x - 1) ^ j) ^ 3 * (-1) ^ (j * 3) * (y * w y * w (w y)) ^ p := by simp only [pow_mul, mul_pow (x ^ i)]; ring
      _ = _ := by rw [h, pow_right_comm y 3]; ring
end

theorem exists_two_elements_prod_eq {k : Type} [Field k] {S : Finset k} (h : (S : Set k) = {0, 1}) : ∃ s0 s1 : S, s0.1 = 0 ∧ s1.1 = 1 ∧ s0 ≠ s1 ∧ (∀ s, s = s0 ∨ s = s1) ∧
    ∀ (M : Type) [CommMonoid M] (f : S → M), ∏ s, f s = f s0 * f s1 := by
  classical
  have n : (⟨0, h.ge (by simp)⟩ : S) ≠ ⟨1, h.ge (by simp)⟩ := by simp
  have o : ∀ s : S, s = ⟨0, h.ge (by simp)⟩ ∨ s = ⟨1, h.ge (by simp)⟩ := fun s => (h.le s.2).imp Subtype.ext Subtype.ext
  refine ⟨_, _, rfl, rfl, n, o, fun M _ f => ?_⟩
  rw [← Finset.prod_pair n]
  exact Finset.prod_congr (by ext s; simpa only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff] using o s) fun _ _ => rfl

theorem kummer_character_pow_mul_eq {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (u b : Ω →+* Ω) (hu : ∀ z, IsAlgebraic K z → u z = z) {t x y : Ω} {n : ℕ} [NeZero n] (t0 : t ≠ 0) (t1 : t - 1 ≠ 0)
    (hx : x ^ n = t) (hy : y ^ n = t - 1) (ut : u t = t) (bt : b t = 1 / (1 - t)) (i j : ZMod n) :
    (u (b x) / b x) ^ i.val * (u (b y) / b y) ^ j.val = (u x / x) ^ j.val * (u y / y) ^ (-(i + j)).val := by
  have n0 := NeZero.ne n
  have x0 : x ≠ 0 := fun h => t0 (by rw [← hx, h, zero_pow n0])
  have y0 : y ≠ 0 := fun h => t1 (by rw [← hy, h, zero_pow n0])
  have t2 : 1 - t ≠ 0 := fun h => t1 (by rw [← neg_sub, h, neg_zero])
  have al : ∀ z : Ω, z ^ n = -1 → u z = z := fun z h => hu z (IsAlgebraic.of_pow (Nat.pos_of_ne_zero n0) (h ▸ isAlgebraic_one.neg))
  have h1 := al (b x * y) (by rw [mul_pow, ← map_pow, hx, hy, bt]; field_simp; ring)
  have h2 := al (b y * y / x) (by rw [div_pow, mul_pow, ← map_pow, hx, hy, map_sub, map_one, bt]; field_simp; ring)
  have bx := (map_ne_zero b).2 x0
  have b' := (map_ne_zero b).2 y0
  have ux := (map_ne_zero u).2 x0
  have uy := (map_ne_zero u).2 y0
  rw [map_mul] at h1
  rw [map_div₀, map_mul] at h2
  have e1 : u (b x) / b x * (u y / y) = 1 := by rw [div_mul_div_comm, h1, div_self (mul_ne_zero bx y0)]
  have e2 : u (b y) / b y * (u y / y) = u x / x := by rw [div_mul_div_comm, (div_eq_iff ux).1 h2]; field_simp
  have e3 : (u y / y) ^ ((-(i + j)).val + (i.val + j.val)) = 1 := by
    obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff ((-(i + j)).val + (i.val + j.val)) n).1 (by simp)
    rw [hc, pow_mul, div_pow, ← map_pow, hy, map_sub, map_one, ut, div_self t1, one_pow]
  apply mul_right_cancel₀ (pow_ne_zero (i.val + j.val) (div_ne_zero uy y0))
  rw [mul_assoc ((u x / x) ^ j.val), ← pow_add, e3, pow_add, mul_mul_mul_comm, ← mul_pow, ← mul_pow, e1, e2, one_pow, mul_comm]
end ProPGrothendieck.ForallProSigmaSurfaceQuotients
