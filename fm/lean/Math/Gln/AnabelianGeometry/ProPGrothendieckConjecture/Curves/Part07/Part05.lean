import Mathlib

noncomputable section
namespace ProPGrothendieck.CurveTowers.M
open Polynomial IntermediateField
def cmB {A E : Type} [CommRing A] [Field E] [Algebra A E] {y w : E} {f : A[X]} (e : w ^ 2 = aeval y f) : Subalgebra A E where
  carrier := {b | ∃ α β : A[X], b = aeval y α + aeval y β * w}
  add_mem' := by rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩; exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + b * d * f, a * d + b * c, by simp only [map_add, map_mul, ← e]; ring⟩
  algebraMap_mem' c := ⟨C c, 0, by simp⟩
theorem aeval_mem_hyperellipticRing {A E : Type} [CommRing A] [Field E] [Algebra A E] {y w : E} {f : A[X]} (e : w ^ 2 = aeval y f) (g : A[X]) : aeval y g ∈ cmB e := ⟨g, 0, by simp⟩
theorem sqrt_mem_hyperellipticRing {A E : Type} [CommRing A] [Field E] [Algebra A E] {y w : E} {f : A[X]} (e : w ^ 2 = aeval y f) : w ∈ cmB e := ⟨0, 1, by simp⟩
variable {k E : Type} [Field k] [Field E] [Algebra k E] {y w : E} {f : k[X]}
theorem cm_sq (s : Squarefree f) (n : ¬ IsUnit f) {u α β : k[X]} (hu : IsUnit u) (e : u * α ^ 2 = β ^ 2 * f) : β = 0 := by
  by_contra b
  obtain ⟨γ, rfl⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 (hu.dvd_mul_left.1 ⟨f, e⟩)
  have : u * (γ * γ) = f := mul_left_cancel₀ (pow_ne_zero 2 b) (by rw [← e]; ring)
  have g := s γ ⟨u, by rw [← this]; ring⟩
  exact n (this ▸ hu.mul (g.mul g))
theorem cm_cop (α β : k[X]) : ∃ d a b, α = d * a ∧ β = d * b ∧ IsCoprime a b := by
  classical
  obtain ⟨a, b, h1, h2, h3⟩ := extract_gcd α β
  exact ⟨_, a, b, h1, h2, (gcd_isUnit_iff _ _).1 h3⟩
theorem cm_frac {r : E} (m : r ∈ k⟮y⟯) : ∃ g h : k[X], IsCoprime g h ∧ aeval y h ≠ 0 ∧ r * aeval y h = aeval y g := by
  obtain ⟨g, h, rfl⟩ := (mem_adjoin_simple_iff k r).1 m
  obtain ⟨d, a, b, rfl, rfl, c⟩ := cm_cop g h
  by_cases o : aeval y (d * b) = 0
  · exact ⟨0, 1, isCoprime_one_right, by simp, by simp [o]⟩
  rw [map_mul, mul_eq_zero, not_or] at o
  exact ⟨a, b, c, o.2, by simp only [map_mul]; field_simp [o.1, o.2]⟩
theorem aeval_mem_adjoin_simple₂ (g : k[X]) : aeval y g ∈ k⟮y⟯ := (mem_adjoin_simple_iff k _).2 ⟨g, 1, by simp⟩
theorem cm_rep (e : w ^ 2 = aeval y f) (i : ∀ α β : k[X], aeval y α + aeval y β * w = 0 → β = 0) {z : E} (h : z ∈ k⟮y, w⟯) : ∃ γ : k[X], aeval y γ ≠ 0 ∧ z * aeval y γ ∈ cmB e := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 h
  have l : Algebra.adjoin k {y, w} ≤ cmB e := Algebra.adjoin_le (Set.pair_subset (by simpa using aeval_mem_hyperellipticRing e X) (sqrt_mem_hyperellipticRing e))
  by_cases o : b = 0
  · exact ⟨1, by simp, by simp [o]⟩
  obtain ⟨c, d, rfl⟩ := l hb
  have n : aeval y c + aeval y (-d) * w ≠ 0 := fun z => o (by have := neg_eq_zero.1 (i _ _ z); simpa [this] using z)
  have m : aeval y (c ^ 2 - d ^ 2 * f) = (aeval y c + aeval y d * w) * (aeval y c + aeval y (-d) * w) := by simp only [map_sub, map_mul, map_pow, map_neg, ← e]; ring
  refine ⟨_, m ▸ mul_ne_zero o n, ?_⟩
  rw [m, ← mul_assoc, div_mul_cancel₀ _ o]
  exact mul_mem (l ha) ⟨_, _, rfl⟩
theorem cm_inf (t : Transcendental k y) {α β : k[X]} {n : ℕ} (h : aeval y α = y ^ n * aeval y⁻¹ β) : α.natDegree ≤ n := by
  have y0 : y ≠ 0 := fun o => t (o ▸ isAlgebraic_zero)
  by_cases a : α = 0
  · simp [a]
  let _ := invertibleOfNonzero (inv_ne_zero y0)
  have r := eval₂_reverse_mul_pow (algebraMap k E) y⁻¹ β
  rw [invOf_eq_inv, inv_inv, ← aeval_def, ← aeval_def] at r
  have : α * X ^ β.natDegree = X ^ n * β.reverse := transcendental_iff_injective.1 t (by simp only [map_mul, map_pow, aeval_X, h, ← r, inv_pow]; field_simp)
  have := congrArg natDegree this
  have b := natDegree_mul_le (p := X ^ n) (q := β.reverse)
  have := reverse_natDegree_le β
  rw [natDegree_mul_X_pow _ a, natDegree_X_pow] at *
  omega
theorem cm_pow {p : ℕ} (hp : p.Prime) (t : Transcendental k y) {r : E} (h : ∀ n, ∃ s ∈ k⟮y⟯, r = s ^ p ^ n) : ∃ c, r = algebraMap k E c := by
  by_cases r0 : r = 0
  · exact ⟨0, by simp [r0]⟩
  obtain ⟨s, hs, rfl⟩ : ∃ s ∈ k⟮y⟯, r = s := by simpa using h 0
  obtain ⟨g, g', -, g0, e⟩ := cm_frac hs
  obtain ⟨s, hs, e1⟩ := h (g.natDegree + g'.natDegree)
  have lt := Nat.lt_pow_self (n := g.natDegree + g'.natDegree) hp.one_lt
  generalize p ^ _ = q at e1 lt
  obtain ⟨a, b, c, b0, e2⟩ := cm_frac hs
  have e3 : g * b ^ q = g' * a ^ q := transcendental_iff_injective.1 t (by simp only [map_mul, map_pow, ← e, ← e2, e1]; ring)
  have key : ∀ a g : k[X], aeval y g ≠ 0 → g.natDegree < q → a ^ q ∣ g → a = C (a.coeff 0) := fun a g n l d => by
    have := natDegree_le_of_dvd d (by rintro rfl; simp at n)
    rw [natDegree_pow] at this
    exact eq_C_of_natDegree_eq_zero (by nlinarith)
  rw [key a g (e ▸ mul_ne_zero r0 g0) (by omega) (c.pow.dvd_of_dvd_mul_right ⟨g', by rw [e3, mul_comm]⟩), aeval_C] at e2
  rw [key b g' g0 (by omega) (c.symm.pow.dvd_of_dvd_mul_right ⟨g, by rw [← e3, mul_comm]⟩), aeval_C] at e2 b0
  exact ⟨(_ / _) ^ q, by rw [e1, map_pow, map_div₀, eq_div_of_mul_eq b0 e2]⟩
structure cmH (y w : E) (f : k[X]) : Prop where
  t : Transcendental k y
  e : w ^ 2 = aeval y f
  s : Squarefree f
  n : ¬ IsUnit f
  two : (2 : k) ≠ 0
section
variable (H : cmH y w f)
include H
theorem cm_ind (α β : k[X]) (h : aeval y α + aeval y β * w = 0) : β = 0 :=
  cm_sq H.s H.n (α := α) isUnit_one (transcendental_iff_injective.1 H.t (by
    simp only [map_mul, map_pow, ← H.e, map_one]; linear_combination (aeval y α - aeval y β * w) * h))
theorem eq_and_eq_of_add_mul_eq_add_mul {r s r' s' : E} (a : r ∈ k⟮y⟯) (b : s ∈ k⟮y⟯) (c : r' ∈ k⟮y⟯) (d : s' ∈ k⟮y⟯) (h : r + s * w = r' + s' * w) : r = r' ∧ s = s' := by
  obtain ⟨g, g', -, g0, e⟩ := cm_frac (sub_mem a c)
  obtain ⟨u, u', -, u0, e'⟩ := cm_frac (sub_mem b d)
  have := congrArg (aeval y) (cm_ind H (g * u') (u * g') (by simp only [map_mul, ← e, ← e']; linear_combination aeval y g' * aeval y u' * h))
  obtain rfl : s = s' := by simpa [← e', g0, u0, sub_eq_zero] using this
  exact ⟨add_right_cancel h, rfl⟩
theorem cm_perf {p : ℕ} [hp : Fact p.Prime] [CharP E p] (p2 : p ≠ 2) {a : E} (h : ∀ n, ∃ b ∈ k⟮y, w⟯, a = b ^ p ^ n) : ∃ c, a = algebraMap k E c := by
  have rp : ∀ n, ∃ r ∈ k⟮y⟯, ∃ s ∈ k⟮y⟯, a = (r + s * w) ^ p ^ n := fun n => by
    obtain ⟨b, hb, e⟩ := h n
    obtain ⟨γ, g, α, β, e'⟩ := cm_rep H.e (cm_ind H) hb
    exact ⟨_, div_mem (aeval_mem_adjoin_simple₂ α) (aeval_mem_adjoin_simple₂ γ), _, div_mem (aeval_mem_adjoin_simple₂ β) (aeval_mem_adjoin_simple₂ γ), by rw [e, eq_div_of_mul_eq g e']; ring⟩
  obtain ⟨r, hr, s, hs, rfl⟩ : ∃ r ∈ k⟮y⟯, ∃ s ∈ k⟮y⟯, a = r + s * w := by simpa using rp 0
  have key : ∀ n, (∃ u ∈ k⟮y⟯, r = u ^ p ^ n) ∧ ∃ u ∈ k⟮y⟯, s ^ 2 * aeval y f = u ^ p ^ n := fun n => by
    obtain ⟨a, ha, b, hb, e⟩ := rp n
    obtain ⟨m, hm⟩ := (hp.out.odd_of_ne_two p2).pow (n := n)
    rw [add_pow_char_pow, mul_pow, show w ^ p ^ n = aeval y f ^ m * w by rw [hm, ← H.e]; ring, ← mul_assoc] at e
    obtain ⟨e1, e2⟩ := eq_and_eq_of_add_mul_eq_add_mul H hr hs (pow_mem ha _) (mul_mem (pow_mem hb _) (pow_mem (aeval_mem_adjoin_simple₂ f) _)) e
    exact ⟨⟨a, ha, e1⟩, _, mul_mem (pow_mem hb 2) (aeval_mem_adjoin_simple₂ f), by rw [e2, hm]; ring⟩
  obtain ⟨c, rfl⟩ := cm_pow hp.out H.t fun n => (key n).1
  obtain ⟨d, hd⟩ := cm_pow hp.out H.t fun n => (key n).2
  obtain ⟨g, g', -, g0, e⟩ := cm_frac hs
  have e3 : C d * g' ^ 2 = g ^ 2 * f := transcendental_iff_injective.1 H.t (by simp only [map_mul, map_pow, ← e, aeval_C, ← hd]; ring)
  have : g = 0 := by
    by_cases d0 : d = 0
    · simpa [d0, H.s.ne_zero] using e3
    · exact cm_sq H.s H.n (isUnit_C.2 (Ne.isUnit d0)) e3
  exact ⟨c, by simpa [this, g0] using .inl (by simpa [this, g0] using e)⟩
variable (V : ValuationSubring E) (hk : ∀ c, algebraMap k E c ∈ V) (hy : y ∈ V)
include hk hy
theorem cm_loc : (∀ a ∈ k⟮y, w⟯, a ∈ V → ∃ b ∈ cmB H.e, V.valuation b = 1 ∧ a * b ∈ cmB H.e) ∧ (∀ b ∈ cmB H.e, b ∈ V) ∧
    ((∀ a ∈ k⟮y, w⟯, a ∈ V) ∨ ∃ s ∈ cmB H.e, s ≠ 0 ∧ V.valuation s < 1 ∧ ∀ b ∈ cmB H.e, V.valuation b < 1 → V.valuation b ≤ V.valuation s) := by
  set ν := V.valuation
  have p1 : ∀ g : k[X], ν (aeval y g) ≤ 1 := fun g => (V.valuation_le_one_iff _).2 (by
    rw [aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (hk _) (pow_mem hy _))
  have w1 : ν w ≤ 1 := (pow_le_one_iff two_ne_zero).1 (by rw [← map_pow, H.e]; exact p1 f)
  have ml : ∀ (g : k[X]) a, ν (aeval y g * a) ≤ ν a := fun g a => by rw [map_mul]; exact mul_le_of_le_one_left' (p1 g)
  have b1 : ∀ b ∈ cmB H.e, ν b ≤ 1 := by rintro _ ⟨α, β, rfl⟩; exact ν.map_add_le (p1 _) ((ml _ _).trans w1)
  let I : Ideal k[X] :=
    { carrier := {g | ν (aeval y g) < 1}
      add_mem' := fun a b => by simpa using ν.map_add_lt a b
      zero_mem' := by simp
      smul_mem' := fun c g h => by simpa using (ml c _).trans_lt h }
  obtain ⟨π, hπ⟩ := (IsPrincipalIdealRing.principal I).principal
  replace hπ : ∀ g, ν (aeval y g) < 1 ↔ π ∣ g := fun g => (SetLike.ext_iff.1 hπ g).trans Ideal.mem_span_singleton
  have π1 := (hπ π).2 dvd_rfl
  have πu : ¬ IsUnit π := fun u => by simpa using (hπ 1).2 u.dvd
  have le : ∀ g, ν (aeval y g) < 1 → ν (aeval y g) ≤ ν (aeval y π) := fun g h => by
    obtain ⟨c, rfl⟩ := (hπ g).1 h
    rw [mul_comm, map_mul]; exact ml _ _
  have co : ∀ g h, IsCoprime g h → ν (aeval y g) < 1 → ν (aeval y h) = 1 := fun g h c l => (p1 h).eq_of_not_lt fun l' => πu (c.isUnit_of_dvd' ((hπ _).1 l) ((hπ _).1 l'))
  have fr : ∀ r ∈ k⟮y⟯, ∀ b a, ν b = 1 → a ∈ V → a * b = r → ∃ g h : k[X], ν (aeval y h) = 1 ∧ r * aeval y h = aeval y g := fun r m b a u o e => by
    obtain ⟨g, h, c, -, e'⟩ := cm_frac m
    refine ⟨g, h, (p1 h).eq_of_not_lt fun l => ?_, e'⟩
    have := co _ _ c.symm l
    rw [← e', ← e, map_mul, map_mul, u, mul_one] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_right ((V.valuation_le_one_iff a).2 o) zero_le l).ne this
  have hf : ∀ a b, ν (a + b) < 1 → ν (a - b) < 1 → ν a < 1 ∧ ν b < 1 := fun a b h h' => by
    have e : aeval y (C (2 : k)⁻¹) * 2 = 1 := by rw [aeval_C, ← map_ofNat (algebraMap k E), ← map_mul, inv_mul_cancel₀ H.two, map_one]
    refine ⟨?_, ?_⟩
    · convert (ml (C 2⁻¹) _).trans_lt (ν.map_add_lt h h') using 2; linear_combination -a * e
    · convert (ml (C 2⁻¹) _).trans_lt (ν.map_sub_lt h h') using 2; linear_combination -b * e
  have w0 : w ≠ 0 := fun o => one_ne_zero (cm_ind H 0 1 (by simp [o]))
  have ra : ν w < 1 → ∀ g : k[X], ν (aeval y g) < 1 → ν (aeval y g) < ν w := fun l g h => by
    obtain ⟨c, e⟩ := (hπ f).1 (by rw [← H.e, map_pow]; exact pow_lt_one' l two_ne_zero)
    have := (p1 c).eq_of_not_lt fun l' => πu (H.s π (e ▸ mul_dvd_mul_left π ((hπ _).1 l')))
    have e2 := congrArg ν H.e
    rw [e, map_mul, map_mul, this, mul_one, sq, map_mul] at e2
    exact (le g h).trans_lt (e2 ▸ mul_lt_of_lt_one_left (ν.pos_iff.2 w0) l)
  have nm : ∀ α β : k[X], (aeval y α + aeval y β * w) * (aeval y α - aeval y β * w) = aeval y (α ^ 2 - β ^ 2 * f) := fun α β => by simp only [map_sub, map_mul, map_pow, ← H.e]; ring
  have cj : ∀ α β : k[X], aeval y α - aeval y β * w ∈ cmB H.e := fun α β => sub_mem (aeval_mem_hyperellipticRing _ _) (mul_mem (aeval_mem_hyperellipticRing _ _) (sqrt_mem_hyperellipticRing _))
  refine ⟨fun a m o => ?_, fun b m => (V.valuation_le_one_iff _).1 (b1 b m), ?_⟩
  · obtain ⟨γ, g0, α, β, e⟩ := cm_rep H.e (cm_ind H) m
    obtain ⟨d, α, β, rfl, rfl, c⟩ := cm_cop α β
    have rm := div_mem (aeval_mem_adjoin_simple₂ (y := y) d) (aeval_mem_adjoin_simple₂ γ)
    replace e : a = aeval y d / aeval y γ * (aeval y α + aeval y β * w) := by rw [eq_div_of_mul_eq g0 e, map_mul, map_mul]; ring
    generalize aeval y d / aeval y γ = r at e rm
    rcases (b1 _ (cj α β)).eq_or_lt with u | u
    · obtain ⟨g, h, h1, h2⟩ := fr _ (mul_mem rm (aeval_mem_adjoin_simple₂ _)) _ a u o (by rw [e, mul_assoc, nm])
      exact ⟨_, mul_mem (cj α β) (aeval_mem_hyperellipticRing _ h), by rw [map_mul, u, h1, mul_one], by rw [e, ← mul_assoc, mul_assoc r, nm, h2]; exact aeval_mem_hyperellipticRing _ _⟩
    obtain ⟨g, h, c', -, e'⟩ := cm_frac rm
    have e2 : a * aeval y h = aeval y g * (aeval y α + aeval y β * w) := by rw [e, ← e']; ring
    refine ⟨_, aeval_mem_hyperellipticRing _ h, (p1 h).eq_of_not_lt fun l => ?_, e2 ▸ mul_mem (aeval_mem_hyperellipticRing _ _) ⟨_, _, rfl⟩⟩
    have e3 : ν (aeval y α + aeval y β * w) ≤ ν (aeval y h) := by
      have := congrArg ν e2
      rw [map_mul, map_mul, co _ _ c'.symm l, one_mul] at this
      exact this ▸ mul_le_of_le_one_left' ((V.valuation_le_one_iff a).2 o)
    obtain ⟨a1, a2⟩ := hf _ _ (e3.trans_lt l) u
    have e4 : ν (aeval y β * w) = ν w := by rw [map_mul, co _ _ c a1, one_mul]
    rw [ν.map_add_eq_of_lt_right (e4 ▸ ra (e4 ▸ a2) _ a1), e4] at e3
    exact (ra (e4 ▸ a2) _ l).not_ge e3
  by_cases π0 : π = 0
  · refine .inl fun a m => ?_
    obtain ⟨γ, g0, e⟩ := cm_rep H.e (cm_ind H) m
    have := b1 _ e
    rwa [map_mul, (p1 γ).eq_of_not_lt fun l => g0 (by rw [zero_dvd_iff.1 (π0 ▸ (hπ γ).1 l : 0 ∣ γ), map_zero]), mul_one, V.valuation_le_one_iff] at this
  rcases w1.eq_or_lt with u | u
  · refine .inr ⟨_, aeval_mem_hyperellipticRing _ π, fun o => π0 (transcendental_iff.1 H.t _ o), π1, ?_⟩
    rintro _ ⟨α, β, rfl⟩ l
    rcases (b1 _ (cj α β)).eq_or_lt with u' | u'
    · have := congrArg ν (nm α β)
      rw [map_mul, u', mul_one] at this
      rw [this] at l ⊢
      exact le _ l
    obtain ⟨a1, a2⟩ := hf _ _ l u'
    rw [map_mul, u, mul_one] at a2
    exact ν.map_add_le (le _ a1) (by rw [map_mul, u, mul_one]; exact le _ a2)
  refine .inr ⟨w, sqrt_mem_hyperellipticRing _, w0, u, ?_⟩
  rintro _ ⟨α, β, rfl⟩ l
  exact ν.map_add_le (ra u _ (by simpa using ν.map_sub_lt l ((ml β w).trans_lt u))).le (ml _ _)
end
theorem cm_glob (H : cmH y w f) {a : E} (m : a ∈ k⟮y, w⟯) (h : ∀ V : ValuationSubring E, (∀ c, algebraMap k E c ∈ V) → y ∈ V → a ∈ V) : a ∈ cmB H.e := by
  let I : Ideal (cmB H.e).toSubring :=
    { carrier := {b | a * b ∈ cmB H.e}
      add_mem' := fun s t => by simpa [mul_add] using add_mem s t
      zero_mem' := by simp
      smul_mem' := fun c g h => by simpa [mul_left_comm] using mul_mem c.2 h }
  by_contra n
  obtain ⟨V, h1, h2⟩ := I.image_subset_nonunits_valuationSubring fun o => n (by simpa [I] using (Ideal.eq_top_iff_one I).1 o)
  have a1 : ∀ c, algebraMap k E c ∈ V := fun c => h1 (Subalgebra.algebraMap_mem _ c)
  have a2 : y ∈ V := h1 (by simpa using aeval_mem_hyperellipticRing H.e X)
  obtain ⟨b, b1, b2, b3⟩ := (cm_loc H V a1 a2).1 a m (h V a1 a2)
  exact ((V.mem_nonunits_iff).1 (h2 ⟨⟨b, b1⟩, b3, rfl⟩)).ne b2
end ProPGrothendieck.CurveTowers.M
