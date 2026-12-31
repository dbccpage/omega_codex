import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part04
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part18
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasNineteen.Part21

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.H
open ProPGrothendieck.CurveTowers.S Polynomial
variable {k E : Type} [Field k] [Field E] [Algebra k E] {W W' : ValuationSubring E} {a b : E} {c d : k}
def hasValueAt₂ (W : ValuationSubring E) (a : E) (c : k) : Prop := W.valuation (a - algebraMap k E c) < 1
theorem valuation_mul_lt_one_of_lt_one_of_mem₂ (h : W.valuation a < 1) (m : b ∈ W) : W.valuation (a * b) < 1 := by
  rw [map_mul]; exact mul_lt_one_of_lt_of_le h ((W.valuation_le_one_iff _).2 m)
theorem mem_of_valuation_lt_one (h : W.valuation a < 1) : a ∈ W := (W.valuation_le_one_iff _).1 h.le
theorem mem_valuationSubring_of_pow_mem {n : ℕ} (n0 : n ≠ 0) (h : a ^ n ∈ W) : a ∈ W := by
  rwa [← W.valuation_le_one_iff, map_pow, pow_le_one_iff n0, W.valuation_le_one_iff] at h
theorem algebraMap_mem_of_place (w : IsPlaceTrivialOnConstants k W) (c : k) : algebraMap k E c ∈ W := w.2 _ (isAlgebraic_algebraMap c)
theorem hasValueAt_add (h : hasValueAt₂ W a c) (g : hasValueAt₂ W b d) : hasValueAt₂ W (a + b) (c + d) := by
  rw [hasValueAt₂, map_add, add_sub_add_comm]; exact W.valuation.map_add_lt h g
theorem hasValueAt_neg (h : hasValueAt₂ W a c) : hasValueAt₂ W (-a) (-c) := by
  rwa [hasValueAt₂, map_neg, neg_sub_neg, ← W.valuation.map_neg, neg_sub]
theorem hasValueAt_algebraMap (c : k) : hasValueAt₂ W (algebraMap k E c) c := by simp [hasValueAt₂]
section
variable (w : ∀ c, algebraMap k E c ∈ W)
include w
theorem mem_of_hasValueAt₂ (h : hasValueAt₂ W a c) : a ∈ W := by simpa using add_mem (mem_of_valuation_lt_one h) (w c)
theorem hasValueAt_mul (h : hasValueAt₂ W a c) (g : hasValueAt₂ W b d) : hasValueAt₂ W (a * b) (c * d) := by
  rw [hasValueAt₂, show a * b - algebraMap k E (c * d) = (a - algebraMap k E c) * b + (b - algebraMap k E d) * algebraMap k E c by rw [map_mul]; ring]
  exact W.valuation.map_add_lt (valuation_mul_lt_one_of_lt_one_of_mem₂ h (mem_of_hasValueAt₂ w g)) (valuation_mul_lt_one_of_lt_one_of_mem₂ g (w c))
theorem hasValueAt_pow (h : hasValueAt₂ W a c) : ∀ n : ℕ, hasValueAt₂ W (a ^ n) (c ^ n)
  | 0 => by simp [hasValueAt₂]
  | n + 1 => by rw [pow_succ, pow_succ]; exact hasValueAt_mul w (hasValueAt_pow h n) h
theorem valuation_lt_one_iff_value_eq_zero (h : hasValueAt₂ W a c) : W.valuation a < 1 ↔ c = 0 := by
  refine ⟨fun l => ?_, by rintro rfl; simpa [hasValueAt₂] using h⟩
  have := W.valuation.map_sub_lt l h
  rw [sub_sub_cancel, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at this
  exact this.resolve_right (· (w _))
theorem hasValueAt_unique₂ (h : hasValueAt₂ W a c) (g : hasValueAt₂ W a d) : c = d := sub_eq_zero.1 (by simpa [← sub_eq_add_neg] using valuation_lt_one_iff_value_eq_zero w (hasValueAt_add h (hasValueAt_neg g)))
theorem hasValueAt_inv (h : hasValueAt₂ W a c) (n : c ≠ 0) : hasValueAt₂ W a⁻¹ c⁻¹ := by
  have := (valuation_lt_one_iff_value_eq_zero w h).not.2 n
  rw [FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, not_or, not_not] at this
  have u := this.1
  have v : algebraMap k E c ≠ 0 := by simpa
  rw [hasValueAt₂, show a⁻¹ - algebraMap k E c⁻¹ = (a - algebraMap k E c) * -(a⁻¹ * algebraMap k E c⁻¹) by rw [map_inv₀]; field_simp; ring]
  exact valuation_mul_lt_one_of_lt_one_of_mem₂ h (neg_mem (mul_mem this.2 (w _)))
end
def valueAgreementSubring (w : IsPlaceTrivialOnConstants k W) (w' : IsPlaceTrivialOnConstants k W') (σ : k ≃+* k) : Subring E where
  carrier := {a | ∃ c, hasValueAt₂ W a c ∧ hasValueAt₂ W' a (σ c)}
  mul_mem' := fun ⟨c, u, v⟩ ⟨d, x, y⟩ => ⟨c * d, hasValueAt_mul (algebraMap_mem_of_place w) u x, map_mul σ c d ▸ hasValueAt_mul (algebraMap_mem_of_place w') v y⟩
  one_mem' := ⟨1, by simp [hasValueAt₂], by simp [hasValueAt₂]⟩
  add_mem' := fun ⟨c, u, v⟩ ⟨d, x, y⟩ => ⟨c + d, hasValueAt_add u x, map_add σ c d ▸ hasValueAt_add v y⟩
  zero_mem' := ⟨0, by simp [hasValueAt₂], by simp [hasValueAt₂]⟩
  neg_mem' := fun ⟨c, u, v⟩ => ⟨-c, hasValueAt_neg u, map_neg σ c ▸ hasValueAt_neg v⟩
section
variable {w : IsPlaceTrivialOnConstants k W} {w' : IsPlaceTrivialOnConstants k W'} {σ : k ≃+* k}
theorem mem_and_mem_of_mem_valueAgreement (h : a ∈ valueAgreementSubring w w' σ) : a ∈ W ∧ a ∈ W' := h.elim fun _ u => ⟨mem_of_hasValueAt₂ (algebraMap_mem_of_place w) u.1, mem_of_hasValueAt₂ (algebraMap_mem_of_place w') u.2⟩
theorem valuation_lt_one_iff_of_mem_valueAgreement (h : a ∈ valueAgreementSubring w w' σ) : W.valuation a < 1 ↔ W'.valuation a < 1 := h.elim fun _ u => by
  rw [valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place w) u.1, valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place w') u.2, map_eq_zero]
theorem inv_mem_valueAgreement (h : a ∈ valueAgreementSubring w w' σ) (m : a⁻¹ ∈ W ∨ a⁻¹ ∈ W') : a⁻¹ ∈ valueAgreementSubring w w' σ := by
  obtain rfl | a0 := eq_or_ne a 0
  · rw [inv_zero]; exact h
  have n : ¬ W.valuation a < 1 := fun l => m.elim (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 l).resolve_left a0) (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 ((valuation_lt_one_iff_of_mem_valueAgreement h).1 l)).resolve_left a0)
  obtain ⟨c, u, v⟩ := h
  rw [valuation_lt_one_iff_value_eq_zero (algebraMap_mem_of_place w) u] at n
  exact ⟨c⁻¹, hasValueAt_inv (algebraMap_mem_of_place w) u n, map_inv₀ σ c ▸ hasValueAt_inv (algebraMap_mem_of_place w') v (by simpa)⟩
theorem hasValueAt_map_of_mem_valueAgreement (h : a ∈ valueAgreementSubring w w' σ) (u : hasValueAt₂ W a c) : hasValueAt₂ W' a (σ c) := h.elim fun _ v => hasValueAt_unique₂ (algebraMap_mem_of_place w) v.1 u ▸ v.2
theorem values_at_places_of_charP {p n : ℕ} [hp : Fact p.Prime] [CharP k p] (ev : ∀ W, IsPlaceTrivialOnConstants k W → ∀ a ∈ W, ∃ c : k, hasValueAt₂ (E := E) W a c) (h : ∀ l < p, ((a + l) ^ (p - 1)) ^ p ^ n ∈ valueAgreementSubring w w' σ) : a ∈ valueAgreementSubring w w' σ := by
  have p1 := hp.out.one_lt
  have n0 : p - 1 ≠ 0 := by omega
  have m := mem_and_mem_of_mem_valueAgreement (h 0 hp.out.pos)
  rw [Nat.cast_zero, add_zero, ← pow_mul] at m
  obtain ⟨c, u⟩ := ev W w a (mem_valuationSubring_of_pow_mem (by positivity) m.1)
  obtain ⟨d, v⟩ := ev W' w' a (mem_valuationSubring_of_pow_mem (by positivity) m.2)
  refine ⟨c, u, (?_ : d = σ c) ▸ v⟩
  have e : ∀ l < p, (d + l) ^ (p - 1) = (σ c + l) ^ (p - 1) := fun l o => iterateFrobenius_inj k p n (by
    have := fun W (w : IsPlaceTrivialOnConstants k W) c (u : hasValueAt₂ W a c) => hasValueAt_pow (algebraMap_mem_of_place w) (hasValueAt_pow (algebraMap_mem_of_place w) (hasValueAt_add u (hasValueAt_algebraMap (l : k))) (p - 1)) (p ^ n)
    rw [map_natCast] at this
    simpa [iterateFrobenius_def] using hasValueAt_unique₂ (algebraMap_mem_of_place w') (this _ w' _ v) (hasValueAt_map_of_mem_valueAgreement (h l o) (this _ w _ u)))
  generalize σ c = c at e
  have f : ∀ x : k, x ^ p = x ^ (p - 1) * x := fun x => by rw [← pow_succ, Nat.sub_add_cancel p1.le]
  by_cases o : (-c) ^ p = -c
  · obtain ⟨l, q⟩ := (bot_le (a := (ZMod.castHom dvd_rfl k).fieldRange)) ((Subfield.mem_bot_iff_pow_eq_self k p).2 o)
    rw [← ZMod.natCast_zmod_val l, map_natCast] at q
    have := e _ l.val_lt
    rw [q, add_neg_cancel, zero_pow n0, pow_eq_zero_iff n0] at this
    exact add_neg_eq_zero.1 this
  have e0 := e 0 hp.out.pos
  have e1 := e 1 p1
  have a1 := add_pow_char (p := p) c 1
  have a2 := add_pow_char (p := p) d 1
  rw [Nat.cast_zero, add_zero, add_zero] at e0
  rw [Nat.cast_one] at e1
  rw [f, f c, one_pow] at a1
  rw [f, f d, one_pow, e0, e1] at a2
  by_contra n
  have : (c + 1) ^ (p - 1) = c ^ (p - 1) := mul_right_cancel₀ (sub_ne_zero.2 n) (by linear_combination a2 - a1)
  rw [this] at a1
  exact o (by rw [neg_pow, neg_one_pow_char, f]; linear_combination -c * a1)
end
variable {p : ℕ} [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c)
include hk
theorem exists_prime_pow_mem_adjoin_int {A : Type} [CommRing A] [Nontrivial A] [Algebra k A] {T : Set A} (fT : T.Finite) {s : A} (si : IsIntegral (Algebra.adjoin ℤ T) s)
    (h : ∀ (F G : Algebra.adjoin k (insert s T) →ₐ[k] k) (σ : k ≃+* k), (∀ t, t.1 ∈ T → G t = σ (F t)) → ∀ t, t.1 = s → G t = σ (F t)) : ∃ a, s ^ p ^ a ∈ Algebra.adjoin ℤ T := by
  have it : ∀ (R B : Type) [CommRing R] [CommRing B] (f : R →+* B) (g : k →+* B) c, f.IsIntegralElem (g c) := fun R B _ _ f g c => by
    obtain ⟨n, n0, e⟩ := hk c
    exact p6_int f (Nat.one_lt_pow n0 hp.out.one_lt) 1 (by rw [← map_pow, e, map_one, one_mul])
  let R := Algebra.adjoin ℤ T
  have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
  have : CharP R p := R.val.toRingHom.charP Subtype.val_injective p
  let _ := ZMod.algebra R p
  have : Algebra.FiniteType ℤ R := .adjoin_of_finite fT
  have : IsScalarTower ℤ (ZMod p) R := .of_algebraMap_eq fun n => by simp
  have : Algebra.FiniteType (ZMod p) R := .of_restrictScalars_finiteType ℤ _ _
  let B := Algebra.adjoin R {s}
  let D := Algebra.adjoin k (insert s T)
  have tB : ∀ u ∈ insert s T, u ∈ B := by
    rintro u (rfl | o)
    exacts [Algebra.subset_adjoin rfl, B.algebraMap_mem (⟨u, Algebra.subset_adjoin o⟩ : R)]
  have le : B.toSubring ≤ D.toSubring := fun z o => by
    induction o using Algebra.adjoin_induction with
    | mem x o => exact Algebra.subset_adjoin (.inl o)
    | algebraMap c => exact Algebra.adjoin_le (S := subalgebraOfSubring D.toSubring) (fun x o => Algebra.subset_adjoin (R := k) (.inr o)) c.2
    | add x y _ _ a b => exact add_mem a b
    | mul x y _ _ a b => exact mul_mem a b
  let i : B →+* D := Subring.inclusion le
  have ib : i.IsIntegral := fun ⟨z, o⟩ => by
    induction o using Algebra.adjoin_induction with
    | mem x o => exact i.isIntegralElem_map (x := ⟨x, tB x o⟩)
    | algebraMap c => exact it _ _ _ (algebraMap k D) c
    | add x y _ _ a b => exact a.add _ b
    | mul x y _ _ a b => exact a.mul _ b
  have ex : ∀ f : B →+* k, ∃ (F : D →ₐ[k] k) (σ : k ≃+* k), ∀ b : B, σ (F (i b)) = f b := fun f => by
    obtain ⟨ψ, e⟩ := SurfaceActionLimitTower.M.exists_extension_of_isIntegral_of_ker_le _ ib f (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (Subring.inclusion_injective le)]; exact bot_le)
    let σ := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral (ψ.comp (algebraMap k D)) (it _ _ _ (RingHom.id k)))
    exact ⟨⟨σ.symm.toRingHom.comp ψ, σ.symm_apply_apply⟩, σ, fun b => (σ.apply_symm_apply _).trans (e b)⟩
  obtain ⟨a, r, e⟩ := s1_holds p R B k ⟨s, Algebra.subset_adjoin rfl⟩ ((isIntegral_algHom_iff B.val Subtype.val_injective).1 si)
    (by rw [← Algebra.adjoin_adjoin_coe_preimage]; congr 1; ext z; simp [Subtype.ext_iff]) fun f g e => by
      obtain ⟨F, σ, a⟩ := ex f
      obtain ⟨G, τ, b⟩ := ex g
      rw [← a, ← b, h F G (σ.trans τ.symm) (fun u o => τ.injective ((b ⟨u, tB u (.inr o)⟩).trans ((RingHom.congr_fun e ⟨u, Algebra.subset_adjoin o⟩).symm.trans
        ((a ⟨u, tB u (.inr o)⟩).symm.trans (τ.apply_symm_apply _).symm)))) _ rfl]
      exact (τ.apply_symm_apply _).symm
  exact ⟨a, (show s ^ p ^ a = r.1 from congrArg Subtype.val e) ▸ r.2⟩
omit hk hp [CharP k p] [IsAlgClosed k] in
theorem exists_valuationSubring_hasValueAt {A : Type} [CommRing A] [Algebra k A] (ι : A →ₐ[k] E) (ii : Function.Injective ι) (F : A →ₐ[k] k) : ∃ V : ValuationSubring E, ∀ a, hasValueAt₂ V (ι a) (F a) := by
  let e := RingEquiv.ofBijective ι.toRingHom.rangeRestrict ⟨fun _ _ h => ii (congrArg Subtype.val h), ι.toRingHom.rangeRestrict_surjective⟩
  obtain ⟨V, -, v2⟩ := (RingHom.ker (F.toRingHom.comp e.symm.toRingHom)).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
  exact ⟨V, fun a => v2 ⟨e (a - algebraMap k A (F a)), show F (e.symm (e _)) = 0 by rw [e.symm_apply_apply]; simp, (map_sub ι _ _).trans (by rw [ι.commutes])⟩⟩
omit [CharP k p] [IsAlgClosed k] in
theorem constant_mem_valuationSubring₂ (c : k) : algebraMap k E c ∈ W := by
  obtain ⟨i, i0, q⟩ := hk c
  refine (W.valuation_le_one_iff _).1 (not_lt.1 fun r => ?_)
  have := pow_lt_pow_right₀ r (Nat.one_lt_pow i0 hp.out.one_lt)
  rw [pow_one, ← map_pow, ← map_pow, q] at this
  exact this.false
omit [CharP k p] in
theorem place_of_ne_top (n : W ≠ ⊤) : IsPlaceTrivialOnConstants k W := ⟨n, fun x a => by
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  exact constant_mem_valuationSubring₂ hk c⟩
theorem unique_value_over_cone_point (ev : ∀ W, IsPlaceTrivialOnConstants k W → ∀ a ∈ W, ∃ c : k, hasValueAt₂ (E := E) W a c) {T : Set E} (fT : T.Finite) (t1 : 1 ∈ T) {z y : E} (zT : z ∈ T) (nc : ∀ c, z ≠ algebraMap k E c) {q : ℕ} (q0 : q ≠ 0)
    (h : ∀ W W' (w : IsPlaceTrivialOnConstants k W) (w' : IsPlaceTrivialOnConstants k W') σ, ∀ g ∈ T, g ≠ 0 → (∀ m ∈ T, m / g ∈ valueAgreementSubring w w' σ) → y / g ^ q ∈ valueAgreementSubring w w' σ) : ∃ a, (C y * X ^ q) ^ p ^ a ∈ Algebra.adjoin ℤ ((C · * X) '' T) := by
  let K := FractionRing E[X]
  let j := IsScalarTower.toAlgHom k E[X] K
  have ji : Function.Injective j := IsFractionRing.injective E[X] K
  let κ : E →+* K := (algebraMap E[X] K).comp C
  have dv : ∀ m g (n : ℕ), j (C m * X ^ n) * (j (C g * X))⁻¹ ^ n = κ (m / g ^ n) := fun m g n => by
    have : j X ≠ 0 := (map_ne_zero_iff j ji).2 X_ne_zero
    rw [map_div₀, map_pow, map_mul, map_mul, map_pow, mul_inv, mul_pow, mul_mul_mul_comm, ← mul_pow, mul_inv_cancel₀ this, one_pow, mul_one, inv_pow]; rfl
  have mx : ∀ V : ValuationSubring K, ∃ g ∈ T, ∃ b ∈ V, j (C y * X ^ q) = j (C g * X) ^ q * b := fun V => by
    suffices ∃ g ∈ T, g ≠ 0 ∧ y / g ^ q ∈ V.comap κ by
      obtain ⟨g, u, n, v⟩ := this
      exact ⟨g, u, _, v, by rw [← dv, mul_left_comm, ← mul_pow, mul_inv_cancel₀ ((map_ne_zero_iff j ji).2 (by simpa)), one_pow, mul_one]⟩
    by_cases o : V.comap κ = ⊤
    · exact ⟨1, t1, one_ne_zero, o.ge trivial⟩
    obtain ⟨g, u, v⟩ := T.exists_max_image (V.comap κ).valuation fT ⟨1, t1⟩
    have n : g ≠ 0 := fun e => by simpa [e] using v 1 t1
    exact ⟨g, u, n, (mem_and_mem_of_mem_valueAgreement (h _ _ (place_of_ne_top hk o) (place_of_ne_top hk o) (.refl k) g u n fun m x => (ev _ (place_of_ne_top hk o) _ ((ValuationSubring.valuation_le_one_iff _ _).1 (by
      rw [map_div₀]; exact div_le_one_of_le₀ (v m x) zero_le))).imp fun _ e => ⟨e, e⟩)).1⟩
  refine exists_prime_pow_mem_adjoin_int hk (fT.image _) ?_ fun F G σ e t et => ?_
  · let R := Algebra.adjoin ℤ ((C · * X) '' T)
    have : j (C y * X ^ q) ∈ (integralClosure (Subring.closure (Set.range (algebraMap R K))) K).toSubring := iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun V => by
      obtain ⟨g, u, b, v, e⟩ := mx V
      exact e ▸ mul_mem (pow_mem (V.2 ⟨⟨_, Algebra.subset_adjoin ⟨g, u, rfl⟩⟩, rfl⟩) q) v)
    rw [← RingHom.coe_range, Subring.closure_eq] at this
    refine (isIntegral_algHom_iff (IsScalarTower.toAlgHom R E[X] K) ji).1 ?_
    obtain ⟨P, m, e⟩ := this
    obtain ⟨Q, rfl, -, m'⟩ := lifts_and_degree_eq_and_monic (f := (algebraMap R K).rangeRestrict) (map_surjective _ (algebraMap R K).rangeRestrict_surjective P) m
    rw [eval₂_map] at e
    exact ⟨Q, m', e⟩
  let D := Algebra.adjoin k (insert (C y * X ^ q) ((C · * X) '' T))
  let u (g) (m : g ∈ T) : D := ⟨C g * X, Algebra.subset_adjoin (.inr ⟨g, m, rfl⟩)⟩
  have pt : ∀ F : D →ₐ[k] k, ((∀ g m, F (u g m) = 0) → F t = 0) ∧ ∀ g m, F (u g m) ≠ 0 → ∃ W, IsPlaceTrivialOnConstants k W ∧ hasValueAt₂ W (y / g ^ q) (F t * (F (u g m))⁻¹ ^ q) ∧ ∀ g' m', hasValueAt₂ W (g' / g) (F (u g' m') * (F (u g m))⁻¹) := fun F => by
    obtain ⟨V, v⟩ := exists_valuationSubring_hasValueAt (j.comp D.val) (ji.comp Subtype.val_injective) F
    have w := constant_mem_valuationSubring₂ (W := V) hk
    refine ⟨fun o => (valuation_lt_one_iff_value_eq_zero w (v t)).1 ?_, fun g m o => ?_⟩
    · obtain ⟨g, m, b, x, e⟩ := mx V
      exact (congrArg V.valuation ((congrArg j et).trans e)).trans_lt (valuation_mul_lt_one_of_lt_one_of_mem₂ ((valuation_lt_one_iff_value_eq_zero w (hasValueAt_pow w (v (u g m)) q)).2 (by rw [o g m, zero_pow q0])) x)
    have tr : ∀ a (c : k), hasValueAt₂ V (κ a) c → hasValueAt₂ (V.comap κ) a c := fun a c l => by
      rw [hasValueAt₂, show algebraMap k K c = κ (algebraMap k E c) from rfl, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at l
      exact (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 l
    have i := hasValueAt_inv w (v _) o
    have l : ∀ g' m', hasValueAt₂ (V.comap κ) (g' / g) (F (u g' m') * (F (u g m))⁻¹) := fun g' m' => tr _ _ (by
      have := dv g' g 1
      simp only [pow_one] at this
      rw [← this]; exact hasValueAt_mul w (v (u g' m')) i)
    refine ⟨_, place_of_ne_top hk fun x => ?_, tr _ _ (by rw [← dv, ← et]; exact hasValueAt_mul w (v t) (hasValueAt_pow w i q)), l⟩
    have c := fun g' m' => sub_eq_zero.1 (((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (l g' m')).resolve_right (· (x.ge trivial)))
    have n : g ≠ 0 := fun e => o (by rw [show u g m = 0 from Subtype.ext (by simp [u, e]), map_zero])
    exact nc (F (u z zT) * (F (u g m))⁻¹ / (F (u 1 t1) * (F (u g m))⁻¹)) (by rw [map_div₀, ← c z zT, ← c 1 t1]; field_simp)
  have e' := fun g m => e (u g m) ⟨g, m, rfl⟩
  by_cases o : ∀ g m, F (u g m) = 0
  · rw [(pt F).1 o, (pt G).1 fun g m => by rw [e' g m, o g m, map_zero], map_zero]
  push Not at o
  obtain ⟨g, m, o⟩ := o
  have o' : G (u g m) ≠ 0 := by rw [e' g m]; simpa
  obtain ⟨W, w, a, b⟩ := (pt F).2 g m o
  obtain ⟨W', w', a', b'⟩ := (pt G).2 g m o'
  have := hasValueAt_unique₂ (algebraMap_mem_of_place w') a' (hasValueAt_map_of_mem_valueAgreement (h W W' w w' σ g m (fun e => o (by rw [show u g m = 0 from Subtype.ext (by simp [u, e]), map_zero])) fun g' m' => ⟨_, b g' m', by
    rw [map_mul, map_inv₀, ← e' g m, ← e' g' m']; exact b' g' m'⟩) a)
  rw [map_mul, map_pow, map_inv₀, ← e' g m] at this
  exact mul_right_cancel₀ (pow_ne_zero _ (inv_ne_zero o')) this
end ProPGrothendieck.CurveTowers.A.H
