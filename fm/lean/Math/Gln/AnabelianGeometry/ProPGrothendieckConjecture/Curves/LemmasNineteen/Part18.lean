import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part11
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.HigherDimensionalBase.SpanOverGeneralPoint
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

noncomputable section
namespace ProPGrothendieck.CurveTowers.S
open Polynomial
theorem p6_int {R A : Type} [CommRing R] [CommRing A] (f : R →+* A) {a : A} {q : ℕ} (h : 1 < q) (r : R) (e : a ^ q = f r * a) : f.IsIntegralElem a :=
  ⟨X ^ q - C r * X, monic_X_pow_sub ((degree_C_mul_X_le r).trans_lt (by exact_mod_cast h)), by simp [e]⟩
theorem p6_alg (s1 : S1) {p : ℕ} [hp : Fact p.Prime] {k A : Type} [Field k] [CharP k p] [IsAlgClosed k] [CommRing A] [Algebra k A] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c)
    {T : Set A} (fT : T.Finite) (aT : Algebra.adjoin k T = ⊤) (c : k) {t : A} (m : t ∈ T)
    (h : ∀ (F G : A →ₐ[k] k) (σ : k ≃+* k), (∀ t ∈ T, G t = σ (F t)) → F t ≠ 0 → σ c = c) : ∃ a, (c • t) ^ p ^ a ∈ Subring.closure T := by
  let _ : Algebra (ZMod p) A := ((algebraMap k A).comp (ZMod.castHom dvd_rfl k)).toAlgebra
  have it : ∀ (R B : Type) [CommRing R] [CommRing B] (f : R →+* B) (g : k →+* B) c, f.IsIntegralElem (g c) := fun R B _ _ f g c => by
    obtain ⟨n, n0, e⟩ := hk c
    exact p6_int f (Nat.one_lt_pow n0 hp.out.one_lt) 1 (by rw [← map_pow, e, map_one, one_mul])
  let R := Algebra.adjoin (ZMod p) T
  have : Algebra.FiniteType (ZMod p) R := .adjoin_of_finite fT
  let B := Algebra.adjoin R {c • t}
  have tB : ∀ u ∈ T, u ∈ B := fun u o => B.algebraMap_mem (⟨u, Algebra.subset_adjoin o⟩ : R)
  have ib : B.val.toRingHom.IsIntegral := fun z => by
    have o : z ∈ Algebra.adjoin k T := aT.ge trivial
    induction o using Algebra.adjoin_induction with
    | mem x o => exact B.val.toRingHom.isIntegralElem_map (x := ⟨x, tB x o⟩)
    | algebraMap c => exact it _ _ _ _ c
    | add x y _ _ a b => exact a.add _ b
    | mul x y _ _ a b => exact a.mul _ b
  have ex : ∀ f : B →+* k, ∃ (F : A →ₐ[k] k) (σ : k ≃+* k), ∀ b : B, σ (F b) = f b := fun f => by
    obtain ⟨ψ, e⟩ := SurfaceActionLimitTower.M.exists_extension_of_isIntegral_of_ker_le _ ib f (by rw [(RingHom.injective_iff_ker_eq_bot _).1 Subtype.val_injective]; exact bot_le)
    let σ := RingEquiv.ofBijective _ (IsAlgClosed.ringHom_bijective_of_isIntegral (ψ.comp (algebraMap k A)) (it _ _ _ (RingHom.id k)))
    exact ⟨⟨σ.symm.toRingHom.comp ψ, σ.symm_apply_apply⟩, σ, fun b => (σ.apply_symm_apply _).trans (e b)⟩
  obtain ⟨n, n0, e⟩ := hk c
  have q1 := Nat.one_lt_pow n0 hp.out.one_lt
  obtain ⟨a, r, e⟩ := s1 p R B k ⟨c • t, Algebra.subset_adjoin rfl⟩ (p6_int _ q1 (⟨t, Algebra.subset_adjoin m⟩ ^ (p ^ n - 1)) (Subtype.ext (by
      change (c • t) ^ p ^ n = t ^ (p ^ n - 1) * c • t
      rw [_root_.smul_pow, e, mul_smul_comm, ← pow_succ, Nat.sub_add_cancel q1.le])))
    (by rw [← Algebra.adjoin_adjoin_coe_preimage]; congr 1; ext z; simp [Subtype.ext_iff]) fun f g e => by
      obtain ⟨F, σ, a⟩ := ex f
      obtain ⟨G, τ, b⟩ := ex g
      have w : ∀ u ∈ T, τ (G u) = σ (F u) := fun u o => (b ⟨u, tB u o⟩).trans ((RingHom.congr_fun e ⟨u, Algebra.subset_adjoin o⟩).symm.trans (a ⟨u, tB u o⟩).symm)
      rw [← a, ← b, map_smul F, map_smul G, smul_eq_mul, smul_eq_mul, map_mul, map_mul, w t m]
      by_cases z : F t = 0
      · simp [z]
      · rw [← τ.apply_symm_apply (σ c)]
        exact congrArg (τ · * _) (h F G (σ.trans τ.symm) (fun u o => by simp [← w u o]) z)
  refine ⟨a, ?_⟩
  rw [show (c • t) ^ p ^ a = r.1 from congrArg Subtype.val e]
  obtain ⟨r, o⟩ := r
  clear e
  induction o using Algebra.adjoin_induction with
  | mem x o => exact Subring.subset_closure o
  | algebraMap c =>
    obtain ⟨c, rfl⟩ := ZMod.natCast_zmod_surjective c
    simpa only [map_natCast] using natCast_mem _ c
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b
theorem p6_pt {k E A : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] [CommRing A] [Algebra k A] (j : A →ₐ[k] E[X]) (ji : Function.Injective j) (F : A →ₐ[k] k)
    {m₀ m₁ : E} {t₀ t₁ : A} (e₀ : j t₀ = C m₀ * X) (e₁ : j t₁ = C m₁ * X) (z : F t₀ ≠ 0) (li : ∀ c : k, m₁ ≠ c • m₀) :
    ∃ W, IsPlaceTrivialOnConstants k W ∧ ∀ m t, j t = C m * X → W.valuation (m / m₀ - algebraMap k E (F t / F t₀)) < 1 := by
  let K := FractionRing E[X]
  let ι : A →+* K := (algebraMap E[X] K).comp j
  have ii : Function.Injective ι := (IsFractionRing.injective E[X] K).comp ji
  let e := RingEquiv.ofBijective ι.rangeRestrict ⟨fun _ _ h => ii (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  obtain ⟨V, v1, v2⟩ := (RingHom.ker (F.toRingHom.comp e.symm.toRingHom)).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top _)
  have a1 : ∀ a, V.valuation (ι a) ≤ 1 := fun a => (V.valuation_le_one_iff _).2 (v1 ⟨a, rfl⟩)
  have a2 : ∀ a, F a = 0 → V.valuation (ι a) < 1 := fun a o => v2 ⟨e a, by simpa using o, rfl⟩
  have a3 : ∀ a, F a ≠ 0 → V.valuation (ι a) = 1 := fun a o => (a1 a).eq_of_not_lt fun l => by
    have b := a2 (a * algebraMap k A (F a)⁻¹ - 1) (by simp [o])
    have c : V.valuation (ι (a * algebraMap k A (F a)⁻¹)) < 1 := by
      rw [map_mul, map_mul]
      exact (mul_le_of_le_one_right' (a1 _)).trans_lt l
    simpa using V.valuation.map_sub_lt c b
  let κ : E →+* K := (algebraMap E[X] K).comp C
  have kc : ∀ c, κ (algebraMap k E c) = ι (algebraMap k A c) := fun c => congrArg (algebraMap E[X] K) (j.commutes c).symm
  have m0 : m₀ ≠ 0 := fun o => z (by rw [ji (e₀.trans (by simp [o]) : _ = j 0), map_zero])
  have key : ∀ m t, j t = C m * X → (V.comap κ).valuation (m / m₀ - algebraMap k E (F t / F t₀)) < 1 := fun m t o => by
    have b := a2 (t - algebraMap k A (F t / F t₀) * t₀) (by simp [z])
    have c : ι (t - algebraMap k A (F t / F t₀) * t₀) = κ (m / m₀ - algebraMap k E (F t / F t₀)) * ι t₀ := by
      rw [map_sub, map_sub, map_mul, kc, sub_mul]
      congr 1
      change algebraMap E[X] K (j t) = algebraMap E[X] K (C _) * algebraMap E[X] K (j t₀)
      rw [← map_mul, o, e₀, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ m0]
    rw [c, map_mul, a3 _ z, mul_one, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, ← map_inv₀] at b
    exact (FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).2 b
  refine ⟨V.comap κ, ⟨fun o => li (F t₁ / F t₀) ?_, fun x a => ?_⟩, key⟩
  · have := ((FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂ _ _).1 (key _ _ e₁)).resolve_right (not_not.2 (o.ge trivial))
    rw [Algebra.smul_def, ← sub_eq_zero.1 this, div_mul_cancel₀ _ m0]
  · obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one k x (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible a.isIntegral))
    rw [ValuationSubring.mem_comap, kc]
    exact v1 ⟨_, rfl⟩
theorem p6_gr {p : ℕ} (Y : CharPTower p) (V : Subgroup Y.F) {r : Y.E[X]} (h : r ∈ Subring.closure ((C · * X) '' Y.M V)) : ∀ n, r.coeff n ∈ Y.DegreeAddSubgroup V n := by
  have mu : ∀ i j, ∀ a ∈ Y.DegreeAddSubgroup V i, ∀ b ∈ Y.DegreeAddSubgroup V j, a * b ∈ Y.DegreeAddSubgroup V (i + j) := fun i j a ha b hb => by
    refine (AddSubgroup.closure_le ((Y.DegreeAddSubgroup V (i + j)).comap (AddMonoidHom.mulRight b))).2 ?_ ha
    rintro _ ⟨m, m1, rfl⟩
    refine (AddSubgroup.closure_le ((Y.DegreeAddSubgroup V (i + j)).comap (AddMonoidHom.mulLeft (∏ i, m i)))).2 ?_ hb
    rintro _ ⟨l, l1, rfl⟩
    exact AddSubgroup.subset_closure ⟨Fin.append m l, Fin.addCases (by simpa using m1) (by simpa using l1), by simp [Fin.prod_univ_add]⟩
  induction h using Subring.closure_induction with
  | mem x o =>
    obtain ⟨m, m1, rfl⟩ := o
    intro n
    rw [coeff_C_mul_X]
    split_ifs with e
    · subst e
      exact AddSubgroup.subset_closure ⟨fun _ => m, fun _ => m1, by simp⟩
    · exact zero_mem _
  | zero => exact fun _ => zero_mem _
  | one =>
    intro n
    rw [coeff_one]
    split_ifs with e
    · subst e
      exact AddSubgroup.subset_closure ⟨Fin.elim0, fun i => i.elim0, by simp⟩
    · exact zero_mem _
  | add x y _ _ a b => exact fun n => coeff_add x y n ▸ add_mem (a n) (b n)
  | neg x _ a => exact fun n => coeff_neg x n ▸ neg_mem (a n)
  | mul x y _ _ a b =>
    intro n
    rw [coeff_mul]
    exact sum_mem fun c o => Finset.HasAntidiagonal.mem_antidiagonal.1 o ▸ mu _ _ _ (a _) _ (b _)
theorem eq_of_value_at_place {p : ℕ} {Y : CharPTower p} {W : ValuationSubring Y.E} (w : IsPlaceTrivialOnConstants Y.k W) {a : Y.E} {c c' : Y.k} (h : Y.HasValueAtPlace₈ W a c) (h' : Y.HasValueAtPlace₈ W a c') : c = c' := by
  have := W.valuation.map_sub_lt h' h
  rw [sub_sub_sub_cancel_left, ← map_sub, FinitelyGeneratedFields.valuation_lt_one_iff_eq_zero_or_inv_not_mem₁₂, map_eq_zero, sub_eq_zero] at this
  exact this.resolve_right (not_not.2 (w.2 _ (isAlgebraic_algebraMap _).inv))
theorem p6_ev (p1 : P1) (p2 : P2) : ForAllCurvesWithLayer fun _ Y V => ∀ (A : Type) [CommRing A] [Algebra Y.k A] (j : A →ₐ[Y.k] Y.E[X]) (F : A →ₐ[Y.k] Y.k), Function.Injective j → (∀ m ∈ Y.M V, ∃ t, j t = C m * X) →
    ∀ m₀ ∈ Y.M V, ∀ t₀, j t₀ = C m₀ * X → F t₀ ≠ 0 → ∃ W s l, Y.IsParameterAtPlace W s ∧ l ≠ 0 ∧ ∀ m t, j t = C m * X → Y.HasValueAtPlace₈ W (m / Y.d s) (l * F t) := by
  intro p Y V hp ok A _ _ j F ji ht m₀ hm t₀ e₀ z
  have m0 : m₀ ≠ 0 := fun o => z (by rw [ji (e₀.trans (by simp [o]) : _ = j 0), map_zero])
  obtain ⟨m₁, h₁, li⟩ : ∃ m₁ ∈ Y.M V, ∀ c : Y.k, m₁ ≠ c • m₀ := by
    by_contra! o
    obtain ⟨n, n2, -, ⟨m, m1, m2⟩, -⟩ := ok.2.2.2.2.2.2.2.2 V
    have := linearIndependent_le_span_aux' m m2 {m₀} (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨c, e⟩ := o _ (m1 i)
      exact e ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl))
    simp at this
    omega
  obtain ⟨t₁, e₁⟩ := ht _ h₁
  obtain ⟨W, w, k⟩ := p6_pt j ji F e₀ e₁ z li
  obtain ⟨⟨s, hs⟩, ev, -⟩ := (p1 p Y V hp ok).1 W w
  have u := hm.2 W s hs
  obtain ⟨b, hb⟩ := ev _ u
  have key : ∀ m t, j t = C m * X → Y.HasValueAtPlace₈ W (m / Y.d s) (b / F t₀ * F t) := fun m t o => by
    have e : m / Y.d s - algebraMap _ _ (b / F t₀ * F t) = (m / m₀ - algebraMap _ _ (F t / F t₀)) * (m₀ / Y.d s) + (m₀ / Y.d s - algebraMap _ _ b) * algebraMap _ _ (F t / F t₀) := by
      rw [sub_mul, div_mul_div_cancel₀ m0, map_mul, map_div₀, map_div₀]
      ring
    rw [CharPTower.HasValueAtPlace₈, e]
    refine W.valuation.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 u)).trans_lt (k m t o)
    · exact (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 (w.2 _ (isAlgebraic_algebraMap _)))).trans_lt hb
  refine ⟨W, s, _, hs, fun o => ?_, key⟩
  obtain ⟨m, m1, m2⟩ := (p2 p Y V hp ok).2.2 W s hs
  obtain ⟨t, e⟩ := ht m m1
  have := key m t e
  rw [CharPTower.HasValueAtPlace₈, o, zero_mul, map_zero, sub_zero] at this
  exact this.ne m2
theorem p6_of (p1 : P1) (p2 : P2) (p5 : P5) (s1 : S1) : P6 := by
  intro p Y V hp ok
  have := Fact.mk hp
  obtain ⟨U, le, h⟩ := p5 p Y V hp ok
  refine ⟨U, le, fun U' le' c hc m hm => ?_⟩
  obtain ⟨T, hT⟩ : ∃ T : Set Y.E[X], T = (C · * X) '' Y.M U'.toSubgroup := ⟨_, rfl⟩
  obtain ⟨A, _, _, j, ji, aj, ht⟩ : ∃ (A : Type) (_ : CommRing A) (_ : Algebra Y.k A) (j : A →ₐ[Y.k] Y.E[X]), Function.Injective j ∧ Algebra.adjoin Y.k (j ⁻¹' T) = ⊤ ∧ ∀ z ∈ T, ∃ t, j t = z :=
    ⟨Algebra.adjoin Y.k T, _, _, Subalgebra.val _, Subtype.val_injective, Algebra.adjoin_adjoin_coe_preimage, fun z o => ⟨⟨z, Algebra.subset_adjoin o⟩, rfl⟩⟩
  subst hT
  replace ht : ∀ m ∈ Y.M U'.toSubgroup, ∃ t, j t = C m * X := fun m o => ht _ ⟨m, o, rfl⟩
  obtain ⟨t, e⟩ := ht m hm
  obtain ⟨a, ha⟩ := p6_alg s1 ok.1 (((p2 p Y U' hp ok).2.1.image _).preimage ji.injOn) aj c (t := t) ⟨m, hm, e.symm⟩ fun F G σ o z => by
    obtain ⟨W, s, l, hs, l0, a⟩ := p6_ev p1 p2 p Y U' hp ok A j F ji ht m hm t e z
    obtain ⟨W', s', l', hs', -, a'⟩ := p6_ev p1 p2 p Y U' hp ok A j G ji ht m hm t e (by rw [o t ⟨m, hm, e.symm⟩]; simpa using z)
    refine hc σ (h W s W' s' σ (l' / σ l) hs hs' fun y ⟨⟨f, f1, f2⟩, y2⟩ b hb => ?_)
    have y1 : y ∈ Y.M U'.toSubgroup := ⟨⟨f, fun γ g => f1 γ (le' g), f2⟩, y2⟩
    obtain ⟨u, eu⟩ := ht y y1
    rw [eq_of_value_at_place hs.1 hb (a y u eu), map_mul, ← mul_assoc, div_mul_cancel₀ _ (by simpa using l0), ← o u ⟨y, y1, eu.symm⟩]
    exact a' y u eu
  refine ⟨a, ?_⟩
  have b : j ((c • t) ^ p ^ a) ∈ Subring.closure ((C · * X) '' Y.M U'.toSubgroup) :=
    Subring.mem_comap.1 ((Subring.closure_le (t := (Subring.closure _).comap j.toRingHom)).2 (fun _ o => Subring.mem_comap.2 (Subring.subset_closure o)) ha)
  have := p6_gr Y _ b (p ^ a)
  (simp only [map_pow] at this; (first | rewrite [map_smul] at this | erw [map_smul] at this | simp only [map_smul] at this | skip); (first | rewrite [e] at this | erw [e] at this | simp only [e] at this | skip); (first | rewrite [← smul_mul_assoc] at this | erw [← smul_mul_assoc] at this | simp only [← smul_mul_assoc] at this | skip); (first | rewrite [smul_C] at this | erw [smul_C] at this | simp only [smul_C] at this | skip); (first | rewrite [mul_pow] at this | erw [mul_pow] at this | simp only [mul_pow] at this | skip); (first | rewrite [← C_pow] at this | erw [← C_pow] at this | simp only [← C_pow] at this | skip); (first | rewrite [coeff_C_mul_X_pow] at this | erw [coeff_C_mul_X_pow] at this | simp only [coeff_C_mul_X_pow] at this | skip); (first | rewrite [if_pos rfl] at this | erw [if_pos rfl] at this | simp only [if_pos rfl] at this | skip); assumption)
end ProPGrothendieck.CurveTowers.S
