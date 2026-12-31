import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Logarithms.GroupSpan

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open Module LinearMap Matrix
open scoped TensorProduct
variable {R Z n : Type} [CommRing R] [AddCommGroup Z] [Module R Z] [Fintype n] [DecidableEq n] (ι : Z →ₗ[R] n → R) (c : n → Z)
def leM (E : End R Z) : Matrix n n R := .of fun k j => ι (E (c j)) k
def leT {A : Type} [Ring A] (E F : A) : A := (E * F - F * E) ^ 2
theorem ringHom_map_binaryExpression {A B G : Type} [Ring A] [Ring B] [FunLike G A B] [RingHomClass G A B] (f : G) (E F : A) : f (leT E F) = leT (f E) (f F) := by simp [leT]
theorem koszul_sum_smul_eq_smul_of_dotProduct_eq_zero (inj : Function.Injective ι) {δ : n → R} {i} (h : ∀ j, ι (c j) = Pi.single j (δ i) - Pi.single i (δ j)) {a} (o : δ ⬝ᵥ ι a = 0) : ∑ j, ι a j • c j = δ i • a := inj <| funext fun k => by
  simp only [map_sum, map_smul, h, Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [dotProduct_comm] at o
  split_ifs
  · rw [show ∑ j, ι a j * δ j = 0 from o, sub_zero, mul_comm]
  · simp [mul_comm]
variable [Module.Free R Z] [Module.Finite R Z]
omit [DecidableEq n] in
theorem trace_matrix_eq_trace_sum_smulRight_mul (E : End R Z) : (leM ι c E).trace = trace R Z ((∑ j, (proj j ∘ₗ ι).smulRight (c j)) * E) := by
  rw [LinearMap.trace_mul_comm, Finset.mul_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [show E * (proj j ∘ₗ ι).smulRight (c j) = (proj j ∘ₗ ι).smulRight (E (c j)) from LinearMap.ext fun _ => by simp, trace_smulRight]; rfl
omit [DecidableEq n] in
theorem le_td' {d : R} (h : ∀ a, ∑ j, ι a j • c j = d • a) (E : End R Z) : (leM ι c E).trace = d * trace R Z E := by
  rw [trace_matrix_eq_trace_sum_smulRight_mul, ← smul_eq_mul d, ← map_smul]
  exact congrArg _ (LinearMap.ext fun a => by simpa using h (E a))
theorem le_tt {d : R} (h : ∀ a, ∑ j, ι a j • c j = d • a) (E F : End R Z) : (leT (leM ι c E) (leM ι c F)).trace = d ^ 4 * trace R Z (leT E F) := by
  have m E F : leM ι c E * leM ι c F = d • leM ι c (E * F) := Matrix.ext fun k j => by
    simpa [leM, Matrix.mul_apply, mul_comm] using congrArg (fun a => ι (E a) k) (h (F (c j)))
  rw [leT, m, m, ← smul_sub, show leM ι c (E * F) - leM ι c (F * E) = leM ι c (E * F - F * E) from Matrix.ext fun _ _ => by simp [leM], smul_pow, sq (leM _ _ _), m, trace_smul, trace_smul, le_td' ι c h, leT, sq (_ - _)]
  simp only [smul_eq_mul]
  ring
theorem le_red {C V : Type} [Field C] [AddCommGroup V] [Module C V] (φ : R →+* C) (κ : V →ₗ[C] n → C) (inj : Function.Injective ι) (inj' : Function.Injective κ) {δ : n → R} (hδ : ∀ w, δ ⬝ᵥ w = 0 ↔ ∃ a, ι a = w)
    {i} (i0 : φ (δ i) ≠ 0) (r : Z → V) (hr : ∀ a, κ (r a) = φ ∘ ι a) {E F : End R Z} {E' F' : End C V} (e : ∀ a, E' (r a) = r (E a)) (f : ∀ a, F' (r a) = r (F a)) : φ (trace R Z (leT E F)) = trace C V (leT E' F') := by
  have := FiniteDimensional.of_injective κ inj'
  choose c h using fun j => (hδ (Pi.single j (δ i) - Pi.single i (δ j))).1 (by simp [mul_comm])
  have z a := (hδ _).2 ⟨a, rfl⟩
  have h' j : κ (r (c j)) = Pi.single j ((φ ∘ δ) i) - Pi.single i ((φ ∘ δ) j) := funext fun k => by simp [hr, h, Pi.single_apply, apply_ite φ]
  let l : V →ₗ[C] C := dotProductBilin C C (φ ∘ δ) ∘ₗ κ
  have s (T : End R Z) (T' : End C V) (t : ∀ a, T' (r a) = r (T a)) : ∃ b, ∀ v, l (T' v) = b * l v := by
    have k v (o : l v = 0) : l (T' v) = 0 := mul_left_cancel₀ i0 <| by
      have := congrArg (l ∘ T') (koszul_sum_smul_eq_smul_of_dotProduct_eq_zero κ _ inj' h' o)
      simp only [Function.comp, map_sum, map_smul, t, smul_eq_mul] at this
      rw [← this, mul_zero]
      exact Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (by simpa [l, hr, dotProduct] using congrArg φ (z (T (c j))))
    by_cases o : ∀ v, l v = 0
    · exact ⟨0, by simp [o]⟩
    obtain ⟨u, o⟩ := not_forall.1 o
    refine ⟨l (T' u) / l u, fun v => ?_⟩
    have := k (l u • v - l v • u) (by simp [mul_comm])
    simp only [map_sub, map_smul, smul_eq_mul] at this
    field_simp
    linear_combination this
  obtain ⟨a, ha⟩ := s _ _ e
  obtain ⟨b, hb⟩ := s _ _ f
  have g x : (E' * F' - F' * E') (r x) = r ((E * F - F * E) x) := inj' (funext fun k => by simp [e, f, hr])
  refine mul_left_cancel₀ i0 ?_
  rw [← map_mul, ← le_td' ι c fun a => koszul_sum_smul_eq_smul_of_dotProduct_eq_zero ι c inj h (z a), ← smul_eq_mul, ← map_smul, AddMonoidHom.map_trace, show (leM ι c (leT E F)).map φ = leM κ (r ∘ c) (leT E' F') from Matrix.ext fun k j => by
    simp only [leM, leT, sq, End.mul_apply, Function.comp, g, hr, Matrix.map_apply, of_apply], trace_matrix_eq_trace_sum_smulRight_mul]
  refine congrArg _ (LinearMap.ext fun v => ?_)
  simpa using koszul_sum_smul_eq_smul_of_dotProduct_eq_zero κ _ inj' h' (a := leT E' F' v) (show l _ = 0 by simp only [leT, sq, End.mul_apply (_ - _), LinearMap.sub_apply, map_sub, End.mul_apply, ha, hb]; ring)
variable [IsNoetherianRing R] [IsLocalRing R] {ϖ : R} (ne : ¬ IsUnit ϖ) (inj : Function.Injective ι)
include ne inj
omit [DecidableEq n] in
theorem krull_end_mem_of_forall_pow_dvd_sub {D : Submodule R (End R Z)} {Y} (h : ∀ m, ∃ Y' ∈ D, ∀ a i, ϖ ^ m ∣ ι ((Y - Y') a) i) : Y ∈ D := by
  let b := Free.chooseBasis R Z
  let j : End R Z →ₗ[R] _ → n → R := .pi fun k => ι ∘ₗ applyₗ (b k)
  have := (Ideal.span {ϖ}).iInf_pow_smul_eq_bot_of_isLocalRing (M := _ ⧸ D.map j) (mt Ideal.span_singleton_eq_top.1 ne)
  obtain ⟨Y', m, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 (this.le (show Submodule.Quotient.mk (j Y) ∈ _ from (Submodule.mem_iInf _).2 fun m => by
    obtain ⟨Y', s, t⟩ := h m
    choose w t using t
    rw [show j Y = j Y' + ϖ ^ m • fun k i => w (b k) i from eq_add_of_sub_eq' ((map_sub ..).symm.trans (funext₂ fun k i => t _ _)), Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_map_of_mem s), zero_add, Submodule.Quotient.mk_smul]
    exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) m) trivial))
  rwa [← b.ext fun k => inj (congrFun e k)]
omit ne inj [IsNoetherianRing R] [IsLocalRing R] in
theorem le_int (s2 : S2) [IsDomain R] [CharZero R] {K : Type} [Group K] (ρ : K →* End R Z) {E F : End R Z} {D} (hD : D = Submodule.span R (Set.range ρ)) (h1 : ∀ k ∈ commutator K, IsNilpotent (ρ k - 1))
    (h2 : ∀ k, E * ρ k - ρ k * E ∈ D ∧ F * ρ k - ρ k * F ∈ D) (h3 : (E * F - F * E) * E - E * (E * F - F * E) - 2 • E ∈ D) (h4 : (E * F - F * E) * F - F * (E * F - F * E) + 2 • F ∈ D) :
    ∃ a : ℤ, trace R Z (leT E F) = a := by
  let L := AlgebraicClosure (FractionRing R)
  let Φ := End.baseChangeHom R L Z
  have t {Y} (m : Y ∈ D) : Φ Y ∈ groupSpanSubalgebra L (Φ.toRingHom.toMonoidHom.comp ρ) :=
    (hD.le.trans (Submodule.span_le.2 (Set.range_subset_iff.2 (apply_mem_groupSpanSubalgebra L (Φ.toRingHom.toMonoidHom.comp ρ)))) : D ≤ ((groupSpanSubalgebra L _).toSubmodule.restrictScalars R).comap Φ.toLinearMap) m
  obtain ⟨a, e⟩ := trace_sq_int_of_isNormalizingTriple s2 (ρ := Φ.toRingHom.toMonoidHom.comp ρ) (E := Φ E) (F := Φ F) ⟨fun k m => by simpa using (h1 k m).map Φ, fun k => ⟨by simpa using t (h2 k).1, by simpa using t (h2 k).2⟩,
    by simpa only [map_sub, map_mul, map_nsmul] using t h3, by simpa only [map_sub, map_add, map_mul, map_nsmul] using t h4⟩
  refine ⟨a, (show Function.Injective (algebraMap R L) from (algebraMap (FractionRing R) L).injective.comp (IsFractionRing.injective R (FractionRing R))) ?_⟩
  rw [map_intCast, ← e, ← trace_baseChange]
  exact congrArg _ (ringHom_map_binaryExpression Φ E F)
end ProPGrothendieck.VirtuallySolubleAction
