import Mathlib

namespace ArtinSoluble.R.Split

open Module TensorProduct

theorem compare {Z : Type} [Ring Z] [IsSimpleRing Z] [IsArtinianRing Z] {e f : Z} (he : e * e = e) (hf : f * f = f) :
    (∃ x y, e = x * f * y) ∨ ∃ x y, f = x * e * y := by
  obtain ⟨S, hS⟩ := IsSemisimpleModule.exists_simple_submodule Z Z
  have H (e : Z) : ∃ a : ℕ, Nonempty (Submodule.span Z {e} ≃ₗ[Z] Fin a → S) :=
    ((IsSimpleRing.isIsotypic Z Z S).of_injective _ (Submodule.span Z {e}).injective_subtype).linearEquiv_fun
  have K {e f : Z} (hf : f * f = f) {a b : ℕ} (h : a ≤ b) (α : Submodule.span Z {e} ≃ₗ[Z] Fin a → S)
      (β : Submodule.span Z {f} ≃ₗ[Z] Fin b → S) : ∃ x y, e = x * f * y := by
    obtain ⟨φ, hφ⟩ : ∃ φ : Submodule.span Z {f} →ₗ[Z] Submodule.span Z {e}, Function.Surjective φ :=
      ⟨α.symm.toLinearMap ∘ₗ LinearMap.funLeft Z S (Fin.castLE h) ∘ₗ β.toLinearMap, α.symm.surjective.comp
        ((LinearMap.funLeft_surjective_of_injective Z S _ (Fin.castLE_injective h)).comp β.surjective)⟩
    obtain ⟨w, hw⟩ := hφ ⟨e, Submodule.mem_span_singleton_self e⟩
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 w.2
    have : w = (x * f) • ⟨f, Submodule.mem_span_singleton_self f⟩ := Subtype.ext (by simp [← hx, mul_assoc, hf])
    rw [this, map_smul] at hw
    exact ⟨x, _, (congrArg Subtype.val hw).symm⟩
  obtain ⟨a, ⟨α⟩⟩ := H e
  obtain ⟨b, ⟨β⟩⟩ := H f
  exact (le_total a b).imp (K hf · α β) (K he · β α)

variable {R Y J : Type} [CommRing R] [Ring Y] [Algebra R Y] [Fintype J]

theorem chinese_remainder_semilocal [Finite (MaximalSpectrum R)] {M : Type} [AddCommGroup M] [Module R M] (x : MaximalSpectrum R → M) :
    ∃ y, ∀ 𝔪, y - x 𝔪 ∈ 𝔪.1 • (⊤ : Submodule R M) := by
  classical
  have := Fintype.ofFinite (MaximalSpectrum R)
  choose c hc using fun 𝔫 : MaximalSpectrum R => Ideal.exists_forall_sub_mem_ideal (I := fun 𝔪 : MaximalSpectrum R => 𝔪.1)
    (fun _ _ => MaximalSpectrum.isCoprime_of_ne) fun 𝔪 => if 𝔫 = 𝔪 then 1 else 0
  refine ⟨∑ 𝔫, c 𝔫 • x 𝔫, fun 𝔪 => ?_⟩
  simpa [sub_smul] using Submodule.sum_mem (𝔪.1 • ⊤) (t := .univ) fun 𝔫 _ =>
    Submodule.smul_mem_smul (hc 𝔫 𝔪) (Submodule.mem_top (x := x 𝔫))

theorem mul_mem {I : Ideal R} {x : Y} (h : x ∈ I • (⊤ : Submodule R Y)) (a b : Y) : a * x * b ∈ I • (⊤ : Submodule R Y) :=
  Submodule.smul_top_le_comap_smul_top I (LinearMap.mulRight R b ∘ₗ LinearMap.mulLeft R a) h

theorem nakayama [Module.Finite R Y] {I : Ideal R} (hI : I ≠ ⊤) {e f x y : Y} (he : e * e = e)
    (h : e - x * f * y ∈ I • (⊤ : Submodule R Y)) : ∃ s ∉ I, ∃ z, z * (f * y * e) = s • e := by
  obtain ⟨s, hs, h⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (I := I)
    (N := (LinearMap.range (LinearMap.mulRight R (f * y * e))).comap (LinearMap.mulRight R e))
    Module.Finite.fg_top le_rfl fun z _ => Submodule.mem_sup.2
      ⟨z - z * (e - x * f * y) * 1, ⟨z * x, by simp [mul_sub, sub_mul, mul_assoc, he]⟩, _, mul_mem h z 1, by simp⟩
  obtain ⟨z, hz⟩ := h (Submodule.smul_mem_pointwise_smul 1 s ⊤ trivial)
  exact ⟨s, fun h => hI (I.eq_top_iff_one.2 (by simpa using sub_mem h hs)), z, by simpa [mul_assoc] using hz⟩

structure IsFrame (T : Y →ₗ[R] R) (u v : J → Y) : Prop where
  comm : ∀ x y, T (x * y) = T (y * x)
  expand : ∀ x, ∑ j, T (x * u j) • v j = x
  sandwich : ∀ x, ∑ j, u j * x * v j = T x • 1

namespace IsFrame

variable {T : Y →ₗ[R] R} {u v : J → Y} (F : IsFrame T u v)
include F

theorem finite : Module.Finite R Y := .of_surjective (Fintype.linearCombination R v) fun x => ⟨_, F.expand x⟩

theorem compare (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] {e f : Y} (he : e * e = e) (hf : f * f = f) :
    (∃ x y, e - x * f * y ∈ 𝔪 • (⊤ : Submodule R Y)) ∨ ∃ x y, f - x * e * y ∈ 𝔪 • (⊤ : Submodule R Y) := by
  have := F.finite
  obtain ⟨Z, _, _, q, hq, hk⟩ : ∃ (Z : Type) (_ : Ring Z) (_ : IsArtinianRing Z) (q : Y →+* Z), Function.Surjective q ∧
      ∀ x, x ∈ 𝔪 • (⊤ : Submodule R Y) ↔ q x = 0 := by
    have : IsArtinianRing (R ⧸ 𝔪) := let _ := Ideal.Quotient.field 𝔪; inferInstance
    exact ⟨(R ⧸ 𝔪) ⊗[R] Y, _, .of_finite (R ⧸ 𝔪) _, Algebra.TensorProduct.includeRight.toRingHom,
      TensorProduct.mk_surjective R Y _ Ideal.Quotient.mk_surjective, fun x => by
        rw [← LinearMap.ker_tensorProductMk]; rfl⟩
  rcases subsingleton_or_nontrivial Z with _ | _
  · exact .inl ⟨0, 0, (hk _).2 (Subsingleton.elim _ _)⟩
  have : IsSimpleRing Z := .of_eq_bot_or_eq_top fun I => or_iff_not_imp_right.2 fun hI => eq_bot_iff.2 fun x hx => by
    obtain ⟨x, rfl⟩ := hq x
    rw [TwoSidedIdeal.mem_bot, ← hk, ← F.expand x]
    refine sum_mem fun j _ => Submodule.smul_mem_smul (by_contra fun h => hI ?_) trivial
    obtain ⟨a, m, hm, e⟩ := h𝔪.exists_inv h
    have h1 : q (T (x * u j) • 1) ∈ I := by
      simp only [← F.sandwich, map_sum, map_mul]
      exact sum_mem fun k _ => I.mul_mem_right _ _ (I.mul_mem_left _ _ (I.mul_mem_right _ _ hx))
    have h2 := add_mem (I.mul_mem_left (q (a • 1)) _ h1) (zero_mem I)
    rw [← (hk (m • 1)).1 (Submodule.smul_mem_smul hm trivial), ← map_mul, ← map_add, smul_one_mul, smul_smul,
      ← add_smul, e, one_smul, map_one] at h2
    exact I.one_mem_iff.1 h2
  simpa only [hk, map_sub, map_mul, sub_eq_zero, hq.exists] using
    Split.compare (e := q e) (f := q f) (by rw [← map_mul, he]) (by rw [← map_mul, hf])

variable [IsDomain R] [Finite (MaximalSpectrum R)]

theorem exists_rep_of_idem {E : Y} (hE : E * E = E) : Module.Finite R (Submodule.span Y {E}) ∧
    ∃ r : Y →ₐ[R] Matrix (Fin (finrank R (Submodule.span Y {E}))) (Fin (finrank R (Submodule.span Y {E}))) R,
      ∀ g, (r g).trace = T g * T E := by
  let P := Submodule.span Y {E}
  let w (j : J) : P := ⟨v j * E, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩
  let l (j : J) : P →ₗ[R] R := T ∘ₗ LinearMap.mulRight R (u j) ∘ₗ P.subtype.restrictScalars R
  have h (x : P) : ∑ j, l j x • w j = x := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 x.2
    have h1 : (x : Y) * E = x := by simp [← ha, mul_assoc, hE]
    have h2 := congrArg (· * E) (F.expand x)
    exact Subtype.ext (by simpa [l, w, Finset.sum_mul, h1] using h2)
  have fin : Module.Finite R P := .of_surjective (Fintype.linearCombination R w) fun x => ⟨_, h x⟩
  have : Module.Projective R P := .of_split (LinearMap.pi l) (Fintype.linearCombination R w) (LinearMap.ext h)
  have : Module.Free R P := free_of_flat_of_finrank_eq R P (finrank R P) fun 𝔪 => by
    have : Module.Free (R ⧸ 𝔪.1) ((R ⧸ 𝔪.1) ⊗[R] P) := let _ := Ideal.Quotient.field 𝔪.1; .of_divisionRing _ _
    rw [← Ideal.finrank_fiber_eq_finrank (M := P) 𝔪.1,
      ← (AlgebraTensorModule.cancelBaseChange R (R ⧸ 𝔪.1) 𝔪.1.ResidueField 𝔪.1.ResidueField P).finrank_eq,
      finrank_baseChange (R := 𝔪.1.ResidueField)]
  refine ⟨fin, (LinearMap.toMatrixAlgEquiv (finBasis R P)).toAlgHom.comp (Algebra.lsmul R R P), fun g => ?_⟩
  refine (LinearMap.trace_eq_matrix_trace R (finBasis R P) (Algebra.lsmul R R P g)).symm.trans ?_
  have h1 : Algebra.lsmul R R P g = ∑ j, (l j ∘ₗ Algebra.lsmul R R P g).smulRight (w j) :=
    LinearMap.ext fun x => by simpa using (h (g • x)).symm
  have h2 := congrArg (fun x => T (x * E)) (F.sandwich g)
  simp only [Finset.sum_mul, map_sum, smul_one_mul, map_smul, smul_eq_mul] at h2
  rw [h1, map_sum, ← h2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [LinearMap.trace_smulRight]
  exact (F.comm (g * (v j * E)) (u j)).trans (by simp only [mul_assoc])

theorem finrank_eq {E : Y} (hE : E * E = E) : (finrank R (Submodule.span Y {E}) : R) = T 1 * T E := by
  obtain ⟨-, r, h⟩ := F.exists_rep_of_idem hE
  simpa using h 1

theorem exists_rep [CharZero R] {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (h1 : T 1 = Fintype.card n)
    {e f : Y} (he : e * e = e) (hf : f * f = f) (hT : T f = T e + 1) :
    ∃ r : Y →ₐ[R] Matrix n n R, ∀ g, (r g).trace = T g := by
  have := F.finite
  have H (𝔪 : MaximalSpectrum R) : ∃ x y, e - x * f * y ∈ 𝔪.1 • (⊤ : Submodule R Y) := by
    refine (F.compare 𝔪.1 he hf).resolve_right ?_
    rintro ⟨x, y, h⟩
    obtain ⟨s, hs, z, hz⟩ := nakayama 𝔪.2.ne_top hf h
    have s0 : s ≠ 0 := fun h => hs (h ▸ zero_mem _)
    have := (F.exists_rep_of_idem he).1
    let φ : Submodule.span Y {f} →ₗ[Y] Submodule.span Y {e} :=
      (Submodule.subtype _).smulRight ⟨z * e, Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩
    have h2 := (φ.restrictScalars R).finrank_le_finrank_of_injective ((injective_iff_map_eq_zero _).2 fun w hw => by
      have hw : (w : Y) * (z * e) = 0 := congrArg Subtype.val hw
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 w.2
      have h1 : (w : Y) * f = w := by simp [← ha, mul_assoc, hf]
      have h2 : s • (w : Y) = 0 := by
        rw [← h1, ← mul_smul_comm, ← hz, ← zero_mul (y * f), ← hw]
        simp only [mul_assoc]
      have h3 (j) : T (w * u j) = 0 := by simpa [s0] using congrArg (fun x => T (x * u j)) h2
      exact Subtype.ext ((F.expand w).symm.trans (by simp [h3])))
    have h3 : finrank R (Submodule.span Y {f}) = finrank R (Submodule.span Y {e}) + Fintype.card n :=
      Nat.cast_injective (R := R) (by rw [Nat.cast_add, F.finrank_eq he, F.finrank_eq hf, hT, h1]; ring)
    have := Fintype.card_pos (α := n)
    omega
  choose x' y' H using H
  obtain ⟨y, hy⟩ := chinese_remainder_semilocal y'
  obtain ⟨z, hz⟩ : (1 : R) ∈ (LinearMap.range (LinearMap.mulRight R (f * y * e))).comap (LinearMap.toSpanSingleton R Y e) := by
    by_contra h
    obtain ⟨𝔪, h𝔪, h⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h)
    obtain ⟨s, hs, h'⟩ := nakayama (f := f) (x := x' ⟨𝔪, h𝔪⟩) (y := y) h𝔪.ne_top he (by
      simpa [mul_sub] using sub_mem (H ⟨𝔪, h𝔪⟩) (mul_mem (hy ⟨𝔪, h𝔪⟩) (x' ⟨𝔪, h𝔪⟩ * f) 1))
    exact hs (h h')
  have hz : z * (f * (y * e)) = e := by simpa [mul_assoc] using hz
  have a1 (w : Y) : f * (f * w) = f * w := by rw [← mul_assoc, hf]
  have a2 (w : Y) : e * (e * w) = e * w := by rw [← mul_assoc, he]
  have a3 (w : Y) : z * (f * (y * (e * w))) = e * w := by simpa only [mul_assoc] using congrArg (· * w) hz
  obtain ⟨E, hE, hTE⟩ : ∃ E : Y, E * E = E ∧ T E = 1 :=
    ⟨f - f * y * e * (z * f), by simp [mul_sub, sub_mul, mul_assoc, a1, a2, a3, hf], by
      rw [map_sub, F.comm]; simp [mul_assoc, a1, hz, hT]⟩
  obtain ⟨-, r, hr⟩ := F.exists_rep_of_idem hE
  have σ : Fin (finrank R (Submodule.span Y {E})) ≃ n := Fintype.equivOfCardEq (by simpa [h1, hTE] using F.finrank_eq hE)
  refine ⟨(Matrix.reindexAlgEquiv R R σ).toAlgHom.comp r, fun g => ?_⟩
  exact (σ.symm.sum_comp fun i => r g i i).trans ((hr g).trans (by rw [hTE, mul_one]))

end IsFrame

end ArtinSoluble.R.Split
