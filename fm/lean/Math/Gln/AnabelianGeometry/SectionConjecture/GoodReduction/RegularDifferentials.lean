import Gln.AnabelianGeometry.SectionConjecture.GoodReduction.ApproximateHomomorphisms

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
open scoped IntermediateField
open Filter Polynomial KaehlerDifferential

section one
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_D_ne (hF : IsCurve k F) : ∃ x, D k F x ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨t, ht, hfin⟩ := hF.finite
  have : Algebra.EssFiniteType k k⟮t⟯ := IntermediateField.essFiniteType_iff.mpr ⟨{t}, by simp⟩
  have : Algebra.EssFiniteType k F := .comp k k⟮t⟯ F
  have : Algebra.FormallyUnramified k F := ⟨by
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have h1 : ω ∈ Submodule.span F (Set.range (D k F)) := by rw [span_range_derivation]; trivial
    have h2 : Submodule.span F (Set.range (D k F)) ≤ ⊥ := Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact h x)
    exact h2 h1⟩
  have := Algebra.FormallyUnramified.isSeparable k F
  exact ht (Algebra.IsAlgebraic.isAlgebraic t)

theorem D_ne_of_top (hF : IsCurve k F) {t y a : F} (htop : k⟮t, y⟯ = ⊤) (hy : D k F y = a • D k F t) : D k F t ≠ 0 := by
  intro ht
  obtain ⟨x, hx⟩ := exists_D_ne hF
  apply hx
  have h1 : x ∈ k⟮t, y⟯ := htop ▸ trivial
  clear hx
  induction h1 using IntermediateField.adjoin_induction with
  | mem x hx => rcases hx with rfl | rfl <;> simp [*]
  | algebraMap a => simp
  | add x y _ _ hx hy => simp [*]
  | mul x y _ _ hx hy => simp [*]
  | inv x _ hx => simp [Derivation.leibniz_inv, hx]

theorem span_D [CharZero k] (t : F) [Algebra.IsAlgebraic k⟮t⟯ F] (ω : Ω[F⁄k]) : ∃ a : F, a • D k F t = ω := by
  rw [← Submodule.mem_span_singleton]
  have h1 : ω ∈ Submodule.span F (Set.range (D k F)) := by rw [span_range_derivation]; trivial
  refine Submodule.span_le.mpr ?_ h1
  rintro _ ⟨x, rfl⟩
  have hA : Approx k (⊤ : Filter Unit) (fun _ => k) (E := fun _ => F) (fun _ x => x) :=
    ⟨by simp, by simp, by simp, by simp⟩
  have := hA.deriv_zero (M := fun _ => Ω[F⁄k] ⧸ Submodule.span F {D k F t}) (fun _ x => Submodule.mkQ _ (D k F x)) t
    (by simp) (by simp) (by simp) (by simp) x
  simpa using this

theorem D_ne [CharZero k] (hF : IsCurve k F) (t : F) [Algebra.IsAlgebraic k⟮t⟯ F] : D k F t ≠ 0 := by
  intro ht
  obtain ⟨x, hx⟩ := exists_D_ne hF
  obtain ⟨a, ha⟩ := span_D t (D k F x)
  exact hx (by rw [← ha, ht, smul_zero])

theorem exists_coord [CharZero k] (hF : IsCurve k F) (t : F) [Algebra.IsAlgebraic k⟮t⟯ F] :
    ∃ c : Ω[F⁄k] ≃ₗ[F] F, c (D k F t) = 1 := by
  refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton F _ (D k F t))
    ⟨smul_left_injective F (D_ne hF t), span_D t⟩).symm, ?_⟩
  rw [LinearEquiv.symm_apply_eq]
  exact (one_smul F (D k F t)).symm

open IntermediateField.algebraAdjoinAdjoin in
theorem regular_le [CharZero k] {s : F} (hs : Transcendental k s) [FiniteDimensional k⟮s⟯ F] :
    regular k F ≤ .span k {ω | ∃ a : F, IsIntegral (Algebra.adjoin k {s}) a ∧ ∃ b, IsIntegral (Algebra.adjoin k {s}) b ∧
      ω = a • D k F b} := by
  intro ω hω
  set B := Algebra.adjoin k {s}
  set M : Submodule k Ω[F⁄k] := .span k {ω | ∃ a : F, IsIntegral B a ∧ ∃ b, IsIntegral B b ∧ ω = a • D k F b} with hM
  let A := integralClosure B F
  let e : k[X] ≃ₐ[k] B := Polynomial.algEquivOfTranscendental k s hs
  have : IsPrincipalIdealRing B := .of_surjective e.toRingHom e.surjective
  have : CharZero k⟮s⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮s⟯).injective
  have : IsDedekindDomain A := IsIntegralClosure.isDedekindDomain B k⟮s⟯ F A
  have : IsFractionRing A F := IsIntegralClosure.isFractionRing_of_finite_extension B k⟮s⟯ F A
  have hA : ¬ IsField A := fun hA =>
    Polynomial.not_isField k (e.toMulEquiv.isField
      (isField_of_isIntegral_of_isField (R := B) (S := A) (fun x y h => Subtype.ext (congrArg (fun z : A => (z : F)) h)) hA))
  have hsm : ∀ (c : A) η, η ∈ M → (c : F) • η ∈ M := by
    intro c η hη
    induction hη using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hx
      exact Submodule.subset_span ⟨c * a, IsIntegral.mul c.2 ha, b, hb, by rw [mul_smul]⟩
    | zero => simp
    | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
    | smul a x _ hx => rw [smul_comm]; exact M.smul_mem a hx
  let J : Ideal A :=
    { carrier := {c | (c : F) • ω ∈ M}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by simpa [add_smul] using add_mem ha hb
      smul_mem' := fun a b hb => by simpa [mul_smul] using hsm a _ hb }
  by_contra hn
  obtain ⟨m, hm, hJ⟩ := J.exists_le_maximal (by rw [Ideal.ne_top_iff_one]; simpa [J] using hn)
  let v : IsDedekindDomain.HeightOneSpectrum A := ⟨m, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm hA⟩
  have hw : IsPlace k (v.valuationSubringAtPrime F) := by
    refine ⟨?_, fun a => ⟨algebraMap k A a, 1, one_mem _, by simp⟩⟩
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    simp only [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
  have h1 := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hω _) hw
  have h2 : ∃ c ∈ m.primeCompl, (c : F) • ω ∈ M := by
    clear hJ J hn hω
    induction h1 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨_, ⟨a, a', ha', rfl⟩, _, ⟨b, b', hb', rfl⟩, rfl⟩ := hx
      have ha0 : (a' : F) ≠ 0 := fun h => ha' (by rw [show a' = 0 from Subtype.ext h]; exact m.zero_mem)
      have hb0 : (b' : F) ≠ 0 := fun h => hb' (by rw [show b' = 0 from Subtype.ext h]; exact m.zero_mem)
      refine ⟨a' * (b' * b'), mul_mem ha' (mul_mem hb' hb'), ?_⟩
      have : ((a' * (b' * b') : A) : F) • ((a : F) * (a' : F)⁻¹) • D k F ((b : F) * (b' : F)⁻¹) =
          ((a * b' : A) : F) • D k F b - ((a * b : A) : F) • D k F b' := by
        simp only [Derivation.leibniz, Derivation.leibniz_inv, MulMemClass.coe_mul]
        match_scalars <;> field_simp
      refine this ▸ sub_mem ?_ ?_
      · exact Submodule.subset_span ⟨_, (a * b').2, _, b.2, rfl⟩
      · exact Submodule.subset_span ⟨_, (a * b).2, _, b'.2, rfl⟩
    | zero => exact ⟨1, one_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc, hx⟩ := hx
      obtain ⟨d, hd, hy⟩ := hy
      refine ⟨c * d, mul_mem hc hd, ?_⟩
      rw [smul_add, MulMemClass.coe_mul]
      refine add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact hsm _ _ hx
      · rw [mul_smul]; exact hsm _ _ hy
    | smul a x _ hx =>
      obtain ⟨c, hc, hx⟩ := hx
      exact ⟨c, hc, by rw [smul_comm]; exact M.smul_mem a hx⟩
  obtain ⟨c, hc, h2⟩ := h2
  exact hc (hJ h2)
end one

universe u
variable {k : Type} {F : Type} [Field k] [CharZero k] [Field F] [Algebra k F] {I : Type u} {𝓕 : Filter I}
  {κ : I → Type} {E : I → Type} [∀ i, Field (κ i)] [∀ i, Field (E i)] [∀ i, Algebra (κ i) (E i)] {φ : ∀ i, F → E i}
  (h : Approx k 𝓕 κ φ) {t : F} [FiniteDimensional k⟮t⟯ F] (c : Ω[F⁄k] ≃ₗ[F] F) (hc : c (D k F t) = 1)
include h hc

theorem Approx.D_eq (b : F) : ∀ᶠ i in 𝓕, D (κ i) (E i) (φ i b) = φ i (c (D k F b)) • D (κ i) (E i) (φ i t) := by
  have := h.deriv_zero (M := fun i => Ω[E i⁄κ i])
    (fun i b => D (κ i) (E i) (φ i b) - φ i (c (D k F b)) • D (κ i) (E i) (φ i t)) t ?_ ?_ ?_ ?_ b
  · exact this.mono fun i => sub_eq_zero.mp
  · intro x y
    filter_upwards [h.add x y, h.add (c (D k F x)) (c (D k F y))] with i h1 h2
    simp only [map_add, h1, h2]
    module
  · intro x y
    filter_upwards [h.mul x y, h.add (x * c (D k F y)) (y * c (D k F x)), h.mul x (c (D k F y)), h.mul y (c (D k F x))]
      with i h1 h2 h3 h4
    simp only [Derivation.leibniz, map_add, map_smul, smul_eq_mul, h1, h2, h3, h4]
    module
  · intro a
    filter_upwards [h.const a, h.zero] with i ⟨b, hb⟩ h2
    simp [← hb, h2]
  · filter_upwards [h.one] with i h1
    simp [hc, h1]

theorem Approx.local {s : F} (hs : Transcendental k s) [FiniteDimensional k⟮s⟯ F] {ω : Ω[F⁄k]} (hω : ω ∈ regular k F) :
    ∀ᶠ i in 𝓕, ∀ w : Place (κ i) (E i), φ i s ∈ w.1 → φ i (c ω) • D (κ i) (E i) (φ i t) ∈
      Submodule.span (κ i) {ω | ∃ a ∈ w.1, ∃ b ∈ w.1, ω = a • D (κ i) (E i) b} := by
  have h1 := regular_le hs hω
  clear hω
  induction h1 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    filter_upwards [h.integral ha, h.integral hb, h.D_eq c hc b, h.mul a (c (D k F b))] with i h1 h2 h3 h4 w hw
    refine Submodule.subset_span ⟨_, h1 w hw, _, h2 w hw, ?_⟩
    rw [map_smul, smul_eq_mul, h4, h3, mul_smul]
  | zero =>
    filter_upwards [h.zero] with i h1 w _
    simp [h1]
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy, h.add (c x) (c y)] with i h1 h2 h3 w hw
    rw [map_add, h3, add_smul]
    exact add_mem (h1 w hw) (h2 w hw)
  | smul a x _ hx =>
    filter_upwards [hx, h.mul (algebraMap k F a) (c x), h.const a] with i h1 h2 ⟨b, hb⟩ w hw
    rw [← algebraMap_smul F a x, map_smul, smul_eq_mul, h2, ← hb, mul_smul, algebraMap_smul]
    exact Submodule.smul_mem _ b (h1 w hw)

theorem Approx.regular (ht : Transcendental k t) {ω : Ω[F⁄k]} (hω : ω ∈ regular k F) :
    ∀ᶠ i in 𝓕, φ i (c ω) • D (κ i) (E i) (φ i t) ∈ regular (κ i) (E i) := by
  have : FiniteDimensional k⟮t⁻¹⟯ F := by
    have : k⟮t⁻¹⟯ = k⟮t⟯ := le_antisymm
      (IntermediateField.adjoin_simple_le_iff.mpr (inv_mem (IntermediateField.mem_adjoin_simple_self k t)))
      (IntermediateField.adjoin_simple_le_iff.mpr (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k t⁻¹)))
    rw [this]; infer_instance
  filter_upwards [h.local c hc ht hω, h.local c hc (s := t⁻¹) (fun h => ht (IsAlgebraic.inv_iff.mp h)) hω, h.inv t]
    with i h1 h2 h3
  refine (Submodule.mem_iInf _).mpr fun w => (Submodule.mem_iInf _).mpr fun hw => ?_
  rcases w.mem_or_inv_mem (φ i t) with h4 | h4
  · exact h1 ⟨w, hw⟩ h4
  · exact h2 ⟨w, hw⟩ (h3 ▸ h4)

theorem Approx.indep (hker : ∀ x : F, D k F x = 0 → x ∈ (algebraMap k F).range)
    (hD : ∀ᶠ i in 𝓕, D (κ i) (E i) (φ i t) ≠ 0) (n : ℕ) (f : Fin n → F) (hf : LinearIndependent k f) :
    ∀ᶠ i in 𝓕, LinearIndependent (κ i) (fun j => φ i (f j)) := by
  induction n with
  | zero => exact .of_forall fun i => linearIndependent_empty_type
  | succ n ih =>
    have h0 : f 0 ≠ 0 := hf.ne_zero 0
    have h1 : LinearIndependent k fun j : Fin n => c (D k F (f j.succ * (f 0)⁻¹)) := by
      rw [Fintype.linearIndependent_iff] at hf ⊢
      intro l hl j
      obtain ⟨a, ha⟩ := hker (∑ j, l j • (f j.succ * (f 0)⁻¹)) (by
        apply c.injective
        rw [map_zero, ← hl, map_sum, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Derivation.map_smul, ← algebraMap_smul F, map_smul, algebraMap_smul])
      refine hf (Fin.cons (-a) l) ?_ j.succ
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [neg_smul, Algebra.smul_def a, ha, Finset.sum_mul, neg_add_eq_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_mul_assoc, inv_mul_cancel_right₀ h0]
    have h2 : ∀ᶠ i in 𝓕, ∀ j : Fin n, D (κ i) (E i) (φ i (f j.succ) * (φ i (f 0))⁻¹) =
        φ i (c (D k F (f j.succ * (f 0)⁻¹))) • D (κ i) (E i) (φ i t) := by
      rw [eventually_all]
      intro j
      filter_upwards [h.D_eq c hc (f j.succ * (f 0)⁻¹), h.mul (f j.succ) (f 0)⁻¹, h.inv (f 0)] with i h1 h2 h3
      rw [← h1, h2, h3]
    filter_upwards [ih _ h1, h2, hD, h.ne h0] with i h1 h2 h3 h4
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro l hl
    rw [Fin.sum_univ_succ] at hl
    have h5 : ∀ j : Fin n, l j.succ = 0 := by
      apply h1
      have := congrArg (fun x => D (κ i) (E i) (x * (φ i (f 0))⁻¹)) hl
      simp only [add_mul, Finset.sum_mul, smul_mul_assoc, mul_inv_cancel₀ h4, map_add, map_sum, Derivation.map_smul, h2,
        Derivation.map_one_eq_zero, smul_zero, zero_add, zero_mul, map_zero, ← smul_assoc, ← Finset.sum_smul] at this
      exact (smul_eq_zero.mp this).resolve_right h3
    refine Fin.cases ?_ h5
    simpa [h5, h4] using hl

theorem Approx.genus_le (ht : Transcendental k t) (hker : ∀ x : F, D k F x = 0 → x ∈ (algebraMap k F).range)
    (hD : ∀ᶠ i in 𝓕, D (κ i) (E i) (φ i t) ≠ 0) (g : ℕ) (hg : genus k F = g) : ∀ᶠ i in 𝓕, g ≤ genus (κ i) (E i) := by
  obtain ⟨ω, hω⟩ := exists_linearIndependent_of_le_rank (R := k) (M := FunctionField₂.regular k F) hg.ge
  have h1 : LinearIndependent k fun j => c (ω j) :=
    (hω.map' (FunctionField₂.regular k F).subtype (Submodule.ker_subtype _)).map' (c.restrictScalars k).toLinearMap (LinearEquiv.ker _)
  filter_upwards [h.indep c hc hker hD g _ h1, hD, eventually_all.mpr fun j => h.regular c hc ht (ω j).2] with i h1 h2 h3
  have h4 : LinearIndependent (κ i) fun j => (⟨_, h3 j⟩ : FunctionField₂.regular (κ i) (E i)) := by
    refine .of_comp (FunctionField₂.regular (κ i) (E i)).subtype ?_
    exact h1.map' ((LinearMap.toSpanSingleton (E i) _ (D (κ i) (E i) (φ i t))).restrictScalars (κ i))
      (LinearMap.ker_eq_bot.mpr (smul_left_injective (E i) h2))
  simpa [genus] using h4.cardinal_le_rank

end SectionsAndComplements.FunctionField₂.AlmostAllGoodReduction
