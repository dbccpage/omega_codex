import Gln.AnabelianGeometry.SectionConjecture.Statement.ConstantReduction

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
open scoped IntermediateField Classical
open Filter Module

section ord
variable {F : Type} [Field F] {w : ValuationSubring F}

theorem ord_nonneg_iff (h : IsDiscreteValuationRing w) (f : F) : 0 ≤ ord w f ↔ f ∈ w := by
  rcases eq_or_ne f 0 with rfl | h0
  · simp [ord, w.zero_mem]
  have hv : (IsDiscreteValuationRing.maximalIdeal w).valuation F f ≠ 0 := by simpa using h0
  rw [ord, dite_eq_left h, neg_nonneg, WithZero.log_le_iff_le_exp hv, WithZero.exp_zero]
  refine ⟨fun H => ?_, fun H => IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ (⟨f, H⟩ : w)⟩
  obtain ⟨a, rfl⟩ := IsDiscreteValuationRing.exists_lift_of_le_one H
  exact a.2

theorem ord_mul {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) : ord w (f * g) = ord w f + ord w g := by
  unfold ord
  split_ifs with h
  · rw [map_mul, WithZero.log_mul (by simpa using hf) (by simpa using hg), neg_add]
  · simp

theorem ord_pow (f : F) (n : ℕ) : ord w (f ^ n) = n * ord w f := by
  unfold ord
  split_ifs with h
  · rw [map_pow, WithZero.log_pow]; simp
  · simp

theorem ord_inv (f : F) : ord w f⁻¹ = -ord w f := by
  unfold ord
  split_ifs with h
  · rw [map_inv₀, WithZero.log_inv]
  · simp

theorem ord_zero : ord w 0 = 0 := by simp [ord]

theorem exists_ord (h : IsDiscreteValuationRing w) (n : ℤ) : ∃ f : F, f ≠ 0 ∧ ord w f = n := by
  obtain ⟨f, hf⟩ := (IsDiscreteValuationRing.maximalIdeal w).valuation_surjective F (WithZero.exp (-n))
  refine ⟨f, fun h0 => ?_, by rw [ord, dite_eq_left h, hf]; simp⟩
  rw [h0, map_zero] at hf
  exact WithZero.exp_ne_zero hf.symm

theorem ord_pos_iff (h : IsDiscreteValuationRing w) {f : F} (hf : f ≠ 0) : 0 < ord w f ↔ f ∈ w.nonunits := by
  rw [w.mem_nonunits_iff_or, ← ord_nonneg_iff h, ord_inv]
  simp [hf]

theorem mem_nonunits_comap {K : Type} [Field K] (i : K →+* F) (x : K) : x ∈ (w.comap i).nonunits ↔ i x ∈ w.nonunits := by
  simp [ValuationSubring.mem_nonunits_iff_or]

theorem mul_mem_nonunits {x y : F} (hx : x ∈ w.nonunits) (hy : y ∈ w) : x * y ∈ w.nonunits := by
  rw [w.mem_nonunits_iff] at *
  rw [map_mul]
  exact mul_lt_one_of_lt_of_le hx ((w.valuation_le_one_iff _).2 hy)

theorem mem_of_pow_mem {x : F} {n : ℕ} (hn : n ≠ 0) (hx : x ^ n ∈ w) : x ∈ w := by
  rw [← w.valuation_le_one_iff] at *
  rwa [map_pow, pow_le_one_iff hn] at hx

theorem const_eq_zero {k : Type} [Field k] [Algebra k F] (hw : IsPlace k w) {a : k} (ha : algebraMap k F a ∈ w.nonunits) : a = 0 := by
  rcases w.mem_nonunits_iff_or.1 ha with h | h
  · simpa using h
  · exact (h (by rw [← map_inv₀]; exact hw.mem _)).elim

theorem exists_ext {E : Type} [Field E] (i : F →+* E) (v : ValuationSubring F) : ∃ w : ValuationSubring E, w.comap i = v := by
  obtain ⟨w, h, hl⟩ := IsLocalRing.exists_factor_valuationRing (i.comp v.subtype)
  refine ⟨w, SetLike.ext fun x => ⟨fun hx => by_contra fun hx' => ?_, fun hx => h ⟨x, hx⟩⟩⟩
  have hi := (v.mem_or_inv_mem x).resolve_left hx'
  have h0 : x ≠ 0 := fun h0 => hx' (h0 ▸ v.zero_mem)
  have hu : IsUnit (⟨x⁻¹, hi⟩ : v) := by
    refine hl.1 _ (IsUnit.of_mul_eq_one ⟨i x, hx⟩ (Subtype.ext ?_))
    change i x⁻¹ * i x = 1
    rw [← map_mul, inv_mul_cancel₀ h0, map_one]
  have : ((⟨x⁻¹, hi⟩ : v) : F) ∈ v.nonunits := v.inv_mem_nonunits_iff.2 (Or.inr hx')
  exact (v.coe_mem_nonunits_iff.1 this) hu

theorem isPlace_of_comap {k L : Type} [Field k] [Field L] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    {w : ValuationSubring L} (h : IsPlace k (w.comap (algebraMap F L))) : IsPlace k w :=
  ⟨fun h' => h.ne (by rw [h']; rfl), fun a => by rw [IsScalarTower.algebraMap_apply k F L]; exact h.mem a⟩
end ord

section red
variable {F F' L L' : Type} [Field F] [Field F'] [Field L] [Field L'] {R : Red F F'} {x y : F} {x' y' : F'}

theorem sends_unique (h : R.Sends x x') (h' : R.Sends x y') : x' = y' := h.2.symm.trans h'.2
theorem sends_of_mem (h : x ∈ R.W) : R.Sends x (R.r ⟨x, h⟩) := ⟨h, rfl⟩
theorem sends_add (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x + y) (x' + y') :=
  ⟨add_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_add]; rfl⟩
theorem sends_sub (h : R.Sends x x') (h' : R.Sends y y') : R.Sends (x - y) (x' - y') :=
  ⟨sub_mem h.1 h'.1, by rw [← h.2, ← h'.2, ← map_sub]; rfl⟩
theorem sends_pow (h : R.Sends x x') (n : ℕ) : R.Sends (x ^ n) (x' ^ n) :=
  ⟨pow_mem h.1 n, by rw [← h.2, ← map_pow]; rfl⟩
theorem sends_zero : R.Sends 0 0 := ⟨zero_mem _, map_zero R.r⟩
theorem sends_sum {ι : Type} (s : Finset ι) {f : ι → F} {f' : ι → F'} (h : ∀ i ∈ s, R.Sends (f i) (f' i)) :
    R.Sends (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := by
  induction s using Finset.induction_on with
  | empty => simpa using sends_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact sends_add (h a (by simp)) (ih fun i hi => h i (by simp [hi]))
theorem exists_sends (h : Function.Surjective R.r) (x' : F') : ∃ x, R.Sends x x' :=
  let ⟨x, hx⟩ := h x'; ⟨x, x.2, hx⟩

theorem exists_over (h : Function.Surjective R.r) (S : Red L L') (i : F →+* L) (hi : S.W.comap i = R.W) :
    ∃ j : F' →+* L', S.Over R i j := by
  have hm : ∀ x : R.W, (i.comp R.W.subtype) x ∈ S.W := fun x => by
    have : x.1 ∈ S.W.comap i := by rw [hi]; exact x.2
    exact this
  let g : R.W →+* L' := S.r.comp ((i.comp R.W.subtype).codRestrict S.W hm)
  have hk : RingHom.ker R.r ≤ RingHom.ker g := fun x hx => by
    have h1 : x.1 ∈ (S.W.comap i).nonunits := by rw [hi]; exact (R.ker x).1 hx
    exact (S.ker _).2 ((mem_nonunits_comap i _).1 h1)
  refine ⟨R.r.liftOfSurjective h ⟨g, hk⟩, hi, ?_⟩
  rintro a _ ⟨ha, rfl⟩
  exact ⟨hm ⟨a, ha⟩, (RingHom.liftOfSurjective_comp_apply R.r h ⟨g, hk⟩ ⟨a, ha⟩).symm⟩

theorem exists_red (h : Function.Surjective R.r) (i : F →+* L) :
    ∃ (L' : Type) (_ : Field L') (_ : Algebra F' L') (S : Red L L'), Function.Surjective S.r ∧ S.Over R i (algebraMap F' L') := by
  obtain ⟨W, hW⟩ := exists_ext i R.W
  let S : Red L (IsLocalRing.ResidueField W) := ⟨W, IsLocalRing.residue W, fun x => by
    rw [IsLocalRing.residue_eq_zero_iff, W.coe_mem_nonunits_iff]⟩
  obtain ⟨j, hj⟩ := exists_over h S i hW
  exact ⟨_, inferInstance, j.toAlgebra, S, IsLocalRing.residue_surjective, hj⟩

theorem over_trans {M M' : Type} [Field M] [Field M'] {S : Red L L'} {T : Red M M'} {i : F →+* L} {j : F' →+* L'}
    {i₁ : L →+* M} {j₁ : L' →+* M'} (h : S.Over R i j) (h₁ : T.Over S i₁ j₁) : T.Over R (i₁.comp i) (j₁.comp j) :=
  ⟨by rw [← ValuationSubring.comap_comap, h₁.1, h.1], fun a b hab => h₁.2 _ _ (h.2 a b hab)⟩

theorem over_unique {S : Red L L'} {i : F →+* L} {j j' : F' →+* L'} (hR : Function.Surjective R.r)
    (h : S.Over R i j) (h' : S.Over R i j') : j = j' := RingHom.ext fun b => by
  obtain ⟨a, ha⟩ := exists_sends hR b
  exact sends_unique (h.2 a b ha) (h'.2 a b ha)

theorem exists_lifts [Algebra F L] [Algebra F' L'] [FiniteDimensional F L] [IsGalois F L] [FiniteDimensional F' L'] {S : Red L L'}
    (hR : Function.Surjective R.r) (onto : Function.Surjective S.r) (above : S.Over R (algebraMap F L) (algebraMap F' L'))
    (unique : ∀ W : ValuationSubring L, W.comap (algebraMap F L) = R.W → W = S.W)
    (scale : ∀ y : L, y ≠ 0 → ∃ (a : F) (y' : L'), y' ≠ 0 ∧ S.Sends (algebraMap F L a * y) y')
    (hle : finrank F' L' ≤ finrank F L) (hn : (finrank F L : L') ≠ 0) : ∃ e, Lifts R L L' S e := by
  have h1 : ∀ σ : L ≃ₐ[F] L, ∃ τ : L' ≃ₐ[F'] L', ∀ x y, S.Sends x y → S.Sends (σ x) (τ y) := fun σ => by
    obtain ⟨j, hj⟩ := exists_over onto S (σ : L →+* L) (unique _ (by
      rw [ValuationSubring.comap_comap, ← above.1]; congr 1; ext; simp))
    let j' : L' →ₐ[F'] L' := ⟨j, fun b => by
      obtain ⟨a, ha⟩ := exists_sends hR b
      have h2 := hj.2 _ _ (above.2 a b ha)
      simp only [RingHom.coe_coe, AlgEquiv.commutes] at h2
      exact sends_unique h2 (above.2 a b ha)⟩
    exact ⟨.ofBijective j' j'.bijective, hj.2⟩
  choose φ hφ using h1
  let ψ : (L ≃ₐ[F] L) →* (L' ≃ₐ[F'] L') := MonoidHom.mk' φ fun σ τ => AlgEquiv.ext fun y => by
    obtain ⟨x, hx⟩ := exists_sends onto y
    exact sends_unique (hφ (σ * τ) x y hx) (hφ σ _ _ (hφ τ x y hx))
  have hinj : Function.Injective ψ := by
    have hc : (Fintype.card ψ.ker : L') ≠ 0 := fun h0 => hn (by
      obtain ⟨c, hc⟩ := ψ.ker.card_subgroup_dvd_card
      rw [← IsGalois.card_aut_eq_finrank, hc, Nat.card_eq_fintype_card, Nat.cast_mul, h0, zero_mul])
    have htr : ∀ y : L, ∑ τ : ψ.ker, τ.1 y = 0 → y = 0 := fun y hy => by
      by_contra h0
      obtain ⟨a, y', hy', hs⟩ := scale y h0
      have h2 : S.Sends (∑ τ : ψ.ker, τ.1 (algebraMap F L a * y)) (∑ _τ : ψ.ker, y') := sends_sum _ fun τ _ => by
        have h3 := hφ τ.1 _ _ hs
        have h4 : φ τ.1 = 1 := τ.2
        rwa [h4] at h3
      simp only [map_mul, AlgEquiv.commutes, ← Finset.mul_sum, hy, mul_zero, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at h2
      exact mul_ne_zero hc hy' (sends_unique h2 sends_zero)
    rw [injective_iff_map_eq_one]
    intro σ hσ
    ext y
    refine sub_eq_zero.1 (htr _ ?_)
    simp only [map_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 (Fintype.sum_equiv (Equiv.mulRight (⟨σ, hσ⟩ : ψ.ker)) _ _ fun τ => rfl)
  have hc1 := Nat.card_le_card_of_injective ψ hinj
  have hc2 : Nat.card (L' ≃ₐ[F'] L') ≤ finrank F' L' := by rw [Nat.card_eq_fintype_card]; exact AlgEquiv.card_le
  have hc3 := IsGalois.card_aut_eq_finrank F L
  have hb : Function.Bijective ψ := hinj.bijective_of_nat_card_le (by omega)
  exact ⟨.ofBijective ψ hb, onto, above, unique, IsGalois.of_card_aut_eq_finrank F' L' (by omega), hφ,
    continuous_of_discreteTopology, continuous_of_discreteTopology⟩
end red

end SectionsAndComplements.FunctionField₂.OneBranchPointSpecialisation
