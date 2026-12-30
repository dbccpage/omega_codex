import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.KummerField
import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.AffinePlaces

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
open ProPGrothendieck.FW Polynomial Jacobians.AffinePlaces
open scoped Pointwise IntermediateField

namespace Inertia
variable {κ F Ω : Type} [Field κ] [Field F] [Field Ω] (V : ValuationSubring Ω)

theorem isEquiv_comap (i : F →+* Ω) : (V.comap i).valuation.IsEquiv (V.valuation.comap i) :=
  Valuation.isEquiv_of_val_le_one fun x => by
    simp [ValuationSubring.valuation_le_one_iff]

theorem valuation_comap_eq_iff (i : F →+* Ω) (f g : F) :
    (V.comap i).valuation f = (V.comap i).valuation g ↔ V.valuation (i f) = V.valuation (i g) :=
  (isEquiv_comap V i).eq_iff

theorem valuation_eq_one {x : Ω} (h0 : x ≠ 0) (h : x ∈ V) (h' : x⁻¹ ∈ V) : V.valuation x = 1 := by
  rw [← V.valuation_le_one_iff] at h h'
  exact h.antisymm ((V.valuation.one_le_val_iff h0).2 h')

theorem exists_sub_lt_one [IsAlgClosed κ] [Algebra κ Ω] (hΩ : Algebra.trdeg κ Ω = 1) (hV : V ≠ ⊤)
    (hκ : ∀ c, algebraMap κ Ω c ∈ V) {x : Ω} (hx : x ∈ V) :
    ∃ c, V.valuation (x - algebraMap κ Ω c) < 1 := by
  by_contra! hc
  have hc (c) : V.valuation (x - algebraMap κ Ω c) = 1 :=
    ((V.valuation_le_one_iff _).2 (sub_mem hx (hκ c))).antisymm (hc c)
  have hp (p : κ[X]) (hp : p ≠ 0) : V.valuation (aeval x p) = 1 := by
    rw [(IsAlgClosed.splits p).eq_prod_roots, map_mul, map_mul, aeval_C,
      valuation_eq_one V (by simpa using hp) (hκ _) (map_inv₀ (algebraMap κ Ω) _ ▸ hκ _)]
    simp [map_multiset_prod, hc]
  let : Algebra κ[X] Ω := (aeval x).toRingHom.toAlgebra
  have : IsScalarTower κ κ[X] Ω := .of_algHom (aeval x)
  replace hp (p : κ[X]) : p ≠ 0 → V.valuation (algebraMap κ[X] Ω p) = 1 := hp p
  have : FaithfulSMul κ[X] Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 <|
    (injective_iff_map_eq_zero _).2 fun p h => by_contra fun h0 => by simpa [h] using hp p h0
  have h := trdeg_add_eq κ κ[X] (A := Ω)
  rw [Polynomial.trdeg_of_isDomain, hΩ] at h
  have : Algebra.IsAlgebraic κ[X] Ω := trdeg_eq_zero_iff.1
    (Cardinal.eq_of_add_eq_add_left (h.trans (add_zero 1).symm) Cardinal.one_lt_aleph0)
  refine hV (top_unique fun z _ => ?_)
  obtain ⟨p, h0, hz⟩ := (this.1 z).exists_integral_multiple
  have hz : p • z ∈ V := mem_of_isIntegral (fun q => by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · exact (V.valuation_le_one_iff _).1 (hp q hq).le) hz
  rwa [← V.valuation_le_one_iff, Algebra.smul_def, map_mul, hp p h0, one_mul,
    V.valuation_le_one_iff] at hz

theorem valuation_sum_congr {s : Finset ℕ} {a b : ℕ → Ω}
    (h : ∀ j, V.valuation (b j) = V.valuation (a j))
    (ha : ∀ j ∈ s, ∀ m ∈ s, a m ≠ 0 → V.valuation (a j) = V.valuation (a m) → j = m) :
    V.valuation (∑ j ∈ s, b j) = V.valuation (∑ j ∈ s, a j) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · rfl
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image (fun j => V.valuation (a j)) hs
  by_cases h0 : a m = 0
  · rw [Finset.sum_eq_zero fun j hj => by simpa [h0] using (h j).trans_le (hmax j hj),
      Finset.sum_eq_zero fun j hj => by simpa [h0] using hmax j hj]
  have hlt (j) (hj : j ∈ s \ {m}) : V.valuation (a j) < V.valuation (a m) := by
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hj
    exact (hmax j hj.1).lt_of_ne fun e => hj.2 (ha j hj.1 m hm h0 e)
  rw [V.valuation.map_sum_eq_of_lt hm hlt,
    V.valuation.map_sum_eq_of_lt hm (by simpa only [h] using hlt), h]

theorem exists_decomposition [Algebra F Ω] [IsGalois F Ω] {π : Ω} {t : F} {n : ℕ} (hn : n ≠ 0)
    (hπ : π ^ n = algebraMap F Ω t) (h0 : π ≠ 0) (h1 : V.valuation π ≠ 1)
    (ht : ∀ f : F, f ≠ 0 → ∃ a : ℤ, V.valuation (algebraMap F Ω f) = V.valuation π ^ (n * a))
    (σ : Ω ≃ₐ[F] Ω) : ∃ s : Ω ≃ₐ[F] Ω, (∀ x, s x ∈ V ↔ x ∈ V) ∧ s π = σ π := by
  have hv : V.valuation π ≠ 0 := by simpa using h0
  have hσ : V.valuation (σ π) = V.valuation π :=
    (pow_left_inj₀ zero_le zero_le hn).1 (by simp only [← map_pow, hπ, σ.commutes])
  have key (z : Ω) (hz : z ∈ F⟮π⟯) : V.valuation (σ z) = V.valuation z := by
    rw [← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic π),
      Algebra.adjoin_singleton_eq_range_aeval] at hz
    obtain ⟨p, hp, rfl⟩ : ∃ p : F[X], p.natDegree < n ∧ aeval π p = z := by
      obtain ⟨p, rfl⟩ := hz
      refine ⟨p %ₘ (X ^ n - C t), ?_, aeval_modByMonic_eq_self_of_root (by simp [hπ])⟩
      simpa using natDegree_modByMonic_lt p (monic_X_pow_sub_C t hn)
        fun h => hn (by simpa using congrArg natDegree h)
    simp only [aeval_eq_sum_range' hp, map_sum, Algebra.smul_def]
    refine valuation_sum_congr V (fun j => by simp [hσ]) fun j hj m hm hm0 e => ?_
    obtain ⟨a, ha⟩ := ht (p.coeff j) fun h => hm0 (V.valuation.zero_iff.1 (by rw [← e]; simp [h]))
    obtain ⟨b, hb⟩ := ht (p.coeff m) fun h => hm0 (by simp [h])
    rw [map_mul, map_mul, map_pow, map_pow, ha, hb, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hv,
      ← zpow_add₀ hv, zpow_right_inj₀ (zero_lt_iff.2 hv) h1] at e
    exact (Nat.modEq_iff_dvd.2 ⟨a - b, by linarith⟩).eq_of_lt_of_lt (Finset.mem_range.1 hj)
      (Finset.mem_range.1 hm)
  obtain ⟨τ, hτ⟩ := Layers.Places.exists_smul_eq_of_comap_eq (F := F⟮π⟯) (V := V)
      (W := V.comap (σ : Ω →+* Ω)) rfl (by
    ext z
    change σ z ∈ V ↔ (z : Ω) ∈ V
    rw [← V.valuation_le_one_iff, ← V.valuation_le_one_iff, key z z.2])
  refine ⟨σ * τ.restrictScalars F, fun x => ?_,
    congrArg σ (τ.commutes (IntermediateField.AdjoinSimple.gen F π))⟩
  rw [← ValuationSubring.smul_mem_pointwise_smul_iff (g := τ) (x := x), hτ]
  rfl

theorem exists_uniformizer [CharZero κ] [Algebra κ F] (hF : Fn κ F) (W : Pl κ F) :
    ∃ t : F, t ≠ 0 ∧ W.1.valuation t < 1 ∧
      ∀ f : F, f ≠ 0 → ∃ a : ℤ, W.1.valuation f = W.1.valuation t ^ a := by
  obtain ⟨A, _, _, _, _, _, _, _, p, rfl⟩ := exists_affine hF W
  obtain ⟨t, ht⟩ := p.valuation_exists_uniformizer F
  have hu := (uniformizer_place_iff_valuation_eq (k := κ) p t).2 ht
  refine ⟨t, (p.valuation F).ne_zero_iff.1 (ht ▸ WithZero.exp_ne_zero), hu.1, fun f hf =>
    ⟨-(p.valuation F f).log, (order_place_iff p f _).2 ?_ t hu⟩⟩
  rw [neg_neg, WithZero.exp_log (by simpa using hf)]

end Inertia

open Inertia
variable {k κ F : Type} [Field k] [Field κ] [Field F] [Algebra κ F] {C : FieldCurve k}
  {i : F →+* C.Ω} {V : ValuationSubring C.Ω}

theorem inertia_fixes_unit (hV : V ∈ C.places) {s : C.Ω ≃ₐ[C.F] C.Ω} (hs : s ∈ C.inertia V)
    {u : C.Ω} (hu : V.valuation u = 1) {n : ℕ} (hn : n ≠ 0) (h : s (u ^ n) = u ^ n) : s u = u := by
  have h0 : u ≠ 0 := by rintro rfl; simp at hu
  have hζ : IsAlgebraic k ((s u - u) / u) := by
    rw [sub_div, div_self h0]
    refine .sub (.of_pow (Nat.pos_of_ne_zero hn) ?_) isAlgebraic_one
    rw [div_pow, ← map_pow, h, div_self (pow_ne_zero n h0)]
    exact isAlgebraic_one
  by_contra hne
  have := valuation_eq_one V (div_ne_zero (sub_ne_zero.2 hne) h0) (hV.2 _ hζ) (hV.2 _ hζ.inv)
  rw [map_div₀, hu, div_one] at this
  exact (hs u ((V.valuation_le_one_iff u).1 hu.le)).ne this

theorem inertia_fixes_of_valuation_eq (h : IsGeometricField C κ i) (hV : V ∈ C.places)
    {s : C.Ω ≃ₐ[C.F] C.Ω} (hs : s ∈ C.inertia V) {y z : C.Ω} {n : ℕ} {f : F} (hn : n ≠ 0)
    (hy : y ^ n = i f) (hv : V.valuation y = V.valuation z) (hz : s z = z) : s y = y := by
  rcases eq_or_ne z 0 with rfl | h0
  · rw [show y = 0 by simpa using hv, map_zero]
  have hf := (mem_geometric_iff h s).1 (C.inertia_subset_geometric hV hs) f
  have := inertia_fixes_unit hV hs (u := y / z) (by simp [hv, h0]) hn
    (by rw [div_pow, hy, map_div₀, hf, map_pow, hz])
  rwa [map_div₀, hz, div_left_inj' h0] at this

theorem exists_mem_inertia (h : IsGeometricField C κ i) (hV : V ∈ C.places) (s : C.Ω ≃+* C.Ω)
    (hs : ∀ f, s (i f) = i f) (hsV : ∀ x, s x ∈ V ↔ x ∈ V) : ∃ s' ∈ C.inertia V, ∀ x, s' x = s x := by
  refine ⟨.ofRingEquiv (f := s) fun x => ?_, fun x hx => ?_, fun _ => rfl⟩
  · obtain ⟨f, hf⟩ := exists_eq_of_mem h x.2
    exact show s x = x from hf ▸ hs f
  let := i.toAlgebra
  let := (i.comp (algebraMap κ F)).toAlgebra
  have : IsScalarTower κ F C.Ω := .of_algebraMap_eq' rfl
  have : Algebra.IsIntegral F C.Ω := ⟨isIntegral h⟩
  have := isAlgClosed h
  obtain ⟨c, hc⟩ : ∃ c, V.valuation (x - i (algebraMap κ F c)) < 1 :=
    exists_sub_lt_one V (by rw [← trdeg_add_eq κ F, (fn h).2, trdeg_eq_zero, add_zero]) hV.1
      (fun c => hV.2 _ ((isAlgebraic_iff h _).2 ⟨c, rfl⟩)) hx
  have hc' : V.valuation (s (x - i (algebraMap κ F c))) < 1 := by
    rw [← V.mem_nonunits_iff, V.mem_nonunits_iff_or] at hc ⊢
    rwa [← map_inv₀, hsV, map_eq_zero]
  rw [map_sub, hs] at hc'
  simpa using V.valuation.map_sub_lt hc' hc

theorem inertia_fixes_iff [CharZero k] (h : IsGeometricField C κ i) {y : C.Ω} {n : ℕ} {f : F}
    (hn : n ≠ 0) (hf : f ≠ 0) (hy : y ^ n = i f) : (∀ V ∈ C.places, ∀ s ∈ C.inertia V, s y = y) ↔
      ∀ V : Pl κ F, ∃ g, V.1.valuation f = V.1.valuation g ^ n := by
  let := i.toAlgebra
  have : Algebra.IsIntegral F C.Ω := ⟨isIntegral h⟩
  have root (V : ValuationSubring C.Ω) (g : F) :
      (V.comap i).valuation f = (V.comap i).valuation g ^ n ↔ V.valuation y = V.valuation (i g) := by
    rw [← map_pow, valuation_comap_eq_iff, ← hy, map_pow, map_pow, map_pow,
      pow_left_inj₀ zero_le zero_le hn]
  refine ⟨fun H W => ?_, fun H V hV s hs => ?_⟩
  · have : CharZero C.Ω := charZero_of_injective_algebraMap (algebraMap k _).injective
    have : CharZero F := i.charZero
    have : CharZero κ := (algebraMap κ F).charZero
    have : IsAlgClosure F C.Ω := ⟨inferInstance, inferInstance⟩
    obtain ⟨t, ht0, ht1, ht⟩ := exists_uniformizer (fn h) W
    obtain ⟨W, hκ, hW⟩ := W
    obtain ⟨V, rfl⟩ := Layers.Places.exists_comap_eq i W
    have hV : V ∈ C.places := ⟨by rintro rfl; exact hW rfl, fun x hx => by
      obtain ⟨c, rfl⟩ := (isAlgebraic_iff h x).1 hx
      exact hκ c⟩
    obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (i t) (Nat.pos_of_ne_zero hn)
    have h0 : π ≠ 0 := ne_zero_pow hn (by simpa [hπ] using ht0)
    have h1 : V.valuation π ≠ 1 := fun e => ((isEquiv_comap V i).lt_one_iff_lt_one.1 ht1).ne
      (by simp [← hπ, e])
    have ht (g : F) (hg : g ≠ 0) : ∃ a : ℤ, V.valuation (i g) = V.valuation π ^ (n * a) :=
      (ht g hg).imp fun a ha => by
        rw [(valuation_comap_eq_iff V i g (t ^ a)).1 (ha.trans (map_zpow₀ _ _ _).symm)]
        simp [← hπ, zpow_mul]
    obtain ⟨a, ha⟩ := ht f hf
    rw [← hy, map_pow, zpow_mul', zpow_natCast, pow_left_inj₀ zero_le zero_le hn, ← map_zpow₀] at ha
    obtain ⟨g, hg⟩ : π ^ a ∈ Set.range (algebraMap F C.Ω) :=
      (InfiniteGalois.mem_range_algebraMap_iff_fixed _).2 fun σ => by
        obtain ⟨τ, hτ, hτπ⟩ := exists_decomposition V hn hπ h0 h1 ht σ
        obtain ⟨s, hs, hsτ⟩ := exists_mem_inertia h hV τ.toRingEquiv τ.commutes hτ
        rw [map_zpow₀, ← (hsτ π).trans hτπ, ← map_zpow₀]
        refine inertia_fixes_of_valuation_eq h hV hs (f := t ^ a) hn ?_ ha.symm (H V hV s hs)
        rw [map_zpow₀, ← hπ, ← zpow_natCast, zpow_comm, zpow_natCast]
    exact ⟨g, (root V g).2 (ha.trans (congrArg _ hg.symm))⟩
  · obtain ⟨g, hg⟩ := H ⟨V.comap i, fun c => hV.2 _ ((isAlgebraic_iff h _).2 ⟨c, rfl⟩),
      fun e => hV.1 <| top_unique fun x _ =>
        mem_of_isIntegral (A := F) (V := V) (fun a => e.ge (ValuationSubring.mem_top a))
          (Algebra.IsIntegral.isIntegral x)⟩
    exact inertia_fixes_of_valuation_eq h hV hs hn hy ((root V g).1 hg)
      ((mem_geometric_iff h s).1 (C.inertia_subset_geometric hV hs) g)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction.Kummer
