import Gln.ArtinConjecture.GaloisFields.Statements.FundamentalChain.Realisation
set_option autoImplicit false
open scoped Classical Pointwise
noncomputable section
namespace ArtinGaloisProofs.DoubleCosetFubini

variable {G : Type} [Group G] {A : Type} [AddCommGroup A]

def ConjugateIntersectionLevel (U U' : Subgroup G) (b : G) : Subgroup G where
  carrier := {v | v ∈ U ∧ b⁻¹ * v * b ∈ U'}
  mul_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨U.mul_mem hx hy, ?_⟩
    have e : b⁻¹ * (x * y) * b = (b⁻¹ * x * b) * (b⁻¹ * y * b) := by group
    rw [e]; exact U'.mul_mem hx' hy'
  one_mem' := ⟨U.one_mem, by simp⟩
  inv_mem' := by
    rintro x ⟨hx, hx'⟩
    refine ⟨U.inv_mem hx, ?_⟩
    have e : b⁻¹ * x⁻¹ * b = (b⁻¹ * x * b)⁻¹ := by group
    rw [e]; exact U'.inv_mem hx'

lemma mem_conjugateIntersectionLevel {U U' : Subgroup G} {b v : G} : v ∈ ConjugateIntersectionLevel U U' b ↔ v ∈ U ∧ b⁻¹ * v * b ∈ U' := Iff.rfl

lemma finsum_ite_eq_mem {α : Type} (p : α → Prop) (g : α → A) :
    (∑ᶠ z, if p z then g z else 0) = ∑ᶠ z ∈ {z | p z}, g z := by
  simp only [finsum_eq_if, Set.mem_ofPred_eq]

lemma fibre_one (U U' : Subgroup G) (b x : G) (f : G → G → A)
    (hU : ∀ y y', ∀ u ∈ U, f (y * u) y' = f y y')
    (hU' : ∀ y y', ∀ u ∈ U', f y (y' * u) = f y y') :
    (∑ᶠ z : G ⧸ ConjugateIntersectionLevel U U' b, if x⁻¹ * z.out ∈ U then f z.out (z.out * b) else 0) =
      ∑ᶠ y : G ⧸ U', if (∃ u ∈ U, ∃ u' ∈ U', x⁻¹ * y.out = u * b * u') then f x y.out else 0 := by
  rw [finsum_ite_eq_mem, finsum_ite_eq_mem]
  refine finsum_mem_eq_of_bijOn (fun z : G ⧸ ConjugateIntersectionLevel U U' b => (QuotientGroup.mk (z.out * b) : G ⧸ U')) ⟨?_, ?_, ?_⟩ ?_
  · intro z hz
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul U' (z.out * b)
    refine ⟨x⁻¹ * z.out, hz, (w : G), w.2, ?_⟩
    simp only [hw]; group
  · intro z₁ hz₁ z₂ hz₂ h
    simp only at h
    rw [QuotientGroup.eq] at h
    have h1 : z₁.out⁻¹ * z₂.out ∈ ConjugateIntersectionLevel U U' b := by
      refine ⟨?_, ?_⟩
      · have e : z₁.out⁻¹ * z₂.out = (x⁻¹ * z₁.out)⁻¹ * (x⁻¹ * z₂.out) := by group
        rw [e]; exact U.mul_mem (U.inv_mem hz₁) hz₂
      · have e : b⁻¹ * (z₁.out⁻¹ * z₂.out) * b = (z₁.out * b)⁻¹ * (z₂.out * b) := by group
        rw [e]; exact h
    rw [← QuotientGroup.out_eq' z₁, ← QuotientGroup.out_eq' z₂]
    exact QuotientGroup.eq.2 h1
  · rintro y ⟨u, hu, u', hu', he⟩
    refine ⟨(QuotientGroup.mk (x * u) : G ⧸ ConjugateIntersectionLevel U U' b), ?_, ?_⟩
    · obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (ConjugateIntersectionLevel U U' b) (x * u)
      show x⁻¹ * (QuotientGroup.mk (x * u) : G ⧸ ConjugateIntersectionLevel U U' b).out ∈ U
      rw [hv]
      have e : x⁻¹ * (x * u * (v : G)) = u * v := by group
      rw [e]; exact U.mul_mem hu v.2.1
    · obtain ⟨v, hv⟩ := QuotientGroup.mk_out_eq_mul (ConjugateIntersectionLevel U U' b) (x * u)
      simp only
      rw [hv, ← QuotientGroup.out_eq' y, QuotientGroup.eq]
      have hy : y.out = x * (u * b * u') := by rw [← he]; group
      rw [hy]
      have e : (x * u * (v : G) * b)⁻¹ * (x * (u * b * u')) = (b⁻¹ * (v : G) * b)⁻¹ * u' := by group
      rw [e]; exact U'.mul_mem (U'.inv_mem v.2.2) hu'
  · intro z hz
    obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul U' (z.out * b)
    show f z.out (z.out * b) = f x (QuotientGroup.mk (z.out * b) : G ⧸ U').out
    rw [hw, hU' x (z.out * b) w w.2]
    have h2 := hU x (z.out * b) (x⁻¹ * z.out) hz
    simp only [mul_inv_cancel_left] at h2
    exact h2

lemma decomp (U U' : Subgroup G) {ι : Type} (s : Finset ι) (b : ι → G) (x : G) (f : G → G → A)
    (hU : ∀ y y', ∀ u ∈ U, f (y * u) y' = f y y')
    (hU' : ∀ y y', ∀ u ∈ U', f y (y' * u) = f y y')
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ u ∈ U, ∀ u' ∈ U', u * b i * u' ≠ b j)
    (hcov : ∀ y, f x y ≠ 0 → ∃ i ∈ s, ∃ u ∈ U, ∃ u' ∈ U', x⁻¹ * y = u * b i * u')
    (hfin : (Function.support fun y : G ⧸ U' => f x y.out).Finite) :
    (∑ᶠ y : G ⧸ U', f x y.out) =
      ∑ i ∈ s, ∑ᶠ z : G ⧸ ConjugateIntersectionLevel U U' (b i), if x⁻¹ * z.out ∈ U then f z.out (z.out * b i) else 0 := by
  simp_rw [fibre_one U U' (b _) x f hU hU']
  rw [← finsum_sum_comm]
  · congr 1
    funext y
    by_cases h0 : f x y.out = 0
    · simp [h0]
    · obtain ⟨i, hi, u, hu, u', hu', he⟩ := hcov _ h0
      rw [Finset.sum_eq_single i]
      · rw [if_pos ⟨u, hu, u', hu', he⟩]
      · intro j hj hji
        rw [if_neg]
        rintro ⟨v, hv, v', hv', he'⟩
        apply hdis i hi j hj (Ne.symm hji) (v⁻¹ * u) (U.mul_mem (U.inv_mem hv) hu) (u' * v'⁻¹)
          (U'.mul_mem hu' (U'.inv_mem hv'))
        calc v⁻¹ * u * b i * (u' * v'⁻¹) = v⁻¹ * (u * b i * u') * v'⁻¹ := by group
          _ = v⁻¹ * (v * b j * v') * v'⁻¹ := by rw [← he, he']
          _ = b j := by group
      · intro hi'; exact absurd hi hi'
  · intro i _
    refine Set.Finite.subset hfin ?_
    intro y hy
    simp only [Function.mem_support] at hy ⊢
    intro h0; apply hy; simp [h0]

def doubleCosetSetoid₃ (U U' : Subgroup G) : Setoid G where
  r x y := ∃ u ∈ U, ∃ u' ∈ U', y = u * x * u'
  iseqv := ⟨fun _ => ⟨1, U.one_mem, 1, U'.one_mem, by simp⟩,
    fun ⟨u, hu, u', hu', h⟩ => ⟨u⁻¹, U.inv_mem hu, u'⁻¹, U'.inv_mem hu', by rw [h]; group⟩,
    fun ⟨u, hu, u', hu', h⟩ ⟨v, hv, v', hv', h'⟩ => ⟨v * u, U.mul_mem hv hu, u' * v', U'.mul_mem hu' hv', by rw [h', h]; group⟩⟩

lemma mul_out_mul_ne_out_of_ne (U U' : Subgroup G) (q₁ q₂ : Quotient (doubleCosetSetoid₃ U U')) (h : q₁ ≠ q₂) (u : G) (hu : u ∈ U) (u' : G)
    (hu' : u' ∈ U') : u * q₁.out * u' ≠ q₂.out := by
  intro he; apply h
  rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
  exact Quotient.sound ⟨u, hu, u', hu', he.symm⟩

lemma mul_out_inv_mul_ne_out_inv_of_ne (U U' : Subgroup G) (q₁ q₂ : Quotient (doubleCosetSetoid₃ U U')) (h : q₁ ≠ q₂) (u : G) (hu : u ∈ U') (u' : G)
    (hu' : u' ∈ U) : u * q₁.out⁻¹ * u' ≠ q₂.out⁻¹ := by
  intro he; apply mul_out_mul_ne_out_of_ne U U' q₁ q₂ h u'⁻¹ (U.inv_mem hu') u⁻¹ (U'.inv_mem hu)
  rw [← inv_inv q₂.out, ← he]; group

lemma exists_eq_mul_doubleCoset_out_mul₂ (U U' : Subgroup G) (g : G) : ∃ u ∈ U, ∃ u' ∈ U', g = u * (Quotient.mk (doubleCosetSetoid₃ U U') g).out * u' := by
  obtain ⟨u, hu, u', hu', h⟩ := Quotient.mk_out (s := doubleCosetSetoid₃ U U') g
  exact ⟨u, hu, u', hu', h⟩

section top
variable [TopologicalSpace G] [IsTopologicalGroup G]

lemma fin_cosets (U' : Subgroup G) (hU' : IsOpen (U' : Set G)) {C : Set G} (hC : IsCompact C) :
    ((QuotientGroup.mk : G → G ⧸ U') '' C).Finite := by
  obtain ⟨t, ht⟩ := hC.elim_finite_subcover (fun g : G => g • (U' : Set G)) (fun g => hU'.smul g)
    (fun g _ => Set.mem_iUnion.2 ⟨g, ⟨1, U'.one_mem, by simp⟩⟩)
  refine ((t.image fun g => (QuotientGroup.mk g : G ⧸ U')).finite_toSet).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨g₀, hg₀, hm⟩ := Set.mem_iUnion₂.1 (ht hg)
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
  refine ⟨g₀, hg₀, QuotientGroup.eq.2 ?_⟩
  rwa [mem_leftCoset_iff] at hm

lemma finite_doubleCoset_image_of_isCompact (U U' : Subgroup G) (hU' : IsOpen (U' : Set G)) {C : Set G} (hC : IsCompact C) :
    (Quotient.mk (doubleCosetSetoid₃ U U') '' C).Finite := by
  refine ((fin_cosets U' hU' hC).image fun y : G ⧸ U' => Quotient.mk (doubleCosetSetoid₃ U U') y.out).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨(QuotientGroup.mk g : G ⧸ U'), ⟨g, hg, rfl⟩, ?_⟩
  obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul U' g
  simp only [hw]
  exact Quotient.sound ⟨1, U.one_mem, (w : G)⁻¹, U'.inv_mem w.2, by group⟩

lemma fin_supp (U' : Subgroup G) (hU' : IsOpen (U' : Set G)) {C : Set G} (hC : IsCompact C) (φ : G → A)
    (x : G) (hφ : ∀ y, φ y ≠ 0 → x⁻¹ * y ∈ C) : (Function.support fun y : G ⧸ U' => φ y.out).Finite := by
  refine ((fin_cosets U' hU' (hC.smul x))).subset ?_
  intro y hy
  refine ⟨y.out, ?_, QuotientGroup.out_eq' y⟩
  exact ⟨x⁻¹ * y.out, hφ _ hy, by simp⟩

end top

lemma reindex (U' W' : Subgroup G) (h : G) (hW : ∀ u, u ∈ W' ↔ h * u * h⁻¹ ∈ U') (φ : G → A)
    (hφ : ∀ y, ∀ w ∈ W', φ (y * w) = φ y) :
    (∑ᶠ y : G ⧸ W', φ y.out) = ∑ᶠ y : G ⧸ U', φ (y.out * h) := by
  have key : ∀ y : G, ∃ w ∈ W', (QuotientGroup.mk (y * h) : G ⧸ W').out = y * h * w := by
    intro y; obtain ⟨w, hw⟩ := QuotientGroup.mk_out_eq_mul W' (y * h); exact ⟨w, w.2, hw⟩
  let e : G ⧸ U' ≃ G ⧸ W' :=
    { toFun := fun y => QuotientGroup.mk (y.out * h)
      invFun := fun y => QuotientGroup.mk (y.out * h⁻¹)
      left_inv := by
        intro y
        obtain ⟨w, hw, he⟩ := key y.out
        simp only [he]
        conv_rhs => rw [← QuotientGroup.out_eq' y]
        refine QuotientGroup.eq.2 ?_
        have e1 : (y.out * h * w * h⁻¹)⁻¹ * y.out = (h * w * h⁻¹)⁻¹ := by group
        rw [e1]; exact U'.inv_mem ((hW w).1 hw)
      right_inv := by
        intro y
        obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul U' (y.out * h⁻¹)
        simp only [hu]
        conv_rhs => rw [← QuotientGroup.out_eq' y]
        refine QuotientGroup.eq.2 ?_
        have e1 : (y.out * h⁻¹ * (u : G) * h)⁻¹ * y.out = (h⁻¹ * (u : G) * h)⁻¹ := by group
        rw [e1]; refine W'.inv_mem ((hW _).2 ?_)
        have e2 : h * (h⁻¹ * (u : G) * h) * h⁻¹ = u := by group
        rw [e2]; exact u.2 }
  rw [← finsum_comp_equiv e]
  congr 1; funext y
  show φ (QuotientGroup.mk (y.out * h) : G ⧸ W').out = φ (y.out * h)
  obtain ⟨w, hw, he⟩ := key y.out
  rw [he, hφ _ _ hw]

end ArtinGaloisProofs.DoubleCosetFubini
