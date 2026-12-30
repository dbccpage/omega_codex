import Mathlib
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels.Q

theorem sum_mul_smul_sub_smul {Rg : Type} [CommRing Rg] {ι : Type} [Fintype ι] (e β β₀ : ι → Rg) (a b : Rg) :
    ∑ i, e i * ((a • β - b • β₀) i) = a * ∑ i, e i * β i - b * ∑ i, e i * β₀ i := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by ring)

theorem kernel_mem_span_of_finite_system {Ph : Type} [Field Ph] (Rg : Subring Ph) {ι : Type} [Fintype ι]
    (E : Set (ι → Rg)) (hE : E.Finite) :
    ∃ (D : Rg) (B : Set (ι → Rg)), D ≠ 0 ∧ B.Finite ∧ (∀ β ∈ B, ∀ e ∈ E, ∑ i, e i * β i = 0) ∧
      ∀ (L : Type) [Field L] (φ : Rg →+* L), φ D ≠ 0 → ∀ x : ι → L,
        (∀ e ∈ E, ∑ i, φ (e i) * x i = 0) → x ∈ Submodule.span L ((fun β i => φ (β i)) '' B) := by
  induction E, hE using Set.Finite.induction_on with
  | empty =>
    refine ⟨1, Set.range (fun j : ι => fun i => if j = i then (1:Rg) else 0), one_ne_zero,
      Set.finite_range _, by simp, ?_⟩
    intro L _ φ _ x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    refine ⟨fun i => if j = i then (1:Rg) else 0, ⟨j, rfl⟩, ?_⟩
    funext i; split_ifs <;> simp_all
  | @insert e E₀ _ _ ih =>
    obtain ⟨D, B, hD, hB, hBk, hev⟩ := ih
    by_cases h0 : ∀ β ∈ B, ∑ i, e i * β i = 0
    · refine ⟨D, B, hD, hB, ?_, ?_⟩
      · intro β hβ e' he'
        rcases he' with rfl | he'
        · exact h0 β hβ
        · exact hBk β hβ e' he'
      · intro L _ φ hφ x hx
        exact hev L φ hφ x (fun e' he' => hx e' (Set.mem_insert_of_mem _ he'))
    · push Not at h0
      obtain ⟨β₀, hβ₀, hc₀⟩ := h0
      refine ⟨D * ∑ i, e i * β₀ i, (fun β => (∑ i, e i * β₀ i) • β - (∑ i, e i * β i) • β₀) '' B,
        mul_ne_zero hD hc₀, hB.image _, ?_, ?_⟩
      · rintro _ ⟨β, hβ, rfl⟩ e' he'
        rw [sum_mul_smul_sub_smul]
        rcases he' with rfl | he'
        · rw [mul_comm]; exact sub_self _
        · simp [hBk β hβ e' he', hBk β₀ hβ₀ e' he']
      · intro L _ φ hφ x hx
        have hφD : φ D ≠ 0 := by intro h; apply hφ; rw [map_mul, h, zero_mul]
        have hφc : φ (∑ i, e i * β₀ i) ≠ 0 := by intro h; apply hφ; rw [map_mul, h, mul_zero]
        have hxB := hev L φ hφD x (fun e' he' => hx e' (Set.mem_insert_of_mem _ he'))
        have hxe : ∑ i, φ (e i) * x i = 0 := hx e (Set.mem_insert _ _)
        let ℓ : (ι → L) →ₗ[L] L := ∑ i, φ (e i) • LinearMap.proj i
        have hℓ : ∀ v, ℓ v = ∑ i, φ (e i) * v i := by
          intro v; simp [ℓ]
        let f : (ι → L) →ₗ[L] (ι → L) :=
          LinearMap.id - ℓ.smulRight ((φ (∑ i, e i * β₀ i))⁻¹ • fun i => φ (β₀ i))
        have hf : ∀ v, f v = v - (ℓ v * (φ (∑ i, e i * β₀ i))⁻¹) • fun i => φ (β₀ i) := by
          intro v; simp [f, mul_smul]
        have hfx : f x = x := by rw [hf, hℓ, hxe, zero_mul, zero_smul, sub_zero]
        have hm := Submodule.apply_mem_span_image_of_mem_span f hxB
        rw [hfx] at hm
        refine (Submodule.span_le.mpr ?_) hm
        rintro _ ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
        have : f (fun i => φ (β i)) = (φ (∑ i, e i * β₀ i))⁻¹ •
            (fun i => φ (((∑ i, e i * β₀ i) • β - (∑ i, e i * β i) • β₀) i)) := by
          rw [hf, hℓ]
          funext i
          have hc' : (∑ x, φ (e x) * φ (β₀ x)) ≠ 0 := by simpa [map_sum] using hφc
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, map_sum]
          field_simp
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨β, hβ, rfl⟩, rfl⟩)

theorem kernel_mem_span_of_system {Ph : Type} [Field Ph] (Rg : Subring Ph) {ι : Type} [Fintype ι] (E : Set (ι → Rg)) :
    ∃ (D : Rg) (B : Set (ι → Rg)), D ≠ 0 ∧ B.Finite ∧ (∀ β ∈ B, ∀ e ∈ E, ∑ i, e i * β i = 0) ∧
      ∀ (L : Type) [Field L] (φ : Rg →+* L), φ D ≠ 0 → ∀ x : ι → L,
        (∀ e ∈ E, ∑ i, φ (e i) * x i = 0) → x ∈ Submodule.span L ((fun β i => φ (β i)) '' B) := by
  let cst : (ι → Rg) → (ι → Ph) := fun e i => (e i : Ph)
  have hcst : Function.Injective cst := fun a b h => funext fun i => Subtype.ext (congrFun h i)
  obtain ⟨b, hbE, hbs, hbli⟩ := exists_linearIndependent Ph (cst '' E)
  have hbf : b.Finite := hbli.setFinite
  have hE₀f : (E ∩ cst ⁻¹' b).Finite := (hbf.preimage hcst.injOn).subset Set.inter_subset_right
  obtain ⟨D, B, hD, hB, hBk, hev⟩ := kernel_mem_span_of_finite_system Rg (E ∩ cst ⁻¹' b) hE₀f
  have himg : cst '' (E ∩ cst ⁻¹' b) = b := by
    ext y; constructor
    · rintro ⟨e, ⟨_, he⟩, rfl⟩; exact he
    · intro hy; obtain ⟨e, he, rfl⟩ := hbE hy; exact ⟨e, ⟨he, hy⟩, rfl⟩
  refine ⟨D, B, hD, hB, ?_, ?_⟩
  · intro β hβ e he
    have key : ∀ v ∈ Submodule.span Ph (cst '' (E ∩ cst ⁻¹' b)), ∑ i, v i * (β i : Ph) = 0 := by
      intro v hv
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨e', he', rfl⟩ := hv
        have h1 : ((∑ i, e' i * β i : Rg) : Ph) = 0 := by rw [hBk β hβ e' he']; rfl
        simpa [cst] using h1
      | zero => simp
      | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
      | smul a x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]
    have h2 := key (cst e) (by rw [himg, hbs]; exact Submodule.subset_span ⟨e, he, rfl⟩)
    apply Subtype.ext
    simpa [cst] using h2
  · intro L _ φ hφ x hx; exact hev L φ hφ x (fun e' he' => hx e' he'.1)

theorem exists_mul_eq_sum_of_mem_span {Ph : Type} [Field Ph] (Rg : Subring Ph) {ι κ : Type} [Fintype ι] [Fintype κ]
    (g : κ → ι → Rg) (y : ι → Rg)
    (hy : (fun i => (y i : Ph)) ∈ Submodule.span Ph (Set.range fun j i => (g j i : Ph))) :
    ∃ (μ : Rg) (a : κ → Rg), μ ≠ 0 ∧ ∀ i, μ * y i = ∑ j, a j * g j i := by
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun Ph).mp hy
  obtain ⟨D, B, hD, _, hBk, hev⟩ := kernel_mem_span_of_system Rg
    (Set.range fun i : ι => fun o : Option κ => o.elim (-(y i)) (fun j => g j i))
  have hD' : Rg.subtype D ≠ 0 := by simpa using hD
  have hx := hev Ph Rg.subtype hD' (fun o => o.elim 1 lam) (by
    rintro _ ⟨i, rfl⟩
    have hi := congrFun hlam i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp [Fintype.sum_option]
    rw [← hi, neg_add_eq_zero]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _))
  by_cases hall : ∀ β ∈ B, β none = 0
  · exfalso
    have hle : Submodule.span Ph ((fun β i => Rg.subtype (β i)) '' B) ≤
        LinearMap.ker (LinearMap.proj (R := Ph) (φ := fun _ : Option κ => Ph) none) := by
      rw [Submodule.span_le]
      rintro _ ⟨β, hβ, rfl⟩
      simp [hall β hβ]
    have := hle hx
    simp at this
  · push Not at hall
    obtain ⟨β, hβ, hn⟩ := hall
    refine ⟨β none, fun j => β (some j), hn, fun i => ?_⟩
    have h := hBk β hβ _ ⟨i, rfl⟩
    simp [Fintype.sum_option] at h
    have h' : ∑ j, β (some j) * g j i = ∑ j, g j i * β (some j) :=
      Finset.sum_congr rfl (fun _ _ => mul_comm _ _)
    linear_combination -h - h'
