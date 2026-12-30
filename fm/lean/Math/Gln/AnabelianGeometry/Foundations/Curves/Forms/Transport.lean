import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Forms.BaseChange
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.LiftFixesFunctions
import Gln.AnabelianGeometry.Foundations.Curves.ConstantModel.FixedFunctions

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace FormTransport

variable {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

section Tr

variable (C C₁ : Cv k Ω) (q : ℕ) (ψ : C₁.F ≃+* C.F)
  (hψΩ : ∀ a : Ω, ψ (algebraMap Ω C₁.F a) = algebraMap Ω C.F (a ^ q))

include hψΩ in
theorem psi_k (c : k) : ψ (algebraMap k C₁.F c) = algebraMap k C.F (c ^ q) := by
  rw [IsScalarTower.algebraMap_apply k Ω C₁.F, hψΩ, IsScalarTower.algebraMap_apply k Ω C.F,
    map_pow (algebraMap k Ω)]

include hψΩ in
theorem psi_smul (a : Ω) (y : C₁.F) : ψ (a • y) = (a ^ q) • ψ y := by
  rw [Algebra.smul_def, map_mul, hψΩ, ← Algebra.smul_def]

include hψΩ in
theorem psi_smulk (c : k) (y : C₁.F) : ψ (c • y) = (c ^ q) • ψ y := by
  rw [Algebra.smul_def, map_mul, psi_k C C₁ q ψ hψΩ, ← Algebra.smul_def]

def placeComapAlong (V : C.CurvePlace₂) : C₁.CurvePlace₂ :=
  ⟨V.1.comap ψ.toRingHom, fun c => by
      rw [ValuationSubring.mem_comap]
      show ψ (algebraMap Ω C₁.F c) ∈ V.1
      rw [hψΩ]; exact V.2.1 _, fun h => V.2.2 (eq_top_iff.2 fun x _ => by
      have : ψ.symm x ∈ V.1.comap ψ.toRingHom := by rw [h]; trivial
      rw [ValuationSubring.mem_comap] at this
      simpa using this)⟩

theorem plc_valuation_le_iff (V : C.CurvePlace₂) (x y : C₁.F) :
    (placeComapAlong C C₁ q ψ hψΩ V).1.valuation x ≤ (placeComapAlong C C₁ q ψ hψΩ V).1.valuation y ↔
      V.1.valuation (ψ x) ≤ V.1.valuation (ψ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨⟨ψ a, ValuationSubring.mem_comap.1 a.2⟩, ?_⟩
    rw [← ha, map_mul]
  · rintro ⟨b, hb⟩
    refine ⟨⟨ψ.symm b, ?_⟩, ?_⟩
    · show ψ.symm b ∈ V.1.comap ψ.toRingHom
      rw [ValuationSubring.mem_comap]
      simpa using b.2
    · apply ψ.injective
      rw [map_mul]
      simpa using hb

theorem plc_valuation_lt_iff (V : C.CurvePlace₂) (x y : C₁.F) :
    (placeComapAlong C C₁ q ψ hψΩ V).1.valuation x < (placeComapAlong C C₁ q ψ hψΩ V).1.valuation y ↔
      V.1.valuation (ψ x) < V.1.valuation (ψ y) := by
  rw [lt_iff_not_ge, lt_iff_not_ge, plc_valuation_le_iff]

theorem mem_transportedPlace_iff (V : C.CurvePlace₂) (x : C₁.F) :
    x ∈ (placeComapAlong C C₁ q ψ hψΩ V).1 ↔ ψ x ∈ V.1 := ValuationSubring.mem_comap


theorem plc_valuation_lt_one_iff (V : C.CurvePlace₂) (x : C₁.F) :
    (placeComapAlong C C₁ q ψ hψΩ V).1.valuation x < 1 ↔ V.1.valuation (ψ x) < 1 := by
  have := plc_valuation_lt_iff C C₁ q ψ hψΩ V x 1
  rwa [map_one, map_one, map_one] at this

theorem mem_functionsOver_iff_map_mem (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel)
    (hψσ : ∀ (σ : Ω ≃ₐ[k] Ω) (y : C₁.F), ψ ((C₁.lift σ).σ y) = (C.lift σ).σ (ψ y)) (y : C₁.F) :
    y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) ↔ ψ y ∈ C.FunctionSubfieldOver (k0 k k Ω) := by
  constructor
  · intro hy
    exact PadicSections.G.LiftFixedField.fix p k Ω hp hU C hC (ψ y) fun σ => by
      rw [← hψσ, PadicSections.G.ConstantModelTransport.lift_fix C₁ hC₁ σ y hy]
  · intro hy
    exact PadicSections.G.LiftFixedField.fix p k Ω hp hU C₁ hC₁ y fun σ => ψ.injective (by
      rw [hψσ, PadicSections.G.ConstantModelTransport.lift_fix C hC σ _ hy])

end Tr

theorem isFormOver_map (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) (C C₁ : Cv k Ω) (hC : C.IsCurveModel) (hC₁ : C₁.IsCurveModel)
    (q : ℕ) (hq : 0 < q) (ψ : C₁.F ≃+* C.F)
    (hψΩ : ∀ a : Ω, ψ (algebraMap Ω C₁.F a) = algebraMap Ω C.F (a ^ q))
    (hψσ : ∀ (σ : Ω ≃ₐ[k] Ω) (y : C₁.F), ψ ((C₁.lift σ).σ y) = (C.lift σ).σ (ψ y))
    (L M : Subfield k) (hLM : ∀ c ∈ L, ∃ r ∈ M, r ^ q = c) (hML : ∀ r ∈ M, r ^ q ∈ L)
    (G : Subfield C₁.F) (hG : IsFormOver₂ C₁ M G) : IsFormOver₂ C L (G.map ψ.toRingHom) := by
  have : IsAlgClosed k := hU.2.1.isAlgClosed
  have : IsAlgClosed Ω := hU.2.2.1
  have hfl := mem_functionsOver_iff_map_mem C C₁ ψ hp hU hC hC₁ hψσ
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩
    obtain ⟨r, hr, rfl⟩ := hLM c hc
    exact ⟨algebraMap k C₁.F r, hG.1 ⟨r, hr, rfl⟩, psi_k C C₁ q ψ hψΩ r⟩
  · apply le_antisymm
    · rw [Subfield.closure_le]
      rintro x (hx | ⟨y, hy, rfl⟩)
      · exact Subfield.subset_closure (Or.inr hx)
      · have hy' : y ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := by
          rw [← hG.2.1]; exact Subfield.subset_closure (Or.inr hy)
        exact (hfl y).1 hy'
    · intro x hx
      have hy : ψ.symm x ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := (hfl _).2 (by simpa using hx)
      rw [← hG.2.1] at hy
      have hle : Subfield.closure ((algebraMap Ω C₁.F '' (k0 k k Ω : Set Ω)) ∪ (G : Set C₁.F)) ≤
          (Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪
            ((G.map ψ.toRingHom : Subfield C.F) : Set C.F))).comap ψ.toRingHom := by
        rw [Subfield.closure_le]
        rintro z (⟨a, ⟨c, rfl⟩, rfl⟩ | hz)
        · change ψ (algebraMap Ω C₁.F (algebraMap k Ω c)) ∈ (Subfield.closure ((algebraMap Ω C.F '' (k0 k k Ω : Set Ω)) ∪
            ((G.map ψ.toRingHom : Subfield C.F) : Set C.F)))
          rw [hψΩ]
          exact Subfield.subset_closure (Or.inl ⟨_, ⟨c ^ q, by rw [map_pow]; rfl⟩, rfl⟩)
        · exact Subfield.subset_closure (Or.inr ⟨z, hz, rfl⟩)
      have := hle hy
      simpa using this
  · intro n x hx hc
    have hxG : ∀ i, ψ.symm (x i) ∈ G := by
      intro i
      obtain ⟨g, hg, hgx⟩ := hx i
      rw [← hgx]; simpa using hg
    set y : Fin n → C₁.F := fun i => ψ.symm (x i)
    have hyfree : ∀ c : Fin n → k, (∀ i, c i ∈ M) → ∑ i, c i • y i = 0 → ∀ i, c i = 0 := by
      intro c hcM hsum i
      have h1 : ∑ i, (c i ^ q) • x i = 0 := by
        have := congrArg ψ hsum
        rw [map_sum, map_zero] at this
        rw [← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [psi_smulk C C₁ q ψ hψΩ]
        simp [y]
      have := hc (fun i => c i ^ q) (fun i => hML _ (hcM i)) h1 i
      exact pow_eq_zero_iff (n := q) hq.ne' |>.1 this
    have hyli : LinearIndependent Ω y := hG.2.2.1 n y hxG hyfree
    rw [Fintype.linearIndependent_iff]
    intro ω hω i
    choose θ hθ using fun j => IsAlgClosed.exists_pow_nat_eq (ω j) hq
    have h0 : ∑ j, θ j • y j = 0 := by
      apply ψ.injective
      rw [map_sum, map_zero, ← hω]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [psi_smul C C₁ q ψ hψΩ, hθ]
      simp [y]
    have := Fintype.linearIndependent_iff.1 hyli θ h0 i
    rw [← hθ i, this, zero_pow hq.ne']
  · intro V hV h hh hhV
    set W := placeComapAlong C C₁ q ψ hψΩ V
    have hW : C₁.IsRationalPointOver (k0 k k Ω) W := by
      refine ⟨?_, ?_⟩
      · obtain ⟨t, ht, htu⟩ := hV.1
        refine ⟨ψ.symm t, (hfl _).2 (by simpa using ht), ?_, ?_⟩
        · rw [plc_valuation_lt_one_iff]; simpa using htu.1
        · intro a ha
          rw [plc_valuation_lt_one_iff] at ha
          rw [plc_valuation_le_iff]
          simpa using htu.2 _ ha
      · intro f hf hfW
        obtain ⟨a, ⟨c, rfl⟩, hac⟩ := hV.2 (ψ f) ((hfl f).1 hf) ((mem_transportedPlace_iff C C₁ q ψ hψΩ V f).1 hfW)
        obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq c hq
        refine ⟨algebraMap k Ω r, ⟨r, rfl⟩, ?_⟩
        rw [plc_valuation_lt_one_iff, map_sub, hψΩ, ← map_pow, hr]
        exact hac
    have hh₁ : ψ.symm h ∈ C₁.FunctionSubfieldOver (k0 k k Ω) := (hfl _).2 (by simpa using hh)
    have hh₁W : ψ.symm h ∈ W.1 := (mem_transportedPlace_iff C C₁ q ψ hψΩ V _).2 (by simpa using hhV)
    obtain ⟨n, c, f, hf, heq⟩ := hG.2.2.2 W hW _ hh₁ hh₁W
    refine ⟨n, fun i => c i ^ q, fun i => ψ (f i), fun i =>
      ⟨⟨f i, (hf i).1, rfl⟩, (mem_transportedPlace_iff C C₁ q ψ hψΩ V _).1 (hf i).2⟩, ?_⟩
    have := congrArg ψ heq
    rw [ψ.apply_symm_apply, map_sum] at this
    rw [this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [psi_smulk C C₁ q ψ hψΩ]

end FormTransport

end PadicSections.G.Mv
