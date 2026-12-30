import Gln.AbcConjecture.NumberFields.Torelli.Theta.Siegel
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

noncomputable section
namespace AbcNumberFields.Torelli

open Complex Set Filter Metric Matrix
open scoped InnerProductSpace Topology ComplexConjugate Real

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private lemma symplecticForm_add_left₄ (x x' y : W) : sy (x + x') y = sy x y + sy x' y := by
  simp [sy]

private lemma symplecticForm_add_right₄ (x y y' : W) : sy x (y + y') = sy x y + sy x y' := by
  simp [sy]

private lemma symplectic_smul_left (c : ℝ) (x y : W) : sy (c • x) y = c * sy x y := by
  simp [sy, ← Complex.coe_smul]; ring

private lemma symplectic_smul_right (c : ℝ) (x y : W) : sy x (c • y) = c * sy x y := by
  simp [sy, ← Complex.coe_smul]

private lemma symplecticForm_swap (x y : W) : sy y x = - sy x y := by
  simp only [sy]; rw [← inner_conj_symm x y, Complex.conj_im, neg_neg]

private lemma symplectic_I_smul_self (x : W) : sy x (I • x) = ‖x‖ ^ 2 := by
  simp [sy, inner_self_eq_norm_sq_to_K]; norm_cast

private def symplecticBilinForm : W →ₗ[ℝ] W →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ sy symplecticForm_add_left₄ symplectic_smul_left symplecticForm_add_right₄ symplectic_smul_right

private lemma symplecticBilinForm_apply (x y : W) : symplecticBilinForm x y = sy x y := rfl

private lemma symplecticBilinForm_injective : Function.Injective (symplecticBilinForm : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have h := congrArg (fun f : W →ₗ[ℝ] ℝ => f (I • x)) hx
  simp only [symplecticBilinForm_apply, symplectic_I_smul_self, LinearMap.zero_apply] at h
  simpa using h

private lemma span_eq_top_of_cover [FiniteDimensional ℂ W] {Λ : AddSubgroup W} {R : ℝ}
    (hR : ∀ x, ∃ l ∈ Λ, ‖x - l‖ ≤ R) : Submodule.span ℝ (Λ : Set W) = ⊤ := by
  by_contra h
  set V := Submodule.span ℝ (Λ : Set W)
  have hc : IsClosed (V : Set W) := V.closed_of_finiteDimensional
  have hex : ∃ x, x ∉ V := by
    by_contra h'
    push Not at h'
    exact h (eq_top_iff.2 fun x _ => h' x)
  obtain ⟨x₀, hx₀, hfar⟩ := riesz_lemma hc hex (r := 1 / 2) (by norm_num)
  have hx₀0 : 0 < ‖x₀‖ := norm_pos_iff.2 fun h0 => hx₀ (h0 ▸ V.zero_mem)
  set c : ℝ := 2 * (|R| + 1) / ‖x₀‖
  have hcpos : 0 < c := by positivity
  obtain ⟨l, hl, hle⟩ := hR (c • x₀)
  have hfl := hfar _ (V.smul_mem c⁻¹ (Submodule.subset_span hl))
  have heq : c • x₀ - l = c • (x₀ - c⁻¹ • l) := by rw [smul_sub, smul_inv_smul₀ hcpos.ne']
  rw [heq, norm_smul, Real.norm_of_nonneg hcpos.le] at hle
  have hc' : c * ‖x₀‖ = 2 * (|R| + 1) := by simp only [c]; field_simp
  nlinarith [le_abs_self R]

end

section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

private lemma cast_round_symplectic {Λ : AddSubgroup W} (hΛ : Principal Λ) {x y : W} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    ((round (sy x y) : ℤ) : ℝ) = sy x y := by
  obtain ⟨k, hk⟩ := (hΛ.2 x).1 hx y hy
  rw [hk, round_intCast]

private def intForm {Λ : AddSubgroup W} (hΛ : Principal Λ) :
    LinearMap.BilinForm ℤ (AddSubgroup.toIntSubmodule Λ) :=
  LinearMap.mk₂ ℤ (fun x y => round (sy (x : W) y))
    (fun x x' y => Int.cast_injective (α := ℝ) <| by
      push_cast
      rw [cast_round_symplectic hΛ (Λ.add_mem x.2 x'.2) y.2, cast_round_symplectic hΛ x.2 y.2, cast_round_symplectic hΛ x'.2 y.2]
      exact symplecticForm_add_left₄ _ _ _)
    (fun k x y => Int.cast_injective (α := ℝ) <| by
      push_cast
      rw [cast_round_symplectic hΛ (Λ.zsmul_mem x.2 k) y.2, smul_eq_mul, Int.cast_mul, cast_round_symplectic hΛ x.2 y.2, ← Int.cast_smul_eq_zsmul ℝ]
      exact symplectic_smul_left _ _ _)
    (fun x y y' => Int.cast_injective (α := ℝ) <| by
      push_cast
      rw [cast_round_symplectic hΛ x.2 (Λ.add_mem y.2 y'.2), cast_round_symplectic hΛ x.2 y.2, cast_round_symplectic hΛ x.2 y'.2]
      exact symplecticForm_add_right₄ _ _ _)
    (fun k x y => Int.cast_injective (α := ℝ) <| by
      push_cast
      rw [cast_round_symplectic hΛ x.2 (Λ.zsmul_mem y.2 k), smul_eq_mul, Int.cast_mul, cast_round_symplectic hΛ x.2 y.2, ← Int.cast_smul_eq_zsmul ℝ]
      exact symplectic_smul_right _ _ _)

private lemma cast_intForm {Λ : AddSubgroup W} (hΛ : Principal Λ) (x y : AddSubgroup.toIntSubmodule Λ) :
    ((intForm hΛ x y : ℤ) : ℝ) = sy (x : W) y :=
  cast_round_symplectic hΛ x.2 y.2

end
section
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]

private lemma intForm_bijective {Λ : AddSubgroup W} (hΛ : Principal Λ)
    (hspan : Submodule.span ℝ (Λ : Set W) = ⊤) [DiscreteTopology (AddSubgroup.toIntSubmodule Λ)]
    [IsZLattice ℝ (AddSubgroup.toIntSubmodule Λ)] : Function.Bijective (intForm hΛ) := by
  have : Module.Free ℤ (AddSubgroup.toIntSubmodule Λ) := ZLattice.module_free ℝ _
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hker : Submodule.span ℝ (Λ : Set W) ≤ LinearMap.ker (symplecticBilinForm (x : W)) :=
      Submodule.span_le.2 fun y hy => by
        have h := congrArg (fun f => ((f ⟨y, hy⟩ : ℤ) : ℝ)) hx
        simpa [cast_intForm, symplecticBilinForm_apply] using h
    rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hker
    exact Subtype.ext (symplecticBilinForm_injective (hker.trans (map_zero symplecticBilinForm).symm))
  · intro φ
    let L := AddSubgroup.toIntSubmodule Λ
    let b := Module.Free.chooseBasis ℤ L
    let B := b.ofZLatticeBasis ℝ L
    let f : Module.Dual ℝ W := B.constr ℝ fun i => (φ (b i) : ℝ)
    have hS : Function.Surjective (symplecticBilinForm : W →ₗ[ℝ] Module.Dual ℝ W) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).1 symplecticBilinForm_injective
    obtain ⟨x, hx⟩ := hS f
    have hf : (f.restrictScalars ℤ).comp L.subtype = (Int.castAddHom ℝ).toIntLinearMap.comp φ :=
      b.ext fun i => by
        show f (b i : W) = ((φ (b i) : ℤ) : ℝ)
        rw [← Module.Basis.ofZLatticeBasis_apply ℝ L b i]
        exact Module.Basis.constr_basis _ _ _ _
    have hfx : ∀ y : L, sy x y = φ y := fun y => by
      rw [← symplecticBilinForm_apply, hx]
      exact congrArg (fun g : L →ₗ[ℤ] ℝ => g y) hf
    have hxΛ : x ∈ Λ := (hΛ.2 x).2 fun y hy => ⟨φ ⟨y, hy⟩, hfx ⟨y, hy⟩⟩
    refine ⟨⟨x, hxΛ⟩, LinearMap.ext fun y => Int.cast_injective (α := ℝ) ?_⟩
    rw [cast_intForm, hfx]

end

section
variable {n : ℕ}
private lemma symplectic_smul_single (a a' : Fin n) (c c' : ℂ) : sy (c • EuclideanSpace.single a (1 : ℂ)) (c' • EuclideanSpace.single a' (1 : ℂ)) =
    if a = a' then (conj c * c').im else 0 := by
  by_cases h : a = a'
  · subst h
    simp [sy]
    ring
  · simp [sy, EuclideanSpace.inner_single_left, h]
end

theorem Theta.stdExists_proof [UptoEnergy] : LatticeLaws → GaussLaws → Frobenius → StdExists := by
  intro hLat _ hFrob W _ _ _ Λ hΛ
  obtain ⟨-, ⟨R, hR⟩, -, -⟩ := hLat W Λ hΛ
  have hspan := span_eq_top_of_cover hR
  let L := AddSubgroup.toIntSubmodule Λ
  have : DiscreteTopology L := hΛ.1
  have : IsZLattice ℝ L := ⟨hspan⟩
  have : Module.Free ℤ L := ZLattice.module_free ℝ L
  have : Module.Finite ℤ L := ZLattice.module_finite ℝ L
  have halt : (intForm hΛ).IsAlt := fun x => Int.cast_injective (α := ℝ) <| by
    rw [cast_intForm, Int.cast_zero]
    linarith [symplecticForm_swap (x : W) x]
  set n := Module.finrank ℂ W
  obtain ⟨g', bb, hbb⟩ := hFrob L (intForm hΛ) halt (intForm_bijective hΛ hspan)
  have hr := ZLattice.rank ℝ L
  rw [Module.finrank_eq_card_basis bb, finrank_real_of_complex] at hr
  simp only [Fintype.card_sum, Fintype.card_fin] at hr
  obtain rfl : g' = n := by omega
  let B0 : Module.Basis (Fin 2 × Fin n) ℝ (Euc n) :=
    Complex.basisOneI.smulTower (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
  let BB := bb.ofZLatticeBasis ℝ L
  let e : Fin 2 × Fin n ≃ Fin n ⊕ Fin n :=
    (finTwoEquiv.prodCongr (Equiv.refl _)).trans (Equiv.boolProdEquivSum _)
  let T₀ := B0.equiv BB e
  have hB0 : ∀ k a, B0 (k, a) = Complex.basisOneI k • EuclideanSpace.single a (1 : ℂ) := fun k a => by
    simp [B0]
  have hBB : ∀ s, (BB s : W) = (bb s : W) := fun s => Module.Basis.ofZLatticeBasis_apply ℝ L bb s
  have hsy : ∀ s t, sy (bb s : W) (bb t) = intForm hΛ (bb s) (bb t) := fun s t => (cast_intForm hΛ _ _).symm
  have hT : ∀ i, T₀ (B0 i) = (bb (e i) : W) := fun i => by
    rw [Module.Basis.equiv_apply, hBB]
  have he0 : ∀ a, e (0, a) = Sum.inl a := fun a => rfl
  have he1 : ∀ a, e (1, a) = Sum.inr a := fun a => rfl
  refine ⟨T₀.toContinuousLinearEquiv, fun x y => ?_, fun x => ?_⟩
  · have key : (symplecticBilinForm : W →ₗ[ℝ] W →ₗ[ℝ] ℝ).compl₁₂ (T₀ : Euc n →ₗ[ℝ] W) (T₀ : Euc n →ₗ[ℝ] W) = symplecticBilinForm :=
      LinearMap.ext_basis B0 B0 fun i j => by
        obtain ⟨k, a⟩ := i
        obtain ⟨k', a'⟩ := j
        rw [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, hT, hT, symplecticBilinForm_apply, symplecticBilinForm_apply,
          hB0, hB0, symplectic_smul_single]
        have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
        rcases h2 k with rfl | rfl <;> rcases h2 k' with rfl | rfl
        · simp [he0, hsy, hbb]
        · simp [he0, he1, hsy, hbb]
        · rw [he1, he0, symplecticForm_swap, hsy, (hbb _ _).2.2]
          by_cases h : a' = a
          · subst h; simp
          · simp [h, Ne.symm h]
        · simp [he1, hsy, hbb]
    exact congrArg (fun F => F x y) key
  · have hrange : range B0 =
        range (fun j => EuclideanSpace.single j (1 : ℂ)) ∪ range (fun j => EuclideanSpace.single j I) := by
      have h2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
      have hsI : ∀ a : Fin n, I • (EuclideanSpace.single a (1 : ℂ) : Euc n) = EuclideanSpace.single a I := fun a => by
        ext j
        by_cases h : j = a <;> simp [h]
      ext v
      constructor
      · rintro ⟨⟨k, a⟩, rfl⟩
        rcases h2 k with rfl | rfl
        · exact Or.inl ⟨a, by simp [hB0]⟩
        · exact Or.inr ⟨a, by simp [hB0, hsI]⟩
      · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
        · exact ⟨(0, a), by simp [hB0]⟩
        · exact ⟨(1, a), by simp [hB0, hsI]⟩
    have hgauss : x ∈ gauss n ↔ x ∈ Submodule.span ℤ (range B0) := by
      rw [gauss, hrange, ← Submodule.span_int_eq_addSubgroupClosure, Submodule.mem_toAddSubgroup]
    have himg : range BB = T₀ '' range B0 := by
      rw [← range_comp, ← e.surjective.range_comp]
      exact congrArg range (funext fun i => (Module.Basis.equiv_apply _ _ _ _).symm)
    let Tz : Euc n ≃ₗ[ℤ] W := T₀.toAddEquiv.toIntLinearEquiv
    have hspanT : Submodule.span ℤ (range BB) = (Submodule.span ℤ (range B0)).map (Tz : Euc n →ₗ[ℤ] W) := by
      rw [himg, ← Submodule.span_image]
      rfl
    have hmem : T₀ x ∈ Λ ↔ T₀ x ∈ Submodule.span ℤ (range BB) := by
      rw [Module.Basis.ofZLatticeBasis_span ℝ L bb]
      rfl
    rw [hgauss, LinearEquiv.coe_toContinuousLinearEquiv', hmem, hspanT, Submodule.mem_map_equiv]
    exact Iff.of_eq (congrArg (· ∈ _) (Tz.symm_apply_apply x))
end AbcNumberFields.Torelli
