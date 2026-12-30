import Gln.AnabelianGeometry.TeichmullerForms.Rigidity.Hyperelliptic
import Gln.AnabelianGeometry.ReciprocityLaw.Complements.GenusConstants
import Gln.AnabelianGeometry.ReciprocityLaw.Schemes.Main

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Descent.Examples
open CategoryTheory AlgebraicGeometry IntermediateField Forms.Rigidity AnabelianReciprocityLaw.Schemes AnabelianReciprocityLaw.Complements.Genus

section genus
variable (κ Φ : Type) [Field κ] [IsAlgClosed κ] [CharZero κ] [Field Φ] [Algebra κ Φ] [IsFunctionField κ Φ]

open KaehlerDifferential (D) in
theorem rank_regular : SectionsAndComplements.FunctionField₂.genus κ Φ = genus κ Φ := by
  obtain ⟨x, hx, -⟩ := IsFunctionField.exists_transcendental (k := κ) (F := Φ)
  obtain ⟨e, he⟩ := exists_kaehlerEquiv hx
  have hD (b : Φ) : e (D κ Φ b) = derivative κ x b := by
    rw [derivation_apply (D κ Φ) hx, map_smul, he, smul_eq_mul, mul_one]
  have key (v : Place κ Φ) {t} (ht : v.ord t = 1) (ω) :
      ω ∈ regularAt κ v.ring ↔ e ω * derivative κ t x ∈ v.ring := by
    refine ⟨fun h => ?_, fun h => Submodule.subset_span ⟨_, h, t, v.ord_nonneg_iff.1 (by omega), e.injective ?_⟩⟩
    · induction h using Submodule.span_induction with
      | mem ω h =>
        obtain ⟨a, ha, b, hb, rfl⟩ := h
        rw [map_smul, hD, smul_eq_mul, mul_assoc, derivative_mul_derivative hx]
        exact mul_mem ha (v.derivative_mem ht hb)
      | zero => simp
      | add _ _ _ _ a b => rw [map_add, add_mul]; exact add_mem a b
      | smul c _ _ a =>
        rw [← algebraMap_smul Φ, map_smul, smul_eq_mul, mul_assoc]
        exact mul_mem (v.algebraMap_mem c) a
    · rw [map_smul, hD, smul_eq_mul, mul_assoc,
        derivative_mul_derivative (v.transcendental_of_ord_ne_zero (by omega)), derivative_self hx, mul_one]
  have : SectionsAndComplements.FunctionField₂.regular κ Φ = (sections (1 • canonicalDivisor κ x)).comap (e.restrictScalars κ).toLinearMap := by
    ext ω
    simp only [regular_eq, Submodule.mem_iInf, Submodule.mem_comap, mem_sections_smul_canonicalDivisor hx, pow_one]
    exact ⟨fun h v t ht => (key v ht ω).1 (h _ ⟨v.ne_top, v.algebraMap_mem⟩), fun h V hV =>
      (Place.exists_ord_eq_one ⟨V, hV.1, hV.2⟩).elim fun t ht => (key _ ht ω).2 (h _ t ht)⟩
  rw [SectionsAndComplements.FunctionField₂.genus, this, Submodule.comap_equiv_eq_map_symm, LinearEquiv.rank_map_eq, one_smul,
    ← finrank_sections_canonicalDivisor hx, Module.finrank_eq_rank]

theorem genus_eq_compositum {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] [Algebra K κ]
    [Algebra.IsAlgebraic K κ] [Algebra K Φ] [IsScalarTower K κ Φ] (hF : algebraicClosure K F = ⊥)
    (φ : F →ₐ[K] Φ) (hφ : adjoin κ (Set.range φ) = ⊤) {C : Over (Spec (.of K))}
    (h₁ : SmoothOfRelativeDimension 1 C.hom) (h₂ : IsProper C.hom) (h₃ : GeometricallyConnected C.hom)
    (η : Spec (.of F) ⟶ C.left) (hη : η ≫ C.hom = Spec.map (CommRingCat.ofHom (algebraMap K F)))
    (hp : IsPreimmersion η) (hd : IsDominant η) : SectionsAndComplements.genus C = genus κ Φ := by
  let _ := φ.toAlgebra
  have := IsScalarTower.of_algHom φ
  have := isPushout_of_adjoin (κ := κ) (Φ := Φ) hF hφ
  obtain ⟨G, -⟩ := Compare.exists_generic ⟨h₁, inferInstance, inferInstance, h₃⟩ η hη
  rw [genus_eq_baseChange κ Φ G, rank_regular]

end genus

namespace Hyperelliptic
variable (K : Type) [Field K] (g : ℕ)

def branch : RatFunc K := ∏ a ∈ Finset.range (2 * g + 1), (.X - a)

theorem intDegree_branch : (branch K g).intDegree = 2 * g + 1 := by
  have := RatFunc.intDegree_polynomial (p := ∏ a ∈ Finset.range (2 * g + 1), (.X - .C (a : K)))
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card] at this
  simpa [branch] using this

theorem branch_ne_zero : branch K g ≠ 0 := fun h => by
  have := intDegree_branch K g
  rw [h, RatFunc.intDegree_zero] at this
  omega

local instance not_isSquare : Fact (¬IsSquare (branch K g)) := .mk fun ⟨r, h⟩ => by
  have r0 := left_ne_zero_of_mul (h ▸ branch_ne_zero K g)
  have := intDegree_branch K g
  rw [h, RatFunc.intDegree_mul r0 r0] at this
  omega

abbrev Functions := QuadraticAlgebra (RatFunc K) (branch K g) 0

local instance isFunctionField : IsFunctionField K (Functions K g) :=
  have : IsFunctionField K (RatFunc K) :=
    ⟨_, RatFunc.transcendental_X, .of_finrank_eq_succ (finrank_eq_one_iff_eq_top.2 RatFunc.adjoin_X)⟩
  .of_finite K (RatFunc K) _

def involution : Functions K g →ₐ[K] Functions K g := ⟨starRingEnd _, fun c => by
  rw [IsScalarTower.algebraMap_apply K (RatFunc K)]
  ext <;> simp [starRingEnd_apply]⟩

theorem involution_apply (z : Functions K g) : involution K g z = star z := rfl

theorem adjoin_X : K⟮algebraMap (RatFunc K) (Functions K g) .X⟯ =
    (IsScalarTower.toAlgHom K (RatFunc K) (Functions K g)).fieldRange := by
  rw [AlgHom.fieldRange_eq_map, ← RatFunc.adjoin_X, adjoin_map, Set.image_singleton]
  rfl

theorem exists_baseChange (κ : Type) [Field κ] [Algebra K κ] :
    ∃ φ : Functions K g →ₐ[K] Functions κ g, adjoin κ (Set.range φ) = ⊤ := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : RatFunc K →ₐ[K] RatFunc κ, ψ .X = .X :=
    have h := (RatFunc.transcendental_X (K := κ)).restrictScalars (algebraMap K κ).injective
    ⟨(IntermediateField.val _).comp (RatFunc.algEquivOfTranscendental _ h).toAlgHom, by simp⟩
  have hb : ψ (branch K g) = branch κ g := by simp [branch, hψ]
  obtain ⟨φ, hφ⟩ : ∃ φ : Functions K g →ₐ[K] Functions κ g, ∀ z, φ z = ⟨ψ z.re, ψ z.im⟩ := by
    refine ⟨.ofLinearMap ⟨⟨fun z => ⟨ψ z.re, ψ z.im⟩, ?_⟩, ?_⟩ ?_ ?_, fun _ => rfl⟩ <;>
      intros <;> ext <;> simp [hb, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have mem (a) : algebraMap (RatFunc κ) _ a ∈ adjoin κ (Set.range φ) :=
    adjoin_simple_le_iff.2 (subset_adjoin _ (Set.range φ) ⟨algebraMap (RatFunc K) _ .X, by ext <;> simp [hφ, hψ]⟩)
      ((adjoin_X κ g).ge ⟨a, rfl⟩)
  refine ⟨φ, eq_top_iff.2 fun z _ => ?_⟩
  convert add_mem (mem z.re) (mul_mem (mem z.im) (subset_adjoin κ (Set.range φ) ⟨.omega, rfl⟩))
  ext <;> simp [hφ]

variable [CharZero K]

theorem constants : algebraicClosure K (Functions K g) = ⊥ := eq_bot_iff.2 fun z hz => by
  have const (a : RatFunc K) (h : algebraMap _ _ a ∈ algebraicClosure K (Functions K g)) : ∃ c, a = .C c :=
    by_contra fun ne => RatFunc.transcendental_of_ne_C a ne <|
      (isAlgebraic_algebraMap_iff (algebraMap (RatFunc K) (Functions K g)).injective).1
        (mem_algebraicClosure_iff.1 h)
  have h := sub_mem hz ((map_mem_algebraicClosure_iff (involution K g)).2 hz)
  obtain ⟨c, hc⟩ := const (branch K g * (2 * z.im) * (2 * z.im)) <| by
    convert mul_mem h h
    ext <;> simp [involution_apply, two_mul]
  have im : 2 * z.im = 0 := by_contra fun ne => by
    have := congrArg RatFunc.intDegree hc
    rw [RatFunc.intDegree_mul (mul_ne_zero (branch_ne_zero K g) ne) ne,
      RatFunc.intDegree_mul (branch_ne_zero K g) ne, intDegree_branch, RatFunc.intDegree_C] at this
    omega
  obtain ⟨a, rfl⟩ : ∃ a : RatFunc K, z = algebraMap _ _ a := ⟨z.re, QuadraticAlgebra.ext rfl (by simpa using im)⟩
  obtain ⟨c, rfl⟩ := const a hz
  exact ⟨c, rfl⟩

theorem genus_eq [IsAlgClosed K] : genus K (Functions K g) = g := by
  let φ := IsScalarTower.toAlgHom K (RatFunc K) (Functions K g)
  refine Forms.Rigidity.Hyperelliptic.genus_eq (x := algebraMap (RatFunc K) _ .X) (y := .omega)
    (σ := involution K g) (s := (Finset.range (2 * g + 1)).map Nat.castEmbedding)
    ((transcendental_algebraMap_iff φ.injective).2 RatFunc.transcendental_X) ?_ ?_ (by simp) ?_ ?_
  · rw [adjoin_X, ← QuadraticAlgebra.finrank_eq_two (branch K g) 0]
    exact (Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (.refl _) rfl).symm
  · trans algebraMap _ _ (branch K g)
    · ext <;> simp [sq]
    · exact (map_prod ..).trans (by simp)
  all_goals ext <;> simp [involution_apply]

theorem exists_curve : ∃ C : Over (Spec (.of K)), SmoothOfRelativeDimension 1 C.hom ∧ IsProper C.hom ∧
    GeometricallyConnected C.hom ∧ SectionsAndComplements.genus C = g := by
  obtain ⟨_, trdeg⟩ := (isFunctionField_iff _ _).1 (isFunctionField K g)
  obtain ⟨S, f, η, h₁, h₂, _, hη, hp, hd⟩ := Model.exists_completeModel K _ trdeg (constants K g)
  have h₃ := Model.geometricallyConnected_of_geometricallyIntegral f
  obtain ⟨φ, hφ⟩ := exists_baseChange K g (AlgebraicClosure K)
  refine ⟨.mk f, h₁, h₂, h₃, ?_⟩
  rw [genus_eq_compositum _ _ (constants K g) φ hφ (C := .mk f) h₁ h₂ h₃ η hη hp hd, genus_eq]

end Hyperelliptic
end MainClauses.AnabelianReciprocity.ProP.Descent.Examples
