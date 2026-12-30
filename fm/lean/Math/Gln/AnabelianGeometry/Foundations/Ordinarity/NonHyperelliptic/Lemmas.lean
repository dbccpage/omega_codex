import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.NonHyperelliptic.Statements

universe u

namespace PadicSections
namespace O
open PadicSections.B

noncomputable def DivisorPolePart₂ {k F : Type u} [Field k] [Field F] [Algebra k F] (D : HDiv k F) :
    HDiv k F :=
  Finsupp.mapRange (fun n : ℤ => max (-n) 0) (by simp) D

def UniformizersExist : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ V : HPlace k F, ∃ t : F, IsUnif V t

def PoleDegreeEqFieldDegree : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ f : F, Transcendental k f → (∃ D : HDiv k F, IsDivOf k F f D) ∧
      ∀ D : HDiv k F, IsDivOf k F f D →
        FiniteDimensional (IntermediateField.adjoin k {f}) F ∧
        (Module.finrank (IntermediateField.adjoin k {f}) F : ℤ) = (DivisorPolePart₂ D).deg

def RiemannRochLargeDegreeUpperBound : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ g : ℤ, IsGenus k F g → ∀ D : HDiv k F, 2 * g - 1 ≤ D.deg →
      (Module.finrank k (LSp D) : ℤ) ≤ D.deg + 1 - g

def MobiusFixesPlace : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ x : F, Module.finrank (IntermediateField.adjoin k {x}) F = 2 →
    ∀ (τ : ConstantPreservingAut₃ k F) (n : ℕ), 0 < n → (∀ c : k, τ.σ (algebraMap k F c) = algebraMap k F c) →
      (∀ y : F, (τ.σ : F → F)^[n] y = y) →
      (∀ y ∈ IntermediateField.adjoin k {x}, τ.σ y ∈ IntermediateField.adjoin k {x}) →
      ∃ V : HPlace k F, ∀ y ∈ IntermediateField.adjoin k {x}, (τ.σ y ∈ V.1 ↔ y ∈ V.1)

def QuadraticPlaceFibreLeTwo : Prop :=
  ∀ (k F : Type u) [Field k] [IsAlgClosed k] [Field F] [Algebra k F], IsFunField k F →
    ∀ x : F, Module.finrank (IntermediateField.adjoin k {x}) F = 2 →
    ∀ V₁ V₂ V₃ : HPlace k F, (∀ y ∈ IntermediateField.adjoin k {x}, y ∈ V₁.1 ↔ y ∈ V₂.1) →
      (∀ y ∈ IntermediateField.adjoin k {x}, y ∈ V₁.1 ↔ y ∈ V₃.1) → V₁ = V₂ ∨ V₁ = V₃ ∨ V₂ = V₃

section Lem

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem poleDivisor_apply₃ (D : HDiv k F) (V : HPlace k F) : DivisorPolePart₂ D V = max (-(D V)) 0 := by
  simp [DivisorPolePart₂]

theorem isDivOf_one_zero₈ : IsDivOf k F (1 : F) 0 := fun V t _ => by simp

theorem isDivOf_mul_add₁₈ {f g : F} {D E : HDiv k F} (hf : IsDivOf k F f D)
    (hg : IsDivOf k F g E) : IsDivOf k F (f * g) (D + E) := fun V t ht => by
  rw [map_mul, hf V t ht, hg V t ht, Finsupp.add_apply, zpow_add₀ (Voc_unif_ne_zero V ht)]

theorem isDivOf_pow_nsmul₁₁ {f : F} {D : HDiv k F} (hf : IsDivOf k F f D) (n : ℕ) :
    IsDivOf k F (f ^ n) (n • D) := by
  induction n with
  | zero => simpa using (isDivOf_one_zero₈ (k := k) (F := F))
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isDivOf_mul_add₁₈ ih hf

theorem inL_of_isDivOf_of_neg_le₃ {f : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (h : ∀ V, -(E V) ≤ D V) :
    InL E f := fun V t ht => by
  rw [hf V t ht]
  exact zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1.le (h V)

theorem mem_lSp_of_inL {f : F} {D : HDiv k F} (h : InL D f) : f ∈ LSp D :=
  Submodule.subset_span h

theorem deg_add_hDiv (D E : HDiv k F) : (D + E).deg = D.deg + E.deg :=
  (degHom k F).map_add D E

theorem hDiv_deg_nsmul₂ (n : ℕ) (D : HDiv k F) : (n • D).deg = (n : ℤ) * D.deg := by
  have h := map_nsmul (degHom k F) n D
  change (n • D).deg = n • D.deg at h
  rw [h, nsmul_eq_mul]

theorem hDiv_deg_nonneg_of_forall {D : HDiv k F} (h : ∀ V, 0 ≤ D V) : 0 ≤ D.deg :=
  Finsupp.sum_nonneg fun V _ => mul_nonneg (h V) (Nat.cast_nonneg _)

theorem hDiv_deg_mono {D E : HDiv k F} (h : ∀ V, D V ≤ E V) : D.deg ≤ E.deg := by
  have h1 := hDiv_deg_nonneg_of_forall (D := E - D) (fun V => by simp [h V])
  have h2 : D + (E - D) = E := by abel
  have h3 := deg_add_hDiv D (E - D)
  rw [h2] at h3
  linarith

theorem pole_ge (D : HDiv k F) (V : HPlace k F) : -(DivisorPolePart₂ D V) ≤ D V := by
  rw [poleDivisor_apply₃]; have := le_max_left (-(D V)) 0; linarith

theorem poleDivisor_nonneg₂ (D : HDiv k F) (V : HPlace k F) : 0 ≤ DivisorPolePart₂ D V := by
  rw [poleDivisor_apply₃]; exact le_max_right _ _

theorem inL_nsmul_poleDivisor_pow {x : F} {D : HDiv k F} (hx : IsDivOf k F x D) {i r : ℕ} (hir : i ≤ r) :
    InL (r • DivisorPolePart₂ D) (x ^ i) := by
  refine inL_of_isDivOf_of_neg_le₃ (isDivOf_pow_nsmul₁₁ hx i) fun V => ?_
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  have h1 := pole_ge D V
  have h2 := poleDivisor_nonneg₂ D V
  have h3 : ((i : ℤ)) ≤ r := by exact_mod_cast hir
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) i) (by linarith : 0 ≤ D V + DivisorPolePart₂ D V),
    mul_nonneg (by linarith : (0 : ℤ) ≤ r - i) h2]

theorem inL_pow_mul {x y : F} {D E : HDiv k F} (hx : IsDivOf k F x D)
    (hy : IsDivOf k F y E) {i r : ℕ} (hir : i ≤ r) :
    InL (r • DivisorPolePart₂ D + DivisorPolePart₂ E) (x ^ i * y) := by
  refine inL_of_isDivOf_of_neg_le₃ (isDivOf_mul_add₁₈ (isDivOf_pow_nsmul₁₁ hx i) hy) fun V => ?_
  simp only [Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
  have h1 := pole_ge D V
  have h2 := poleDivisor_nonneg₂ D V
  have h4 := pole_ge E V
  have h3 : ((i : ℤ)) ≤ r := by exact_mod_cast hir
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℤ) i) (by linarith : 0 ≤ D V + DivisorPolePart₂ D V),
    mul_nonneg (by linarith : (0 : ℤ) ≤ r - i) h2]

theorem linearIndependent_pow_of_transcendental₅ {x : F} (hx : Transcendental k x) :
    LinearIndependent k (fun n : ℕ => x ^ n) := by
  have hinj : Function.Injective (Polynomial.aeval (R := k) x) :=
    (transcendental_iff_injective).1 hx
  have h := (Polynomial.basisMonomials k).linearIndependent.map'
    (Polynomial.aeval (R := k) x).toLinearMap (LinearMap.ker_eq_bot.2 hinj)
  have he : (fun n : ℕ => x ^ n) =
      (Polynomial.aeval (R := k) x).toLinearMap ∘ (Polynomial.basisMonomials k) := by
    funext n
    simp [Polynomial.coe_basisMonomials]
  rw [he]
  exact h

theorem card_le_finrank_of_linearIndependent_mem {ι : Type*} [Fintype ι] {b : ι → F} (hb : LinearIndependent k b)
    {S : Submodule k F} [FiniteDimensional k S] (h : ∀ i, b i ∈ S) :
    Fintype.card ι ≤ Module.finrank k S := by
  rw [← finrank_span_eq_card hb]
  exact Submodule.finrank_mono (Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i))

theorem linearIndependent_pow_sum_elim_pow_mul {x y : F} (hx : Transcendental k x)
    (hy : y ∉ IntermediateField.adjoin k {x}) (n : ℕ) :
    LinearIndependent k
      (Sum.elim (fun i : Fin n => x ^ (i : ℕ)) (fun i : Fin n => x ^ (i : ℕ) * y)) := by
  have h0 : LinearIndependent k (fun i : Fin n => x ^ (i : ℕ)) :=
    (linearIndependent_pow_of_transcendental₅ hx).comp _ Fin.val_injective
  have hy0 : y ≠ 0 := fun h => hy (h ▸ (IntermediateField.adjoin k {x}).zero_mem)
  have hK : ∀ i : ℕ, x ^ i ∈ IntermediateField.adjoin k {x} := fun i =>
    pow_mem (IntermediateField.mem_adjoin_simple_self k x) i
  refine h0.sum_type ?_ ?_
  · exact h0.map' (LinearMap.mulRight k y) (LinearMap.ker_eq_bot.2 (mul_left_injective₀ hy0))
  · rw [Submodule.disjoint_def]
    intro z hz1 hz2
    have hA : Submodule.span k (Set.range fun i : Fin n => x ^ (i : ℕ)) ≤
        Subalgebra.toSubmodule (IntermediateField.adjoin k {x}).toSubalgebra := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact hK i
    have hB : Submodule.span k (Set.range fun i : Fin n => x ^ (i : ℕ) * y) ≤
        (Subalgebra.toSubmodule (IntermediateField.adjoin k {x}).toSubalgebra).map
          (LinearMap.mulRight k y) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨x ^ (i : ℕ), hK i, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hB hz2
    have hz : w * y ∈ IntermediateField.adjoin k {x} := hA hz1
    have hw' : w ∈ IntermediateField.adjoin k {x} := hw
    by_contra hne
    have hw0 : w ≠ 0 := by rintro rfl; simp at hne
    apply hy
    have he : y = (w * y) / w := by field_simp
    rw [he]
    exact div_mem hz hw'

theorem transcendental_of_finrank_adjoin_ne_zero (hF : IsFunField k F) {x : F}
    (hx : Module.finrank (IntermediateField.adjoin k {x}) F ≠ 0) : Transcendental k x := by
  intro halg
  obtain ⟨z, hz, -⟩ := hF.2.1
  have : FiniteDimensional k (IntermediateField.adjoin k {x}) :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have : FiniteDimensional (IntermediateField.adjoin k {x}) F :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hx)
  have : FiniteDimensional k F := Module.Finite.trans (IntermediateField.adjoin k {x}) F
  exact hz (Algebra.IsAlgebraic.isAlgebraic z)

theorem exists_inL_not_mem_range_of_two_le_finrank {D : HDiv k F} (h : 2 ≤ Module.finrank k (LSp D)) :
    ∃ f : F, InL D f ∧ f ∉ Set.range (algebraMap k F) := by
  by_contra hc
  push Not at hc
  have hle : LSp D ≤ Submodule.span k {(1 : F)} := by
    rw [LSp, Submodule.span_le]
    intro f hf
    obtain ⟨c, rfl⟩ := hc f hf
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]⟩
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_span_le_card (R := k) ({1} : Set F)
  simp only [Set.toFinset_singleton, Finset.card_singleton] at h2
  omega

theorem finrank_adjoin_eq_finrank_adjoin_map (e : F ≃ₐ[k] F) (x : F) :
    Module.finrank (IntermediateField.adjoin k {x}) F =
      Module.finrank (IntermediateField.adjoin k {e x}) F := by
  have hmap : (IntermediateField.adjoin k {x}).map e.toAlgHom =
      IntermediateField.adjoin k {e x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  refine Algebra.finrank_eq_of_equiv_equiv
    (((IntermediateField.adjoin k {x}).equivMap e.toAlgHom).trans
      (IntermediateField.equivOfEq hmap)).toRingEquiv e.toRingEquiv ?_
  ext z
  rfl

theorem le_of_inL {f : F} {D E : HDiv k F} (hf : IsDivOf k F f D) (hE : InL E f)
    (V : HPlace k F) (t : F) (ht : IsUnif V t) : -(E V) ≤ D V := by
  by_contra hlt
  push Not at hlt
  have h1 := hE V t ht
  rw [hf V t ht] at h1
  have h2 : V.1.valuation t ^ (-(E V)) < V.1.valuation t ^ (D V) :=
    zpow_lt_zpow_right_of_lt_one₀ (zero_lt_iff.2 (Voc_unif_ne_zero V ht)) ht.1 hlt
  exact absurd h1 (not_le.2 h2)

theorem no_deg1 (hR : RiemannRochLargeDegreeUpperBound.{u}) [IsAlgClosed k] (hF : IsFunField k F) {g : ℤ}
    (hg : IsGenus k F g) (hg1 : 1 ≤ g) {f : F} (hft : Transcendental k f) {D : HDiv k F}
    (hD : IsDivOf k F f D) (h1 : (DivisorPolePart₂ D).deg = 1) : False := by
  set r : ℕ := (2 * g).toNat with hr
  have hfd : FiniteDimensional k (LSp (r • DivisorPolePart₂ D)) := (hg.1 _).1
  have hcard := card_le_finrank_of_linearIndependent_mem ((linearIndependent_pow_of_transcendental₅ hft).comp (fun i : Fin (r + 1) => (i : ℕ))
    Fin.val_injective) (S := LSp (r • DivisorPolePart₂ D))
    (fun i => mem_lSp_of_inL (inL_nsmul_poleDivisor_pow hD (Nat.lt_succ_iff.1 i.2)))
  have hRR := hR k F hF g hg (r • DivisorPolePart₂ D) (by rw [hDiv_deg_nsmul₂, h1]; omega)
  rw [hDiv_deg_nsmul₂, h1] at hRR
  simp only [Fintype.card_fin] at hcard
  omega

end Lem

end O
end PadicSections
