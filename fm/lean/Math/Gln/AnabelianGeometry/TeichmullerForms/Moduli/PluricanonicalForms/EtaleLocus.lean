import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Covers.Admissible

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
open Series Polynomial Covers

theorem etale_of_dual {R W ι : Type} (B : Type) [CommRing R] [CommRing W] [CommRing B] [Algebra R W] [Algebra W B]
    [Algebra R B] [IsScalarTower R W B] [Fintype ι] (Δ : W) [IsLocalization.Away Δ B] (e f : ι → W)
    (τ : ι → W →ₗ[R] R) (h₁ : ∀ b, ∑ l, τ l b • e l = b) (h₂ : ∀ b m, ∑ l, τ m (b * e l) • f l = f m * b)
    (h₃ : ∑ l, f l * e l = Δ) : Algebra.Etale R B := by
  have : Module.Projective R W := .of_split (LinearMap.pi τ) (Fintype.linearCombination R e) (LinearMap.ext h₁)
  have : Module.Finite R W := .of_surjective (Fintype.linearCombination R e) fun b => ⟨_, h₁ b⟩
  have := Module.finitePresentation_of_projective R W
  have := IsLocalization.flat B (.powers Δ)
  have := Module.Flat.trans R W B
  have := IsLocalization.Away.finitePresentation Δ (S := B)
  have := Algebra.FinitePresentation.trans R W B
  suffices Algebra.FormallyUnramified R B from .of_formallyUnramified_of_flat
  have key (D : Derivation R W Ω[B⁄R]) (b) : D b = 0 := by
    have : ∑ l, f l • D (b * e l) = ∑ m, (f m * b) • D (e m) := by
      simp only [← h₂, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      conv_lhs => rw [← h₁ (b * e l)]
      simp only [map_sum, Finset.smul_sum, D.map_smul, smul_assoc, smul_comm (f l)]
    simp only [D.leibniz, smul_add, smul_smul, Finset.sum_add_distrib, add_eq_left, ← Finset.sum_smul, h₃] at this
    rwa [← algebraMap_smul B, (IsLocalization.Away.algebraMap_isUnit Δ).smul_eq_zero] at this
  refine ⟨(Submodule.subsingleton_iff B).1 (subsingleton_of_top_eq_bot ?_)⟩
  rw [← KaehlerDifferential.span_range_map_derivation_of_isLocalization R W B (.powers Δ), Submodule.span_eq_bot]
  rintro _ ⟨b, rfl⟩
  exact key ((KaehlerDifferential.map R R W B).compDer (KaehlerDifferential.D R W)) b

variable {G A : Type} [Group G] [CommRing A] {n : ℕ} (W : Cover G n A) (Δ : A[X])

def away : Subalgebra A (Series G n A) where
  carrier := {f | ∃ m : ℕ, poly Δ ^ m * f ∈ W.ring}
  mul_mem' := fun ⟨l, a⟩ ⟨m, b⟩ => ⟨l + m, by rw [pow_add, mul_mul_mul_comm]; exact mul_mem a b⟩
  add_mem' := fun ⟨l, a⟩ ⟨m, b⟩ => ⟨l + m, by
    convert add_mem (mul_mem a (pow_mem (W.poly_mem Δ) m)) (mul_mem b (pow_mem (W.poly_mem Δ) l)) using 1
    ring⟩
  algebraMap_mem' a := ⟨0, by simp⟩

theorem ring_le_away : W.ring ≤ away W Δ := fun _ h => ⟨0, by simpa⟩

instance instMulSemiringActionSubtypeSeriesMemSubalgebraAway : MulSemiringAction G (away W Δ) where
  smul γ w := ⟨γ • w.1, w.2.imp fun m h => by simpa only [smul_mul', smul_pow', smul_poly] using W.smul_mem γ _ h⟩
  one_smul w := Subtype.ext (one_smul G w.1)
  mul_smul γ γ' w := Subtype.ext (mul_smul γ γ' w.1)
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

variable {W Δ}

theorem isUnit_away (h : Δ.Monic) : IsUnit (⟨poly Δ, ring_le_away W Δ (W.poly_mem Δ)⟩ : away W Δ) :=
  let ⟨u, hu⟩ := (isUnit_poly (G := G) (n := n) h).exists_right_inv
  .of_mul_eq_one ⟨u, 1, by simp [hu]⟩ (Subtype.ext hu)

variable [Fintype G]

theorem smooth_away [Algebra ℚ A] (h : W.IsAdmissible Δ) : Algebra.Smooth A (away W Δ) := by
  let φ : A[X] →ₐ[A] W.ring := poly.codRestrict _ W.poly_mem
  let ψ := Subalgebra.inclusion (ring_le_away W Δ)
  let := φ.toAlgebra
  let := ψ.toAlgebra
  let := (ψ.comp φ).toAlgebra
  have : IsScalarTower A[X] W.ring (away W Δ) := .of_algebraMap_eq' rfl
  have : IsScalarTower A A[X] (away W Δ) := .of_algHom _
  have : IsLocalization.Away (φ Δ) (away W Δ) := .mk _ (isUnit_away h.monic)
    (fun ⟨f, m, hf⟩ => ⟨m, ⟨_, hf⟩, Subtype.ext (mul_comm _ _)⟩)
    fun a b e => ⟨0, by rw [Subalgebra.inclusion_injective _ e]⟩
  obtain ⟨ι, _, e, f, he, hf, hd, -⟩ := exists_isDual W
  obtain ⟨_, H⟩ := exists_isGenerator h
  let τ (l) : W.ring →ₗ[A[X]] A[X] :=
    { toFun b := tracePoly (f l * b.1)
      map_add' a b := by simp [mul_add]
      map_smul' p b := (congrArg tracePoly (mul_left_comm _ _ _)).trans
        (tracePoly_poly_mul (dualizing_mul (hf l) b.2) p) }
  have hτ (l) (b c : W.ring) : (τ l b • c).1 = c.1 * sheetTrace (f l * b.1) := by
    rw [sheetTrace_dualizing (dualizing_mul (hf l) b.2), mul_comm]; rfl
  have := etale_of_dual (away W Δ) (φ Δ) (fun l => ⟨e l, he l⟩) (fun l => ⟨_, H.poly_mul_mem (hf l)⟩) τ
    (fun b => Subtype.ext (by simpa only [AddSubmonoidClass.coe_finsetSum, hτ] using hd b))
    (fun b m => Subtype.ext (by
      simp only [AddSubmonoidClass.coe_finsetSum, hτ, Subalgebra.coe_mul, mul_assoc, ← Finset.mul_sum]
      rw [← hd.symm (f m * b)]
      simp only [mul_rotate' (e _)]))
    (Subtype.ext (by simp [mul_assoc, ← Finset.mul_sum, hd.symm.sum_mul, φ]))
  have : Algebra.Smooth A A[X] := {}
  exact .comp A A[X] _

theorem mem_map_away (h : Δ.Monic) {K : Type} [CommRing K] (t : A →+* K) {f : away W Δ} (hf : Series.map t f.1 = 0) :
    f ∈ (RingHom.ker t).map (algebraMap A _) := by
  obtain ⟨m, hm⟩ := f.2
  have : RingHom.ker t • W.ring.toSubmodule ≤
      (((RingHom.ker t).map (algebraMap A (away W Δ))).restrictScalars A).map (away W Δ).val.toLinearMap :=
    Submodule.smul_le.2 fun a ha w hw => ⟨_, Ideal.mul_mem_right ⟨w, ring_le_away W Δ hw⟩ _
      (Ideal.mem_map_of_mem _ ha), by simp [Algebra.smul_def]⟩
  obtain ⟨b, hb, e⟩ := this (W.mem_smul_ring _ hm fun i j => by
    rw [RingHom.mem_ker, ← Series.coeff_map, map_mul, hf, mul_zero, map_zero])
  have : b = ⟨poly Δ, ring_le_away W Δ (W.poly_mem Δ)⟩ ^ m * f := Subtype.ext e
  exact (Ideal.unit_mul_mem_iff_mem _ ((isUnit_away h).pow m)).1 (this ▸ hb)

end MainClauses.AnabelianReciprocity.Forms.Moduli.Rules
