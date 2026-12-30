import Gln.Functoriality.SmallRank.AbelianVarieties.AbelianSchemes.Defs
import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.ThetaFunctions
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.DescentAlongSmoothSurjective
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.Smooth.LocalRelativeDimension
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.SmoothRelativeDimension.KrullFibreDimension
section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped TensorProduct Matrix
noncomputable section
namespace UnitaryShimuraModels
open AbS
def evalAt {X : SmallScheme₄} {T : Type} [CommRing T] (x : Sp T ⟶ X) (U : X.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U) (φ : Γ(X, U)) : T :=
  (Scheme.ΓSpecIso (CommRingCat.of T)).hom (x.appLE U ⊤ h φ)
def dualNumberIdeal : Ideal (DualNumber ℂ) := Ideal.span {DualNumber.eps}
theorem dualNumberIdeal_mul_self : dualNumberIdeal * dualNumberIdeal = ⊥ := by
  rw [dualNumberIdeal, Ideal.span_singleton_mul_span_singleton, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
def IsLieDifferentialOfUniformization {g : ℕ} {X : AbS ℂ g} (d : X.Lie) (Λ : Submodule ℤ (Fin g → ℂ))
    (e : SchemeHomOver (𝟙 (Sp ℂ)) X.f ≃ ((Fin g → ℂ) ⧸ Λ.toAddSubgroup)) (ℓ : d.V ≃ₗ[ℂ] (Fin g → ℂ)) : Prop :=
  ∀ (U : X.A.Opens) (φ : Γ(X.A, U)) (F : (Fin g → ℂ) → ℂ) (v : d.V)
    (h : ⊤ ≤ (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (@TensorProduct.tmul _ _ _ _ _ _ (_) _ ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ v)).1 ⁻¹ᵁ U),
    (∀ (w : Fin g → ℂ) (hw : ⊤ ≤ (e.symm (w : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ⁻¹ᵁ U),
      F w = evalAt _ U hw φ) → (evalAt _ U h φ).snd = fderiv ℂ F 0 (ℓ v)
def DifferentialInducesHom : Prop := (∀ (g : ℕ) (X : AbS ℂ g) (d : X.Lie) Λ e, UnitarySimilitudeShimura.Unif X.f X.L g Λ e → ∃ ℓ, IsLieDifferentialOfUniformization d Λ e ℓ) ∧
  ∀ (g g' : ℕ) (X : AbS ℂ g) (Y : AbS ℂ g') (d : X.Lie) (d' : Y.Lie) Λ e Λ' e' ℓ ℓ' (φ : Hom X Y)
    (D : d.V →ₗ[ℂ] d'.V), UnitarySimilitudeShimura.Unif X.f X.L g Λ e → UnitarySimilitudeShimura.Unif Y.f Y.L g' Λ' e' → IsLieDifferentialOfUniformization d Λ e ℓ →
    IsLieDifferentialOfUniformization d' Λ' e' ℓ' → Lie.IsDifferentialOf d d' φ D → ∀ v : d.V,
      (e.symm ((ℓ v : Fin g → ℂ) : (Fin g → ℂ) ⧸ Λ.toAddSubgroup)).1 ≫ Hom.m φ =
        (e'.symm ((ℓ' (D v) : Fin g' → ℂ) : (Fin g' → ℂ) ⧸ Λ'.toAddSubgroup)).1
structure Chart (T : Type) [CommRing T] [Algebra ℂ T] (n : ℕ) (σ₀ : T →ₐ[ℂ] ℂ) where
  r : ℝ
  pos : 0 < r
  σ : (Fin n → ℂ) → (T →ₐ[ℂ] ℂ)
  ctr : σ 0 = σ₀
  hol : ∀ s : T, DifferentiableOn ℂ (fun z => σ z s) (Metric.ball 0 r)
  inj : Set.InjOn σ (Metric.ball 0 r)
  crd : ∃ t : Fin n → T, ∀ z ∈ Metric.ball (0 : Fin n → ℂ) r, ∀ i, σ z (t i) = σ₀ (t i) + z i
  nhd : ∀ r' : ℝ, 0 < r' → ∃ (S : Finset T) (ε : ℝ), 0 < ε ∧ ∀ σ' : T →ₐ[ℂ] ℂ,
    (∀ s ∈ S, ‖σ' s - σ₀ s‖ < ε) → ∃ z ∈ Metric.ball (0 : Fin n → ℂ) (min r r'), σ z = σ'
def UniformisationInFamilies : Prop := ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n g : ℕ)
  [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (X : AbS T g) (d : X.Lie) (b : Module.Basis (Fin g) T d.V)
  (σ₀ : T →ₐ[ℂ] ℂ), ∃ (c : Chart T n σ₀) (ex : (Fin n → ℂ) → (Fin g → ℂ) → (Sp ℂ ⟶ X.A))
    (lam : Fin (2 * g) → (Fin n → ℂ) → Fin g → ℂ),
    (∀ j, DifferentiableOn ℂ (lam j) (Metric.ball 0 c.r)) ∧
    (∀ (U : X.A.Opens) (φ : Γ(X.A, U)),
      IsOpen {p : (Fin n → ℂ) × (Fin g → ℂ) | p.1 ∈ Metric.ball 0 c.r ∧ ⊤ ≤ ex p.1 p.2 ⁻¹ᵁ U} ∧
      ∃ F : (Fin n → ℂ) × (Fin g → ℂ) → ℂ,
        DifferentiableOn ℂ F {p | p.1 ∈ Metric.ball 0 c.r ∧ ⊤ ≤ ex p.1 p.2 ⁻¹ᵁ U} ∧
        ∀ z w (h : ⊤ ≤ ex z w ⁻¹ᵁ U), z ∈ Metric.ball 0 c.r → F (z, w) = evalAt _ U h φ) ∧
    ∀ z ∈ Metric.ball 0 c.r, ∀ (Y : AbS ℂ g) (gA : Y.A ⟶ X.A) (d' : Y.Lie) (b' : Fin g → d'.V),
      IsBC (c.σ z).toRingHom X Y gA →
      (∀ j, letI : Algebra T (DualNumber ℂ) := ((algebraMap ℂ _).comp (c.σ z).toRingHom).toAlgebra
        (d'.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (@TensorProduct.tmul _ _ _ _ _ _ (_) _ ⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ (b' j))).1 ≫ gA =
        (d.τ (DualNumber ℂ) dualNumberIdeal dualNumberIdeal_mul_self (⟨DualNumber.eps, Ideal.mem_span_singleton_self _⟩ ⊗ₜ b j)).1) →
      ∃ e ℓ, UnitarySimilitudeShimura.Unif Y.f Y.L g (Submodule.span ℤ (Set.range fun j => lam j z)) e ∧
        IsLieDifferentialOfUniformization d' (Submodule.span ℤ (Set.range fun j => lam j z)) e ℓ ∧ (∀ j, ℓ (b' j) = Pi.single j 1) ∧
        LinearIndependent ℝ (fun j => lam j z) ∧ ∀ w : Fin g → ℂ, (e.symm (QuotientAddGroup.mk w)).1 ≫ gA = ex z w
structure Per {X : SmallScheme₄} (f : X ⟶ Sp ℂ) (N : ℕ) where
  J : Type
  [cnt : Countable J]
  Q : J → Matrix (Fin N) (Fin N) ℂ
  Γ : J → Subgroup (GL (Fin N) ℂ)
  lor : ∀ j, UnitarySimilitudeShimura.Lor (Q j)
  fix : ∀ j, ∀ γ ∈ Γ j, γ.valᴴ * Q j * γ.val = Q j
  disc : ∀ j (R : ℝ), {γ | γ ∈ Γ j ∧ ∀ a b, ‖γ.val a b‖ ≤ R}.Finite
  free : ∀ j, ∀ γ ∈ Γ j, ∀ v ∈ UnitarySimilitudeShimura.Neg (Q j), ∀ c : ℂ, γ.val *ᵥ v = c • v → γ = 1
  π : J → (Fin N → ℂ) → (Sp ℂ ⟶ X)
  ovr : ∀ j, ∀ v ∈ UnitarySimilitudeShimura.Neg (Q j), π j v ≫ f = 𝟙 _
  surj : ∀ x : Sp ℂ ⟶ X, x ≫ f = 𝟙 _ → ∃ j, ∃ v ∈ UnitarySimilitudeShimura.Neg (Q j), π j v = x
  eq_iff : ∀ j j', ∀ v ∈ UnitarySimilitudeShimura.Neg (Q j), ∀ v' ∈ UnitarySimilitudeShimura.Neg (Q j'),
    π j v = π j' v' ↔ j = j' ∧ ∃ γ ∈ Γ j, ∃ c : ℂ, v' = c • (γ.val *ᵥ v)
  hol : ∀ (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (a : Sp T ⟶ X) (σ₀ : T →ₐ[ℂ] ℂ),
    a ≫ f = spm (algebraMap ℂ T) → ∃ (c : Chart T n σ₀) (j : J) (v : (Fin n → ℂ) → Fin N → ℂ),
      DifferentiableOn ℂ v (Metric.ball 0 c.r) ∧
      ∀ z ∈ Metric.ball 0 c.r, v z ∈ UnitarySimilitudeShimura.Neg (Q j) ∧ π j (v z) = spm (c.σ z).toRingHom ≫ a
attribute [instance] Per.cnt
def IsSmoothOfDimAt {X : SmallScheme₄} (f : X ⟶ Sp ℂ) (d : ℕ) (x : Sp ℂ ⟶ X) : Prop :=
  ∃ U : X.Opens, ⊤ ≤ x ⁻¹ᵁ U ∧ SmoothOfRelativeDimension d (U.ι ≫ f)
def Pure : Prop := ∀ (X : SmallScheme₄) (f : X ⟶ Sp ℂ) [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X] (N : ℕ)
  (P : Per f N) (Δ : P.J → Set (Matrix (Fin N) (Fin N) ℂ)),
  (∀ j, ∀ g ∈ Δ j, ∀ v ∈ UnitarySimilitudeShimura.Neg (P.Q j), g *ᵥ v ∈ UnitarySimilitudeShimura.Neg (P.Q j) ∧
    ∀ d, IsSmoothOfDimAt f d (P.π j v) → IsSmoothOfDimAt f d (P.π j (g *ᵥ v))) →
  (∀ j, ∀ v ∈ UnitarySimilitudeShimura.Neg (P.Q j), UnitarySimilitudeShimura.Neg (P.Q j) ⊆ closure {w | ∃ g ∈ Δ j, ∃ c : ℂ, c ≠ 0 ∧ w = c • (g *ᵥ v)}) →
  ∀ Z ∈ irreducibleComponents X, ((N - 1 : ℕ) : WithBot ℕ∞) ≤ topologicalKrullDim Z
structure Per.Taut {X Y : SmallScheme₄} {f : Y ⟶ Sp ℂ} {N : ℕ} (P : Per f N) (ω : Coc X) (a : Y ⟶ X) where
  Fr : ω.I → (j : P.J) → (Fin N → ℂ) → Prop
  mem : ∀ i j v, Fr i j v → v ∈ UnitarySimilitudeShimura.Neg (P.Q j) ∧ ⊤ ≤ (P.π j v ≫ a) ⁻¹ᵁ ω.U i
  ex : ∀ i j, ∀ v ∈ UnitarySimilitudeShimura.Neg (P.Q j), ⊤ ≤ (P.π j v ≫ a) ⁻¹ᵁ ω.U i → ∃ c : ℂ, Fr i j (c • v)
  uniq : ∀ i j v (c : ℂ), Fr i j v → (Fr i j (c • v) ↔ c ^ N = 1)
  inv : ∀ i j v, Fr i j v → ∀ γ ∈ P.Γ j, Fr i j (γ.val *ᵥ v)
  chg : ∀ i i' j v (c : ℂ) (h : ⊤ ≤ (P.π j v ≫ a) ⁻¹ᵁ (ω.U i ⊓ ω.U i')), Fr i j v →
    c ^ N = evalAt _ _ h (ω.c i i' : Γ(X, ω.U i ⊓ ω.U i')) → Fr i' j (c • v)
  hol : ∀ (i : ω.I) (T : Type) [CommRing T] [Algebra ℂ T] [Algebra.FiniteType ℂ T] (n : ℕ)
    [Algebra.IsStandardSmoothOfRelativeDimension n ℂ T] (y : Sp T ⟶ Y) (σ₀ : T →ₐ[ℂ] ℂ),
    y ≫ f = spm (algebraMap ℂ T) → ⊤ ≤ (y ≫ a) ⁻¹ᵁ ω.U i →
    ∃ (c : Chart T n σ₀) (j : P.J) (v : (Fin n → ℂ) → Fin N → ℂ), DifferentiableOn ℂ v (Metric.ball 0 c.r) ∧
      ∀ z ∈ Metric.ball 0 c.r, Fr i j (v z) ∧ P.π j (v z) = spm (c.σ z).toRingHom ≫ y
def HodgeBundleAmpleAlgebraic : Prop := ∀ (X Y : SmallScheme₄) (f : Y ⟶ Sp ℂ) (N : ℕ) (P : Per f N) (ω : Coc X) (a : Y ⟶ X),
  IsAffineHom a → SmoothOfRelativeDimension (N - 1) f → IsProj f → Nonempty (P.Taut ω a) → ω.Ample a
end UnitaryShimuraModels
end
end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
noncomputable section
namespace UnitaryShimuraModels
namespace LevelGroupFixedPoints

theorem relativeDimension_unique {X Y : SmallScheme₄} (f : X ⟶ Y) {n m : ℕ} (h1 : SmoothOfRelativeDimension n f)
    (h2 : SmoothOfRelativeDimension m f) (x : X) : n = m := by
  have e1 := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f n (f.base x) ⟨x, rfl⟩
  have e2 := SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f m (f.base x) ⟨x, rfl⟩
  rw [e1] at e2
  exact_mod_cast e2

theorem top_le_iff {X : SmallScheme₄} (x : Sp ℂ ⟶ X) (U : X.Opens) (p : ↥(Sp ℂ)) :
    ⊤ ≤ x ⁻¹ᵁ U ↔ x.base p ∈ U := by
  constructor
  · intro h; exact h (show p ∈ (⊤ : (Sp ℂ).Opens) from trivial)
  · intro h q _
    have : q = p := Subsingleton.elim _ _
    subst this; exact h

theorem sm0 {X Y Z : SmallScheme₄} (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] {d : ℕ} (h : SmoothOfRelativeDimension d g) :
    SmoothOfRelativeDimension d (f ≫ g) := by
  have := smoothOfRelativeDimension_comp (n := 0) (m := d) f g
  rwa [zero_add] at this

theorem isSmoothOfDimAt_transfer {W X Y : SmallScheme₄} {fW : W ⟶ Sp ℂ} {fX : X ⟶ Sp ℂ} {fY : Y ⟶ Sp ℂ} (a : W ⟶ X) (b : W ⟶ Y)
    [Etale a] [Etale b] [IsSeparated fY] (ha : a ≫ fX = fW) (hb : b ≫ fY = fW) (y : Sp ℂ ⟶ W) (d : ℕ)
    (h : IsSmoothOfDimAt fX d (y ≫ a)) : IsSmoothOfDimAt fY d (y ≫ b) := by
  obtain ⟨U, hU, hs⟩ := h
  obtain ⟨p⟩ : Nonempty ↥(Sp ℂ) := inferInstance
  let w : W := y.base p
  have hw : w ∈ a ⁻¹ᵁ U := by
    have := (top_le_iff _ U p).1 hU
    simpa using this
  obtain ⟨W₀, hW₀, hwW₀, hle⟩ := exists_isAffineOpen_mem_and_subset (U := a ⁻¹ᵁ U) hw
  have hle' : W₀ ≤ a ⁻¹ᵁ U := hle
  let a₀ : (W₀ : SmallScheme₄) ⟶ U := a.resLE U W₀ hle'
  have e0 : W₀.ι ≫ fW = a₀ ≫ U.ι ≫ fX := by
    have : a₀ ≫ U.ι = W₀.ι ≫ a := Scheme.Hom.resLE_comp_ι a hle'
    rw [← Category.assoc, this, Category.assoc, ha]
  have ea₀ : Etale a₀ := by dsimp only [a₀]; infer_instance
  have s0 : SmoothOfRelativeDimension d (W₀.ι ≫ fW) := by rw [e0]; exact sm0 _ _ hs
  let g : (W₀ : SmallScheme₄) ⟶ Y := W₀.ι ≫ b
  have hg : g ≫ fY = W₀.ι ≫ fW := by simp [g, hb]
  have eg : Etale g := by dsimp only [g]; infer_instance
  let V : Y.Opens := ⟨Set.range g.base, g.isOpenMap.isOpen_range⟩
  have cW : CompactSpace (W₀ : SmallScheme₄) := by
    have : IsAffine (W₀ : SmallScheme₄) := hW₀
    infer_instance
  have qg : QuasiCompact g := by
    have : QuasiCompact (g ≫ fY) := by rw [hg]; infer_instance
    exact QuasiCompact.of_comp g fY
  let f := g ∣_ V
  have hf : f ≫ V.ι = (g ⁻¹ᵁ V).ι ≫ g := morphismRestrict_ι g V
  have ef : Etale f := by dsimp only [f]; infer_instance
  have qf : QuasiCompact f := by dsimp only [f]; infer_instance
  have sf : Surjective f := by
    refine ⟨fun v => ?_⟩
    obtain ⟨v, x, rfl⟩ := v
    exact ⟨⟨x, ⟨x, rfl⟩⟩, Subtype.ext (morphismRestrict_base_coe g V _)⟩
  have s1 : SmoothOfRelativeDimension d (f ≫ V.ι ≫ fY) := by
    have e : f ≫ V.ι ≫ fY = (g ⁻¹ᵁ V).ι ≫ W₀.ι ≫ fW := by
      rw [← Category.assoc, hf, Category.assoc, hg]
    rw [e]; exact sm0 _ _ s0
  have s2 : Smooth (f ≫ V.ι ≫ fY) := SmoothOfRelativeDimension.smooth d _
  have s3 : Smooth (V.ι ≫ fY) := Smooth.of_comp_of_smooth_of_surjective f _
  let x₀ : ↥(g ⁻¹ᵁ V) := ⟨⟨w, hwW₀⟩, ⟨_, rfl⟩⟩
  obtain ⟨V₂, d', hv, hd⟩ := Smooth.exists_mem_and_smoothOfRelativeDimension_opensInclusion_comp
    (V.ι ≫ fY) (f x₀)
  let T := f ⁻¹ᵁ V₂
  let r : (T : SmallScheme₄) ⟶ V₂ := f.resLE V₂ T le_rfl
  have hr : r ≫ V₂.ι = T.ι ≫ f := Scheme.Hom.resLE_comp_ι f le_rfl
  have er : Etale r := by dsimp only [r]; infer_instance
  have A : SmoothOfRelativeDimension d' (r ≫ V₂.ι ≫ V.ι ≫ fY) := sm0 r _ hd
  have B : SmoothOfRelativeDimension d (T.ι ≫ f ≫ V.ι ≫ fY) := sm0 _ _ s1
  have e : r ≫ V₂.ι ≫ V.ι ≫ fY = T.ι ≫ f ≫ V.ι ≫ fY := by
    rw [← Category.assoc, hr, Category.assoc]
  rw [e] at A
  have hdd : d = d' := relativeDimension_unique _ B A ⟨x₀, hv⟩
  subst hdd
  refine ⟨V.ι ''ᵁ V₂, (top_le_iff _ _ p).2 ?_, ?_⟩
  · have h1 : V.ι.base (f x₀) ∈ (V.ι ''ᵁ V₂ : Y.Opens) := by
      change _ ∈ V.ι.base '' (V₂ : Set V)
      exact ⟨_, hv, rfl⟩
    have h2 : V.ι.base (f x₀) = (y ≫ b).base p := morphismRestrict_base_coe g V x₀
    rwa [h2] at h1
  · have e2 : (V.ι.isoImage V₂).hom ≫ (V.ι ''ᵁ V₂).ι = V₂.ι ≫ V.ι := V.ι.isoImage_hom_ι V₂
    have e3 : (V.ι ''ᵁ V₂).ι ≫ fY = (V.ι.isoImage V₂).inv ≫ V₂.ι ≫ V.ι ≫ fY := by
      rw [← Category.assoc V₂.ι, ← e2]; simp
    rw [e3]
    exact sm0 _ _ hd

end LevelGroupFixedPoints
end UnitaryShimuraModels
end
end
