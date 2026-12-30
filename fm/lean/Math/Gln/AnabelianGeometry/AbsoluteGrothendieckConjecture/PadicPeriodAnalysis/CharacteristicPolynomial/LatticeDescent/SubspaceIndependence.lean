import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.LatticeIndependence

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

noncomputable section

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] {n m : ℕ}

def submoduleBasisOfSpan (V : Submodule F (Fin n → F)) {b : Fin m → (Fin n → F)}
    (hli : LinearIndependent F b) (hsp : Submodule.span F (Set.range b) = V) :
    Module.Basis (Fin m) F V :=
  have hmem : ∀ j, b j ∈ V := fun j => hsp ▸ Submodule.subset_span ⟨j, rfl⟩
  Module.Basis.mk (v := fun j => (⟨b j, hmem j⟩ : V))
    (LinearIndependent.of_comp V.subtype (by convert hli; funext j; rfl))
    (by
      rintro ⟨x, hx⟩ -
      have h1 : Submodule.map V.subtype
          (Submodule.span F (Set.range fun j => (⟨b j, hmem j⟩ : V))) =
          Submodule.span F (Set.range b) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hsp, ← h1] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = ⟨x, by simp [← hyx]⟩ := Subtype.ext hyx
      rw [this] at hy
      exact hy)

theorem submoduleBasisOfSpan_apply (V : Submodule F (Fin n → F)) {b : Fin m → (Fin n → F)}
    (hli : LinearIndependent F b) (hsp : Submodule.span F (Set.range b) = V) (j : Fin m) :
    ((submoduleBasisOfSpan V hli hsp j : V) : Fin n → F) = b j := by
  simp [submoduleBasisOfSpan]

theorem charpoly_map_quotient_eq_of_stableBases (ε : NNReal) (δ : F →+ F) (hL : ∀ f h : F, δ (f * h) = δ f * h + f * δ h)
    (hδ : ∀ f : F, ‖δ f‖ ≤ ε * ‖f‖) (V : Submodule F (Fin n → F))
    (Ut : (Fin n → F) →+ (Fin n → F)) (hUV : ∀ v ∈ V, Ut v ∈ V)
    (hUl : ∀ (f : F) v, v ∈ V → Ut (f • v) = δ f • v + f • Ut v)
    {b₁ b₂ : Fin m → (Fin n → F)} {A₁ A₂ : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F)}
    (hli₁ : LinearIndependent F b₁) (hsp₁ : Submodule.span F (Set.range b₁) = V)
    (hU₁ : ∀ j, Ut (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i)
    (hli₂ : LinearIndependent F b₂) (hsp₂ : Submodule.span F (Set.range b₂) = V)
    (hU₂ : ∀ j, Ut (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) :
    A₁.charpoly.map (Ideal.Quotient.mk (AbsoluteGrothendieck.unitBallNormLeIdeal F ε)) =
      A₂.charpoly.map (Ideal.Quotient.mk (AbsoluteGrothendieck.unitBallNormLeIdeal F ε)) := by
  set B₁ := submoduleBasisOfSpan V hli₁ hsp₁
  set B₂ := submoduleBasisOfSpan V hli₂ hsp₂
  set φ := B₁.equivFun
  let UtV : V →+ V :=
    { toFun := fun v => ⟨Ut v, hUV v v.2⟩
      map_zero' := by ext1; simp
      map_add' := fun v w => by ext1; simp }
  let U' : (Fin m → F) →+ (Fin m → F) :=
    (φ.toLinearMap.toAddMonoidHom.comp UtV).comp φ.symm.toLinearMap.toAddMonoidHom
  have hU' : ∀ y, U' y = φ (UtV (φ.symm y)) := fun y => rfl
  have hUVl : ∀ (f : F) (v : V), UtV (f • v) = δ f • v + f • UtV v := by
    intro f v
    ext1
    exact hUl f v v.2
  have hU : ∀ (f : F) (y : Fin m → F), U' (f • y) = δ f • y + f • U' y := by
    intro f y
    rw [hU', hU', map_smul, hUVl, map_add, map_smul, map_smul, φ.apply_symm_apply]
  have hst : ∀ (b : Fin m → (Fin n → F)) (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F))
      (hli : LinearIndependent F b) (hsp : Submodule.span F (Set.range b) = V)
      (hUb : ∀ j, Ut (b j) = ∑ i, (A i j : F) • b i) (j : Fin m),
      U' ((submoduleBasisOfSpan V hli hsp).map φ j) = ∑ i, (A i j : F) • (submoduleBasisOfSpan V hli hsp).map φ i := by
    intro b A hli hsp hUb j
    simp only [Module.Basis.map_apply]
    rw [hU', φ.symm_apply_apply]
    have e1 : UtV (submoduleBasisOfSpan V hli hsp j) = ∑ i, (A i j : F) • submoduleBasisOfSpan V hli hsp i := by
      ext1
      simp only [UtV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, submoduleBasisOfSpan_apply, Submodule.coe_sum,
        Submodule.coe_smul]
      rw [hUb j]
    rw [e1, map_sum]
    simp only [map_smul]
  exact AbsoluteGrothendieck.charpoly_mod_independent_of_smith_form (fun m g g' hg => AbsoluteGrothendieck.smith_normal_form_unitBall m g g' hg) ε δ m U' hL hδ hU
    (B₁.map φ) (B₂.map φ) A₁ A₂ (hst b₁ A₁ hli₁ hsp₁ hU₁) (hst b₂ A₂ hli₂ hsp₂ hU₂)

theorem norm_charpoly_coeff_sub_le_of_stableBases (ε : NNReal) (δ : F →+ F) (hL : ∀ f h : F, δ (f * h) = δ f * h + f * δ h)
    (hδ : ∀ f : F, ‖δ f‖ ≤ ε * ‖f‖) (V : Submodule F (Fin n → F))
    (Ut : (Fin n → F) →+ (Fin n → F)) (hUV : ∀ v ∈ V, Ut v ∈ V)
    (hUl : ∀ (f : F) v, v ∈ V → Ut (f • v) = δ f • v + f • Ut v)
    {b₁ b₂ : Fin m → (Fin n → F)} {A₁ A₂ : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring F)}
    (hli₁ : LinearIndependent F b₁) (hsp₁ : Submodule.span F (Set.range b₁) = V)
    (hU₁ : ∀ j, Ut (b₁ j) = ∑ i, (A₁ i j : F) • b₁ i)
    (hli₂ : LinearIndependent F b₂) (hsp₂ : Submodule.span F (Set.range b₂) = V)
    (hU₂ : ∀ j, Ut (b₂ j) = ∑ i, (A₂ i j : F) • b₂ i) (k : ℕ) :
    ‖(A₁.charpoly.coeff k : F) - (A₂.charpoly.coeff k : F)‖ ≤ ε := by
  have hind := charpoly_map_quotient_eq_of_stableBases ε δ hL hδ V Ut hUV hUl hli₁ hsp₁ hU₁ hli₂ hsp₂ hU₂
  have hk := congrArg (fun P => P.coeff k) hind
  simp only [Polynomial.coeff_map] at hk
  have hmem := Ideal.Quotient.eq.1 hk
  change ‖((A₁.charpoly.coeff k - A₂.charpoly.coeff k : AbsoluteGrothendieck.ultrametricUnitBallSubring F) : F)‖ ≤ ε
  exact hmem

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
