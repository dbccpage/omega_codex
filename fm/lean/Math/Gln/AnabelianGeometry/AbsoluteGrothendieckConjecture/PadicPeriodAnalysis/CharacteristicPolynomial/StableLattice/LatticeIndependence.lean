import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.CharacteristicPolynomial.StableLattice.Lattice

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm MvPowerSeries

noncomputable section

variable {C' : Type*} [NontriviallyNormedField C'] [IsUltrametricDist C'] {g : ℕ}
  {ρ : Fin g → ℝ} [hρ : Fact (∀ i, 0 < ρ i)] {n m : ℕ} (X : gaussPointOperatorData (C' := C') ρ n m)

namespace gaussPointOperatorData

def IsStable (b : Fin m → (Fin n → tateGaussField C' g ρ))
    (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))) : Prop :=
  LinearIndependent (tateGaussField C' g ρ) b ∧ Submodule.span (tateGaussField C' g ρ) (Set.range b) = X.V ∧
    ∀ j, X.GaussFieldExtendedOperator (b j) = ∑ i, (A i j : tateGaussField C' g ρ) • b i

def basisV {b : Fin m → (Fin n → tateGaussField C' g ρ)}
    (hli : LinearIndependent (tateGaussField C' g ρ) b)
    (hsp : Submodule.span (tateGaussField C' g ρ) (Set.range b) = X.V) : Module.Basis (Fin m) (tateGaussField C' g ρ) X.V :=
  have hmem : ∀ j, b j ∈ X.V := fun j => hsp ▸ Submodule.subset_span ⟨j, rfl⟩
  Module.Basis.mk (v := fun j => (⟨b j, hmem j⟩ : X.V))
    (LinearIndependent.of_comp X.V.subtype (by convert hli; funext j; rfl))
    (by
      rintro ⟨x, hx⟩ -
      have h1 : Submodule.map X.V.subtype
          (Submodule.span (tateGaussField C' g ρ) (Set.range fun j => (⟨b j, hmem j⟩ : X.V))) =
          Submodule.span (tateGaussField C' g ρ) (Set.range b) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hsp, ← h1] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      have : y = ⟨x, by simp [← hyx]⟩ := Subtype.ext hyx
      rw [this] at hy
      exact hy)

theorem basisV_apply {b : Fin m → (Fin n → tateGaussField C' g ρ)}
    (hli : LinearIndependent (tateGaussField C' g ρ) b)
    (hsp : Submodule.span (tateGaussField C' g ρ) (Set.range b) = X.V) (j : Fin m) :
    ((X.basisV hli hsp j : X.V) : Fin n → tateGaussField C' g ρ) = b j := by
  simp [basisV]

def UtV : X.V →+ X.V where
  toFun v := ⟨X.GaussFieldExtendedOperator v, X.Ut_mem_V⟩
  map_zero' := by ext1; simp
  map_add' v w := by ext1; simp

theorem indep (ε : NNReal) (hε : X.ε0 ≤ ε)
    {b₁ b₂ : Fin m → (Fin n → tateGaussField C' g ρ)}
    {A₁ A₂ : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ))}
    (h₁ : X.IsStable b₁ A₁) (h₂ : X.IsStable b₂ A₂) :
    A₁.charpoly.map (Ideal.Quotient.mk (AbsoluteGrothendieck.unitBallNormLeIdeal (tateGaussField C' g ρ) ε)) =
      A₂.charpoly.map (Ideal.Quotient.mk (AbsoluteGrothendieck.unitBallNormLeIdeal (tateGaussField C' g ρ) ε)) := by
  set B₁ := X.basisV h₁.1 h₁.2.1
  set B₂ := X.basisV h₂.1 h₂.2.1
  set φ := B₁.equivFun
  let U' : (Fin m → tateGaussField C' g ρ) →+ (Fin m → tateGaussField C' g ρ) :=
    (φ.toLinearMap.toAddMonoidHom.comp X.UtV).comp φ.symm.toLinearMap.toAddMonoidHom
  have hU' : ∀ y, U' y = φ (X.UtV (φ.symm y)) := fun y => rfl
  have hL : ∀ f h : tateGaussField C' g ρ, X.δ (f * h) = X.δ f * h + f * X.δ h :=
    gaussFieldDerivation_mul X.D X.D_leib
  have hδ : ∀ f : tateGaussField C' g ρ, ‖X.δ f‖ ≤ ε * ‖f‖ := fun f =>
    (X.δ_le f).trans (mul_le_mul_of_nonneg_right hε (norm_nonneg _))
  have hUV : ∀ (f : tateGaussField C' g ρ) (v : X.V), X.UtV (f • v) = X.δ f • v + f • X.UtV v := by
    intro f v
    ext1
    exact X.Ut_smul_leibniz f v.2
  have hU : ∀ (f : tateGaussField C' g ρ) (y : Fin m → tateGaussField C' g ρ), U' (f • y) = X.δ f • y + f • U' y := by
    intro f y
    rw [hU', hU', map_smul, hUV, map_add, map_smul, map_smul, φ.apply_symm_apply]
  have hst : ∀ (b : Fin m → (Fin n → tateGaussField C' g ρ)) (A : Matrix (Fin m) (Fin m) (AbsoluteGrothendieck.ultrametricUnitBallSubring (tateGaussField C' g ρ)))
      (h : X.IsStable b A) (j : Fin m),
      U' ((X.basisV h.1 h.2.1).map φ j) = ∑ i, (A i j : tateGaussField C' g ρ) • (X.basisV h.1 h.2.1).map φ i := by
    intro b A h j
    simp only [Module.Basis.map_apply]
    rw [hU', φ.symm_apply_apply]
    have e1 : X.UtV (X.basisV h.1 h.2.1 j) = ∑ i, (A i j : tateGaussField C' g ρ) • X.basisV h.1 h.2.1 i := by
      ext1
      simp only [UtV, AddMonoidHom.coe_mk, ZeroHom.coe_mk, basisV_apply, Submodule.coe_sum,
        Submodule.coe_smul]
      rw [h.2.2 j]
    rw [e1, map_sum]
    simp only [map_smul]
  exact AbsoluteGrothendieck.charpoly_mod_independent_of_smith_form (fun m g g' hg => AbsoluteGrothendieck.smith_normal_form_unitBall m g g' hg) ε X.δ m U' hL hδ hU
    (B₁.map φ) (B₂.map φ) A₁ A₂ (hst b₁ A₁ h₁) (hst b₂ A₂ h₂)

end gaussPointOperatorData

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial
