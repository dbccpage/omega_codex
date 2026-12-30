import Gln.AnabelianGeometry.ReciprocityLaw.Jacobians.Defs

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
open CategoryTheory AlgebraicGeometry MonObj AbelianCuspForms ProPGrothendieck.FW

def PushForward : Prop :=
  ∀ (k F L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Algebra k F] [Field L]
    [Algebra k L], Fn k F → Fn k L → ∀ e : F →ₐ[k] L, ∃ r : Pl k L → Pl k F,
    (∀ W, (r W).1 = W.1.comap e.toRingHom) ∧ ∀ E : Pl k L →₀ ℤ, (E : Pic k L) = 0 →
      ((E.mapDomain r : Pl k F →₀ ℤ) : Pic k F) = 0

structure ValuesOn {K : Type} [Field K] (A : AbelianVariety K) (k F : Type) [Field k] [Field F]
    [Algebra K k] [Algebra k F] [Algebra K F] [IsScalarTower K k F] : Prop where
  value : ∀ V : Pl k F, ∃ v : Point A F →* Point A k, ∀ x y, HasValue A V x y ↔ v x = y
  const : ∀ (V : Pl k F) y, HasValue A V (mapPoint A (IsScalarTower.toAlgHom K k F) y) y
  comp : ∀ (B : AbelianVariety K) (f : A.X ⟶ B.X) (V : Pl k F) x y, HasValue A V x y →
    HasValue B V (x ≫ f) (y ≫ f)
  map : ∀ (L : Type) [Field L] [Algebra k L] [Algebra K L] [IsScalarTower K k L], Fn k L →
    ∀ (e : F →ₐ[K] L) (g : k ≃ₐ[K] k) (V : Pl k F) (W : Pl k L) x y,
    (∀ c, e (algebraMap k F c) = algebraMap k L (g c)) → V.1 = W.1.comap e.toRingHom →
    HasValue A V x y → HasValue A W (mapPoint A e x) (mapPoint A g.toAlgHom y)

def Values : Prop :=
  ∀ (K k F : Type) [Field K] [Field k] [IsAlgClosed k] [Field F] [Algebra K k] [Algebra k F]
    [Algebra K F] [IsScalarTower K k F] (A : AbelianVariety K), Fn k F → ValuesOn A k F

def HomIsCorrespondence : Prop :=
  ∀ (K k F F' : Type) [Field K] [Field k] [CharZero k] [IsAlgClosed k] [Field F] [Field F']
    [Algebra K k] [Algebra k F] [Algebra K F] [IsScalarTower K k F] [Algebra k F'] [Algebra K F']
    [IsScalarTower K k F'] (J J' : AbelianVariety K) (α : Point J F) (α' : Point J' F')
    (a : Pl k F → Point J k) (a' : Pl k F' → Point J' k) (f : J.X ⟶ J'.X) [IsMonHom f],
    Fn k F → Fn k F' → IsJacobian J α a → IsJacobian J' α' a' →
    ∃ φ : To k F →+ To k F', Co φ ∧ ∀ x y, SumsTo J a x y → SumsTo J' a' (φ x) (y ≫ f)

def Descent : Prop :=
  ∀ (k F : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] [Field F] [Algebra k F] (J : Finset F),
    IntermediateField.adjoin k (J : Set F) = ⊤ → Algebra.trdeg k F = 1 → ∃ S : Finset k,
    ∀ (K : Type) [Field K] [Algebra K k] [Algebra K F] [IsScalarTower K k F]
      (F₀ : IntermediateField K F), ↑S ⊆ Set.range (algebraMap K k) → F₀ = .adjoin K J →
      Algebra.IsPushout K k F₀ F ∧ Fn K F₀ ∧
      (∃ V : Pl K F₀, ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F₀ c) < 1) ∧
      ∀ g : k ≃ₐ[K] k, ∃ s : F ≃ₐ[K] F,
        (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) ∧ ∀ z ∈ F₀, s z = z

def CurveThroughOrigin : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (A : AbelianVariety K), 𝟙 A.X ≠ 1 →
    ∃ (F₀ : Type) (_ : Field F₀) (_ : Algebra K F₀) (β : Point A F₀), Fn K F₀ ∧
      (∃ V : Pl K F₀, ∀ x ∈ V.1, ∃ c : K, V.1.valuation (x - algebraMap K F₀ c) < 1) ∧
      β ∉ Set.range (mapPoint A (Algebra.ofId K F₀))

def TorsionOfJacobian : Prop :=
  ∀ (K k F : Type) [Field K] [Field k] [IsAlgClosed k] [Field F] [Algebra K k] [Algebra k F]
    [Algebra K F] [IsScalarTower K k F] (J : AbelianVariety K) (α : Point J F)
    (a : Pl k F → Point J k), Fn k F → IsJacobian J α a →
    ∃ e : To k F →+ Additive (Point J k), Function.Injective e ∧
      (∀ x y, SumsTo J a x y ↔ (e x).toMul = y) ∧ (∀ y, IsOfFinAddOrder y → y ∈ e.range) ∧
      ∀ (g : k ≃ₐ[K] k) (s : F ≃ₐ[K] F), (∀ c, s (algebraMap k F c) = algebraMap k F (g c)) →
        mapPoint J s.toAlgHom α = α → ∀ x x', Ph s.toRingEquiv.symm.toRingHom x x' ↔
          (e x').toMul = mapPoint J g.toAlgHom (e x).toMul

def FaltingsNearOne : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosure ℚ k] (X Y : Fam k) (l : ℕ) [Fact l.Prime]
    (w w' : ℕ) (b : (Fin w → ℚ_[l]) →+ X.T) (b' : (Fin w' → ℚ_[l]) →+ Y.T), Fam.Bs b → Fam.Bs b' →
    ∃ S₀ : Finset k, ∀ S : Finset k, S₀ ⊆ S →
    let U := {u : (X.T →+ X.T) × (Y.T →+ Y.T) |
      ∃ g : RingAut k, (∀ c ∈ S, g c = c) ∧ X.Ga g u.1 ∧ Y.Ga g u.2}
    let G := {M : Module.End ℚ_[l] (Fin w → ℚ_[l]) × Module.End ℚ_[l] (Fin w' → ℚ_[l]) |
      ∃ u ∈ U, Fam.On b b u.1 M.1 ∧ Fam.On b' b' u.2 M.2}
    (∀ W : Submodule ℚ_[l] _, (∀ M ∈ G, W.map M.1 ≤ W) →
      ∃ W', (∀ M ∈ G, W'.map M.1 ≤ W') ∧ IsCompl W W') ∧
    ∀ N, (∀ M ∈ G, N ∘ₗ M.1 = M.2 ∘ₗ N) → N ∈ Submodule.span ℚ_[l]
      {M | ∃ φ, Fam.Mx φ ∧ (∀ u ∈ U, φ.comp u.1 = u.2.comp φ) ∧ Fam.On b b' φ M}

structure CorrespondencesOn {k : Type} [Field k] (X Y : Fam k) : Prop where
  zero : Fam.Mx (0 : X.T →+ Y.T)
  add : ∀ φ ψ : X.T →+ Y.T, Fam.Mx φ → Fam.Mx ψ → Fam.Mx (φ + ψ)
  conj : ∀ g u u' (φ : X.T →+ Y.T), X.Ga g⁻¹ u → Y.Ga g u' → Fam.Mx φ → Fam.Mx (u'.comp (φ.comp u))

def Correspondences : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (X Y : Fam k), CorrespondencesOn X Y

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Jacobians
