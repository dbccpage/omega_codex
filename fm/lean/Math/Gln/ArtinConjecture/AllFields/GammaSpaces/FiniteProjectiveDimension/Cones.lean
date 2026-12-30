import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.Main
open CategoryTheory Limits Simplicial Opposite AlgebraicTopology MonoidalCategory
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

section
variable {R I : Type} [CommRing R] [SmallCategory I] {P Q T : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {f : P ⟶ Q} {g : Q ⟶ T}

theorem finPd_of_quasiIso (h : ∀ i, QuasiIso (f.app i)) : ConeFiniteProjDim f :=
  have := (isIso_complexToDerived_iff R I f).2 h; FiniteProjectiveDimension.derivedConeFiniteProjDim_of_isIso ((complexToDerived R I).map f)
theorem ConeFiniteProjDim.comp_iff_right (h : ConeFiniteProjDim f) : ConeFiniteProjDim (f ≫ g) ↔ ConeFiniteProjDim g :=
  by rw [finPd_iff_D, Functor.map_comp]; exact FiniteProjectiveDimension.comp_iff_right h
theorem ConeFiniteProjDim.comp_iff_left (h : ConeFiniteProjDim g) : ConeFiniteProjDim (f ≫ g) ↔ ConeFiniteProjDim f :=
  by rw [finPd_iff_D, Functor.map_comp]; exact FiniteProjectiveDimension.comp_iff_left h
end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {Γ S : Type} [Group Γ] [Finite S]

theorem ConeFiniteProjDim.res {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Injective u)
    {P Q : SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ} {f : P ⟶ Q} (h : ConeFiniteProjDim f) : ConeFiniteProjDim (Functor.whiskerLeft u.toFunctor f) :=
  FiniteProjectiveDimension.finPd_res u hu h

theorem finPd_of_subsingleton [Subsingleton Γ] {P Q : SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q)
    (h : ∃ d, ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n) : ConeFiniteProjDim f :=
  FiniteProjectiveDimension.finPd_of_subsingleton f h

theorem finPd_iff_trivial [Finite Γ] (hΓ : IsPGroup p Γ) {P Q : SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q) :
    ConeFiniteProjDim f ↔ (∃ d, ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n) ∧ ∃ d : ℤ, ∀ j ≤ d, Function.Bijective
      fun g : (complexToDerived k _).obj Q ⟶ (DerivedCategory.singleFunctor _ j).obj ((Functor.const _).obj (.of k k)) =>
        (complexToDerived k _).map f ≫ g :=
  FiniteProjectiveDimension.finPd_iff_trivial hΓ f

theorem finPd_of_cyc {X : Type} [Fintype X] {Λ : Type} [CommGroup Λ] {n : ℕ} (φ : Multiplicative (ZMod (p ^ n)) →* MulAut Λ)
    (t : X → Λ) (ht : Function.Bijective fun m : X → ℤ => ∏ x, t x ^ m x) (hφ : ∀ g x, ∃ y, φ g (t x) = t y)
    {P Q : SingleObj (Λ ⋊[φ] Multiplicative (ZMod (p ^ n))) ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q)
    (h : ConeFiniteProjDim (Functor.whiskerLeft (cyc (SemidirectProduct.inr (.ofAdd ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))))) f)) : ConeFiniteProjDim f :=
  FiniteProjectiveDimension.finPd_of_injDim _ (FiniteProjectiveDimension.injDim_of_cyc φ ht hφ) h

theorem coneFiniteProjDim_of_whiskerLeft_cyc {n : ℕ} {P Q : SingleObj (LayerGroup S (p ^ n)) ⥤ ChainComplex (ModuleCat.{0} k) ℕ} (f : P ⟶ Q)
    (h : ConeFiniteProjDim (Functor.whiskerLeft (cyc (SemidirectProduct.inr (.ofAdd ((p ^ (n - 1) : ℕ) : ZMod (p ^ n))))) f)) : ConeFiniteProjDim f :=
  let ⟨_, hr⟩ := FiniteProjectiveDimension.injDim_lat p S (p ^ n) n (.id _); FiniteProjectiveDimension.finPd_of_injDim (Γ := LayerGroup S (p ^ n)) (.inr _) (hr k) h

theorem exists_injBound (S : Type) [Finite S] (n : ℕ) : ∃ r : ℕ, ∀ (k : Type) [Field k] [CharP k p] (J : Type) [SmallCategory J],
    Nonempty (J ≌ Discrete Unit) ∨ Nonempty (J ≌ ℕ) →
    ∀ (P Q : J × SingleObj (Mid S (step p n)) ⥤ ChainComplex (ModuleCat.{0} k) ℕ) (f : P ⟶ Q),
      (∃ a, ∀ m, a < m → ∀ i, QuasiIsoAt (f.app i) m) →
      (∀ j, ConeFiniteProjDim (Functor.whiskerLeft (cyc (Mid.c S (step p n)) ⋙ Prod.sectR j _) f)) →
      ∀ (d : ℕ) (T : D k (J × SingleObj (Mid S (step p n)))), T.IsGE (-d) → (∀ i, ∀ m ≤ d + r, QuasiIsoAt (f.app i) m) →
        Function.Bijective fun g : T ⟶ (complexToDerived k _).obj P => g ≫ (complexToDerived k _).map f :=
  let ⟨r, hr⟩ := FiniteProjectiveDimension.injDim_lat p S (p ^ n) (n + 1) (cycMap (step p n))
  ⟨r + 2, fun k _ _ => FiniteProjectiveDimension.bijective_of_injDim (Mid.c S (step p n)) (FiniteProjectiveDimension.finite_zpowers_inr _ _) (hr k)⟩

end ArtinAllFields.GammaSpaceModel
