import Gln.ArtinConjecture.AllFields.GammaSpaces.ProjectiveDimension.Main
open CategoryTheory Limits Pretriangulated
noncomputable section
namespace ArtinAllFields.GammaSpaceModel

section
variable {A : Type 1} [Category.{0} A] [Abelian A]

theorem FiniteProjectiveDimension₂.exists_isCone {K L : ChainComplex A ℕ} (f : K ⟶ L) : ∃ N, FiniteProjectiveDimension₂.IsCone f N :=
  FiniteProjectiveDimension.exists_isCone f

variable [HasDerivedCategory.{1} A] {X Y Z X' Y' : DerivedCategory A} {φ : X ⟶ Y} {ψ : Y ⟶ Z}

theorem derivedConeFiniteProjDim_of_isIso (φ : X ⟶ Y) [IsIso φ] : DerivedConeFiniteProjDim φ :=
  FiniteProjectiveDimension.derivedConeFiniteProjDim_of_isIso φ
theorem DerivedConeFiniteProjDim.comp_iff_right (h : DerivedConeFiniteProjDim φ) : DerivedConeFiniteProjDim (φ ≫ ψ) ↔ DerivedConeFiniteProjDim ψ :=
  FiniteProjectiveDimension.comp_iff_right h
theorem DerivedConeFiniteProjDim.comp_iff_left (h : DerivedConeFiniteProjDim ψ) : DerivedConeFiniteProjDim (φ ≫ ψ) ↔ DerivedConeFiniteProjDim φ :=
  FiniteProjectiveDimension.comp_iff_left h
theorem derivedConeFiniteProjDim_congr {φ' : X' ⟶ Y'} (a : X ≅ X') (b : Y ≅ Y') (w : φ ≫ b.hom = a.hom ≫ φ') : DerivedConeFiniteProjDim φ ↔ DerivedConeFiniteProjDim φ' :=
  FiniteProjectiveDimension.derivedConeFiniteProjDim_congr a b w
theorem derivedConeFiniteProjDim_shift (φ : X ⟶ Y) (n : ℤ) : DerivedConeFiniteProjDim (φ⟦n⟧') ↔ DerivedConeFiniteProjDim φ :=
  FiniteProjectiveDimension.derivedConeFiniteProjDim_shift φ n

theorem derivedConeFiniteProjDim_iff_cone {T : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) :
    DerivedConeFiniteProjDim T.mor₁ ↔ ∃ d : ℤ, ∀ j ≤ d, ∀ M, ∀ g : T.obj₃ ⟶ (DerivedCategory.singleFunctor A j).obj M, g = 0 :=
  (FiniteProjectiveDimension.derivedConeFiniteProjDim_iff_orth hT).trans Filter.eventually_atBot

theorem derivedConeFiniteProjDim_triangle {T T' : Triangle (DerivedCategory A)} (hT : T ∈ distTriang _) (hT' : T' ∈ distTriang _) (u : T ⟶ T') :
    (DerivedConeFiniteProjDim u.hom₂ → DerivedConeFiniteProjDim u.hom₃ → DerivedConeFiniteProjDim u.hom₁) ∧ (DerivedConeFiniteProjDim u.hom₁ → DerivedConeFiniteProjDim u.hom₃ → DerivedConeFiniteProjDim u.hom₂) ∧
      (DerivedConeFiniteProjDim u.hom₁ → DerivedConeFiniteProjDim u.hom₂ → DerivedConeFiniteProjDim u.hom₃) :=
  FiniteProjectiveDimension.derivedConeFiniteProjDim_triangle hT hT' u

theorem FiniteProjectiveDimension₂.IsCone.derivedConeFiniteProjDim_iff {K L N : ChainComplex A ℕ} {f : K ⟶ L} (h : FiniteProjectiveDimension₂.IsCone f N) :
    DerivedConeFiniteProjDim (FiniteProjectiveDimension₂.der.map f) ↔ ∃ d, FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ N d :=
  FiniteProjectiveDimension.cone_derivedConeFiniteProjDim_iff h

theorem FiniteProjectiveDimension₂.extZero_congr {K L : ChainComplex A ℕ} (f : K ⟶ L) (h : QuasiIso f) (n : ℕ) (M : A) :
    FiniteProjectiveDimension₂.ExtZero K n M ↔ FiniteProjectiveDimension₂.ExtZero L n M :=
  FiniteProjectiveDimension.extZero_congr f h n M

theorem FiniteProjectiveDimension₂.exactAt_of_extZero {K : ChainComplex A ℕ} {n : ℕ} (h : ∀ M, FiniteProjectiveDimension₂.ExtZero K n M) : K.ExactAt n :=
  FiniteProjectiveDimension.exactAt_of_extZero h

theorem FiniteProjectiveDimension₂.extZero_iff {K : ChainComplex A ℕ} [∀ i, Projective (K.X i)] (n : ℕ) (M : A) :
    FiniteProjectiveDimension₂.ExtZero K (n + 1) M ↔ ∀ a : K.X (n + 1) ⟶ M, K.d (n + 2) (n + 1) ≫ a = 0 → ∃ b, K.d (n + 1) n ≫ b = a :=
  FiniteProjectiveDimension.extZero_iff n M

theorem FiniteProjectiveDimension₂.projective_cycles {K : ChainComplex A ℕ} [∀ i, Projective (K.X i)] {n : ℕ} (h : ∀ M, FiniteProjectiveDimension₂.ExtZero K (n + 1) M) :
    Projective (K.cycles (n + 1)) :=
  FiniteProjectiveDimension.projective_cycles h

theorem FiniteProjectiveDimension₂.projectiveDimensionLE_of_projective_opcycles {K : ChainComplex A ℕ} [∀ i, Projective (K.X i)] {d : ℕ} (h : ∀ n, d < n → K.ExactAt n)
    (h' : ∀ n, d ≤ n → Projective (K.opcycles n)) : FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ K d :=
  FiniteProjectiveDimension.projectiveDimension_le_of_projective_opcycles h h'
end

section
variable {R I : Type} [CommRing R] [SmallCategory I] {S T : ShortComplex (I ⥤ ChainComplex (ModuleCat.{0} R) ℕ)}

theorem FiniteProjectiveDimension₂.shortExact_pack (hS : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact) :
    ∃ w, (ShortComplex.mk ((pack R I _).map S.f) ((pack R I _).map S.g) w).ShortExact :=
  ⟨_, FiniteProjectiveDimension.shortExact_pack hS⟩

theorem finPd_iff_coker (hS : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact) :
    ConeFiniteProjDim S.f ↔ ∃ d, FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ ((pack R I _).obj S.X₃) d :=
  FiniteProjectiveDimension.cone_derivedConeFiniteProjDim_iff (FiniteProjectiveDimension₂.isCone_of_shortExact (FiniteProjectiveDimension.shortExact_pack hS))

theorem finPd_iff_ker (hS : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact) :
    ConeFiniteProjDim S.g ↔ ∃ d, FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ ((pack R I _).obj S.X₁) d :=
  FiniteProjectiveDimension.derivedConeFiniteProjDim_g_iff (FiniteProjectiveDimension.shortExact_pack hS)

theorem finPd_shortExact (hS : ∀ i, (S.map ((evaluation _ _).obj i)).ShortExact)
    (hT : ∀ i, (T.map ((evaluation _ _).obj i)).ShortExact) (u : S ⟶ T) :
    (ConeFiniteProjDim u.τ₂ → ConeFiniteProjDim u.τ₃ → ConeFiniteProjDim u.τ₁) ∧ (ConeFiniteProjDim u.τ₁ → ConeFiniteProjDim u.τ₃ → ConeFiniteProjDim u.τ₂) ∧ (ConeFiniteProjDim u.τ₁ → ConeFiniteProjDim u.τ₂ → ConeFiniteProjDim u.τ₃) :=
  FiniteProjectiveDimension.finPd_shortExact hS hT u

theorem ConeFiniteProjDim.quasiIsoAt {P Q : I ⥤ ChainComplex (ModuleCat.{0} R) ℕ} {f : P ⟶ Q} (h : ConeFiniteProjDim f) :
    ∃ d, ∀ n, d < n → ∀ i, QuasiIsoAt (f.app i) n :=
  FiniteProjectiveDimension.quasiIsoAt_of_finPd h
end

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] {Γ : Type} [Group Γ] {P Q : SingleObj Γ ⥤ ChainComplex (ModuleCat.{0} k) ℕ}

theorem finPd_res_iff {Δ : Type} [Group Δ] (u : Δ →* Γ) (hu : Function.Bijective u) (f : P ⟶ Q) :
    ConeFiniteProjDim (Functor.whiskerLeft u.toFunctor f) ↔ ConeFiniteProjDim f :=
  FiniteProjectiveDimension.finPd_res_iff u hu f

theorem FiniteProjectiveDimension₂.projectiveDimensionLE_of_trace [Fintype Γ] (θ : P.obj (.star _) ⟶ P.obj (.star _))
    (hθ : ∑ g : Γ, P.map (X := .star _) (Y := .star _) g⁻¹ ≫ θ ≫ P.map (X := .star _) (Y := .star _) g = 𝟙 _) {d : ℕ}
    (h : ∀ n, d < n → (P.obj (.star _)).ExactAt n) : FiniteProjectiveDimension₂.ProjectiveDimensionLE₂ ((pack k _ _).obj P) d :=
  FiniteProjectiveDimension.projectiveDimension_le_of_trace_eq_id θ hθ h

variable (p) in
theorem finPd_restrictScalars [Finite Γ] (hΓ : IsPGroup p Γ) {k₀ : Type} [Field k₀] (ι : k₀ →+* k) (f : P ⟶ Q) :
    ConeFiniteProjDim (Functor.whiskerRight f ((ModuleCat.restrictScalars ι).mapHomologicalComplex _)) ↔ ConeFiniteProjDim f :=
  FiniteProjectiveDimension.finPd_restrictScalars hΓ ι f

theorem finPd_iff_borel (g : Γ) (hg : orderOf g = p) (gen : ∀ x, x ∈ Subgroup.zpowers g) (f : P ⟶ Q) {d : ℕ}
    (h : ∀ n, d < n → QuasiIsoAt (f.app (.star _)) n) :
    ConeFiniteProjDim f ↔ FiniteProjectiveDimension₂.BorelHomologyInjective p (P.map (X := .star _) (Y := .star _) g) (Q.map (X := .star _) (Y := .star _) g) d (f.app _) ∧
      FiniteProjectiveDimension₂.BorelHomologySurjective p (P.map (X := .star _) (Y := .star _) g) (Q.map (X := .star _) (Y := .star _) g) (d + 1) (f.app _) :=
  FiniteProjectiveDimension.finPd_iff_borel g hg gen f h

end ArtinAllFields.GammaSpaceModel
