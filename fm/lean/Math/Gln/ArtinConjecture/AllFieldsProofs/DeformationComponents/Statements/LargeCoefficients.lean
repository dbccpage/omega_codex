import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
variable {p : ℕ} [Fact p.Prime]

abbrev IntegralPowerSeries₄ (E : PField p) : Type := PowerSeries (IntegerSubring₂ E)

def cX {E : PField p} (a : IntegerSubring₂ E) : IntegralPowerSeries₄ E := PowerSeries.C (R := IntegerSubring₂ E) a

def xX {E : PField p} : IntegralPowerSeries₄ E := PowerSeries.X (R := IntegerSubring₂ E)

section Coh
variable {𝒦 E : PField p}

def AtX (t : IntegerSubring₂ E) (f : IntegralPowerSeries₄ E) (v : IntegerSubring₂ E) : Prop := f - cX v ∈ Ideal.span {xX - cX t}

def piR (ϖ : IntegerSubring₂ E) : Ideal (IntegralPowerSeries₄ E) := Ideal.span {cX ϖ} * Ideal.span {cX ϖ, xX}

def IsPowerSeriesOneCocycle (ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ) (γ : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E) : Prop :=
  IsCont (IntegralPowerSeries₄ E) γ ∧ ∀ g h, γ (g * h) = (ψ g : IntegralPowerSeries₄ E) * γ h + γ g

def IsIntegralOneCocycle (ψ₀ : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ) (γ : 𝒦.fixingSubgroup → IntegerSubring₂ E) : Prop :=
  IsCont (IntegerSubring₂ E) γ ∧ ∀ g h, γ (g * h) = (ψ₀ g : IntegerSubring₂ E) * γ h + γ g

def IsPowerSeriesTwoCocycle (ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ) (σ : 𝒦.fixingSubgroup → 𝒦.fixingSubgroup → IntegralPowerSeries₄ E) : Prop :=
  IsCont (IntegralPowerSeries₄ E) (fun q : 𝒦.fixingSubgroup × 𝒦.fixingSubgroup => σ q.1 q.2) ∧
    ∀ g h k, (ψ g : IntegralPowerSeries₄ E) * σ h k - σ (g * h) k + σ g (h * k) - σ g h = 0

def Kills2 (ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ) (a : IntegralPowerSeries₄ E) (c : IntegerSubring₂ E) : Prop :=
  ∀ σ : 𝒦.fixingSubgroup → 𝒦.fixingSubgroup → IntegralPowerSeries₄ E, IsPowerSeriesTwoCocycle ψ σ → (∀ g h, σ g h ∈ Ideal.span {a}) →
    ∃ τ : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E, IsCont (IntegralPowerSeries₄ E) τ ∧ (∀ g, τ g ∈ Ideal.span {a}) ∧
      ∀ g h, cX c * σ g h = (ψ g : IntegralPowerSeries₄ E) * τ h - τ (g * h) + τ g

def Interp (ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ) (ϖ : IntegerSubring₂ E) : Prop :=
  ∀ ψ₀ ψ₁ : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ, (∀ g, AtX 0 (ψ g : IntegralPowerSeries₄ E) (ψ₀ g : IntegerSubring₂ E)) → (∀ g, AtX ϖ (ψ g : IntegralPowerSeries₄ E) (ψ₁ g : IntegerSubring₂ E)) →
    ∀ γ₀ γ₁ : 𝒦.fixingSubgroup → IntegerSubring₂ E, IsIntegralOneCocycle ψ₀ γ₀ → IsIntegralOneCocycle ψ₁ γ₁ →
      ∃ (k : ℕ) (Γ : 𝒦.fixingSubgroup → IntegralPowerSeries₄ E), IsPowerSeriesOneCocycle ψ Γ ∧ ∀ g, AtX 0 (Γ g) (ϖ ^ k * γ₀ g) ∧ AtX ϖ (Γ g) (ϖ ^ k * γ₁ g)
end Coh

structure TriangularIntegralData (C : Const p) (𝒦 : PField p) (Vinf : PadicHodge.LRep p C.N) {I : Type} (V₀ : MatrixFunctionTuple C 𝒦 I)
    (z₀ : I → Fin C.N → PadicAlgCl p) {E : PField p} (ϖ : IntegerSubring₂ E) where
  e : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ
  he : ∀ s, ((e s : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1)
  vi : 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegerSubring₂ E)
  hvi : ∀ s i j, ((vi s i j : IntegerSubring₂ E) : PadicAlgCl p) = (Vinf s.1).val i j
  v0 : I → 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegerSubring₂ E)
  hv0 : ∀ u s i j, ((v0 u s i j : IntegerSubring₂ E) : PadicAlgCl p) = V₀ u s i j
  zi : Fin C.N → IntegerSubring₂ E
  hzi : ∀ i, ((zi i : IntegerSubring₂ E) : PadicAlgCl p) = basePointMarks C 𝒦 i
  z0 : I → Fin C.N → IntegerSubring₂ E
  hz0 : ∀ u i, ((z0 u i : IntegerSubring₂ E) : PadicAlgCl p) = z₀ u i
  d : I → Fin C.N → IntegerSubring₂ E
  hd : ∀ u i, ϖ * d u i = z0 u i - zi i
  rep_map_mul : ∀ g h, vi (g * h) = vi g * vi h
  mul0 : ∀ u g h, v0 u (g * h) = v0 u g * v0 u h
  conti : IsCont (IntegerSubring₂ E) vi
  cont0 : ∀ u, IsCont (IntegerSubring₂ E) (v0 u)
  rep_upperTriangular : ∀ s i j, j < i → vi s i j = 0
  tri0 : ∀ u s i j, j < i → v0 u s i j = 0
  rep_diag_eq : ∀ s i, (HasDeg s.1 0 → vi s i i = ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) ∧
    (HasDeg s.1 (resDeg 𝒦) → vi s i i = ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) * zi i)
  deg0 : ∀ u s i, (HasDeg s.1 0 → v0 u s i i = ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) ∧
    (HasDeg s.1 (resDeg 𝒦) → v0 u s i i = ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) * z0 u i)
  mi : ∀ s i j, (vi s - 1) i j ∈ Ideal.span {ϖ ^ 3}
  m0 : ∀ u s i j, (v0 u s - 1) i j ∈ Ideal.span {ϖ ^ 3}
  mzi : ∀ i, zi i - 1 ∈ Ideal.span {ϖ ^ 3}
  mz0 : ∀ u i, z0 u i - 1 ∈ Ideal.span {ϖ ^ 3}

def interpolatedMarks {C : Const p} {𝒦 : PField p} {Vinf : PadicHodge.LRep p C.N} {I : Type} {V₀ : MatrixFunctionTuple C 𝒦 I}
    {z₀ : I → Fin C.N → PadicAlgCl p} {E : PField p} {ϖ : IntegerSubring₂ E} (D : TriangularIntegralData C 𝒦 Vinf V₀ z₀ ϖ) (u : I) (i : Fin C.N) :
    IntegralPowerSeries₄ E :=
  cX (D.zi i) + cX (D.d u i) * xX

structure TriangularPowerSeriesRep (C : Const p) (𝒦 : PField p) {E : PField p} (ϖ : IntegerSubring₂ E) (ψ : Fin C.N → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ)
    (vi v0 : 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegerSubring₂ E)) (k : ℕ) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegralPowerSeries₄ E)) : Prop where
  mul : ∀ g h, ρ (g * h) = ρ g * ρ h
  cont : IsCont (IntegralPowerSeries₄ E) ρ
  tri : ∀ g i j, j < i → ρ g i j = 0
  diag : ∀ g i, ρ g i i = (ψ i g : IntegralPowerSeries₄ E)
  at0 : ∀ g i j, i ≤ j → AtX 0 (ρ g i j) (ϖ ^ (k * (j.val - i.val)) * vi g i j)
  atϖ : ∀ g i j, i ≤ j → AtX ϖ (ρ g i j) (ϖ ^ (k * (j.val - i.val)) * v0 g i j)

def ST.l8field : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (Vinf : PadicHodge.LRep p C.N)
    (hV : BaseRep C 𝒦 0 Vinf) (htri : ∀ s ∈ 𝒦.fixingSubgroup, ∀ i j, j < i → (Vinf s).val i j = 0)
    (hdiag : ∀ (s : 𝒦.fixingSubgroup) (i : Fin C.N), (HasDeg s.1 0 → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i) ∧
      (HasDeg s.1 (resDeg 𝒦) → (Vinf s.1).val i i = toQ (epsL s.1) ^ C.h i * basePointMarks C 𝒦 i))
    (I : Type) [Finite I] (V₀ : MatrixFunctionTuple C 𝒦 I) (hV₀ : ∀ u, IsOrd C (V₀ u)) (z₀ : I → Fin C.N → PadicAlgCl p)
    (hz₀ : MarksOf C V₀ z₀),
    ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ ∀ E ≥ E₁, ∀ (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
      Nonempty (TriangularIntegralData C 𝒦 Vinf V₀ z₀ ϖ)

def ST.l8chars : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (Vinf : PadicHodge.LRep p C.N)
    (I : Type) [Finite I] (V₀ : MatrixFunctionTuple C 𝒦 I) (z₀ : I → Fin C.N → PadicAlgCl p) (E : PField p) [FiniteDimensional ℚ_[p] E]
    (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (D : TriangularIntegralData C 𝒦 Vinf V₀ z₀ ϖ),
    ∃ ψ : I → Fin C.N → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ, ∀ u,
      (∀ i, IsCont (IntegralPowerSeries₄ E) fun s => (ψ u i s : IntegralPowerSeries₄ E)) ∧ (∀ i s, (ψ u i s : IntegralPowerSeries₄ E) - 1 ∈ piR ϖ) ∧
      (∀ i s, HasDeg s.1 0 → (ψ u i s : IntegralPowerSeries₄ E) = cX ((D.e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) ∧
      (∀ i s, HasDeg s.1 (resDeg 𝒦) → (ψ u i s : IntegralPowerSeries₄ E) = cX ((D.e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) * interpolatedMarks D u i) ∧
      (∀ i s, AtX 0 (ψ u i s : IntegralPowerSeries₄ E) (D.vi s i i) ∧ AtX ϖ (ψ u i s : IntegralPowerSeries₄ E) (D.v0 u s i i)) ∧
      ∀ i j, i < j → IsCont (IntegralPowerSeries₄ E) (fun s => ((ψ u i / ψ u j) s : IntegralPowerSeries₄ E)) ∧
        ∃ (g : 𝒦.fixingSubgroup) (c : IntegerSubring₂ E), c ≠ 0 ∧ ((ψ u i / ψ u j) g : IntegralPowerSeries₄ E) = cX ((D.e g : IntegerSubring₂ E) * (1 + c))

def ST.secondCohomologyAnnihilation : Prop := ∀ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) [FiniteDimensional ℚ_[p] E]
    (e : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ), (∀ s, ((e s : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1)) →
    ∀ ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ, IsCont (IntegralPowerSeries₄ E) (fun s => (ψ s : IntegralPowerSeries₄ E)) →
    ∀ (g : 𝒦.fixingSubgroup) (c : IntegerSubring₂ E), c ≠ 0 → (ψ g : IntegralPowerSeries₄ E) = cX ((e g : IntegerSubring₂ E) * (1 + c)) →
    ∀ a : IntegralPowerSeries₄ E, Kills2 ψ a c

def ST.l8interp : Prop := ∀ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) [FiniteDimensional ℚ_[p] E]
    (ϖ : IntegerSubring₂ E), IsUniformiserCubeDvd ϖ → ∀ ψ : 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ, IsCont (IntegralPowerSeries₄ E) (fun s => (ψ s : IntegralPowerSeries₄ E)) →
    ∀ c : IntegerSubring₂ E, c ≠ 0 → Kills2 ψ (xX * (xX - cX ϖ)) c → Interp ψ ϖ

def ST.l8fill : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p)
    [FiniteDimensional ℚ_[p] E] (ϖ : IntegerSubring₂ E), IsUniformiserCubeDvd ϖ → ∀ (ψ : Fin C.N → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ)
    (vi v0 : 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegerSubring₂ E)),
    (∀ i, IsCont (IntegralPowerSeries₄ E) fun s => (ψ i s : IntegralPowerSeries₄ E)) →
    (∀ i j, i < j → ∃ c : IntegerSubring₂ E, c ≠ 0 ∧ Kills2 (ψ i / ψ j) 1 c ∧ Interp (ψ i / ψ j) ϖ) →
    (∀ g h, vi (g * h) = vi g * vi h) → (∀ g h, v0 (g * h) = v0 g * v0 h) → IsCont (IntegerSubring₂ E) vi → IsCont (IntegerSubring₂ E) v0 →
    (∀ g i j, j < i → vi g i j = 0) → (∀ g i j, j < i → v0 g i j = 0) →
    (∀ g i, AtX 0 (ψ i g : IntegralPowerSeries₄ E) (vi g i i)) → (∀ g i, AtX ϖ (ψ i g : IntegralPowerSeries₄ E) (v0 g i i)) →
    ∃ (k : ℕ) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegralPowerSeries₄ E)), TriangularPowerSeriesRep C 𝒦 ϖ ψ vi v0 k ρ

def ST.l8grade : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (Vinf : PadicHodge.LRep p C.N)
    (I : Type) [Finite I] (V₀ : MatrixFunctionTuple C 𝒦 I) (z₀ : I → Fin C.N → PadicAlgCl p) (E : PField p) [FiniteDimensional ℚ_[p] E]
    (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (D : TriangularIntegralData C 𝒦 Vinf V₀ z₀ ϖ) (ψ : I → Fin C.N → 𝒦.fixingSubgroup →* (IntegralPowerSeries₄ E)ˣ)
    (k : I → ℕ) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) (IntegralPowerSeries₄ E)),
    (∀ u i, IsCont (IntegralPowerSeries₄ E) fun s => (ψ u i s : IntegralPowerSeries₄ E)) → (∀ u i s, (ψ u i s : IntegralPowerSeries₄ E) - 1 ∈ piR ϖ) →
    (∀ u, TriangularPowerSeriesRep C 𝒦 ϖ (ψ u) D.vi (D.v0 u) (k u) (ρ u)) →
    ∃ (A : Dom E) (ι : IntegralPowerSeries₄ E →+* A) (ρA : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A),
      (∀ a : IntegerSubring₂ E, ι (cX a) = algebraMap (IntegerSubring₂ E) A a) ∧ (∀ u, IsLift (ρA u)) ∧
      (∀ u s i, ρA u s i i = ι (ψ u i s)) ∧ (∀ u s i j, j < i → ρA u s i j = 0) ∧
      (∀ u s i j, (ρA u s - 1) i j ∈ piM ϖ A) ∧ (∀ u i, ι (interpolatedMarks D u i) - 1 ∈ piM ϖ A) ∧
      (∃ a₀ : A.Pt, a₀.f (ι xX) = 0 ∧ ∀ u s, pt (ρA u) a₀ s = (Vinf s.1).val) ∧
      ∃ a₁ : A.Pt, a₁.f (ι xX) = (ϖ : PadicAlgCl p) ∧ ∀ u s, pt (ρA u) a₁ s = V₀ u s

def ST.l8crys : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (E : PField p)
    (A : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) A) (δ : Fin C.N → 𝒦.fixingSubgroup →* Aˣ)
    (e : 𝒦.fixingSubgroup →* (IntegerSubring₂ E)ˣ) (z : Fin C.N → A),
    (∀ s, ((e s : IntegerSubring₂ E) : PadicAlgCl p) = toQ (epsL s.1)) → IsLift ρ →
    (∀ s i, ρ s i i = (δ i s : A)) → (∀ s i j, j < i → ρ s i j = 0) →
    (∀ s i, HasDeg s.1 0 → (δ i s : A) = algebraMap (IntegerSubring₂ E) A ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E)) →
    (∀ s i, HasDeg s.1 (resDeg 𝒦) → (δ i s : A) = algebraMap (IntegerSubring₂ E) A ((e s ^ C.h i : (IntegerSubring₂ E)ˣ) : IntegerSubring₂ E) * z i) →
    ∀ a : A.Pt, IsCrys 𝒦 (hodge C 0) (toL (pt ρ a)) ∧ Roots 𝒦 (pt ρ a) (psiRoots C 𝒦 0 fun i => a.f (z i))

def ST.l8image : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] (E : PField p)
    (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (A : Dom E) (w : A) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) A)
    (z : I → Fin C.N → A), (∀ u, IsLift (ρ u)) → w ∈ piM ϖ A → (∀ u i, z u i - 1 ∈ piM ϖ A) →
    (∀ u s i j, (ρ u s - 1) i j ∈ piM ϖ A) →
    ∃ (Z : Dom E) (ι : Z →+* A) (wZ : Z) (ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (zZ : I → Fin C.N → Z),
      Function.Injective ι ∧ ι wZ = w ∧ (∀ u s, (ρZ u s).map ι = ρ u s) ∧ (∀ u i, ι (zZ u i) = z u i) ∧
      DilationQuotientFamily C 𝒦 ϖ Z wZ ρZ zZ ∧ (∀ a : A.Pt, ∃ b : Z.Pt, b.f = a.f.comp ι) ∧
      ∀ P : Z.Pt → Prop, (∀ (a : A.Pt) (b : Z.Pt), b.f = a.f.comp ι → P b) → Z.Dense P

end ArtinAllFieldsProofs.CrystallinePath
