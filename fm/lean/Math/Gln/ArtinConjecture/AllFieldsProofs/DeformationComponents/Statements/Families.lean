import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Families.Statements
import Gln.ArtinConjecture.AllFieldsProofs.DeformationComponents.Statements.Component
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
noncomputable section
namespace ArtinAllFieldsProofs.CrystallinePath
open ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime]

def IsEpsUnr (C : Const p) {𝒦 E : PField p} {B : Dom E} (i : Fin C.N) (c : B) (δ : 𝒦.fixingSubgroup →* B) : Prop :=
  IsCont B δ ∧ (∀ (b : B.Pt) (s : 𝒦.fixingSubgroup), HasDeg s.1 0 → b.f (δ s) = toQ (epsL s.1) ^ C.h i) ∧
    ∀ (b : B.Pt) (s : 𝒦.fixingSubgroup), HasDeg s.1 (resDeg 𝒦) → b.f (δ s) = toQ (epsL s.1) ^ C.h i * b.f c

def ST.dilationQuotientIsFamily : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] {I : Type} (E : PField p) (ϖ : IntegerSubring₂ E)
    (B : Dom E) (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B),
    DilationQuotientFamily C 𝒦 ϖ B w ρ z → IsFam C w ρ (fun u i b => b.f (z u i))

def ST.existsCyclotomicUnramifiedChar : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) (B : Dom E) (c : B),
    c - 1 ∈ IsLocalRing.maximalIdeal B → ∀ i : Fin C.N, ∃ δ : 𝒦.fixingSubgroup →* B, IsEpsUnr C i c δ

def ST.existsProPCharPower : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (E : PField p)
    (hE : UnramifiedQuadraticBase C ≤ E) (B : Dom E) (w : B), w ∈ IsLocalRing.maximalIdeal B → ∃ X : 𝒦.fixingSubgroup → B, IsPow C w X

def ST.ordinaryPointDiagonalChar : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (E : PField p) (B : Dom E) (c : B)
    (i : Fin C.N) (δ : 𝒦.fixingSubgroup →* B), IsEpsUnr C i c δ →
    ∀ (b₀ : B.Pt) (V : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)), IsOrd C V →
    (∀ s : 𝒦.fixingSubgroup, HasDeg s.1 (resDeg 𝒦) → V s i i = toQ (epsL s.1) ^ C.h i * b₀.f c) →
    ∀ s, b₀.f (δ s) = V s i i

def ST.detAtCrystallinePoints : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) {I : Type} [Finite I]
    (E : PField p) (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (B : Dom E) (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B)
    (z : I → Fin C.N → B), DilationQuotientFamily C 𝒦 ϖ B w ρ z →
    ∀ δ : I → Fin C.N → 𝒦.fixingSubgroup →* B, (∀ u i, IsEpsUnr C i (z u i) (δ u i)) →
    ∀ X : 𝒦.fixingSubgroup → B, IsPow C w X →
    ∀ b : B.Pt, CrysPt w ρ z b → ∀ u s, b.f (ρ u s).det = b.f (X s * ∏ i, δ u i s)

open Classical in
def trTw {𝒦 : PField p} {n : ℕ} {A : Type} [CommRing A] (ρ : 𝒦.fixingSubgroup → Mat n A) (δ : 𝒦.fixingSubgroup →* A) :
    PadicHodge.Γ p → Matrix (Fin (n + 1)) (Fin (n + 1)) A := fun g =>
  if h : g ∈ 𝒦.fixingSubgroup then δ ⟨g, h⟩ • (ρ ⟨g, h⟩⁻¹).transpose else 1

def IsEpsUnrQ (C : Const p) {𝒦 : PField p} {R : Type} [CommRing R] (j : R →+* PadicAlgCl p) (i : Fin C.N)
    (c : PadicAlgCl p) (δ : 𝒦.fixingSubgroup →* R) : Prop :=
  Continuous (fun s => j (δ s)) ∧ (∀ s : 𝒦.fixingSubgroup, HasDeg s.1 0 → j (δ s) = toQ (epsL s.1) ^ C.h i) ∧
    ∀ s : 𝒦.fixingSubgroup, HasDeg s.1 (resDeg 𝒦) → j (δ s) = toQ (epsL s.1) ^ C.h i * c

def ST.atCrystallinePoint : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (E' : PadicHodge.PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E'], (∀ a : PadicAlgCl p, (∀ s ∈ 𝒦.fixingSubgroup, s a = a) → ∀ γ : PadicAbsoluteGaloisGroup₂ p, γ a ∈ E') →
    ∀ w' : ℕ, (p ^ 2 - 1) ∣ w' → (w' = 0 ∨ 2 * (C.h 0 - C.h (Fin.last _)) < w') →
    ∀ (V : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicHodge.OE E')) (c : Fin C.N → PadicAlgCl p), (∀ i, ‖c i‖ = 1) →
      IsLiftQ (fun s => (V s).map (PadicHodge.OE E').val) → IsCrys 𝒦 (hodge C w') (toL fun s => (V s).map (PadicHodge.OE E').val) →
      Roots 𝒦 (fun s => (V s).map (PadicHodge.OE E').val) (psiRoots C 𝒦 w' c) →
    ∀ i : Fin C.N, i ≠ Fin.last _ → ∀ δ : 𝒦.fixingSubgroup →* PadicHodge.OE E', IsEpsUnrQ C (PadicHodge.OE E').val.toRingHom i (c i) δ →
      PeriodModule.HasPer 𝒦.fixingSubgroup (trTw V δ) (AlgHom.id ℤ_[p] (PadicHodge.OE E')) (C.h 0 - C.h (Fin.last _)).toNat fun _ => 0

def ST.ordinaryPointPeriodLine : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) (E' : PadicHodge.PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E'], (∀ a : PadicAlgCl p, (∀ s ∈ 𝒦.fixingSubgroup, s a = a) → ∀ γ : PadicAbsoluteGaloisGroup₂ p, γ a ∈ E') →
    ∀ V : 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicHodge.OE E'), IsOrd C (fun s => (V s).map (PadicHodge.OE E').val) →
    ∀ (i : Fin C.N) (δ : 𝒦.fixingSubgroup →* PadicHodge.OE E'), (∀ s, δ s = V s i i) →
    ∀ (g : ℕ) (x x' : Fin C.N → PadicHodge.BmaxPlusWithCoefficients p (PadicHodge.OE E')),
      PeriodModule.Per 𝒦.fixingSubgroup (trTw V δ) (AlgHom.id ℤ_[p] (PadicHodge.OE E')) g (fun _ => 0) x →
      PeriodModule.Per 𝒦.fixingSubgroup (trTw V δ) (AlgHom.id ℤ_[p] (PadicHodge.OE E')) g (fun _ => 0) x' →
      ∃ a b : PadicHodge.OE E', (a ≠ 0 ∨ b ≠ 0) ∧ (fun l => BreuilKisin.aB _ a * x l) = fun l => BreuilKisin.aB _ b * x' l

def ST.tb_pass : Prop := p ≠ 2 → ∀ (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (A : Type) [CommRing A] [Algebra ℤ_[p] A],
    BreuilKisin.FF p A → ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (V : PadicHodge.Γ p → Matrix ι ι A) (E : PadicHodge.PadicCoeffField p)
    [FiniteDimensional ℚ_[p] E] (o : PadicHodge.OE E →ₐ[ℤ_[p]] A) (g : ℕ) (x : ι → PadicHodge.BmaxPlusWithCoefficients p A),
    PeriodModule.Per 𝒦.fixingSubgroup V o g (fun _ => 0) x →
    ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra ℂ_[p] S] [Module.Finite ℂ_[p] S] (j : A →+* S),
      (∀ a : PadicHodge.OE E, j (o a) = algebraMap ℂ_[p] S (algebraMap (PadicAlgCl p) ℂ_[p] a)) →
    ∀ (E' : PadicHodge.PadicCoeffField p) [FiniteDimensional ℚ_[p] E'] (π : A →ₐ[ℤ_[p]] PadicHodge.OE E') (r : S →ₐ[ℂ_[p]] ℂ_[p]),
      (∀ a, r (j a) = algebraMap (PadicAlgCl p) ℂ_[p] (π a)) → PeriodModule.baseChangePeriodVector π x ≠ 0 →
      LocalAtP.HasPeriod ℂ_[p] fun s : 𝒦.fixingSubgroup => (V s.1).map j

def ST.finiteLocalPointFactorization : Prop := ∀ (E : PField p) (B : Dom E) (b₀ : B.Pt) (S : Type) [CommRing S] [IsLocalRing S]
    [Algebra ℂ_[p] S] [Module.Finite ℂ_[p] S] (f : B →+* S),
    (∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap ℂ_[p] S a.1) →
    (∀ a, IsNilpotent (f a - algebraMap ℂ_[p] S (b₀.f a))) →
    ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A) (y : B →+* A) (j : A →+* S) (E' : PadicHodge.PadicCoeffField p)
      (_ : FiniteDimensional ℚ_[p] E') (π : A →ₐ[ℤ_[p]] PadicHodge.OE E') (r : S →ₐ[ℂ_[p]] ℂ_[p]),
      BreuilKisin.FF p A ∧ Function.Injective j ∧ j.comp y = f ∧ Function.Surjective y ∧
      (∀ n : ℤ_[p], j (algebraMap ℤ_[p] A n) = algebraMap ℂ_[p] S (algebraMap ℤ_[p] ℂ_[p] n)) ∧
      (∀ a, ((π (y a) : PadicHodge.OE E') : PadicAlgCl p) = b₀.f a) ∧ (∀ c, π c = 0 → IsNilpotent c) ∧
      ∀ a, r (j a) = algebraMap (PadicAlgCl p) ℂ_[p] (π a)

def ST.periodEquationsVanish : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (h𝒦 : Big C 𝒦) {I : Type}
    [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E) (hϖ : IsLargeCoefficientField C 𝒦 ϖ) (B : Dom E) (w : B)
    (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B), DilationQuotientFamily C 𝒦 ϖ B w ρ z →
    ∀ δ : I → Fin C.N → 𝒦.fixingSubgroup →* B, (∀ u i, IsEpsUnr C i (z u i) (δ u i)) →
    ∀ (u : I) (i : Fin C.N), i ≠ Fin.last _ → ∃ T : Set B,
      (∀ b : B.Pt, CrysPt w ρ z b → ∀ t ∈ T, b.f t = 0) ∧
      ∀ b₀ : B.Pt, IsOrd C (pt (ρ u) b₀) → (∀ s, b₀.f (δ u i s) = pt (ρ u) b₀ s i i) → (∀ t ∈ T, b₀.f t = 0) →
      ∀ (S : Type) [CommRing S] [IsLocalRing S] [Algebra ℂ_[p] S] [Module.Finite ℂ_[p] S] (f : B →+* S),
        (∀ a : IntegerSubring₂ E, f (algebraMap _ B a) = algebraMap ℂ_[p] S a.1) →
        (∀ a, IsNilpotent (f a - algebraMap ℂ_[p] S (b₀.f a))) → (∀ t ∈ T, f t = 0) →
        LocalAtP.HasPeriod ℂ_[p] fun s => (δ u i s • (ρ u s⁻¹).transpose).map f


theorem piM_le_maximalIdeal {E : PField p} (ϖ : IntegerSubring₂ E) (B : Dom E) : piM ϖ B ≤ IsLocalRing.maximalIdeal B := by
  unfold piM
  exact Ideal.mul_le_right (I := Ideal.span {algebraMap (IntegerSubring₂ E) B ϖ}) (J := IsLocalRing.maximalIdeal B)

theorem three_b_of (hfam : ST.dilationQuotientIsFamily (p := p)) (hdel : ST.existsCyclotomicUnramifiedChar (p := p)) (hpow : ST.existsProPCharPower (p := p))
    (hdiag : ST.ordinaryPointDiagonalChar (p := p)) (hdet : ST.detAtCrystallinePoints (p := p)) (hper : ST.periodEquationsVanish (p := p)) :
    ST.three_b (p := p) := by
  intro C 𝒦 _ h𝒦 I _ V₀ hV₀ z₀ hz₀ E ϖ hϖ Z w ρ z hZ hc ht
  obtain ⟨b₀, hb₀w, hb₀ρ, hb₀z⟩ := ht
  have hρ₀ : ∀ u s, (ρ u s).map b₀.f = V₀ u s := fun u s => congrFun (congrFun hb₀ρ u) s
  choose δ hδ using fun u i => hdel C 𝒦 E Z (z u i) (piM_le_maximalIdeal ϖ Z (hZ.hz u i)) i
  obtain ⟨X, hX⟩ := hpow C 𝒦 h𝒦 E hϖ.2.1 Z w (piM_le_maximalIdeal ϖ Z hZ.hw)
  have hdg : ∀ u i s, b₀.f (δ u i s) = b₀.f (ρ u s i i) := fun u i s => by
    rw [hdiag C 𝒦 E Z (z u i) i (δ u i) (hδ u i) b₀ (V₀ u) (hV₀ u)
      (fun s hs => by rw [hb₀z u i]; exact hz₀ u i s hs) s, ← hρ₀ u s]
    rfl
  refine ⟨hfam C 𝒦 E ϖ Z w ρ z hZ, b₀, hb₀w, hρ₀, fun u => ?_⟩
  refine ⟨δ u, X, hX, fun i => (hδ u i).1, hdg u, fun i b' s hs => (hδ u i).2.2 b' s hs, fun s => ?_, ?_⟩
  · exact sub_eq_zero.1 (hc _ fun b hb => by
      rw [map_sub, hdet C 𝒦 h𝒦 E ϖ hϖ Z w ρ z hZ δ hδ X hX b hb u s, sub_self])
  · intro S _ _ _ _ f hf1 hf2 i hi
    obtain ⟨T, hT1, hT2⟩ := hper C 𝒦 h𝒦 E ϖ hϖ Z w ρ z hZ δ hδ u i hi
    have hT0 : ∀ t ∈ T, t = 0 := fun t ht => hc t fun b hb => hT1 b hb t ht
    have hord : IsOrd C (pt (ρ u) b₀) := by
      rw [show pt (ρ u) b₀ = V₀ u from funext (hρ₀ u)]; exact hV₀ u
    exact hT2 b₀ hord (fun s => hdg u i s) (fun t ht => by rw [hT0 t ht, map_zero]) S f hf1 hf2
      (fun t ht => by rw [hT0 t ht, map_zero])

def rootMarks (C : Const p) (𝒦 : PField p) (w₁ k : ℕ) {E : PField p} {N : Dom E} (γ : Fin C.N → N) (i : Fin C.N)
    (n : N.Pt) : PadicAlgCl p :=
  if h : i.val + 1 < C.N then
    n.f (γ ⟨i.val + 1, h⟩) * (p : PadicAlgCl p) ^ (-(k : ℤ)) * (p : PadicAlgCl p) ^ ((resDeg 𝒦 : ℤ) * C.h i)
  else n.f (γ 0) * (p : PadicAlgCl p) ^ (-(k : ℤ)) *
    (p : PadicAlgCl p) ^ ((resDeg 𝒦 : ℤ) * (C.h (Fin.last _) + ((w₁ / 2 : ℕ) : ℤ)))

theorem pt_map {𝒦 E E' : PField p} {n : ℕ} {B : Dom E} {B' : Dom E'} (ρ : 𝒦.fixingSubgroup → Mat n B) (g : B →+* B')
    (b' : B'.Pt) (b : B.Pt) (h : b'.f.comp g = b.f) : pt (fun s => (ρ s).map g) b' = pt ρ b := by
  funext s
  ext i j
  simp only [pt, Matrix.map_apply, ← h, RingHom.comp_apply]

def ST.existsCoefficientFieldForPoints : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (V : PadicHodge.LRep p C.N) (E₀ : PField p),
    FiniteDimensional ℚ_[p] E₀ → ∃ E₁ : PField p, FiniteDimensional ℚ_[p] E₁ ∧ E₀ ≤ E₁ ∧
      ((∃ (E : PField p) (X : Dom E) (ρ : 𝒦.fixingSubgroup → Mat (2 * C.b) X) (x : X.Pt), IsLift ρ ∧
        pt ρ x = fun s => (V s.1).val) → ∀ (s : 𝒦.fixingSubgroup) (i j : Fin C.N), (V s.1).val i j ∈ E₁)

def ST.frobeniusRootAlgebra : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₁ : ℕ) (E : PField p) (X : Dom E)
    (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w₁) X ρX → ContainsCompanionCrystallineReps C 𝒦 w₁ ρX →
    ∀ (P : Polynomial X) (k : ℕ), FrobPoly C 𝒦 ρX P k → (∀ i < C.N, P.coeff i ∈ Ideal.span {(p : X)}) →
    (∀ E' ≥ E, ∀ (X' : Dom E') (ρ' : 𝒦.fixingSubgroup → Mat (2 * C.b) X') (P' : Polynomial X') (k' : ℕ),
      IsComp 𝒦 (hodge C w₁) X' ρ' → ContainsCompanionCrystallineReps C 𝒦 w₁ ρ' → FrobPoly C 𝒦 ρ' P' k' → IsDomain (Polynomial X' ⧸ Ideal.span {P'})) →
    ∃ (Z : Dom E) (ι : X →+* Z) (θ : Z), IsMap ι ∧ Function.Injective ι ∧ ι.Finite ∧ P.eval₂ ι θ = 0 ∧ GeomIrr Z ∧
      (∀ (x : X.Pt) (β : Fin C.N → PadicAlgCl p), Roots 𝒦 (pt ρX x) β →
        P.map x.f = ∏ i, (Polynomial.X - Polynomial.C ((p : PadicAlgCl p) ^ k * β i))) ∧
      ∀ (x : X.Pt) (β : Fin C.N → PadicAlgCl p), Roots 𝒦 (pt ρX x) β → ∀ i,
        ∃ z : Z.Pt, z.f.comp ι = x.f ∧ z.f θ = (p : PadicAlgCl p) ^ k * β i

def ST.splittingComponentThroughPoint : Prop := ∀ (C : Const p) (E E₀ : PField p) (X : Dom E₀) (Y : Dom E) (I : Type) [Finite I]
    (P : Polynomial X) (g : I → X →+* Y) (θ : I → Y), P.Monic → (∀ u, P.eval₂ (g u) (θ u) = 0) →
    ∀ (y' : Y.Pt) (r : I → Fin C.N → PadicAlgCl p),
      (∀ u, P.map (y'.f.comp (g u)) = ∏ i, (Polynomial.X - Polynomial.C (r u i))) → (∀ u, y'.f (θ u) = r u 0) →
    ∃ (N : Dom E) (h₀ : Y →+* N) (γ : I → Fin C.N → N) (n' : N.Pt),
      IsMap h₀ ∧ Function.Injective h₀ ∧ h₀.Finite ∧
      (∀ u, P.map (h₀.comp (g u)) = ∏ i, (Polynomial.X - Polynomial.C (γ u i))) ∧ (∀ u, γ u 0 = h₀ (θ u)) ∧
      n'.f.comp h₀ = y'.f ∧ (∀ u i, n'.f (γ u i) = r u i) ∧ ∀ y : Y.Pt, ∃ n : N.Pt, n.f.comp h₀ = y.f

def ST.splittingComponentIsFamily : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₁ : ℕ) (hw₁ : p ∣ w₁) (I : Type)
    [Finite I] (E : PField p) (X : Dom E) (ρX : 𝒦.fixingSubgroup → Mat (2 * C.b) X), IsComp 𝒦 (hodge C w₁) X ρX →
    ∀ (P : Polynomial X) (k : ℕ), FrobPoly C 𝒦 ρX P k →
    ∀ (Z : Dom E) (ι : X →+* Z) (θ : Z), IsMap ι → P.eval₂ ι θ = 0 →
      (∀ (x : X.Pt) (β : Fin C.N → PadicAlgCl p), Roots 𝒦 (pt ρX x) β → ∀ i,
        ∃ z : Z.Pt, z.f.comp ι = x.f ∧ z.f θ = (p : PadicAlgCl p) ^ k * β i) →
    ∀ (Y : Dom E) (fY : I → Z →+* Y), (∀ u, IsMap (fY u)) → (∀ z : I → Z.Pt, ∃ y : Y.Pt, ∀ u, y.f.comp (fY u) = (z u).f) →
    ∀ (N : Dom E) (h₀ : Y →+* N) (γ : I → Fin C.N → N), IsMap h₀ →
      (∀ u, P.map (h₀.comp ((fY u).comp ι)) = ∏ i, (Polynomial.X - Polynomial.C (γ u i))) →
      (∀ u, γ u 0 = h₀ (fY u θ)) → (∀ y : Y.Pt, ∃ n : N.Pt, n.f.comp h₀ = y.f) →
      (∀ u, IsLift fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) ∧
      IsFam C (w₁ : N) (fun u s => (ρX s).map (h₀.comp ((fY u).comp ι))) (fun u i n => rootMarks C 𝒦 w₁ k (γ u) i n) ∧
      (∀ (n : N.Pt) (u : I), IsCrys 𝒦 (hodge C w₁) (toL (pt (fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) n)) ∧
        Roots 𝒦 (pt (fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) n)
          fun i => n.f (γ u i) * (p : PadicAlgCl p) ^ (-(k : ℤ))) ∧
      PartD C ρX w₁ (w₁ : N) (fun u s => (ρX s).map (h₀.comp ((fY u).comp ι))) (fun u i n => rootMarks C 𝒦 w₁ k (γ u) i n)

def ST.splittingComponentDeepDilation : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (w₁ : ℕ) (V' : PadicHodge.LRep p C.N),
    BaseRep C 𝒦 w₁ V' → 0 < w₁ → ∀ (I : Type) [Finite I] (E : PField p) (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
    (∀ (s : 𝒦.fixingSubgroup) (i j : Fin C.N), (V' s.1).val i j ∈ E) →
    ∀ (N : Dom E) (ρN : I → 𝒦.fixingSubgroup → Mat (2 * C.b) N) (γ : I → Fin C.N → N) (k : ℕ) (n' : N.Pt),
      (∀ u, IsLift (ρN u)) → (∀ u, pt (ρN u) n' = fun s => (V' s.1).val) →
      (∀ u i, n'.f (γ u i) = (p : PadicAlgCl p) ^ k * psiRoots C 𝒦 w₁ (basePointMarks C 𝒦) i) →
      (∀ (n : N.Pt) (u : I), IsCrys 𝒦 (hodge C w₁) (toL (pt (ρN u) n)) ∧
        Roots 𝒦 (pt (ρN u) n) fun i => n.f (γ u i) * (p : PadicAlgCl p) ^ (-(k : ℤ))) →
    ∃ (B : Dom E) (h : N →+* B) (zB : I → Fin C.N → B) (b' : B.Pt), Function.Injective h ∧
      IsFam C (w₁ : B) (fun u s => (ρN u s).map h) (fun u i b => b.f (zB u i)) ∧
      IsFamMap C h (w₁ : N) ρN (fun u i n => rootMarks C 𝒦 w₁ k (γ u) i n) (w₁ : B) (fun u s => (ρN u s).map h)
        (fun u i b => b.f (zB u i)) ∧
      (w₁ : B) ∈ piM ϖ B ∧ (∀ u i, zB u i - 1 ∈ piM ϖ B) ∧ (∀ u s i j, ((ρN u s).map h - 1) i j ∈ piM ϖ B) ∧
      (∀ b : B.Pt, CrysPt (w₁ : B) (fun u s => (ρN u s).map h) zB b) ∧
      (∀ u, pt (fun s => (ρN u s).map h) b' = fun s => (V' s.1).val) ∧ ∀ u i, b'.f (zB u i) = basePointMarks C 𝒦 i

def ST.crystallineFamilyImage : Prop := ∀ (C : Const p) (𝒦 : PField p) [FiniteDimensional ℚ_[p] 𝒦] (I : Type) [Finite I] (E : PField p)
    (ϖ : IntegerSubring₂ E), IsLargeCoefficientField C 𝒦 ϖ →
    ∀ (B : Dom E) (w : B) (ρ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) B) (z : I → Fin C.N → B),
      (∀ u, IsLift (ρ u)) → w ∈ piM ϖ B → (∀ u i, z u i - 1 ∈ piM ϖ B) → (∀ u s i j, (ρ u s - 1) i j ∈ piM ϖ B) →
      (∀ b : B.Pt, CrysPt w ρ z b) →
    ∃ (Z : Dom E) (wZ : Z) (ρZ : I → 𝒦.fixingSubgroup → Mat (2 * C.b) Z) (zZ : I → Fin C.N → Z) (g : Z →+* B),
      DilationQuotientFamily C 𝒦 ϖ Z wZ ρZ zZ ∧ IsCrysFam wZ ρZ zZ ∧ Function.Injective g ∧
      IsFamMap C g wZ ρZ (fun u i b => b.f (zZ u i)) w ρ (fun u i b => b.f (z u i)) ∧
      ∀ (w₀ : PadicAlgCl p) (V : I → 𝒦.fixingSubgroup → Mat (2 * C.b) (PadicAlgCl p)) (z₀ : I → Fin C.N → PadicAlgCl p),
        Through w ρ z w₀ V z₀ → Through wZ ρZ zZ w₀ V z₀

theorem lemma7_of (hF : ST.existsCoefficientFieldForPoints (p := p)) (hR : ST.frobeniusRootAlgebra (p := p)) (hS : ST.splittingComponentThroughPoint (p := p))
    (hD : ST.splittingComponentIsFamily (p := p)) (hL : ST.splittingComponentDeepDilation (p := p)) (hI : ST.crystallineFamilyImage (p := p)) (hPF : ST.prodFam (p := p))
    (h4 : ST.lemma4 (p := p)) (h5a : ST.lemma5a (p := p)) : ST.lemma7 (p := p) := by
  intro C 𝒦 _ h𝒦 w₁ V' hV hw₁ I _
  obtain ⟨E₅, fd5, h5⟩ := h5a C w₁ 𝒦 h𝒦.1
  obtain ⟨E₁, fd1, h51, hE1⟩ := hF C 𝒦 V' E₅ fd5
  refine ⟨E₁, fd1, fun E hE ϖ hϖ X ρX hX hVa hx => ?_⟩
  obtain ⟨x', hx'⟩ := hx
  have hVE : ∀ (s : 𝒦.fixingSubgroup) (i j : Fin C.N), (V' s.1).val i j ∈ E :=
    fun s i j => hE (hE1 ⟨E, X, ρX, x', hX.lift, hx'⟩ s i j)
  obtain ⟨P, k, hP, hPc⟩ := h4 C w₁ 𝒦 X ρX hX
  have h5' : ∀ E' ≥ E, ∀ (X' : Dom E') (ρ' : 𝒦.fixingSubgroup → Mat (2 * C.b) X') (P' : Polynomial X') (k' : ℕ),
      IsComp 𝒦 (hodge C w₁) X' ρ' → ContainsCompanionCrystallineReps C 𝒦 w₁ ρ' → FrobPoly C 𝒦 ρ' P' k' →
        IsDomain (Polynomial X' ⧸ Ideal.span {P'}) :=
    fun E' hE' => h5 E' (le_trans (le_trans h51 hE) hE')
  obtain ⟨Z, ι, θ, hι, -, -, hθ, hZg, hZP, hClosurePoints⟩ := hR C 𝒦 w₁ E X ρX hX hVa P k hP hPc h5'
  obtain ⟨Y, fY, hfY, hYpts, -, -⟩ := hPF Z hZg I
  have hroots : Roots 𝒦 (pt ρX x') (psiRoots C 𝒦 w₁ (basePointMarks C 𝒦)) := by rw [hx']; exact hV.roots
  obtain ⟨z', hz'ι, hz'θ⟩ := hClosurePoints x' _ hroots 0
  obtain ⟨y', hy'⟩ := hYpts fun _ => z'
  have hy'x : ∀ u, y'.f.comp ((fY u).comp ι) = x'.f := fun u => by
    rw [← RingHom.comp_assoc, hy' u, hz'ι]
  obtain ⟨N, h₀, γ, n', hh₀, -, -, hsplit, hγ0, hn'y, hn'γ, hlift⟩ :=
    hS C E E X Y I P (fun u => (fY u).comp ι) (fun u => fY u θ) hP.1
      (fun u => by rw [← Polynomial.hom_eval₂, hθ, map_zero]) y'
      (fun _ i => (p : PadicAlgCl p) ^ k * psiRoots C 𝒦 w₁ (basePointMarks C 𝒦) i)
      (fun u => by rw [hy'x u]; exact hZP x' _ hroots)
      (fun u => by show (y'.f.comp (fY u)) θ = _; rw [hy' u]; exact hz'θ)
  obtain ⟨hρlift, hfamN, hcrN, hPD⟩ :=
    hD C 𝒦 w₁ (dvd_trans (dvd_pow_self p two_ne_zero) hV.wt.2.2) I E X ρX hX P k hP Z ι θ hι hθ hClosurePoints Y fY hfY hYpts
      N h₀ γ hh₀ hsplit hγ0 hlift
  have hptN : ∀ u, pt (fun s => (ρX s).map (h₀.comp ((fY u).comp ι))) n' = fun s => (V' s.1).val := fun u => by
    rw [← hx']
    exact pt_map ρX _ n' x' (by rw [← RingHom.comp_assoc, hn'y, hy'x u])
  obtain ⟨B, h, zB, b', hhi, hfamB, hmapH, hwB, hzB, hρB, hcrB, hptB, hmkB⟩ :=
    hL C 𝒦 w₁ V' hV hw₁ I E ϖ hϖ hVE N (fun u s => (ρX s).map (h₀.comp ((fY u).comp ι))) γ k n' hρlift hptN hn'γ hcrN
  obtain ⟨Zc, wc, ρc, zc, g, hSF, hCF, -, hmapG, hthr⟩ :=
    hI C 𝒦 I E ϖ hϖ B (w₁ : B) _ zB (fun u => hfamB.rep u) hwB hzB hρB hcrB
  exact ⟨Zc, wc, ρc, zc, B, (w₁ : B), _, fun u i b => b.f (zB u i), N, (w₁ : N), _,
    fun u i n => rootMarks C 𝒦 w₁ k (γ u) i n, g, h, hSF, hCF,
    hthr _ _ _ ⟨b', map_natCast _ _, funext hptB, hmkB⟩, hfamB, hfamN, hmapG, hmapH, hhi, hPD⟩

end ArtinAllFieldsProofs.CrystallinePath
