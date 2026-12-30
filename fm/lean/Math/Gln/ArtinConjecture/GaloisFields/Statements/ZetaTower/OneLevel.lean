import Gln.ArtinConjecture.GaloisFields.Statements.ZetaTower.CriticalForms
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementFlipped
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Filter Topology ArtinSoluble ArtinSoluble.Z ArtinSoluble.Ultra Polynomial Pointwise
open scoped Classical
noncomputable section
namespace ArtinGalois.ZZ
open ArtinGalois.Z
section one
variable {p : ℕ} [Fact p.Prime] {B : Base p} {star : Bool} {Mx : Set QPlace} {G : Geo B star Mx} (D : Lev G)
def _root_.ArtinGalois.Z.Lev.Scal (e : D.GradedEndomorphismCoordinates ℂ_[p]) : Prop := (∀ i a a' β, e i a a' β ∈ WittExtendedSubring G.O) ∧ D.Chain (RingHom.id _) e ∧
  ∀ y π, D.OccursInComplex (RingHom.id _) y π → ∃ s, D.Acts (RingHom.id _) e y π s
def _root_.ArtinGalois.Z.Lev.AllScal {I : Type} (Z : D.Lift I) : Prop :=
  ∀ m f, IsFn G.G G.S f → (∀ g ∈ G.G, f g ∈ WittSubring p) → D.Scal fun i a a' β => Z m i a a' β f
end one
def ScalarProjectionOneLevel : Prop := Clozel → ForallPadicBases fun p _ B => ∀ star Mx (G : Geo B star Mx) (D : Lev G) (I : Type) (Z : D.Lift I),
  D.Integral Z → ∃ Z' : D.Lift I, D.Integral Z' ∧ D.AllScal Z' ∧
    ∀ (C : Type) [NormedField C] [CompleteSpace C] (c : ℂ_[p] →+* C) (f : GQ → ℂ_[p]) (t : I → C), (∀ x, ‖c x‖ = ‖x‖) →
      IsFn G.G G.S f → Tendsto t cofinite (𝓝 0) → D.Chain c (D.val c Z f t) →
      (∀ y π, D.OccursInComplex c y π → ∃ s, D.Acts c (D.val c Z f t) y π s) → D.val c Z' f t = D.val c Z f t

section fam
variable {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A] (X : Family B L A)
structure FamilyComplexes (star : Bool) (Mx : Set QPlace) (S' T' : ℕ → Set QPlace) where
  G : ℕ → Geo B star Mx
  D : ∀ m, Lev (G m)
  y : (A →+* Ultra ℂ_[p]) → ∀ m, (D m).R →+* ℂ_[p]
  mod : ∀ᶠ m in NatHyperfilter, (G m).S = S' m ∧ (G m).T = T' m
  occ : ∀ x ∈ X.pts, ∀ᶠ m in NatHyperfilter, (D m).OccursInComplex (RingHom.id _) (y x m) (X.π x m)
  f4 : ∀ e : ∀ m, (D m).GradedEndomorphismCoordinates ℂ_[p], (∀ᶠ m in NatHyperfilter, (D m).Scal (e m)) → ∃ a : A, ∀ x ∈ X.pts, ∀ s : ℕ → ℂ_[p],
    (∀ᶠ m in NatHyperfilter, (D m).Acts (RingHom.id _) (e m) (y x m) (X.π x m) (s m)) → HasLim s (x a)
def Patched : Prop := ∀ star S (G : ℕ → Subgroup GQ) S' T', IsLevel L S → X.S₀ ⊆ S → IsFieldSeq L.toSubgroup G →
  IsSetSeq S S' → (∀ᶠ m in NatHyperfilter, B.IsModulus star (G m) (S' m) (T' m)) → Nonempty (FamilyComplexes X star ∅ S' T')
def IsCommensurableToTensorLattice {F : Flip B} (G : Geo B false F.mixed) (res : PadicHodge.Γ p →* GQ) (l : LocDat p) (g : Fin l.n → GQ) (e : ℕ) : Prop :=
  ∃ (nd : ℕ) (V : FiniteAdelicGeneralLinear₂ G.K G.N → Matrix (Fin nd) (Fin nd) ℂ_[p]) (lat : IsLat B.ι G.k G.O V)
    (M : Matrix (Fin G.nd) (Fin nd) ℂ_[p]) (M' : Matrix (Fin nd) (Fin G.nd) ℂ_[p]),
    Geo.Loc F ({ G with nd := nd, V := V, lat := lat } : Geo B false F.mixed) res l g ∧ (∀ i j, M i j ∈ G.O ∧ M' j i ∈ G.O) ∧
    M * M' = (p : ℂ_[p]) ^ e • 1 ∧ M' * M = (p : ℂ_[p]) ^ e • 1 ∧ ∀ u, G.V u * M = M * V u
def PatchedF (F : Flip B) : Prop := ∀ res, IsRes B.ι res → ∃ (l : LocDat p) (g : Fin l.n → GQ) (e : ℕ), ∀ S S', IsLevel L S →
  X.S₀ ⊆ S → IsSetSeq S S' → ∃ c : FamilyComplexes X false F.mixed S' fun _ => B.P false, ∀ᶠ m in NatHyperfilter, IsCommensurableToTensorLattice (c.G m) res l g e
variable (𝒞 : Coeffs B) (F : Flip B)
def IsAbelianLocallyUnramifiedFn (S : Set (Place p)) (f : L.toSubgroup → ℤ_[p]) : Prop := Continuous f ∧ (∀ g a b, f (g * (a * b)) = f (g * (b * a))) ∧
  ∀ w ∉ S, ∀ g i : L.toSubgroup, ↑i ∈ w.I → f (g * i) = f g
def Expands {n : ℕ} (S : Set (Place p)) (u : L.toSubgroup → PadicAlgCl p) (a : Fin n → PadicAlgCl p)
    (f : Fin n → L.toSubgroup → ℤ_[p]) : Prop := (∀ j, IsAbelianLocallyUnramifiedFn S (f j)) ∧ ∀ g, u g = ∑ j, a j * algebraMap ℚ_[p] _ (f j g : ℚ_[p])
def comp (res : PadicHodge.Γ p →* GQ) {l : LocDat p} (g : Fin l.n → GQ) (χ : Twist L) : l.Ch := fun w s =>
  if h : ofAbsGaloisRat p ((g w)⁻¹ * res s * g w) ∈ L then χ ⟨_, h⟩ else 1
structure Sec (k : GQ → Finset ℤ) where
  c : ℂ_[p] →+* 𝒞.C
  fits : Fits 𝒞.bd B.ι c
  res : PadicHodge.Γ p →* GQ
  isRes : IsRes B.ι res
  l : LocDat p
  g : Fin l.n → GQ
  v : LocVec 𝒞.bd c l
  deg : l.f = resDeg F.k F.v
  mem : ∀ w, g w ∈ F.embeddingsOver₂ (if l.up w then F.τ₀ else Qb.conj * F.τ₀)
  grp : ∀ w s, s ∈ l.H w ↔ ofAbsGaloisRat p ((g w)⁻¹ * res s * g w) ∈ L
  rep : ∀ x ∈ F.embeddingsOver₂ F.τ₀ ∪ F.embeddingsOver₂ (Qb.conj * F.τ₀), ∃ w s h, ofAbsGaloisRat p h ∈ L ∧ x = res s * g w * h
  wts : ∀ w s, l.k w s = k (res s * g w)
  const : ∀ o ∈ l.O, ∃ b, X.IsConst 𝒞 b (c o)
  z : ℕ → Aˣ
  b : ℕ → L.toSubgroup
  zval : ∀ n, ∃ (β : ℕ → GQ) (u : ℤ_[p]ˣ), ofSeq p β ∈ L ∧ ∀ x ∈ X.pts, ∀ ω : ℕ → GQ → ℂ_[p],
    (∀ᶠ m in NatHyperfilter, IsCC B.ι (X.π x m) (ω m)) → ∃ w, HasLim (fun m => ω m (β m)) w ∧ x (z n) = ofZp p u * w
  φ : Set (Place p) → v.I → (L.toSubgroup → ℤ_[p]) → A
  add : ∀ S i f f', IsAbelianLocallyUnramifiedFn S f → IsAbelianLocallyUnramifiedFn S f' → φ S i (f + f') = φ S i f + φ S i f'
  smul : ∀ S i f (a : ℤ_[p]) (b : A), IsAbelianLocallyUnramifiedFn S f → (∀ x ∈ X.pts, x b = ofZp p a) → φ S i (a • f) = b * φ S i f
  val : ∀ S, IsLevel L S → X.S₀ ⊆ S → ∀ (n : ℕ) τ, F.OfType n τ → ∀ x ∈ X.pts, ∀ S' (χ : Twist L) π', IsSetSeq S S' →
    F.IsCrit τ (X.π x) S' χ π' → ∀ (r : ℕ) (a : Fin r → PadicAlgCl p) f, Expands S (fun g => χ g) a f →
    ∃ V, HasLim (fun m => F.Val τ (π' m) (S' m)) V ∧
      HasSum (fun i => (∑ j, algebraMap ℂ_[p] _ (a j : ℂ_[p]) * x (φ S i (f j))) * 𝒞.emb (v.t n (comp res g χ) i))
        (x (z n) * algebraMap ℂ_[p] _ ((χ (b n) : PadicAlgCl p) : ℂ_[p]) * V)
def IsBasis (e : ℕ → A) : Prop := ∀ a, ∃! r : ℕ → 𝒞.C, (∀ i, r i ∈ 𝒞.bd.j.range) ∧ (∀ i, e i = 0 → r i = 0) ∧
  ∀ y : A → 𝒞.C, X.IsLin 𝒞 y → HasSum (fun i => r i * y (e i)) (y a)
variable {X 𝒞 F}
def Formula {k : GQ → Finset ℤ} (s : Sec X 𝒞 F k) (Θ : Flipped X 𝒞 F k) (n : ℕ) (τ : GQ) : Prop :=
  ∀ S (χ : Twist L), IsLevel L S → X.S₀ ⊆ S → F.MemTwistComponent k τ S χ → ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p,
  Continuous f → ∀ (r : ℕ) (a : Fin r → PadicAlgCl p) u, Expands S (fun g => χ g * f (toCl _ _ g)) a u →
  ∀ y : A → 𝒞.C, X.IsLin 𝒞 y → HasSum (fun i => (∑ j, a j • y (s.φ S i (u j))) * s.v.t n (comp s.res s.g χ) i)
    ((χ (s.b n) : PadicAlgCl p) • Θ.val (fun a => y (s.z n * a)) τ S χ fun g => f (toCl _ _ (s.b n * g)))
def HolLin (k : GQ → Finset ℤ) (τ : GQ) (S : Set (Place p)) (θ : (L.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] 𝒞.C) : Prop :=
  ∀ (σ : Type) [Fintype σ] (γ : Coords L σ) (χ : Twist L) a, UnrOut S γ → ∀ r : ℝ, 0 < r → r < 1 → ∃ M : ℝ,
    ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f → (∀ g, ‖f g‖ ≤ 1) → ∃ s : MvPowerSeries σ 𝒞.C,
    P.ConvOn r s ∧ (∀ n, ‖s.coeff n‖ * r ^ n.degree ≤ M) ∧ ∀ ξ : P.Chars p σ, F.InComp k τ S a (χ * ξ.comp γ) →
      (∀ j, ‖P.coord ξ j‖ ≤ r) → θ (fun g => (χ * ξ.comp γ) g * f (toCl _ _ g)) = P.ev s ξ
end fam
def AllF (P : ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (𝒞 : Coeffs B) (F : Flip B) (L : LimitField p) (A : Type) [CommRing A],
    Family B L A → (GQ → Finset ℤ) → Prop) : Prop := ForallPadicBases fun p _ B => ∀ (𝒞 : Coeffs B) (F : Flip B) (L : LimitField p)
  (A : Type) [CommRing A] (X : Family B L A) (k : GQ → Finset ℤ), X.Flippable 𝒞 F k → P p B 𝒞 F L A X k

def WtFacts : Prop := (∀ (p : ℕ) [Fact p.Prime] (H : Subgroup (PadicHodge.Γ p)) (l : PadicHodge.Γ p → PadicHodge.Qp p), IsOpen (H : Set (PadicHodge.Γ p)) →
    P.IsHom H l → (∀ s, ∃! a, P.HasWt l s a) ∧ ((∀ s, P.HasWt l s 0) → ∀ s ∈ H, Ine s → l s = 0)) ∧
  ForallPadicBases fun p _ B => ∀ (α : Form) χ res, α.G ≤ B.E → α.IsPadicAvatar B.ι χ → IsRes B.ι res →
    (∀ (g : GQ) (μ : PadicHodge.Γ p → (PadicHodge.Qp p)ˣ), (∀ s, g⁻¹ * res s * g ∈ α.G → ((μ s : PadicHodge.Qp p) : ℂ_[p]) = χ (g⁻¹ * res s * g)) →
      ∀ s, ∀ a ∈ α.wt (res s * g), P.wt μ s = a) ∧ (∀ g ∈ α.G, ∃ x : PadicHodge.Qp p, χ g = x) ∧
    ∃ (M : OpenSubgroup GQ) (c : ℤ), α.G ≤ M ∧ M ≤ B.E ∧ (∀ g : GQ, Qb.conj⁻¹ * (g * Qb.conj * g⁻¹) ∈ M) ∧
      ∀ g, (∀ h ∈ M, α.wt (g * h) = α.wt g) ∧ ∀ a ∈ α.wt g, ∀ b ∈ α.wt (Qb.conj * g), a + b = c
def Meas : Prop := TwEx → LamEx → Dens → ForallPadicBases fun p _ B => KatzOp B → OneFormMeasureTheorem B → ∀ (L : LimitField p) (A : Type) [CommRing A]
  (X : Family B L A), Patched X → X.HasMeasures
def FamilySequenceLimitLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (B : Base p) (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A)
  (a : ℕ → A) (z : (A →+* Ultra ℂ_[p]) → Ultra ℂ_[p]), (∀ x ∈ X.pts, Tendsto (fun n => x (a n)) atTop (𝓝 (z x))) →
  ∃ b, ∀ x ∈ X.pts, x b = z x
def FamilySequenceLimitCorollary : Prop := FamilySequenceLimitLemma → TwEx → ForallPadicBases fun p _ B => ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A)
  (y : ℕ → GQ), ofSeq p y ∈ L → ∃ u : Aˣ, ∀ x ∈ X.pts, ∀ ω : ℕ → GQ → ℂ_[p], (∀ᶠ m in NatHyperfilter, IsCC B.ι (X.π x m) (ω m)) →
    HasLim (fun m => ω m (y m)) (x u)
def FormSequenceFromComplexes : Prop := ClassEx → Clozel → LocWell → LatEx → AllF fun p _ B _ F _ _ _ X _ => ∀ x (E : IntermediateField ℚ_[p] ℂ_[p]),
  FiniteDimensional ℚ_[p] E → X.pts = {x} → (∀ᶠ m in NatHyperfilter, ∀ᶠ v in almostAll, ∀ i, ((X.π x m).H B.ι v).coeff i ∈ E) →
  (∀ z, z ∈ x.range ↔ ∃ c, HasLim c z ∧ ∀ m, c m ∈ WittSubring p ⊔ Subring.closure {a | a ∈ E ∧ ‖a‖ ≤ 1}) → PatchedF X F
def ModelEx : Prop := ForallPadicBases fun _ _ B => ∀ star Mx (G : Geo B star Mx) (R : Type) [CommRing R] [Algebra G.O R] (nb : ℕ)
  (_ : Module.Basis (Fin nb) G.O R) (U : Subgroup (FiniteAdelicGeneralLinear₂ G.K G.N)) (κ : U →* Rˣ) (ρ : Representation R U (Fin G.nd → R)),
  IsLevelK (auxiliaryObject₂ G.K (G.S \ Mx)) U κ → IsCoef (O := G.O) G.V κ ρ →
  ∃ (rk : ℕ → ℕ) (C : MatrixComplex₂ R rk) (T : RamanujanSelberg.Pl G.K → ℕ → GradedMatrixEnd rk R) (i : C.cc ⟶ LevelCochainComplex₄ U ρ) (r : LevelCochainComplex₄ U ρ ⟶ C.cc),
    Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp i r) (CategoryTheory.CategoryStruct.id _)) ∧
    Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp r i) (CategoryTheory.CategoryStruct.id _)) ∧
    ∀ w ∉ auxiliaryObject₂ G.K G.S, ∀ j ≤ G.N, ∃ (t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ) (t' : C.cc ⟶ C.cc), IsHecke w j t ∧
      (∀ q x, (t'.f q).hom x = T w j q *ᵥ x) ∧
      Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp t' i) (CategoryTheory.CategoryStruct.comp i t))
def FlipOperatorCommensurable {p : ℕ} [Fact p.Prime] {B : Base p} (F : Flip B) : Prop := ∀ (C : Type) [NormedField C]
  [NormedAlgebra (PadicAlgCl p) C] (Bd : P.Boundary p C) (c : ℂ_[p] →+* C) (res : PadicHodge.Γ p →* GQ), Fits Bd B.ι c →
  IsRes B.ι res → ∀ (l : LocDat p) (e : ℕ), ∃ v : LocVec Bd c l, ∀ (K : IntermediateField ℚ Qb) (g : Fin l.n → GQ),
    ∃ (β : ℕ → GQ) (sg : ZMod l.f → ℤˣ), (∀ n, β n ∈ K.fixingSubgroup) ∧ ∀ G : Geo B false F.mixed, G.K = K →
      IsCommensurableToTensorLattice G res l g e → ∀ D : Lev G, ∃ Z, D.Flip F Bd c res v g β sg Z
def FlipRelationOfModel : Prop := ModelEx → ForallPadicBases fun _ _ B => ∀ F : Flip B, FlipIn F → FlipOperatorCommensurable F
def FlippedSectionExists : Prop := LocWell → WtFacts → ScalarProjectionOneLevel → Clozel → FamilySequenceLimitLemma → FamilySequenceLimitCorollary → TwEx → AllF fun _ _ _ 𝒞 F _ _ _ X k => FlipOperatorCommensurable F → PatchedF X F →
  X.pts.Nonempty → Nonempty (Sec X 𝒞 F k)
def BasisEx : Prop := AllF fun _ _ _ 𝒞 _ _ A _ X _ => ∃ e : ℕ → A, IsBasis X 𝒞 e ∧
  ∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n
def FlippedFunctionValuesForBasis : Prop := LocWell → WtFacts → TwEx → AllF fun _ _ _ 𝒞 F _ A _ X k => ∀ (s : Sec X 𝒞 F k) (e : ℕ → A) (ν : GQ → ℕ), IsBasis X 𝒞 e →
  (∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n) → (∀ τ, F.Induces τ → F.OfType (ν τ) τ) →
  ∃ Θ : Flipped X 𝒞 F k, Θ.e = e ∧ ∀ τ, F.Induces τ → Formula s Θ (ν τ) τ
def IdA : Prop := ∀ (p : ℕ) [Fact p.Prime] (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] [CompleteSpace C]
  (σ : Type) [Fintype σ] (n : ℕ) (l₀ : σ → PadicAlgCl p) (l : Fin n → σ → PadicAlgCl p) (D : Set (Fin n → ℤ_[p]))
  (y : P.Chars p σ → C), p ≠ 2 → Dense D →
  P.HolOn {ξ | ∃ t : Fin n → PadicAlgCl p, ∀ i, P.padicLogarithm (P.coord ξ i + 1) = l₀ i + ∑ j, t j * l j i} y →
  (∀ ξ, ∀ t ∈ D, (∀ i, P.padicLogarithm (P.coord ξ i + 1) = l₀ i + ∑ j, algebraMap ℚ_[p] _ (t j : ℚ_[p]) * l j i) → y ξ = 0) →
  ∀ ξ (t : Fin n → PadicAlgCl p), (∀ i, P.padicLogarithm (P.coord ξ i + 1) = l₀ i + ∑ j, t j * l j i) → y ξ = 0
def Ident : Prop := IdA → WtFacts → LocWell → TwEx → LamEx → AllF fun p _ _ 𝒞 F L _ _ X k => ∀ x ∈ X.pts, ∀ τ S S'
  (θ : (L.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] 𝒞.C), IsLevel L S → IsSetSeq S S' → HolLin (F := F) k τ S θ →
  (∀ (χ : Twist L) π', F.IsCrit τ (X.π x) S' χ π' → θ (fun g => χ g) = 0) →
  ∀ χ, F.MemTwistComponent k τ S χ → ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f → θ (fun g => χ g * f (toCl _ _ g)) = 0
def Red : Prop := AllF fun _ _ _ 𝒞 _ _ A _ X _ => ∀ (I : Type) (r : I → 𝒞.C) (a : I → A) (d : A), d ∈ nonZeroDivisors A →
  (∃ M, ∀ i, ‖r i‖ ≤ M) → (∀ (n : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ i in cofinite,
    a i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n ∨ ‖r i‖ ≤ ε) →
  (∀ x ∈ X.pts, x d ≠ 0 → HasSum (fun i => 𝒞.emb (r i) * x (a i)) 0) →
  ∀ (J : Type) [NormedAddCommGroup J] [NormedSpace 𝒞.C J] (y : A → J), X.IsLin 𝒞 y → HasSum (fun i => r i • y (a i)) 0
def ReducedWithBanachCoefficients : Prop := AllF fun _ _ _ 𝒞 _ _ A _ X _ => ∀ (M : Type) [NormedAddCommGroup M] [NormedSpace 𝒞.C M] [CompleteSpace M]
  [IsUltrametricDist M] (I : Type) (r : I → M) (a : I → A), (∃ c, ∀ i, ‖r i‖ ≤ c) → (∀ (n : ℕ) (ε : ℝ), 0 < ε →
    ∀ᶠ i in cofinite, a i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n ∨ ‖r i‖ ≤ ε) →
  (∀ y : A →+* 𝒞.C, 𝒞.emb.comp y ∈ X.pts → HasSum (fun i => y (a i) • r i) 0) →
  ∀ y : A → 𝒞.C, X.IsLin 𝒞 y → HasSum (fun i => y (a i) • r i) 0
def UniqLin : Prop := LocWell → IdA → WtFacts → Ident → Red → TwEx → LamEx → AllF fun p _ _ 𝒞 F L A _ X k => ∀ (Θ Θ' : Flipped X 𝒞 F k) τ S χ,
  IsLevel L S → X.S₀ ⊆ S → F.MemTwistComponent k τ S χ → ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f →
  ∀ y : A → 𝒞.C, X.IsLin 𝒞 y → Θ.val y τ S χ (f ∘ toCl _ _) = Θ'.val y τ S χ (f ∘ toCl _ _)
def F_one {p : ℕ} [Fact p.Prime] {B : Base p} (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k x (E : IntermediateField ℚ_[p] ℂ_[p]),
    FiniteDimensional ℚ_[p] E → X.Flippable 𝒞 F k → X.pts = {x} →
    (∀ᶠ m in NatHyperfilter, ∀ᶠ v in almostAll, ∀ i, ((X.π x m).H B.ι v).coeff i ∈ E) →
    (∀ z, z ∈ x.range ↔ ∃ c, HasLim c z ∧ ∀ m, c m ∈ WittSubring p ⊔ Subring.closure {a | a ∈ E ∧ ‖a‖ ≤ 1}) →
    X.HasFlipped 𝒞 F k
def F_unique {p : ℕ} [Fact p.Prime] {B : Base p} (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ (L : LimitField p) (A A' : Type) [CommRing A] [CommRing A'] (X : Family B L A) (X' : Family B L A') k
    (Θ : Flipped X 𝒞 F k) (Θ' : Flipped X' 𝒞 F k) (y : A →+* 𝒞.C) (y' : A' →+* 𝒞.C),
    𝒞.emb.comp y ∈ X.pts → 𝒞.emb.comp y' ∈ X'.pts →
    (∀ᶠ m in NatHyperfilter, (X.π (𝒞.emb.comp y) m).IsConj 1 (X'.π (𝒞.emb.comp y') m)) →
    ∀ τ S χ, IsLevel L S → X.S₀ ⊆ S → X'.S₀ ⊆ S → F.MemTwistComponent k τ S χ →
    ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f →
      Θ.val y τ S χ (f ∘ toCl _ _) = Θ'.val y' τ S χ (f ∘ toCl _ _)
def F_norm {p : ℕ} [Fact p.Prime] {B : Base p} (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k (Θ : Flipped X 𝒞 F k) τ S χ,
    IsLevel L S → X.S₀ ⊆ S → F.MemTwistComponent k τ S χ → ∀ w ∉ S, ∀ φ : L.toSubgroup, w.IsFrob L φ →
    ∀ f : Cl L.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y →
      Θ.val y τ (S ∪ w.prime L) χ (f ∘ toCl _ _) = ∑ j ∈ Finset.range (X.N + 1), (χ φ : PadicAlgCl p) ^ j •
        Θ.val (fun a => y ((X.H w).coeff j * a)) τ S χ fun g => f (toCl _ _ (φ ^ j * g))
def F_artin {p : ℕ} [Fact p.Prime] {B : Base p} (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ (L L₁ : LimitField p) (ι : L₁.toSubgroup →ₜ* L.toSubgroup), (∀ g, (ι g : 𝔾 p) = g) →
    ∀ (A A₁ : Type) [CommRing A] [CommRing A₁] (X : Family B L A) (X₁ : Family B L₁ A₁) k (Θ : Flipped X 𝒞 F k)
    (Θ₁ : Flipped X₁ 𝒞 F k) (j : A₁ →+* A), X.OnOpen X₁ j Form.IsBC →
    ∀ (I : Type) [Fintype I] (α : I → Twist L), Fintype.card I = L₁.toSubgroup.relIndex L → (∀ i g, α i (ι g) = 1) →
    Function.Injective α → ∃ u : 𝒞.C, u ^ 4 = 1 ∧ (Odd (Fintype.card I) → u = 1) ∧
    ∀ τ S χ, IsLevel L S → X.S₀ ⊆ S → X₁.S₀ ⊆ S → UnramOutside L L₁ S ∨ (Fintype.card I).Prime → F.MemTwistComponent k τ S χ →
    ∀ (σ : Type) [Fintype σ] (t : Coords L σ), UnrOut (S \ F.mix) t →
    ∀ (J : Type) [NormedCommRing J] [NormedAlgebra 𝒞.C J] (y : A →+* J), X.IsLin 𝒞 y →
      Θ₁.series (y.comp j) τ S (χ.comp ι) (t.comp ι) =
        u • ∏ i, Θ.series y τ (S ∪ {w | ∃ g : L.toSubgroup, ↑g ∈ w.I ∧ α i g ≠ 1}) (χ * α i) t
def F_invariant {p : ℕ} [Fact p.Prime] {B : Base p} (𝒞 : Coeffs B) (F : Flip B) : Prop :=
  ∀ (L L₁ : LimitField p) (a : 𝔾 p) (ι : L₁.toSubgroup →ₜ* L₁.toSubgroup), toAbsoluteGalois p a ∈ F.k →
    (∀ g, (ι g : 𝔾 p) = a * g * a⁻¹) →
    ∀ (A A₁ : Type) [CommRing A] [CommRing A₁] (X : Family B L A) (X₁ : Family B L₁ A₁) k (Θ₁ : Flipped X₁ 𝒞 F k)
    (j : A₁ →+* A), X.Flippable 𝒞 F k → X.OnOpen X₁ j (fun _ π => π.IsConj (toAbsoluteGalois p a) π) →
    ∀ τ S χ, IsLevel L₁ S → X₁.S₀ ⊆ S → (∀ w, a • w ∈ S ↔ w ∈ S) → F.MemTwistComponent k τ S χ →
    ∀ f : Cl L₁.toSubgroup (S \ F.mix) → PadicAlgCl p, Continuous f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y →
      Θ₁.val (y ∘ j) τ S (χ.comp ι) (f ∘ toCl _ _ ∘ ι) = Θ₁.val (y ∘ j) τ S χ (f ∘ toCl _ _)
def F_val_ind {p : ℕ} [Fact p.Prime] {B : Base p} (_c : Coeffs B) (F : Flip B) : Prop :=
  ∀ G G₁ : Subgroup GQ, G ≤ F.k → ∃ u : ℂ_[p], u ^ 4 = 1 ∧ ∀ τ (π π₁ : Form) S, F.Induces τ → π.G = G →
    π₁.G = G₁ → π.IsInd π₁ → π.Critical (F.type τ) → B.IsModulus false G S (B.P false) →
      F.Val τ π₁ S = u ^ π₁.N * F.Val τ π S
def ForallCoeffsFlips (P : ∀ (p : ℕ) [Fact p.Prime] (B : Base p), Coeffs B → Flip B → Prop) : Prop :=
  ForallPadicBases fun p _ B => ∀ 𝒞 F, P p B 𝒞 F
def FlipUniqueness : Prop := IdA → WtFacts → Ident → TwEx → LamEx → LocWell → ForallCoeffsFlips fun _ _ _ 𝒞 F => F_unique 𝒞 F
def FlipNormCompat : Prop := AvatarLocalAgreement → HeckePolynomialsCoprime → IdA → WtFacts → Ident → Red → TwEx → LamEx → LocWell → CriticalFormFunctionalEquation → ForallCoeffsFlips fun _ _ _ 𝒞 F => F_norm 𝒞 F
def OneLevelImplication : Prop := AvatarLocalAgreement → HeckePolynomialsCoprime → IdA → WtFacts → Ident → Red → TwEx → LamEx → LocWell → CriticalFormFunctionalEquation → InductionBaseChangeExact → BracketInductionBaseChange → ForallCoeffsFlips fun _ _ _ 𝒞 F => F_artin 𝒞 F
def FlipInvariance : Prop := IdA → WtFacts → Ident → Red → TwEx → LamEx → LocWell → ForallCoeffsFlips fun _ _ _ 𝒞 F => F_invariant 𝒞 F
def FlipValueInduction : Prop := TwEx → LamEx → LocWell → CriticalFormFunctionalEquation → InductionBaseChangeExact → BracketInductionBaseChange → ForallCoeffsFlips fun _ _ _ 𝒞 F => F_val_ind 𝒞 F
structure BdPre {p : ℕ} [Fact p.Prime] {B : Base p} {L : LimitField p} {A : Type} [CommRing A] {X : Family B L A}
    {𝒞 : Coeffs B} {F : Flip B} {k : GQ → Finset ℤ} (Θ : Flipped X 𝒞 F k) where
  θ : ℕ → (L.toSubgroup →ₜ* Multiplicative ℚ_[p]) → Set (Place p) →
    (L.toSubgroup → PadicAlgCl p) →ₗ[PadicAlgCl p] 𝒞.bd.F
  bound : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ i f, OnTorus S f →
    (∀ r : ℝ, (∀ g, ‖f g‖ ≤ r) → ‖θ i ℓ S f‖ ≤ r) ∧
    ((∀ g, ∃ a : ℤ_[p], f g = algebraMap ℚ_[p] _ a) → θ i ℓ S f ∈ 𝒞.bd.O {c | ∃ b, X.IsConst 𝒞 b c})
  z : ℕ → Aˣ
  b : ℕ → L.toSubgroup
  const : Twist L → ℕ → 𝒞.Cˣ
  start : Twist L → ℕ
  const_eq : ∀ χ χ' : Twist L, (∀ w ∈ F.mix, ∀ g : L.toSubgroup, ↑g ∈ w.I → χ g = χ' g) →
    const χ = const χ' ∧ start χ = start χ'
  bounded_overconvergent : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ τ (χ : Twist L), F.MemTwistComponent k τ S χ → OnTorus S χ →
    𝒞.bd.Bounded (start χ) {a | ∃ i f, Flipped.IsCoeff F S f ∧ a = θ i ℓ S fun g => χ g * f g}
  value : ∀ S ℓ, IsLevel L S → X.S₀ ⊆ S → F.IsEll S ℓ → ∀ τ (χ : Twist L), F.MemTwistComponent k τ S χ → OnTorus S χ →
    ∀ n ≥ start χ, F.OfType n τ → ∀ f, Flipped.IsCoeff F S f → ∀ y : A → 𝒞.C, X.IsLin 𝒞 y →
      ∑' i, 𝒞.bd.ι n (θ i ℓ S fun g => χ g * f g) * y (Θ.e i) =
        const χ n * ((𝒞.theta ℓ n * χ) (b n) : PadicAlgCl p) •
          Θ.val (fun a => y (z n * a)) τ S (𝒞.theta ℓ n * χ) fun g => f (b n * g)
def FlippedFunctionPropertyOfSection : Prop := WtFacts → AllF fun _ _ _ 𝒞 F _ _ _ X k => ∀ (s : Sec X 𝒞 F k) (Θ : Flipped X 𝒞 F k),
  IsBasis X 𝒞 Θ.e → (∀ n τ, F.Induces τ → F.OfType n τ → Formula s Θ n τ) → ∃ b : BdPre Θ, b.z = s.z
def FlippedFunctionReductionProperty : Prop := ReducedWithBanachCoefficients → LocWell → WtFacts → TwEx → LamEx → AllF fun _ _ _ 𝒞 F _ _ _ X k => F_norm 𝒞 F → ∀ Θ : Flipped X 𝒞 F k,
  IsBasis X 𝒞 Θ.e → ∀ b : BdPre Θ, ∃ β : Θ.Boundary, β.z = b.z
def HasFlippedFunctions : Prop := ReducedWithBanachCoefficients → LocWell → ScalarProjectionOneLevel → Clozel → FamilySequenceLimitLemma → FamilySequenceLimitCorollary → TwEx → LamEx → IdA → Ident → Red → FlippedSectionExists → BasisEx → FlippedFunctionValuesForBasis → UniqLin → FlippedFunctionPropertyOfSection → FlippedFunctionReductionProperty → WtFacts →
  AllF fun _ _ _ 𝒞 F _ A _ X k => F_norm 𝒞 F → FlipOperatorCommensurable F → PatchedF X F → X.HasFlipped 𝒞 F k ∧
    ∀ e : ℕ → A, IsBasis X 𝒞 e → (∀ n : ℕ, ∀ᶠ i in atTop, e i ∈ @IsLocalRing.maximalIdeal A _ X.isLocalRing ^ n) →
      ∃ (s : Sec X 𝒞 F k) (Θ : Flipped X 𝒞 F k) (β : Θ.Boundary), Θ.e = e ∧ β.z = s.z
def FlippedFunctionOfClassExistence : Prop := ClassEx → Clozel → LocWell → LatEx → FormSequenceFromComplexes → ForallCoeffsFlips fun p _ B 𝒞 F =>
  (∀ (L : LimitField p) (A : Type) [CommRing A] (X : Family B L A) k, X.Flippable 𝒞 F k → PatchedF X F → X.HasFlipped 𝒞 F k) →
  F_unique 𝒞 F → F_norm 𝒞 F → F_artin 𝒞 F → F_invariant 𝒞 F → F_val_ind 𝒞 F → FlippedJetIdentities 𝒞 F
end ArtinGalois.ZZ
