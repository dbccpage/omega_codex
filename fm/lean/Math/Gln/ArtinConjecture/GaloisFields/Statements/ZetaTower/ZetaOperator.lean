import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.StatementOneForm
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.BoundaryField
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Hodge
set_option autoImplicit false
open NumberField IsDedekindDomain CategoryTheory Matrix Filter Topology ArtinSoluble ArtinSoluble.Z
open scoped Classical TensorProduct
noncomputable section
namespace ArtinGalois.Z

section coh
variable (K : Type) [Field K] [NumberField K] (N : ℕ)
abbrev FiniteAdeles₈ := FiniteAdeleRing (𝓞 K) K
abbrev FiniteAdelicGeneralLinear₂ := GL (Fin N) (FiniteAdeles₈ K)
def iK : GL (Fin N) K →* FiniteAdelicGeneralLinear₂ K N := GeneralLinearGroup.map (algebraMap K (FiniteAdeles₈ K))
variable {K N}
def cpt (w : RamanujanSelberg.Pl K) : FiniteAdelicGeneralLinear₂ K N →* GL (Fin N) (w.adicCompletion K) :=
  GeneralLinearGroup.map (RestrictedProduct.evalRingHom (fun u : RamanujanSelberg.Pl K => u.adicCompletion K) w)
def finitePlaceInclusion₂ (w : RamanujanSelberg.Pl K) (h : GL (Fin N) (w.adicCompletion K)) : FiniteAdelicGeneralLinear₂ K N :=
  GeneralLinearGroup.map (RingHom.snd (InfiniteAdeleRing K) (FiniteAdeles₈ K)) (RamanujanSelberg.finitePlaceEmbedding w h)
variable {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
def EquivariantFunctions₃ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (ρ : Representation R U M) : Submodule R (FiniteAdelicGeneralLinear₂ K N → M) where
  carrier := {f | ∀ (u : U) g, f (g * u) = ρ u⁻¹ (f g)}
  add_mem' {f f'} hf hf' u g := by simp only [Pi.add_apply, hf u g, hf' u g, map_add]
  zero_mem' u g := by simp
  smul_mem' r f hf u g := by simp only [Pi.smul_apply, hf u g, map_smul]
def EquivariantFunctionsRep₂ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (ρ : Representation R U M) : Representation R (GL (Fin N) K) (EquivariantFunctions₃ U ρ) where
  toFun γ :=
    { toFun := fun f => ⟨fun g => f.1 ((iK K N γ)⁻¹ * g), fun u g => by
        show f.1 _ = ρ u⁻¹ (f.1 _)
        rw [← mul_assoc]; exact f.2 u _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp)
  map_mul' γ γ' := LinearMap.ext fun f => Subtype.ext (funext fun g => by simp [mul_assoc])
abbrev LevelCochainComplex₄ (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (ρ : Representation R U M) : CochainComplex (ModuleCat R) ℕ :=
  groupCohomology.inhomogeneousCochains (Rep.of (EquivariantFunctionsRep₂ U ρ))
def IsHecke {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} {ρ : Representation R U M} (w : RamanujanSelberg.Pl K) (j : ℕ) (t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ) : Prop :=
  ∀ ϖ, RamanujanSelberg.Unif w ϖ → ∀ (q : ℕ) (c : (Fin q → GL (Fin N) K) → EquivariantFunctions₃ U ρ) γ g,
    (((t.f q).hom c : (Fin q → GL (Fin N) K) → EquivariantFunctions₃ U ρ) γ).1 g =
      ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO w N) ((RamanujanSelberg.blockScalarDiagonal j ϖ : GL (Fin N) (w.adicCompletion K)) : _ ⧸ RamanujanSelberg.KO w N), (c γ).1 (g * finitePlaceInclusion₂ w h.out)
structure MatrixComplex₂ (R : Type) [CommRing R] (rk : ℕ → ℕ) where
  d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) R
  dd : ∀ i, d (i + 1) * d i = 0
  bnd : ∃ m, ∀ i, m < i → rk i = 0
variable {rk : ℕ → ℕ}
abbrev GradedMatrixEnd (rk : ℕ → ℕ) (A : Type) : Type := ∀ i, Matrix (Fin (rk i)) (Fin (rk i)) A
def MatrixComplex₂.Chain (C : MatrixComplex₂ R rk) {A : Type} [CommRing A] (f : R →+* A) (t : GradedMatrixEnd rk A) : Prop :=
  ∀ i, (C.d i).map f * t i = t (i + 1) * (C.d i).map f
def MatrixComplex₂.cc (C : MatrixComplex₂ R rk) : CochainComplex (ModuleCat R) ℕ :=
  CochainComplex.of (fun i => ModuleCat.of R (Fin (rk i) → R)) (fun i => ModuleCat.ofHom (C.d i).mulVecLin)
    (fun i => by rw [← ModuleCat.ofHom_comp, ← Matrix.mulVecLin_mul, C.dd]; ext x; simp)
def MatrixComplex₂.Bd (C : MatrixComplex₂ R rk) {L : Type} [Field L] (y : R →+* L) : ∀ i, Submodule L (Fin (rk i) → L)
  | 0 => ⊥
  | i + 1 => LinearMap.range ((C.d i).map y).mulVecLin
def Summand (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) (ρ : Representation R U M) (S : Set (RamanujanSelberg.Pl K)) (C : MatrixComplex₂ R rk)
    (T : RamanujanSelberg.Pl K → ℕ → GradedMatrixEnd rk R) : Prop :=
  ∃ (i : C.cc ⟶ LevelCochainComplex₄ U ρ) (r : LevelCochainComplex₄ U ρ ⟶ C.cc), Nonempty (Homotopy (i ≫ r) (𝟙 _)) ∧
    ∀ w ∉ S, ∀ j ≤ N, ∃ (t : LevelCochainComplex₄ U ρ ⟶ LevelCochainComplex₄ U ρ) (t' : C.cc ⟶ C.cc), IsHecke w j t ∧
      (∀ q x, (t'.f q).hom x = T w j q *ᵥ x) ∧ Nonempty (Homotopy (t' ≫ i) (i ≫ t))
end coh

section coef
variable {p : ℕ} [Fact p.Prime] (ι : ℂ →+* ℂ_[p])
def IsO (O : Subring ℂ_[p]) : Prop := ∃ E : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] E ∧
  ∀ x, x ∈ O ↔ x ∈ E ∧ ‖x‖ ≤ 1
def WittExtendedSubring (O : Subring ℂ_[p]) : Subring ℂ_[p] := O ⊔ WittSubring p
def IsHighestWeightRep₂ {L : Type} [Field L] {N d : ℕ} (a : Fin N → ℤ) (ξ : GL (Fin N) L →* Matrix (Fin d) (Fin d) L) : Prop :=
  (∃ (m : ℕ) (P : Fin d → Fin d → MvPolynomial (Fin N × Fin N) L), ∀ g i j,
    ξ g i j * g.val.det ^ m = MvPolynomial.eval (fun x => g.val x.1 x.2) (P i j)) ∧
  (∀ W : Submodule L (Fin d → L), (∀ g, ∀ v ∈ W, ξ g *ᵥ v ∈ W) → W = ⊥ ∨ W = ⊤) ∧
  ∃ v ≠ 0, ∀ b : GL (Fin N) L, b.val.BlockTriangular id → ξ b *ᵥ v = (∏ i, b.val i i ^ a i) • v
variable (K : IntermediateField ℚ Qb) [NumberField K]
def Under (v : QPlace) (w : RamanujanSelberg.Pl K) : Prop := w.asIdeal = v.ideal.under (𝓞 K)
def auxiliaryObject₂ (S : Set QPlace) : Set (RamanujanSelberg.Pl K) := {w | ∃ v ∈ S, Under K v w}
variable {K} {N : ℕ}
def IsLat (k : (K →+* ℂ) → Fin N → ℤ) (O : Subring ℂ_[p]) {δ : Type} [Fintype δ] [DecidableEq δ]
    (V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]) : Prop :=
  (∀ σ, StrictAnti (k σ)) ∧ (∀ g, (∀ w, cpt w g ∈ RamanujanSelberg.KO w N) → ∀ a b, V g a b ∈ O) ∧
  ∃ (d : (K →+* ℂ) → ℕ) (ξ : ∀ σ, GL (Fin N) ℂ_[p] →* Matrix (Fin (d σ)) (Fin (d σ)) ℂ_[p])
    (e : (K →+* ℂ) → FiniteAdeles₈ K →+* ℂ_[p]) (X : Matrix δ (∀ σ, Fin (d σ)) ℂ_[p]) (Y : Matrix (∀ σ, Fin (d σ)) δ ℂ_[p]),
    (∀ σ, IsHighestWeightRep₂ (fun i => k σ i + (i.val + 1) - ((N : ℤ) + 1) / 2) (ξ σ)) ∧
    (∀ σ, Continuous (e σ) ∧ ∀ x : K, e σ (algebraMap K (FiniteAdeles₈ K) x) = ι (σ x)) ∧ X * Y = 1 ∧ Y * X = 1 ∧
    ∀ g, V g = X * (Matrix.of fun a b : ∀ σ, Fin (d σ) => ∏ σ, ξ σ (GeneralLinearGroup.map (e σ) g⁻¹) (b σ) (a σ)) * Y
def IsLevelK (S₁ : Set (RamanujanSelberg.Pl K)) (U : Subgroup (FiniteAdelicGeneralLinear₂ K N)) {R : Type} [CommRing R] (κ : U →* Rˣ) : Prop :=
  ∃ J J' : ∀ w : RamanujanSelberg.Pl K, Subgroup (GL (Fin N) (w.adicCompletion K)),
    (∀ w, IsOpen (J w : Set (GL (Fin N) (w.adicCompletion K))) ∧ J w ≤ RamanujanSelberg.KO w N ∧
      IsOpen (J' w : Set (GL (Fin N) (w.adicCompletion K)))) ∧ (∀ w ∉ S₁, J w = RamanujanSelberg.KO w N) ∧
    (∃ w, ∀ g ∈ J w, IsOfFinOrder g → g = 1) ∧ (∀ g, g ∈ U ↔ ∀ w, cpt w g ∈ J w) ∧
    ∀ u : U, (∀ w ∈ S₁, cpt w u.1 ∈ J' w) → κ u = 1
def IsCoef {O : Subring ℂ_[p]} {δ R : Type} [Fintype δ] [DecidableEq δ] [CommRing R] [Algebra O R]
    (V : FiniteAdelicGeneralLinear₂ K N → Matrix δ δ ℂ_[p]) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (κ : U →* Rˣ) (ρ : Representation R U (δ → R)) : Prop :=
  ∀ (u : U) (V₀ : Matrix δ δ O), V₀.map O.subtype = V u.1 → ∀ x, ρ u x = (κ u : R) • (V₀.map (algebraMap O R) *ᵥ x)
def HasWeights₂ (π : Form) (K : IntermediateField ℚ Qb) {N : ℕ} (k : (K →+* ℂ) → Fin N → ℤ) : Prop :=
  π.G = K.fixingSubgroup ∧ π.N = N ∧
  ∀ g : GQ, π.wt g = Finset.univ.image (k (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap K Qb))))
def Eig {R L : Type} [CommRing R] [Field L] (c : ℂ_[p] →+* L) (S : Set QPlace) {rk : ℕ → ℕ} (C : MatrixComplex₂ R rk)
    (T : RamanujanSelberg.Pl K → ℕ → GradedMatrixEnd rk R) (q : ℕ) (y : R →+* L) (π : Form) : Set (Fin (rk q) → L) :=
  {x | (C.d q).map y *ᵥ x = 0 ∧ ∀ v ∉ S, ∀ w, Under K v w → ∀ j ≤ π.N, ∃ n : ℕ, ((T w j q).map y -
    (c ((-1) ^ j * (Ideal.absNorm w.asIdeal : ℂ_[p]) ^ (j * (π.N - j) / 2) * (π.H ι v).coeff j)) • 1) ^ n *ᵥ x ∈ C.Bd y q}
def deg (K : IntermediateField ℚ Qb) (N : ℕ) : ℕ := N * (N - 1) * Module.finrank ℚ K / 4
def IsMeas (G : Subgroup GQ) (S : Set QPlace) (O : Subring ℂ_[p]) (θ : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) : Prop :=
  (∀ f, IsFn G S f → ∀ r : ℝ, (∀ g ∈ G, ‖f g‖ ≤ r) → ‖θ f‖ ≤ r) ∧
  ∀ f, IsFn G S f → (∀ g ∈ G, f g ∈ WittSubring p) → θ f ∈ WittExtendedSubring O
def IsCC (π : Form) (ω : GQ → ℂ_[p]) : Prop := IsChar π.G Set.univ ω ∧
  ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → ω φ = -(π.H ι v).coeff π.N
def eps (p : ℕ) [Fact p.Prime] (g : GQ) : ℂ_[p] := algebraMap ℚ_[p] ℂ_[p]
  (((cyclotomicCharacter Qb p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) : ℚ_[p])
end coef

section op
variable {p : ℕ} [Fact p.Prime] (B : Base p)
structure Geo (star : Bool) (Mx : Set QPlace) where
  K : IntermediateField ℚ Qb
  [nf : NumberField K]
  le : K.fixingSubgroup ≤ B.E
  N : ℕ
  odd : Odd N
  S : Set QPlace
  T : Set QPlace
  mod : B.IsModulus star K.fixingSubgroup S T
  k : (K →+* ℂ) → Fin N → ℤ
  O : Subring ℂ_[p]
  isO : IsO O
  nd : ℕ
  V : FiniteAdelicGeneralLinear₂ K N → Matrix (Fin nd) (Fin nd) ℂ_[p]
  lat : IsLat B.ι k O V
  rk : ℕ → ℕ
attribute [instance] Geo.nf
variable {B} {star : Bool} {Mx : Set QPlace}
abbrev Geo.G (G : Geo B star Mx) : Subgroup GQ := G.K.fixingSubgroup
abbrev Geo.q (G : Geo B star Mx) : ℕ := deg G.K G.N
def Geo.Crit (G : Geo B star Mx) (Φ : Set GQ) (χ : GQ → ℂ_[p]) : Prop := ∃ α : Form, α.G = G.G ∧ α.IsPadicAvatar B.ι χ ∧
  ∀ g : GQ, ∀ a ∈ α.wt g, ∀ i, 1 ≤ G.k (Qb.toC.comp ((g : Qb →+* Qb).comp (algebraMap G.K Qb))) i + a ↔ g ∈ Φ
def Geo.Has (G : Geo B star Mx) (π : Form) : Prop := HasWeights₂ π G.K G.k ∧ ∀ v ∉ G.S, π.Unr v
structure Lev (G : Geo B star Mx) where
  R : Type
  [cr : CommRing R]
  [alg : Algebra G.O R]
  nb : ℕ
  b : Module.Basis (Fin nb) G.O R
  U : Subgroup (FiniteAdelicGeneralLinear₂ G.K G.N)
  κ : U →* Rˣ
  lev : IsLevelK (auxiliaryObject₂ G.K (G.S \ Mx)) U κ
  ρ : Representation R U (Fin G.nd → R)
  coef : IsCoef (O := G.O) G.V κ ρ
  C : MatrixComplex₂ R G.rk
  Tm : RamanujanSelberg.Pl G.K → ℕ → GradedMatrixEnd G.rk R
  summ : Summand U ρ (auxiliaryObject₂ G.K G.S) C Tm
attribute [instance] Lev.cr Lev.alg
variable {G : Geo B star Mx} (D : Lev G) {L : Type} [NormedField L] (c : ℂ_[p] →+* L) {I : Type}
abbrev Lev.GradedEndomorphismCoordinates (L : Type) : Type := ∀ i, Fin (G.rk i) → Fin (G.rk i) → Fin D.nb → L
def Lev.push (e : D.GradedEndomorphismCoordinates L) {A : Type} [CommRing A] [Algebra L A] (y : D.R →+* A) : GradedMatrixEnd G.rk A :=
  fun i => Matrix.of fun a a' => ∑ β, e i a a' β • y (D.b β)
def Lev.IsCoefficientAlgebraMap {A : Type} [CommRing A] [Algebra L A] (y : D.R →+* A) : Prop :=
  ∀ o : G.O, y (algebraMap _ _ o) = algebraMap L A (c o)
def Lev.Chain (e : D.GradedEndomorphismCoordinates L) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra L A] (y : D.R →+* A), D.IsCoefficientAlgebraMap c y → D.C.Chain y (D.push e y)
abbrev Lev.E (y : D.R →+* L) (π : Form) : Set (Fin (G.rk G.q) → L) := Eig B.ι c G.S D.C D.Tm G.q y π
def Lev.OccursInComplex (y : D.R →+* L) (π : Form) : Prop := D.IsCoefficientAlgebraMap c y ∧ G.Has π ∧ ∃ x ∈ D.E c y π, x ∉ D.C.Bd y G.q
def Lev.Acts (e : D.GradedEndomorphismCoordinates L) (y : D.R →+* L) (π : Form) (s : L) : Prop :=
  ∀ x ∈ D.E c y π, D.push e y G.q *ᵥ x - s • x ∈ D.C.Bd y G.q
abbrev Lev.Lift (I : Type) : Type := I → D.GradedEndomorphismCoordinates ((GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p])
def Lev.Integral (Z : D.Lift I) : Prop := ∀ m i a a' β, IsMeas G.G G.S G.O (Z m i a a' β)
def Lev.val (Z : D.Lift I) (f : GQ → ℂ_[p]) (t : I → L) : D.GradedEndomorphismCoordinates L := fun i a a' β => ∑' m, c (Z m i a a' β f) * t m
def Lev.Katz (Z : D.Lift Unit) : Prop := D.Integral Z ∧
  (∀ f, IsFn G.G G.S f → D.Chain (RingHom.id _) (D.val (RingHom.id _) Z f fun _ => 1)) ∧
  ∀ χ π π' y, IsChar G.G G.S χ → π.IsTwist B.ι χ π' → π'.Critical (B.type star) → D.OccursInComplex (RingHom.id _) y π →
    D.Acts (RingHom.id _) (D.val (RingHom.id _) Z χ fun _ => 1) y π (π'.Val B.ι (B.type star) (fun _ => B.Ω) G.S G.T) ∧
    π'.IsBracket G.S G.T (π'.bracket G.S G.T)
variable (B)
def KatzOp : Prop := ∀ star (G : Geo B star ∅) (D : Lev G), ∃ Z, D.Katz Z
end op

section flip
open PadicHodge ArtinSoluble.P
variable {p : ℕ} [Fact p.Prime] {B : Base p} (F : Flip B)
def IsRes (ι : ℂ →+* ℂ_[p]) (res : Γ p →* GQ) : Prop :=
  ∀ s (x : Qb) (y : Qp p), (y : ℂ_[p]) = ι (Qb.toC x) → ((s y : Qp p) : ℂ_[p]) = ι (Qb.toC (res s x))
def Ine (s : Γ p) : Prop := ∀ (x : Qp p) (n : ℕ), ¬ p ∣ n → x ^ n = 1 → s x = x
structure LocDat (p : ℕ) [Fact p.Prime] where
  f : ℕ
  two : 2 ≤ f
  n : ℕ
  H : Fin n → Subgroup (Γ p)
  ext : ∀ w, IsExt f (H w)
  up : Fin n → Bool
  k : Fin n → Γ p → Finset ℤ
  N : ℕ
  d : Fin n → ℕ
  V : ∀ w, GL (Fin N) ℂ_[p] → Matrix (Fin (d w)) (Fin (d w)) ℂ_[p]
  V_one : ∀ w, V w 1 = 1
  O : Subring ℂ_[p]
abbrev LocDat.Ch (l : LocDat p) : Type := Fin l.n → Γ p → (Qp p)ˣ
def LocDat.IsLocalCharacter (l : LocDat p) (χ : l.Ch) : Prop := ∀ w, ArtinSoluble.P.IsChar (l.H w) (χ w)
def LocDat.Dom (l : LocDat p) (τ : ZMod l.f) (a : Fin l.n → Γ p → ℤ) (χ : l.Ch) : Prop :=
  ∀ w s, Over l.f s τ → wt (χ w) s = a w s ∧ ∀ x ∈ l.k w s, if l.up w then x + a w s ≤ 0 else 1 ≤ x + a w s
def LocDat.Agree (l : LocDat p) (χ χ' : l.Ch) : Prop := ∀ w, ∀ s ∈ l.H w, Ine s → χ w s = χ' w s
def LocDat.Tor (l : LocDat p) {σ : Type} (π : Fin l.n → Γ p → σ → ℤ_[p]) : Prop := ∀ w, IsHom (l.H w) (π w)
structure IsLoc (res : Γ p →* GQ) (K : IntermediateField ℚ Qb) [NumberField K] (l : LocDat p)
    (k : (K →+* ℂ) → Fin l.N → ℤ) (O : Subring ℂ_[p]) {δ : Type} (V : FiniteAdelicGeneralLinear₂ K l.N → Matrix δ δ ℂ_[p])
    (g : Fin l.n → GQ) : Prop where
  le : K.fixingSubgroup ≤ F.k
  deg : l.f = resDeg F.k F.v
  ring : IsO l.O ∧ l.O ≤ O
  mem : ∀ w, g w ∈ F.embeddingsOver₂ (if l.up w then F.τ₀ else Qb.conj * F.τ₀)
  grp : ∀ w s, s ∈ l.H w ↔ (g w)⁻¹ * res s * g w ∈ K.fixingSubgroup
  rep : ∀ x ∈ F.embeddingsOver₂ F.τ₀ ∪ F.embeddingsOver₂ (Qb.conj * F.τ₀), ∃! w, ∃ s, ∃ h ∈ K.fixingSubgroup, x = res s * g w * h
  wts : ∀ w s, l.k w s =
    Finset.univ.image (k (Qb.toC.comp (((res s * g w : GQ) : Qb →+* Qb).comp (algebraMap K Qb))))
  tens : ∃ (r : ℕ) (Vr : FiniteAdelicGeneralLinear₂ K l.N → Matrix (Fin r) (Fin r) ℂ_[p]) (x : δ ≃ (∀ w, Fin (l.d w)) × Fin r)
    (e : Fin l.n → FiniteAdeles₈ K →+* ℂ_[p]), (∀ w, Continuous (e w) ∧ ∀ y : K, e w (algebraMap K (FiniteAdeles₈ K) y) = B.ι (Qb.toC (g w y))) ∧
    (∀ u u', (∀ w ∉ auxiliaryObject₂ K F.mixed, cpt w u = cpt w u') → Vr u = Vr u') ∧
    ∀ u, (∀ w, cpt w u ∈ RamanujanSelberg.KO w l.N) → (∀ a b, Vr u a b ∈ O) ∧
      (∀ w a b, l.V w (GeneralLinearGroup.map (e w) u) a b ∈ l.O) ∧
      ∀ a b, V u a b = (∏ w, l.V w (GeneralLinearGroup.map (e w) u) ((x a).1 w) ((x b).1 w)) * Vr u (x a).2 (x b).2
def IsComp (res : Γ p →* GQ) {l : LocDat p} (g : Fin l.n → GQ) (χ : GQ → ℂ_[p]) (χl : l.Ch) : Prop :=
  ∀ w, ∀ s ∈ l.H w, ((χl w s : Qp p) : ℂ_[p]) = χ ((g w)⁻¹ * res s * g w)
def TypeOf (res : Γ p →* GQ) (f n : ℕ) (τ : GQ) : Prop := ∃ s, Over f s (n : ZMod f) ∧ τ⁻¹ * (res s * F.τ₀) ∈ F.k
variable {C : Type} [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (Bd : Boundary p C)
def GaussLe {σ : Type} (r M : ℝ) (a : MvPowerSeries σ C) : Prop := ∀ m, ‖a.coeff m‖ * r ^ m.degree ≤ M
structure LocVec (c : ℂ_[p] →+* C) (l : LocDat p) where
  I : Type
  t : ℕ → l.Ch → I → C
  cst : ℕ → l.Ch → C
  thr : l.Ch → ℕ
  congr : ∀ χ χ', l.Agree χ χ' → (∀ n, t n χ = t n χ' ∧ cst n χ = cst n χ') ∧ thr χ = thr χ'
  cst_ne : ∀ n χ, cst n χ ≠ 0
  hol : ∀ (n : ℕ) (σ : Type) [Fintype σ] (π : Fin l.n → Γ p → σ → ℤ_[p]) (ξ : l.Ch) a, l.Tor π → l.IsLocalCharacter ξ →
    ∀ r : ℝ, 0 < r → r < 1 → ∃ s : I → MvPowerSeries σ C, (∀ i, ConvOn r (s i)) ∧
      (∀ M > 0, ∀ᶠ i in cofinite, GaussLe r M (s i)) ∧ ∀ χ : Chars p σ, (∀ i, ‖coord χ i‖ ≤ r) →
      l.Dom n a (fun w => ξ w * along (π w) χ) → ∀ i, t n (fun w => ξ w * along (π w) χ) i = ev (s i) χ
  bdry : ∀ (σ : Type) [Fintype σ] (π : Fin l.n → Γ p → σ → ℤ_[p]) (ℓ : σ → ℚ_[p]), l.Tor π →
    (∀ w, ∀ s ∈ l.H w, Ine s → ∑ i, ℓ i * π w s i = if l.up w then logEps s else -logEps s) →
    ∃ A : I → MvPowerSeries σ Bd.F, (∀ i m, (A i).coeff m ∈ Bd.O (c '' l.O)) ∧
      (∃ o : Finset C, (o : Set C) ⊆ c '' l.O ∧ ∀ m (k : ℕ), ∀ M > 0, ∀ᶠ i in cofinite, ∃ x ∈ Bd.ball 0 o M,
        ∃ y ∈ Bd.O (c '' l.O), (A i).coeff m = x + (p : Bd.F) ^ k * y) ∧
      ∀ (τ : ZMod l.f) a (χ : Chars p σ), l.Dom τ a (fun w => along (π w) χ) →
        Bd.Null (thr fun w => along (π w) χ) (fun i => ev (A i) χ) ∧
        ∀ n : ℕ, (n : ZMod l.f) = τ → thr (fun w => along (π w) χ) ≤ n → ∀ i, ev (A i) χ ∈ Bd.R n ∧
          Bd.ι n (ev (A i) χ) = cst n (fun w => along (π w) χ) * t n (fun w => along (π w) (Bd.θ ℓ n * χ)) i
def Fits (ι : ℂ →+* ℂ_[p]) (c : ℂ_[p] →+* C) : Prop := (∀ x, ‖c x‖ = ‖x‖) ∧
  (∀ x : PadicAlgCl p, c x = algebraMap _ C x) ∧
  ∀ n : ℕ, ((Bd.ζ n : PadicAlgCl p) : ℂ_[p]) = ι (Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) ^ n))
def Geo.Loc (G : Geo B false F.mixed) (res : Γ p →* GQ) (l : LocDat p) (g : Fin l.n → GQ) : Prop :=
  G.T = B.P false ∧ ∃ h : l.N = G.N, IsLoc F res G.K l (h ▸ G.k) G.O (h ▸ G.V) g
def Lev.Flip {G : Geo B false F.mixed} (D : Lev G) (c : ℂ_[p] →+* C) (res : Γ p →* GQ) {l : LocDat p} (v : LocVec Bd c l)
    (g : Fin l.n → GQ) (β : ℕ → GQ) (sg : ZMod l.f → ℤˣ) (Z : D.Lift v.I) : Prop :=
  D.Integral Z ∧ ∀ (n : ℕ) τ χ χl, TypeOf F res l.f n τ → IsChar G.G G.S χ → IsComp res g χ χl → G.Crit (F.type τ) χ →
    D.Chain c (D.val c Z χ (v.t n χl)) ∧ ∀ π π' y ω, π.IsTwist B.ι χ π' → D.OccursInComplex c y π → IsCC B.ι π' ω →
      D.Acts c (D.val c Z χ (v.t n χl)) y π
        (c (((sg n : ℤ) : ℂ_[p]) * ω (β n) * eps p (β n) ^ (G.N * (G.N - 1) / 2) * F.Val τ π' G.S)) ∧
      π'.IsBracket G.S G.T (π'.bracket G.S G.T)
def FlipOp (c : ℂ_[p] →+* C) (res : Γ p →* GQ) : Prop := ∀ l : LocDat p, ∃ v : LocVec Bd c l,
  ∀ (K : IntermediateField ℚ Qb) (g : Fin l.n → GQ), ∃ (β : ℕ → GQ) (sg : ZMod l.f → ℤˣ), (∀ n, β n ∈ K.fixingSubgroup) ∧
  ∀ G : Geo B false F.mixed, G.K = K → G.Loc F res l g → ∀ D : Lev G, ∃ Z, D.Flip F Bd c res v g β sg Z
def FlipIn (F : Flip B) : Prop := ∀ (C : Type) [NormedField C] [NormedAlgebra (PadicAlgCl p) C] (Bd : Boundary p C)
  (c : ℂ_[p] →+* C) (res : Γ p →* GQ), Fits Bd B.ι c → IsRes B.ι res → FlipOp F Bd c res
end flip
end ArtinGalois.Z
