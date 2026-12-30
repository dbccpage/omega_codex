import Gln.Functoriality.SmallRank.Statements.UnitaryShimura.HeckePolynomials
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
section
open scoped NumberField TensorProduct Matrix Classical ComplexOrder
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} (C : AdConj k)
def IsArch (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (∀ a, ψ (algebraMap k B a) = Matrix.scalar _ (φ a)) ∧ ∀ b, ψ (star b) = (ψ b)ᴴ
structure Inf (k : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] (N : ℕ) where
  φ : Qb →+* ℂ
  ψ : B →+* Matrix (Fin N) (Fin N) ℂ
  arch : IsArch (φ.comp (algebraMap k Qb)) ψ
structure Tri (I : Inf k B N) where
  β : Bˣ
  v : Fin N → ℂ
  x : UnitaryTraceComparison.FiniteAdelicUnits k B
  herm : star (β : B) = β
  line : 0 < (star v ⬝ᵥ (I.ψ β *ᵥ v)).re
  perp : ∀ y : Fin N → ℂ, y ≠ 0 → star v ⬝ᵥ (I.ψ β *ᵥ y) = 0 → (star y ⬝ᵥ (I.ψ β *ᵥ y)).re < 0
  defn : ∀ (φ : k →+* ℂ) (ψ : B →+* Matrix (Fin N) (Fin N) ℂ), IsArch φ ψ →
    InfinitePlace.mk φ ≠ InfinitePlace.mk (I.φ.comp (algebraMap k Qb)) → (ψ β).PosDef
  sim : ∃ ν, Sim C (β : B) x ν
variable {C} {I : Inf k B N}
def Tri.Hom (τ τ' : Tri C I) (γ : Bˣ) (lam : ℂ) (δ : UnitaryTraceComparison.FiniteAdelicUnits k B) : Prop :=
  (∃ c : ℚ, 0 < c ∧ (τ.β : B) = algebraMap k B c * (star (γ : B) * τ'.β * γ)) ∧
    I.ψ γ *ᵥ τ.v = lam • τ'.v ∧ UnitaryTraceComparison.rationalToFiniteAdelicUnits γ * τ.x = τ'.x * δ
def cw {w : Pl k} (ψ : Spl B N w) (δ : UnitarySimilitudeGroupType B C) : Matrix (Fin N) (Fin N) (Ew k w) :=
  ψ (pr B w (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val)
def AtW (w : Pl k) (δ : UnitarySimilitudeGroupType B C) : Prop := ∃ g ∈ LocalUnitarySubgroup₂ B C w, (g.1 : UnitaryTraceComparison.FiniteAdelicUnits k B) = δ.1
def Opp (E₀ : Fld) (w u : Pl k) : Prop := (∃ p : ℕ, p.Prime ∧ (p : 𝓞 k) ∈ w.asIdeal ∧ (p : 𝓞 k) ∈ u.asIdeal) ∧
  ∃ x ∈ w.asIdeal, ((x : k) : Qb) ∈ E₀ ∧ x ∉ u.asIdeal
def IsOppositeCentral (E₀ : Fld) (w : Pl k) (a : ℚ) (δ : UnitarySimilitudeGroupType B C) : Prop := ∃ z : Ad k, (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = z ⊗ₜ[k] 1 ∧
  ∀ u : Pl k, z u = if Opp E₀ w u then (a : Ew k u) else 1
def GoodAt (E₀ : Fld) (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) : Prop :=
  (∀ δ ∈ K, IsIntegralLocalMatrix₂ (cw ψ δ)) ∧ (∀ δ, AtW w δ → IsIntegralLocalMatrix₂ (cw ψ δ) → IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) → δ ∈ K) ∧
  ∀ (a : ℚ) δ, Valued.v (a : Ew k w) = 1 → IsOppositeCentral E₀ w a δ → δ ∈ K
section
variable [NeZero N] {w : Pl k} (ψ : Spl B N w)
def InP (δ : UnitarySimilitudeGroupType B C) : Prop := ∀ i, i ≠ 0 → cw ψ δ i 0 = 0
def ActsTriviallyOnIgusa (E₀ : Fld) (δ : UnitarySimilitudeGroupType B C) : Prop := InP ψ δ ∧ Valued.v (cw ψ δ 0 0) = 1 ∧
  (∀ i j, i ≠ 0 → j ≠ 0 → cw ψ δ i j = if i = j then 1 else 0) ∧
  (∀ u : Pl k, u ≠ w → ¬ Opp E₀ w u → pr B u (δ.1 : UnitaryTraceComparison.FiniteAdelicUnits k B).val = 1) ∧
  ∃ ν, Sim C (1 : B) δ.1 ν ∧ Valued.v (((ν : RationalFiniteAdeles k) : Ad k) w) = 1
def Slope (δ : UnitarySimilitudeGroupType B C) : Prop := InP ψ δ ∧
  ∀ i j, i ≠ 0 → j ≠ 0 → Valued.v (cw ψ δ i j) < Valued.v (cw ψ δ 0 0)
end
variable (C I) in
structure Tower where
  sm : Subgroup (UnitarySimilitudeGroupType B C) → Prop
  small_isOpen_isCompact : ∀ K, sm K → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ IsCompact (K : Set (UnitarySimilitudeGroupType B C))
  sm_conj : ∀ K g, sm K → sm (K.map (MulAut.conj g).toMonoidHom)
  small_cofinal : ∀ K (U : Subgroup (UnitarySimilitudeGroupType B C)), sm K → IsOpen (U : Set (UnitarySimilitudeGroupType B C)) →
    ∃ K' ≤ K ⊓ U, sm K' ∧ ∀ a ∈ K, ∀ b ∈ K', a * b * a⁻¹ ∈ K'
  S : Subgroup (UnitarySimilitudeGroupType B C) → SmallScheme₃
  f : ∀ K, S K ⟶ Sp k
  sp : ∀ K, sm K → SP (N - 1) (f K)
  t : ∀ (g : UnitarySimilitudeGroupType B C) K' K, sm K' → sm K → (∀ a ∈ K', g⁻¹ * a * g ∈ K) → (S K' ⟶ S K)
  t_over : ∀ g K' K h₁ h₂ h₃, t g K' K h₁ h₂ h₃ ≫ f K = f K'
  transition_finiteEtale₂ : ∀ g K' K h₁ h₂ h₃, IsFiniteEtale (t g K' K h₁ h₂ h₃)
  t_comp : ∀ g h K'' K' K h₀ h₁ h₂ h₃ h₄ h₅,
    t g K'' K' h₀ h₁ h₃ ≫ t h K' K h₁ h₂ h₄ = t (g * h) K'' K h₀ h₂ h₅
  t_mem : ∀ g K h₁ h₃, g ∈ K → t g K K h₁ h₁ h₃ = 𝟙 _
  Pt : Type
  act : Pt → UnitarySimilitudeGroupType B C → Pt
  act_one : ∀ p, act p 1 = p
  act_mul : ∀ p g h, act p (g * h) = act (act p g) h
  pt : ∀ K, Pt → Pts (f K) (algebraMap k Qb)
  pt_surj : ∀ K, sm K → Function.Surjective (pt K)
  pt_eq : ∀ K p p', sm K → (pt K p = pt K p' ↔ ∃ a ∈ K, p' = act p a)
  pt_free : ∀ K p a, sm K → a ∈ K → act p a = p → a = 1
  pt_t : ∀ g K' K h₁ h₂ h₃ p, (pt K' p).1 ≫ t g K' K h₁ h₂ h₃ = (pt K (act p g)).1
  Un : Pt → Tri C I → Prop
  un_ex : ∀ p, ∃ τ, Un p τ
  un_iff : ∀ p τ p' τ' (δ : UnitarySimilitudeGroupType B C), Un p τ → Un p' τ' →
    (p = act p' δ ↔ ∃ γ lam, τ.Hom τ' γ lam δ.1)
  hom_property : ∀ p τ τ' γ lam, Un p τ → τ.Hom τ' γ lam 1 → Un p τ'
  cmPoint_algebraic : ∀ (τ : Tri C I) γ lam δ, τ.Hom τ γ lam δ → (minpoly k (γ : B)).natDegree = N → ∃ p, Un p τ
structure Model [NeZero N] (T : Tower C I) (E₀ : Fld) (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k}
    (ψ : Spl B N w) where
  X : SmallScheme₃
  f : X ⟶ Sp (LocalizedIntegers w)
  sp : SP (N - 1) f
  j : T.S K ⟶ X
  pb : IsPullback j (T.f K) f (spectrumMap₂ (LocalizedIntegers.toK w))
  corr : ∀ g K' h₁ h₂ h₃ h₄, ∃ (c : IntegralCorrespondence f) (j' : T.S K' ⟶ c.C),
    IsPullback j' (T.f K') c.g (spectrumMap₂ (LocalizedIntegers.toK w)) ∧ j' ≫ c.c₂ = T.t 1 K' K h₁ h₂ h₃ ≫ j ∧
      j' ≫ c.c₁ = T.t g K' K h₁ h₂ h₄ ≫ j
  red : (v : Over k w) → T.Pt → Pts f v.toRes
  red_spec : ∀ (v : Over k w) p (x : Pts f (LocalizedIntegers.toQ w)), x.1 = (T.pt K p).1 ≫ j → v.Red x (red v p)
  red_surj : ∀ v, Function.Surjective (red v)
  W : Over k w → T.Pt → Submodule (Ew k w) (Fin N → Ew k w)
  W_act : ∀ v p δ, W v (T.act p δ) = (W v p).comap (cw ψ δ).mulVecLin
  W_ne : ∀ v p, W v p ≠ ⊥
  W_red : ∀ v p p', red v p = red v p' →
    Module.finrank (Ew k w) (W v p) = Module.finrank (Ew k w) (W v p')
  frob : ∀ (v : Over k w) p δ c (a : ℕ), AtW w δ → IsIntegralLocalMatrix₂ (cw ψ δ⁻¹) →
    (∀ y : Fin N → Ew k w, (∀ i, Valued.v (y i) ≤ 1) → ∃ y' : Fin N → Ew k w, (∀ i, Valued.v (y' i) ≤ 1) ∧
      cw ψ δ *ᵥ y - y' ∈ W v p) → Valued.v (cw ψ δ).det = WithZero.exp (a : ℤ) →
    IsOppositeCentral E₀ w (((qw w : ℚ) ^ a)⁻¹) c → v.Fr a (red v p) (red v (T.act p (δ * c)))
  Ig : Over k w → T.Pt → T.Pt → Prop
  igusa_standard_line : ∀ v p p', Ig v p p' → W v p = Submodule.span _ {Pi.single 0 1} ∧ W v p' = W v p
  ig_N : ∀ v p δ, W v p = Submodule.span _ {Pi.single 0 1} → ActsTriviallyOnIgusa ψ E₀ δ → Ig v p (T.act p δ)
  ig_symm : ∀ v p p', Ig v p p' → Ig v p' p
  ig_trans : ∀ v p p' p'', Ig v p p' → Ig v p' p'' → Ig v p p''
  ig_act : ∀ v p p' δ, Ig v p p' → InP ψ δ → Ig v (T.act p δ) (T.act p' δ)
  ig_red : ∀ v p p', Ig v p p → Ig v p' p' →
    (red v p = red v p' ↔ ∃ a ∈ K, InP ψ a ∧ Ig v (T.act p a) p')
  ig_free : ∀ v p a, a ∈ K → Ig v p (T.act p a) → ActsTriviallyOnIgusa ψ E₀ a
  lift : ∀ v p δ, Slope ψ δ → Ig v p (T.act p δ) →
    ∃ p' n, Ig v p p' ∧ ActsTriviallyOnIgusa ψ E₀ n ∧ T.act p' (δ * n) = p'
  lift_uniq : ∀ v p p' δ n n', Slope ψ δ → Ig v p p' → ActsTriviallyOnIgusa ψ E₀ n → ActsTriviallyOnIgusa ψ E₀ n' →
    T.act p (δ * n) = p → T.act p' (δ * n') = p' → ∃ m, ActsTriviallyOnIgusa ψ E₀ m ∧ p' = T.act p m
  lie : ∀ (v : Over k w) p (τ : Tri C I) γ (lam : Qb) (δ : UnitarySimilitudeGroupType B C), T.Un p τ → τ.Hom τ γ (I.φ lam) δ.1 → Slope ψ δ →
    (W v p = Submodule.span _ {Pi.single 0 1} ↔ ∀ a : k,
      Valued.v (algebraMap k (Ew k w) a) = Valued.v (cw ψ δ 0 0) → ∃ u : (ClosureValuationRing v.P)ˣ, lam = a * ClosureValuationRing.toQ v.P u)
def Model.Aff [NeZero N] {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
    (M : Model T E₀ K ψ) : Prop := ∀ v : Over k w, ∃ U : M.X.Opens, IsAffine (bc (U.ι ≫ M.f) v.toRes) ∧
  ∀ p, ¬ (⊤ ≤ (M.red v p).1 ⁻¹ᵁ U) → 2 ≤ Module.finrank (Ew k w) (M.W v p)
def ShVar : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
  [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k)
  (S : Finset (Pl k)), Base k E₀ → Unr k → Odd N → 1 < N → Datum B N C S → ∃ (I : Inf k B N) (T : Tower C I),
  (∀ (w : Pl k) (ψ : Spl B N w) (K₁ : Subgroup (UnitarySimilitudeGroupType B C)), SplitE E₀ w → Far S w →
    IsOpen (K₁ : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K₁ : Set (UnitarySimilitudeGroupType B C)) → GoodAt E₀ K₁ ψ →
    ∃ K ≤ K₁, T.sm K ∧ GoodAt E₀ K ψ ∧ Nonempty (Model T E₀ K ψ)) ∧
  ∀ K, T.sm K → (∃ R : Finset (Pl k), ∀ w ∉ R, ∀ ψ : Spl B N w, SplitE E₀ w → GoodAt E₀ K ψ →
      Nonempty (Model T E₀ K ψ)) ∧
    ∀ R : Finset (Pl k), ∃ w ∉ R, ∃ ψ : Spl B N w, SplitE E₀ w ∧ GoodAt E₀ K ψ ∧
      ∃ M : Model T E₀ K ψ, M.Aff
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
section hecke
variable {Γ : Type} [Group Γ] (K : Subgroup Γ) {R V : Type} [Field R] [AddCommGroup V] [Module R V]
def HFn (φ : Γ → ℤ) : Prop := (∀ a ∈ K, ∀ g, φ (a * g) = φ g ∧ φ (g * a) = φ g) ∧
  {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite
def hk (ρ : Γ →* Module.End R V) (φ : Γ → ℤ) : Module.End R V := ∑ᶠ δ : Γ ⧸ K, φ δ.out • ρ δ.out
def conv (φ φ' : Γ → ℤ) (g : Γ) : ℤ := ∑ᶠ δ : Γ ⧸ K, φ δ.out * φ' (δ.out⁻¹ * g)
def subgroupFixedVectors (ρ : Γ →* Module.End R V) : Submodule R V := Representation.invariants (ρ.comp K.subtype)
def trOn (U : Submodule R V) (f : Module.End R V) : R :=
  if h : ∀ x ∈ U, f x ∈ U then LinearMap.trace R U (f.restrict h) else 0
def rt (Γ : Type) [Group Γ] : Γ →* Module.End ℂ (Γ → ℂ) where
  toFun g := LinearMap.funLeft ℂ ℂ (· * g)
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]
def DoubleCosetFunctions (Δ : Subgroup Γ) : Submodule ℂ (Γ → ℂ) := subgroupFixedVectors K (rt Γ) ⊓
  { carrier := {f | ∀ γ ∈ Δ, ∀ x, f (γ * x) = f x}
    add_mem' := fun ha hb γ h x => by simp [ha γ h x, hb γ h x]
    zero_mem' := fun _ _ _ => rfl
    smul_mem' := fun c f hf γ h x => by simp [hf γ h x] }
end hecke
section loc
variable {E : Type} [Field E] [NumberField E] (w : Pl E) (N : ℕ)
abbrev GLw : Type := GL (Fin N) (Ew E w)
def KOs : Subgroup (GLw w N) := Subgroup.closure (IntegralGLSet w N)
def lat (g : GLw w N) : Set (Fin N → Ew E w) := {x | ∃ y : Fin N → Ew E w, (∀ i, Valued.v (y i) ≤ 1) ∧ x = g.val *ᵥ y}
def VanishesOnLatticeClassesMod (D : GLw w N → ℤ) : Prop := ∀ W : Submodule (Ew E w) (Fin N → Ew E w), 2 ≤ Module.finrank (Ew E w) W →
  ∀ g₀ : GLw w N, (∑ᶠ δ : GLw w N ⧸ KOs w N, if W.mkQ '' lat w N δ.out = W.mkQ '' lat w N g₀ ∧
    Valued.v δ.out.val.det = Valued.v g₀.val.det then D δ.out else 0) = 0
def HeckeIndicator₂ (j : ℕ) : GLw w N → ℤ := (HeckeDoubleCoset₂ w N j).indicator 1
def EigV {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) (y : V) (α : Fin N → ℂ) : Prop :=
  y ∈ subgroupFixedVectors (KOs w N) ρ ∧ ∃ t : ℕ → ℂ, (∀ j ≤ N, hk (KOs w N) ρ (HeckeIndicator₂ w N j) y = t j • y) ∧
    hpoly N (qw w) t = ∏ i, (X - Polynomial.C (α i))
structure IsResultantHeckeFunction (D : GLw w N → ℤ) : Prop where
  hf : HFn (KOs w N) D
  kill : VanishesOnLatticeClassesMod w N D
  kill' : VanishesOnLatticeClassesMod w N fun g => D g⁻¹
  eig : ∃ c : ℂ, c ≠ 0 ∧ ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : GLw w N →* Module.End ℂ V) y α,
    EigV w N ρ y α → hk (KOs w N) ρ D y = (c * ∏ i, ∏ j, ((qw w : ℂ) * α i - α j)) • y
end loc
def StC : Prop := ∀ (E : Type) [Field E] [NumberField E] (w : Pl E) (N : ℕ), ∃ D, IsResultantHeckeFunction w N D

variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N}
variable (B C) in
def Del : Subgroup (UnitarySimilitudeGroupType B C) := ((UnitaryTraceComparison.rationalToFiniteAdelicUnits (E := k) (B := B)).range).subgroupOf (GUs B C)
def cwG {w : Pl k} (ψ : Spl B N w) : UnitarySimilitudeGroupType B C →* GLw w N :=
  (Units.map ψ.toRingEquiv.toRingHom.toMonoidHom).comp ((UnitaryTraceComparison.prF w).comp (GUs B C).subtype)
def upW (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w) (D : GLw w N → ℤ) (δ : UnitarySimilitudeGroupType B C) : ℤ :=
  if ∃ a, AtW w a ∧ a⁻¹ * δ ∈ K then D (cwG ψ δ) else 0
section
variable [NeZero N] (K : Subgroup (UnitarySimilitudeGroupType B C)) {w : Pl k} (ψ : Spl B N w)
def MM : Subgroup (UnitarySimilitudeGroupType B C) := Subgroup.closure {δ | InP ψ δ ∧ ∀ j, j ≠ 0 → cw ψ δ 0 j = 0}
def IsUni (n : UnitarySimilitudeGroupType B C) : Prop := AtW w n ∧ ∀ i j, i ≠ 0 ∨ j = 0 → cw ψ n i j = if i = j then 1 else 0
def LineStabiliser : Subgroup (UnitarySimilitudeGroupType B C) := Subgroup.closure {a | a ∈ K ∧ ∀ i, i ≠ 0 → Valued.v (cw ψ a i 0) < 1}
def ct (φ : UnitarySimilitudeGroupType B C → ℤ) (m : MM (C := C) ψ) : ℤ :=
  ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, if ∃ n, IsUni ψ n ∧ ((n * m.1 : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C ⧸ K) = δ then φ δ.out else 0
def IsUOperatorElement (E₀ : Fld) (r : ℕ) (u : MM (C := C) ψ) (c : UnitarySimilitudeGroupType B C) : Prop := IsOppositeCentral E₀ w (((qw w : ℚ) ^ r)⁻¹) c ∧
  AtW w (u.1 * c⁻¹) ∧ Valued.v (cw ψ u.1 0 0) = WithZero.exp (r : ℤ) ∧
  ∀ i j, i ≠ 0 → j ≠ 0 → cw ψ u.1 i j = if i = j then 1 else 0
structure Ext (f : MM (C := C) ψ → ℤ) (F : UnitarySimilitudeGroupType B C → ℤ) : Prop where
  hf : HFn (K.subgroupOf (MM ψ)) f
  sl : ∀ m, f m ≠ 0 → Slope ψ m.1
  hF : HFn (LineStabiliser K ψ) F
  res : ∀ m : MM ψ, Slope ψ m.1 → F m.1 = f m
  supp : ∀ g, F g ≠ 0 → ∃ a ∈ LineStabiliser K ψ, ∃ b ∈ LineStabiliser K ψ, ∃ m : MM ψ, Slope ψ m.1 ∧ g = a * m.1 * b
end
section
variable [NeZero N] {T : Tower C I} {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}
  (M : Model T E₀ K ψ) (v : Over k w)
def Model.Kills (φ : UnitarySimilitudeGroupType B C → ℤ) : Prop := ∀ p, 2 ≤ Module.finrank (Ew k w) (M.W v p) → ∀ z,
  (∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K, if M.red v (T.act p δ.out) = z then φ δ.out else 0) = 0
def Model.fix (φ : UnitarySimilitudeGroupType B C → ℤ) (r : ℕ) : ℤ := ∑ᶠ z, ∑ᶠ δ : UnitarySimilitudeGroupType B C ⧸ K,
  if v.Fr r (M.red v (T.act (M.red_surj v z).choose δ.out)) z then φ δ.out else 0
def Model.ordinaryFixedPointCount (f : MM (C := C) ψ → ℤ) : ℤ := ∑ᶠ z, if h : ∃ p, M.Ig v p p ∧ M.red v p = z then
  ∑ᶠ a : MM ψ ⧸ K.subgroupOf (MM ψ), if M.red v (T.act h.choose a.out.1) = z then f a.out else 0 else 0
end
structure Hyp (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] (N : ℕ) (C : AdConj k) (S : Finset (Pl k)) : Prop where
  base : Base k E₀
  odd : Odd N
  one : 1 < N
  dat : Datum B N C S
  unr : Unr k
def ForallShimuraModels (P : ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (I : Inf k B N)
    (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w), Model T E₀ K ψ → Over k w → Prop) :
    Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
    (I : Inf k B N) (T : Tower C I) (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (M : Model T E₀ K ψ)
    (v : Over k w), Hyp k E₀ B N C S → T.sm K → SplitE E₀ w → GoodAt E₀ K ψ →
    P k E₀ B N C I T K w ψ M v
def FixedPointsReduceToOrdinary : Prop := ForallShimuraModels fun _ E₀ _ _ B _ _ _ _ _ N _ C _ _ K w ψ M v =>
  (∀ D, HFn (KOs w N) D → HFn K (upW K ψ D) ∧ (VanishesOnLatticeClassesMod w N D → M.Kills v (upW K ψ D))) ∧
  (∀ φ φ', HFn K φ → HFn K φ' → HFn K (conv K φ φ') ∧ (M.Kills v φ' → M.Kills v (conv K φ φ'))) ∧
  (∀ r, ∃ u, ∃ c : UnitarySimilitudeGroupType B C, IsUOperatorElement ψ E₀ r u c) ∧
  ∀ φ, HFn K φ → (M.Kills v φ → ∀ r u c, IsUOperatorElement ψ E₀ r u c → M.fix v φ r = M.ordinaryFixedPointCount v fun m => ct K ψ φ (m * u⁻¹)) ∧
    ∀ᶠ r in atTop, ∀ u c, IsUOperatorElement ψ E₀ r u c → ∃ F, Ext K ψ (fun m => ct K ψ φ (m * u⁻¹)) F
def OrdinaryFixedPointsDefiniteComparison : Prop := ForallShimuraModels fun _ _ _ _ B _ _ _ _ _ _ _ C _ _ K _ ψ M v =>
  ∀ f F, Ext K ψ f F → (M.ordinaryFixedPointCount v f : ℂ) = trOn (DoubleCosetFunctions (LineStabiliser K ψ) (Del B C)) (hk (LineStabiliser K ψ) (rt _) F)
def ConstU (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) : Prop :=
  (∀ f ∈ P, ∃ K : Subgroup (UnitarySimilitudeGroupType B C), IsOpen (K : Set (UnitarySimilitudeGroupType B C)) ∧ f ∈ DoubleCosetFunctions K (Del B C)) ∧ P ≠ ⊥ ∧
  (∀ g, ∀ f ∈ P, rt _ g f ∈ P) ∧ ∀ P' ≤ P, (∀ g, ∀ f ∈ P', rt _ g f ∈ P') → P' = ⊥ ∨ P' = P
def IsInc {w : Pl k} (ψ : Spl B N w) (a : GLw w N →* UnitarySimilitudeGroupType B C) : Prop := ∀ g, AtW w (a g) ∧ cwG ψ (a g) = g
def ParahoricToSphericalLevel : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
    (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) D φ r u c F,
    Hyp k E₀ B N C S → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → SplitE E₀ w →
    GoodAt E₀ K ψ → ConstU P → IsResultantHeckeFunction w N D → HFn K φ → IsUOperatorElement ψ E₀ r u c →
    Ext K ψ (fun m => ct K ψ (conv K φ (upW K ψ D)) (m * u⁻¹)) F →
    (P ⊓ subgroupFixedVectors K (rt _) = ⊥ → trOn (P ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _)) (hk (LineStabiliser K ψ) (rt _) F) = 0) ∧
    ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
      trOn (P ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _)) (hk (LineStabiliser K ψ) (rt _) F) = (∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r) *
        trOn (P ⊓ subgroupFixedVectors K (rt _)) (hk K (rt _) (conv K φ (upW K ψ D)) * rt _ c)
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup Polynomial Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
def ParahoricToSphericalLevelPos : Prop := ∀ (k E₀ : Fld) [NumberField k] [IsCMField k] (B : Type) [DivisionRing B] [Algebra k B]
    [StarRing B] [StarModule k B] [FiniteDimensional k B] (N : ℕ) [NeZero N] (C : AdConj k) (S : Finset (Pl k))
    (K : Subgroup (UnitarySimilitudeGroupType B C)) (w : Pl k) (ψ : Spl B N w) (P : Submodule ℂ (UnitarySimilitudeGroupType B C → ℂ)) D φ r u c F,
    Hyp k E₀ B N C S → IsOpen (K : Set (UnitarySimilitudeGroupType B C)) → IsCompact (K : Set (UnitarySimilitudeGroupType B C)) → SplitE E₀ w →
    GoodAt E₀ K ψ → ConstU P → IsResultantHeckeFunction w N D → HFn K φ → 0 < r → IsUOperatorElement ψ E₀ r u c →
    Ext K ψ (fun m => ct K ψ (conv K φ (upW K ψ D)) (m * u⁻¹)) F →
    (P ⊓ subgroupFixedVectors K (rt _) = ⊥ → trOn (P ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _)) (hk (LineStabiliser K ψ) (rt _) F) = 0) ∧
    ∀ a y α, IsInc ψ a → y ∈ P → y ≠ 0 → EigV w N ((rt _).comp a) y α →
      trOn (P ⊓ subgroupFixedVectors (LineStabiliser K ψ) (rt _)) (hk (LineStabiliser K ψ) (rt _) F) = (∑ i, ((qw w : ℂ) ^ (N - 1) / α i) ^ r) *
        trOn (P ⊓ subgroupFixedVectors K (rt _)) (hk K (rt _) (conv K φ (upW K ψ D)) * rt _ c)
theorem parahoricToSphericalLevel'_of (h : ParahoricToSphericalLevel) : ParahoricToSphericalLevelPos := fun k E₀ _ _ B _ _ _ _ _ N _ C S K w ψ P D φ r u c F a b c' d e f g h' _ =>
  h k E₀ B N C S K w ψ P D φ r u c F a b c' d e f g h'
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {Γ : Type} [Group Γ] (K : Subgroup Γ)

def CosetHeckeOperator (φ : Γ → ℤ) : (Γ ⧸ K →₀ ℤ) →ₗ[ℤ] (Γ ⧸ K →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x =>
    ∑ᶠ δ : Γ ⧸ K, φ δ.out • Finsupp.single ((x.out * δ.out : Γ) : Γ ⧸ K) (1 : ℤ)

def fn (X : Γ ⧸ K →₀ ℤ) (g : Γ) : ℤ := X (g : Γ ⧸ K)

theorem fs_apply {α M : Type} (f : α → (M →₀ ℤ)) (hf : (Function.support f).Finite) (z : M) :
    (∑ᶠ a, f a) z = ∑ᶠ a, f a z := by
  rw [finsum_eq_sum _ hf, Finsupp.finsetSum_apply, finsum_eq_sum_of_support_subset]
  intro a ha
  simp only [Set.Finite.coe_toFinset, Function.mem_support] at ha ⊢
  exact fun h => ha (by rw [h]; rfl)

variable {K}
theorem out_smul (g : Γ) (δ : Γ ⧸ K) : ∃ k ∈ K, (g • δ).out = g * δ.out * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (g * δ.out)
  refine ⟨k, k.2, ?_⟩
  have : g • δ = ((g * δ.out : Γ) : Γ ⧸ K) := by
    conv_lhs => rw [← QuotientGroup.out_eq' δ]
    rfl
  rw [this, hk]

theorem out_mk (g : Γ) : ∃ k ∈ K, ((g : Γ ⧸ K)).out = g * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K g
  exact ⟨k, k.2, hk⟩

theorem mk_eq_iff {a b : Γ} : (a : Γ ⧸ K) = b ↔ a⁻¹ * b ∈ K := QuotientGroup.eq

theorem Hk_single_one_apply {φ : Γ → ℤ} (hφ : HFn K φ) (x z : Γ ⧸ K) :
    CosetHeckeOperator K φ (Finsupp.single x 1) z = φ (x.out⁻¹ * z.out) := by
  rw [CosetHeckeOperator, Finsupp.linearCombination_single, one_smul, fs_apply]
  · have e : ∀ δ : Γ ⧸ K, (φ δ.out • Finsupp.single ((x.out * δ.out : Γ) : Γ ⧸ K) (1 : ℤ)) z =
        if δ = ((x.out⁻¹ * z.out : Γ) : Γ ⧸ K) then φ (x.out⁻¹ * z.out) else 0 := fun δ => by
      rw [Finsupp.smul_apply, Finsupp.single_apply]
      by_cases h : δ = ((x.out⁻¹ * z.out : Γ) : Γ ⧸ K)
      · subst h
        obtain ⟨k, hk, e⟩ := out_mk (K := K) (x.out⁻¹ * z.out)
        have h1 : ((x.out * (((x.out⁻¹ * z.out : Γ) : Γ ⧸ K)).out : Γ) : Γ ⧸ K) = z := by
          rw [e, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, QuotientGroup.mk_mul_of_mem _ hk,
            QuotientGroup.out_eq']
        rw [if_pos h1, if_pos rfl, e, (hφ.1 k hk _).2, smul_eq_mul, mul_one]
      · rw [if_neg h]
        have : ¬ ((x.out * δ.out : Γ) : Γ ⧸ K) = z := fun h1 => h (by
          rw [← QuotientGroup.out_eq' δ, mk_eq_iff]
          rw [← QuotientGroup.out_eq' z, mk_eq_iff] at h1
          simpa [mul_assoc] using h1)
        rw [if_neg this, smul_zero]
    simp_rw [e]
    rw [finsum_eq_single _ ((x.out⁻¹ * z.out : Γ) : Γ ⧸ K) fun δ h => if_neg h, if_pos rfl]
  · refine hφ.2.subset fun δ h => ?_
    simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
    exact fun h' => h (by rw [h', zero_smul])

theorem Hk_apply_eq_sum {φ : Γ → ℤ} (hφ : HFn K φ) (y : Γ ⧸ K →₀ ℤ) (z : Γ ⧸ K) :
    CosetHeckeOperator K φ y z = y.sum fun x c => c * φ (x.out⁻¹ * z.out) := by
  conv_lhs => rw [← Finsupp.sum_single y]
  rw [map_finsuppSum, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [show Finsupp.single x (y x) = y x • Finsupp.single x (1 : ℤ) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
    map_smul, Finsupp.smul_apply, Hk_single_one_apply hφ, smul_eq_mul]

theorem sum_eq_finsum (y : Γ ⧸ K →₀ ℤ) (f : Γ ⧸ K → ℤ) :
    (y.sum fun x c => c * f x) = ∑ᶠ x, y x * f x := by
  rw [Finsupp.sum, finsum_eq_sum_of_support_subset]
  intro x hx
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff] at hx ⊢
  exact fun h => hx (by rw [h, zero_mul])

theorem cosetHeckeOperator_cosetHeckeOperator_single {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) (x z : Γ ⧸ K) :
    CosetHeckeOperator K φ (CosetHeckeOperator K ψ (Finsupp.single x 1)) z = conv K ψ φ (x.out⁻¹ * z.out) := by
  rw [Hk_apply_eq_sum hφ, sum_eq_finsum]
  simp_rw [Hk_single_one_apply hψ]
  rw [conv, ← finsum_comp_equiv (MulAction.toPerm x.out : Equiv.Perm (Γ ⧸ K))]
  refine finsum_congr fun δ => ?_
  obtain ⟨k, hk, e⟩ := out_smul (K := K) x.out δ
  simp only [MulAction.toPerm_apply]
  rw [e, show x.out⁻¹ * (x.out * δ.out * k) = δ.out * k by group, (hψ.1 k hk _).2,
    show (x.out * δ.out * k)⁻¹ * z.out = k⁻¹ * (δ.out⁻¹ * (x.out⁻¹ * z.out)) by group,
    (hφ.1 _ (inv_mem hk) _).1]

theorem Hk_comm_of_conv_comm {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) (h : conv K ψ φ = conv K φ ψ) :
    CosetHeckeOperator K φ ∘ₗ CosetHeckeOperator K ψ = CosetHeckeOperator K ψ ∘ₗ CosetHeckeOperator K φ := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  ext z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  rw [cosetHeckeOperator_cosetHeckeOperator_single hφ hψ, cosetHeckeOperator_cosetHeckeOperator_single hψ hφ, h]

end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC
variable {Γ : Type} [Group Γ] {K : Subgroup Γ}

theorem conv_left {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) {a : Γ} (ha : a ∈ K) (g : Γ) :
    conv K φ ψ (a * g) = conv K φ ψ g := by
  rw [conv, conv, ← finsum_comp_equiv (MulAction.toPerm a : Equiv.Perm (Γ ⧸ K))]
  refine finsum_congr fun δ => ?_
  obtain ⟨k, hk, e⟩ := out_smul (K := K) a δ
  simp only [MulAction.toPerm_apply]
  rw [e, (hφ.1 k hk _).2, (hφ.1 a ha _).1, show (a * δ.out * k)⁻¹ * (a * g) = k⁻¹ * (δ.out⁻¹ * g) by group,
    (hψ.1 _ (inv_mem hk) _).1]

theorem conv_right {φ ψ : Γ → ℤ} (hψ : HFn K ψ) {a : Γ} (ha : a ∈ K) (g : Γ) :
    conv K φ ψ (g * a) = conv K φ ψ g := by
  simp only [conv, ← mul_assoc, (hψ.1 a ha _).2]

section theta
variable (θ : Γ → Γ) (hm : ∀ a b, θ (a * b) = θ b * θ a) (hi : ∀ a, θ (θ a) = a)
  (hK : ∀ k ∈ K, θ k ∈ K)
include hm in
theorem th_one : θ 1 = 1 := by
  have := hm 1 1
  rw [one_mul] at this
  exact (mul_eq_left.1 this.symm)
include hm in
theorem th_inv (a : Γ) : θ a⁻¹ = (θ a)⁻¹ := by
  have := hm a⁻¹ a
  rw [inv_mul_cancel, th_one θ hm] at this
  exact eq_inv_of_mul_eq_one_right this.symm

def tau (u : Γ ⧸ K) : Γ ⧸ K := (((θ u.out)⁻¹ : Γ) : Γ ⧸ K)
include hm hi hK in
theorem tau_inv (u : Γ ⧸ K) : tau θ (tau θ u) = u := by
  obtain ⟨k, hk, e⟩ := out_mk (K := K) (θ u.out)⁻¹
  rw [tau, tau, e, hm, th_inv θ hm, hi, mul_inv_rev, inv_inv]
  conv_rhs => rw [← QuotientGroup.out_eq' u]
  exact QuotientGroup.mk_mul_of_mem _ (inv_mem (hK k hk))

include hm hi hK in
theorem conv_theta {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) (g : Γ) :
    conv K φ ψ (θ g) = conv K (ψ ∘ θ) (φ ∘ θ) g := by
  let e : Equiv.Perm (Γ ⧸ K) := (Function.Involutive.toPerm _ (tau_inv θ hm hi hK)).trans
    (MulAction.toPerm (θ g))
  rw [conv, conv, ← finsum_comp_equiv e]
  refine finsum_congr fun u => ?_
  obtain ⟨k, hk, e1⟩ := out_smul (K := K) (θ g) (tau θ u)
  obtain ⟨k', hk', e2⟩ := out_mk (K := K) (θ u.out)⁻¹
  have e0 : e u = θ g • tau θ u := rfl
  simp only [e0, Function.comp_apply]
  rw [e1, tau, e2, (hφ.1 k hk _).2, show θ g * ((θ u.out)⁻¹ * k') = θ g * (θ u.out)⁻¹ * k' by group,
    (hφ.1 k' hk' _).2, show (θ g * (θ u.out)⁻¹ * k' * k)⁻¹ * θ g = (k⁻¹ * k'⁻¹) * θ u.out by group,
    (hψ.1 _ (mul_mem (inv_mem hk) (inv_mem hk')) _).1, hm, th_inv θ hm, mul_comm]

include hm hi hK in
theorem gelfand (hC : ∀ g, ∃ a ∈ K, ∃ b ∈ K, θ g = a * g * b) {φ ψ : Γ → ℤ} (hφ : HFn K φ)
    (hψ : HFn K ψ) : conv K φ ψ = conv K ψ φ := by
  have inv : ∀ f : Γ → ℤ, HFn K f → f ∘ θ = f := fun f hf => funext fun g => by
    obtain ⟨a, ha, b, hb, e⟩ := hC g
    rw [Function.comp_apply, e, (hf.1 b hb _).2, (hf.1 a ha _).1]
  funext g
  obtain ⟨a, ha, b, hb, e⟩ := hC g
  have h1 : conv K φ ψ g = conv K φ ψ (θ g) := by rw [e, conv_right hψ hb, conv_left hφ hψ ha]
  rw [h1, conv_theta θ hm hi hK hφ hψ, inv _ hψ, inv _ hφ]
end theta

theorem conv_inv {φ ψ : Γ → ℤ} (hφ : HFn K φ) (hψ : HFn K ψ) (g : Γ) :
    conv K φ ψ g⁻¹ = conv K (fun x => ψ x⁻¹) (fun x => φ x⁻¹) g :=
  conv_theta (K := K) (fun x => x⁻¹) (fun a b => mul_inv_rev a b) inv_inv (fun _ h => inv_mem h) hφ hψ g

def lam (a : Γ) : (Γ ⧸ K →₀ ℤ) →ₗ[ℤ] (Γ ⧸ K →₀ ℤ) := Finsupp.lmapDomain ℤ ℤ (a • ·)

theorem lam_apply (a : Γ) (X : Γ ⧸ K →₀ ℤ) (z : Γ ⧸ K) : lam a X z = X (a⁻¹ • z) := by
  have := Finsupp.mapDomain_apply_of_injective (MulAction.injective a) X (a⁻¹ • z)
  rw [smul_inv_smul] at this
  exact this

theorem Hk_comp_lam {φ : Γ → ℤ} (hφ : HFn K φ) (a : Γ) : CosetHeckeOperator K φ ∘ₗ lam a = lam a ∘ₗ CosetHeckeOperator K φ := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  ext z
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  have h0 : lam a (Finsupp.single x (1 : ℤ)) = Finsupp.single (a • x) 1 := by
    simp [lam, Finsupp.mapDomain_single]
  rw [lam_apply, h0, Hk_single_one_apply hφ, Hk_single_one_apply hφ]
  obtain ⟨k, hk, e⟩ := out_smul (K := K) a x
  obtain ⟨k', hk', e'⟩ := out_smul (K := K) a⁻¹ z
  rw [e, e', show (a * x.out * k)⁻¹ * z.out = k⁻¹ * (x.out⁻¹ * a⁻¹ * z.out) by group,
    (hφ.1 _ (inv_mem hk) _).1, show x.out⁻¹ * (a⁻¹ * z.out * k') = x.out⁻¹ * a⁻¹ * z.out * k' by group,
    (hφ.1 _ hk' _).2]

section ev
variable {R V : Type} [Field R] [AddCommGroup V] [Module R V]

def CosetLinearCombination (ρ : Γ →* Module.End R V) (y : V) : (Γ ⧸ K →₀ ℤ) →ₗ[ℤ] V :=
  Finsupp.linearCombination ℤ fun δ => ρ δ.out y

theorem heckeOperator_apply_of_finite (ρ : Γ →* Module.End R V) {φ : Γ → ℤ} (hφ : {δ : Γ ⧸ K | φ δ.out ≠ 0}.Finite) (y : V) :
    hk K ρ φ y = ∑ᶠ δ : Γ ⧸ K, φ δ.out • ρ δ.out y := by
  have h1 : (Function.support fun δ : Γ ⧸ K => φ δ.out • ρ δ.out).Finite := hφ.subset fun δ h => by
    simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
    exact fun h' => h (by rw [h', zero_smul])
  have h2 : (Function.support fun δ : Γ ⧸ K => φ δ.out • ρ δ.out y).Finite := h1.subset fun δ h => by
    simp only [Function.mem_support] at h ⊢
    exact fun h' => h (by rw [← LinearMap.smul_apply, h', LinearMap.zero_apply])
  rw [hk, finsum_eq_sum _ h1, finsum_eq_sum _ h2, LinearMap.sum_apply]
  refine Finset.sum_subset (fun δ h => ?_) (fun δ _ h => ?_) |>.symm
  · simp only [Set.Finite.mem_toFinset, Function.mem_support] at h ⊢
    exact fun h' => h (by rw [← LinearMap.smul_apply, h', LinearMap.zero_apply])
  · simp only [Set.Finite.mem_toFinset, Function.mem_support, not_not] at h
    rw [LinearMap.smul_apply, h]

theorem eval_cosetHeckeOperator_of_eigenvector (ρ : Γ →* Module.End R V) {y : V} (hy : ∀ k ∈ K, ρ k y = y) {φ : Γ → ℤ} (hφ : HFn K φ)
    {t : R} (ht : hk K ρ φ y = t • y) (X : Γ ⧸ K →₀ ℤ) : CosetLinearCombination ρ y (CosetHeckeOperator K φ X) = t • CosetLinearCombination ρ y X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, smul_add]
  | single x c =>
    rw [show Finsupp.single x c = c • Finsupp.single x (1 : ℤ) by rw [Finsupp.smul_single, smul_eq_mul, mul_one],
      map_zsmul, map_zsmul, map_zsmul, smul_comm t c]
    congr 1
    have hs : (Function.support fun δ : Γ ⧸ K =>
        φ δ.out • Finsupp.single ((x.out * δ.out : Γ) : Γ ⧸ K) (1 : ℤ)).Finite := hφ.2.subset fun δ h => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
      exact fun h' => h (by rw [h', zero_smul])
    rw [CosetLinearCombination, CosetHeckeOperator, Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul,
      map_finsum _ hs]
    have e : ∀ δ : Γ ⧸ K, (Finsupp.linearCombination ℤ fun δ : Γ ⧸ K => ρ δ.out y)
        (φ δ.out • Finsupp.single ((x.out * δ.out : Γ) : Γ ⧸ K) (1 : ℤ)) = ρ x.out (φ δ.out • ρ δ.out y) := by
      intro δ
      obtain ⟨k, hk, e⟩ := out_mk (K := K) (x.out * δ.out)
      rw [map_zsmul, Finsupp.linearCombination_single, one_smul, e, map_mul, map_mul,
        Module.End.mul_apply, Module.End.mul_apply, hy k hk, map_zsmul]
    simp_rw [e]
    rw [← map_finsum _ ((hφ.2.subset fun δ h => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at h ⊢
      exact fun h' => h (by rw [h', zero_smul])) : (Function.support fun δ : Γ ⧸ K => φ δ.out • ρ δ.out y).Finite),
      ← heckeOperator_apply_of_finite ρ hφ.2, ht, map_smul]

theorem hk_fn_eq_Ev (ρ : Γ →* Module.End R V) (X : Γ ⧸ K →₀ ℤ) (y : V) : hk K ρ (fn K X) y = CosetLinearCombination ρ y X := by
  have hf : {δ : Γ ⧸ K | fn K X δ.out ≠ 0}.Finite := X.support.finite_toSet.subset fun δ h => by
    simp only [fn, QuotientGroup.out_eq', Set.mem_ofPred_eq] at h
    simpa using h
  rw [heckeOperator_apply_of_finite ρ hf, CosetLinearCombination, Finsupp.linearCombination_apply, Finsupp.sum, finsum_eq_sum_of_support_subset (s := X.support)]
  · simp [fn]
  · intro δ h
    simp only [Function.mem_support, fn, QuotientGroup.out_eq', Finset.mem_coe, Finsupp.mem_support_iff] at h ⊢
    exact fun h' => h (by rw [h', zero_smul])
end ev
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC

def UniversalHeckePolynomial₂ (N q : ℕ) : (MvPolynomial ℕ ℤ)[X] := hpoly N q fun j => MvPolynomial.X j
def Pres (N q : ℕ) : MvPolynomial ℕ ℤ := resultant (UniversalHeckePolynomial₂ N q) ((UniversalHeckePolynomial₂ N q).comp (C (q : MvPolynomial ℕ ℤ) * X)) N N

theorem hpoly_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (N q : ℕ) (t : ℕ → R) :
    (hpoly N q t).map f = hpoly N q (f ∘ t) := by
  simp [hpoly, Polynomial.map_sum, Polynomial.map_monomial]

theorem natDeg_hpoly {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) : (hpoly N q t).natDegree ≤ N := by
  unfold hpoly
  refine natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_monomial_le _).trans (Nat.sub_le _ _)

theorem natDeg_comp {R : Type} [CommRing R] (N q : ℕ) (t : ℕ → R) (c : R) :
    ((hpoly N q t).comp (C c * X)).natDegree ≤ N := by
  refine natDegree_comp_le.trans ?_
  have : (C c * X).natDegree ≤ 1 := (natDegree_C_mul_le _ _).trans natDegree_X_le
  calc _ ≤ N * 1 := Nat.mul_le_mul (natDeg_hpoly N q t) this
    _ = N := mul_one N

theorem Pres_aeval {R : Type} [CommRing R] (N q : ℕ) (τ : ℕ → R) :
    MvPolynomial.aeval τ (Pres N q) = resultant (hpoly N q τ) ((hpoly N q τ).comp (C (q : R) * X)) N N := by
  have e0 : MvPolynomial.aeval τ (Pres N q) = (MvPolynomial.aeval τ).toRingHom (Pres N q) := rfl
  have e1 : ((MvPolynomial.aeval τ).toRingHom ∘ fun j => (MvPolynomial.X j : MvPolynomial ℕ ℤ)) = τ := by funext j; simp
  have e2 : (C (q : MvPolynomial ℕ ℤ) * X).map (MvPolynomial.aeval τ).toRingHom = C (q : R) * X := by simp
  rw [e0, Pres, ← resultant_map_map, UniversalHeckePolynomial₂, hpoly_map, Polynomial.map_comp, hpoly_map, e1, e2]

theorem Pres_zero {R : Type} [CommRing R] {N : ℕ} (hN : N ≠ 0) (q : ℕ) (τ : ℕ → R) (x : R)
    (h1 : (hpoly N q τ).eval x = 0) (h2 : (hpoly N q τ).eval ((q : R) * x) = 0) :
    MvPolynomial.aeval τ (Pres N q) = 0 := by
  rw [Pres_aeval]
  obtain ⟨p, p', -, -, e⟩ := exists_mul_add_mul_eq_C_resultant (hpoly N q τ)
    ((hpoly N q τ).comp (C (q : R) * X)) (natDeg_hpoly N q τ) (natDeg_comp N q τ _) (Or.inl hN)
  have := congrArg (Polynomial.eval x) e
  rw [eval_C, eval_add, eval_mul, eval_mul, eval_comp, h1] at this
  simp only [eval_mul, eval_C, eval_X] at this
  rw [h2] at this
  rw [← this]; ring

theorem Pres_eig {N : ℕ} (q : ℕ) (t : ℕ → ℂ) (α : Fin N → ℂ) (h : hpoly N q t = ∏ i, (X - C (α i))) :
    MvPolynomial.aeval t (Pres N q) = ∏ i, ∏ j, ((q : ℂ) * α i - α j) := by
  rw [Pres_aeval, h]
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin N)), (X - C (α i)).Monic := fun i _ => monic_X_sub_C _
  have hd : (∏ i, (X - C (α i))).natDegree = N := by
    rw [natDegree_prod_of_monic _ _ hm]; simp
  have hg : ((∏ i, (X - C (α i))).comp (C (q : ℂ) * X)).natDegree ≤ N := by
    refine natDegree_comp_le.trans ?_
    rw [hd]
    calc _ ≤ N * 1 := Nat.mul_le_mul le_rfl ((natDegree_C_mul_le _ _).trans natDegree_X_le)
      _ = N := mul_one N
  conv_lhs => enter [3]; rw [← hd]
  rw [resultant_prod_left _ _ _ _ (by simp) hg]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hg, eval_comp]
  simp [eval_prod]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC

structure CommutingSubset (B R : Type) [CommRing B] [Ring R] [Algebra B R] where
  s : Set R
  comm : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a

section
variable {B R : Type} [CommRing B] [Ring R] [Algebra B R]
def CommutingSubset.A (c : CommutingSubset B R) : Type := Algebra.adjoin B c.s
instance (c : CommutingSubset B R) : CommRing c.A := Algebra.adjoinCommRingOfComm B (fun a_ ha_ b_ hb_ _ => (c.comm) a_ ha_ b_ hb_)
def CommutingSubset.algI (c : CommutingSubset B R) : Algebra B c.A := inferInstanceAs (Algebra B (Algebra.adjoin B c.s))
def CommutingSubset.val (c : CommutingSubset B R) : c.A →+* R where
  toFun x := x.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
def CommutingSubset.mkA (c : CommutingSubset B R) (x : R) (hx : x ∈ Algebra.adjoin B c.s) : c.A := ⟨x, hx⟩
theorem CommutingSubset.val_mk (c : CommutingSubset B R) (x : R) (hx : x ∈ Algebra.adjoin B c.s) : c.val (c.mkA x hx) = x := rfl
theorem CommutingSubset.val_mem (c : CommutingSubset B R) (a : c.A) : c.val a ∈ Algebra.adjoin B c.s := a.2
theorem CommutingSubset.val_inj (c : CommutingSubset B R) : Function.Injective c.val := fun _ _ h => Subtype.ext h
end

section
variable {B₁ B₂ M₁ M₂ : Type} [CommRing B₁] [CommRing B₂] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module B₁ M₁] [Module B₂ M₂]

theorem val_aeval_C (c₁ : CommutingSubset B₁ (Module.End B₁ M₁)) (τ : ℕ → c₁.A) (a : ℤ) (x : M₁) :
    c₁.val (MvPolynomial.aeval τ (MvPolynomial.C a)) x = a • x := by
  rw [MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ c₁.A) a, map_intCast, Module.End.intCast_apply]

theorem inter (c₁ : CommutingSubset B₁ (Module.End B₁ M₁)) (c₂ : CommutingSubset B₂ (Module.End B₂ M₂)) (π : M₁ →+ M₂)
    (τ₁ : ℕ → c₁.A) (τ₂ : ℕ → c₂.A) (h : ∀ j x, π (c₁.val (τ₁ j) x) = c₂.val (τ₂ j) (π x))
    (Q : MvPolynomial ℕ ℤ) (x : M₁) :
    π (c₁.val (MvPolynomial.aeval τ₁ Q) x) = c₂.val (MvPolynomial.aeval τ₂ Q) (π x) := by
  induction Q using MvPolynomial.induction_on generalizing x with
  | C a => rw [val_aeval_C, val_aeval_C, map_zsmul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Module.End.mul_apply]
    rw [hp, h]

theorem eig_aeval {V : Type} [AddCommGroup V] [Module ℂ V] (c₁ : CommutingSubset B₁ (Module.End B₁ M₁)) (π : M₁ →+ V)
    (τ₁ : ℕ → c₁.A) (t : ℕ → ℂ) (h : ∀ j x, π (c₁.val (τ₁ j) x) = t j • π x)
    (Q : MvPolynomial ℕ ℤ) (x : M₁) :
    π (c₁.val (MvPolynomial.aeval τ₁ Q) x) = MvPolynomial.aeval t Q • π x := by
  induction Q using MvPolynomial.induction_on generalizing x with
  | C a =>
    rw [val_aeval_C, map_zsmul, MvPolynomial.aeval_C, eq_intCast (algebraMap ℤ ℂ) a, Int.cast_smul_eq_zsmul]
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq, add_smul]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Module.End.mul_apply]
    rw [hp, h, smul_smul]
end

theorem pres_homog {A : Type} [CommRing A] (N q : ℕ) (z : A) (τ : ℕ → A) :
    MvPolynomial.aeval (fun j => z * τ j) (Pres N q) = z ^ (2 * N) * MvPolynomial.aeval τ (Pres N q) := by
  rw [Pres_aeval, Pres_aeval]
  have e : hpoly N q (fun j => z * τ j) = C z * hpoly N q τ := by
    simp only [hpoly, Finset.mul_sum, C_mul_monomial]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1; ring
  rw [e, mul_comp, C_comp, resultant_C_mul_left, resultant_C_mul_right]; ring
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
open Polynomial
noncomputable section
namespace UnitarySimilitudeShimura
namespace CC

theorem triangular_add_one (b : ℕ) : (b + 1) * (b + 1 - 1) / 2 = b * (b - 1) / 2 + b := by
  have : (b + 1).choose 2 = b + b.choose 2 := by simpa using Nat.choose_succ_succ' b 1
  rw [← Nat.choose_two_right, ← Nat.choose_two_right]
  omega
theorem triangular_add_two₂ (b : ℕ) : (b + 2) * (b + 2 - 1) / 2 = b * (b - 1) / 2 + 2 * b + 1 := by
  have := triangular_add_one (b + 1)
  rw [show b + 1 + 1 = b + 2 by omega] at this
  rw [this, triangular_add_one]; omega

variable {A : Type} [CommRing A]

theorem eval_hpoly (N q : ℕ) (t : ℕ → A) (x : A) : (hpoly N q t).eval x =
    ∑ j ∈ Finset.range (N + 1), ((-1) ^ j * (q : A) ^ (j * (j - 1) / 2) * x ^ (N - j)) * t j := by
  simp only [hpoly, eval_finset_sum, eval_monomial]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem sum_T (n : ℕ) (u β γ T a : ℕ → A) (f : A) (hu : ∀ b, n < b → u b = 0) (h0 : T 0 = u 0)
    (h1 : T 1 = u 1 + β 0 * (f * u 0))
    (h2 : ∀ b, T (b + 1 + 1) = u (b + 1 + 1) + β (b + 1) * (f * u (b + 1)) + γ b * (f * f * u b)) :
    ∑ j ∈ Finset.range (n + 3), a j * T j =
      ∑ b ∈ Finset.range (n + 1), (a b + a (b + 1) * β b * f + a (b + 2) * γ b * f * f) * u b := by
  have e0 : ∑ j ∈ Finset.range (n + 3), a j * u j = ∑ b ∈ Finset.range (n + 1), a b * u b := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hu (n + 1) (by omega), hu (n + 2) (by omega)]; simp
  have e1 : ∑ j ∈ Finset.range (n + 2), a (j + 1) * (β j * (f * u j)) =
      ∑ b ∈ Finset.range (n + 1), a (b + 1) * (β b * (f * u b)) := by
    rw [Finset.sum_range_succ, hu (n + 1) (by omega)]; simp
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at e0 ⊢
  rw [Finset.sum_range_succ'] at e1
  simp only [h2, h1, h0, mul_add, Finset.sum_add_distrib, zero_add] at e0 e1 ⊢
  simp only [add_mul, Finset.sum_add_distrib]
  have e3 : ∑ b ∈ Finset.range (n + 1), a (b + 2) * γ b * f * f * u b =
      ∑ b ∈ Finset.range (n + 1), a (b + 1 + 1) * (γ b * (f * f * u b)) :=
    Finset.sum_congr rfl fun b _ => by ring_nf
  have e4 : ∑ b ∈ Finset.range (n + 1), a (b + 1) * β b * f * u b =
      ∑ b ∈ Finset.range (n + 1), a (b + 1) * (β b * (f * u b)) :=
    Finset.sum_congr rfl fun b _ => by ring
  rw [e3, e4, ← e0, ← e1]
  ring

theorem vanish1 (n qn : ℕ) (u T : ℕ → A) (f lam : A) (hu : ∀ b, n < b → u b = 0) (h0 : T 0 = u 0)
    (h1 : T 1 = u 1 + ((qn : A) ^ n + (qn : A) ^ (n + 1)) * (f * u 0))
    (h2 : ∀ b, T (b + 2) = u (b + 2) + ((qn : A) ^ (n - b - 1) + (qn : A) ^ (n - b)) * (f * u (b + 1)) +
      ((qn : A) ^ (n - b) * (qn : A) ^ (n - b)) * (f * f * u b))
    (hlam : (lam - (qn : A) ^ n) * (lam - (qn : A) ^ (n + 1)) = 0) :
    (hpoly (n + 2) qn T).eval (lam * f) = 0 := by
  rw [eval_hpoly, sum_T n u (fun b => (qn : A) ^ (n - b) + (qn : A) ^ (n + 1 - b))
    (fun b => (qn : A) ^ (n - b) * (qn : A) ^ (n - b)) T _ f hu h0 (by simpa using h1) (fun b => by
      rw [h2 b, show n - (b + 1) = n - b - 1 by omega, show n + 1 - (b + 1) = n - b by omega])]
  refine Finset.sum_eq_zero fun b hb => ?_
  obtain ⟨e, rfl⟩ : ∃ e, n = b + e := ⟨n - b, by have := Finset.mem_range.1 hb; omega⟩
  have x1 : b + e + 2 - b = e + 2 := by omega
  have x2 : b + e + 2 - (b + 1) = e + 1 := by omega
  have x3 : b + e + 2 - (b + 2) = e := by omega
  have x4 : b + e - b = e := by omega
  have x5 : b + e + 1 - b = e + 1 := by omega
  rw [x1, x2, x3, x4, x5, triangular_add_one, triangular_add_two₂]
  have : (-1) ^ b * (qn : A) ^ (b * (b - 1) / 2) * (lam * f) ^ (e + 2) +
      (-1) ^ (b + 1) * (qn : A) ^ (b * (b - 1) / 2 + b) * (lam * f) ^ (e + 1) *
        ((qn : A) ^ e + (qn : A) ^ (e + 1)) * f +
      (-1) ^ (b + 2) * (qn : A) ^ (b * (b - 1) / 2 + 2 * b + 1) * (lam * f) ^ e *
        ((qn : A) ^ e * (qn : A) ^ e) * f * f = 0 := by
    linear_combination ((-1) ^ b * (qn : A) ^ (b * (b - 1) / 2) * (lam * f) ^ e * f ^ 2) * hlam
  rw [this, zero_mul]

theorem vanish2 (n qn : ℕ) (u T : ℕ → A) (f y mu : A) (hu : ∀ b, n < b → u b = 0) (h0 : T 0 = u 0)
    (h1 : T 1 = u 1 + ((qn : A) ^ n + (qn : A) ^ (n + 1)) * (f * u 0))
    (h2 : ∀ b, T (b + 2) = u (b + 2) + ((qn : A) ^ (n - b - 1) + (qn : A) ^ (n - b)) * (f * u (b + 1)) +
      ((qn : A) ^ (n - b) * (qn : A) ^ (n - b)) * (f * f * u b))
    (hy : y * f = mu) (hmu : (mu - 1) * (mu - (qn : A)) = 0) :
    (hpoly (n + 2) qn fun j => T (n + 2 - j)).eval y = 0 := by
  rw [eval_hpoly]
  have hre : ∑ j ∈ Finset.range (n + 2 + 1), ((-1) ^ j * (qn : A) ^ (j * (j - 1) / 2) * y ^ (n + 2 - j)) *
        T (n + 2 - j) = ∑ j ∈ Finset.range (n + 3),
      (fun i => (-1) ^ (n + 2 - i) * (qn : A) ^ ((n + 2 - i) * (n + 2 - i - 1) / 2) * y ^ i) j * T j := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    simp only [show n + 2 + 1 - 1 - j = n + 2 - j by omega, show n + 2 - (n + 2 - j) = j by omega]
  rw [hre, sum_T n u (fun b => (qn : A) ^ (n - b) + (qn : A) ^ (n + 1 - b))
    (fun b => (qn : A) ^ (n - b) * (qn : A) ^ (n - b)) T _ f hu h0 (by simpa using h1) (fun b => by
      rw [h2 b, show n - (b + 1) = n - b - 1 by omega, show n + 1 - (b + 1) = n - b by omega])]
  refine Finset.sum_eq_zero fun b hb => ?_
  obtain ⟨e, rfl⟩ : ∃ e, n = b + e := ⟨n - b, by have := Finset.mem_range.1 hb; omega⟩
  have x1 : b + e + 2 - b = e + 2 := by omega
  have x2 : b + e + 2 - (b + 1) = e + 1 := by omega
  have x3 : b + e + 2 - (b + 2) = e := by omega
  have x4 : b + e - b = e := by omega
  have x5 : b + e + 1 - b = e + 1 := by omega
  simp only [x1, x2, x3, x4, x5, triangular_add_one, triangular_add_two₂]
  have : (-1) ^ (e + 2) * (qn : A) ^ (e * (e - 1) / 2 + e + (e + 1)) * y ^ b +
      (-1) ^ (e + 1) * (qn : A) ^ (e * (e - 1) / 2 + e) * y ^ (b + 1) *
        ((qn : A) ^ e + (qn : A) ^ (e + 1)) * f +
      (-1) ^ e * (qn : A) ^ (e * (e - 1) / 2) * y ^ (b + 2) *
        ((qn : A) ^ e * (qn : A) ^ e) * f * f = 0 := by
    linear_combination ((-1) ^ e * (qn : A) ^ (e * (e - 1) / 2) * y ^ b * (qn : A) ^ (2 * e) *
      (y * f + mu - 1 - (qn : A))) * hy +
      ((-1) ^ e * (qn : A) ^ (e * (e - 1) / 2) * y ^ b * (qn : A) ^ (2 * e)) * hmu
  rw [this, zero_mul]
end CC
end UnitarySimilitudeShimura
end
end
section
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
section
variable {α β : Type}

theorem fs_eq (f : α → ℤ) (s : Finset α) (h : ∀ a, f a ≠ 0 → a ∈ s) : ∑ᶠ a, f a = ∑ a ∈ s, f a :=
  finsum_eq_sum_of_support_subset f fun a ha => h a ha

theorem fs_comm (F : α → β → ℤ) (s : Finset α) (t : Finset β) (h : ∀ a b, F a b ≠ 0 → a ∈ s ∧ b ∈ t) :
    ∑ᶠ a, ∑ᶠ b, F a b = ∑ᶠ b, ∑ᶠ a, F a b := by
  have e1 : ∀ a, ∑ᶠ b, F a b = ∑ b ∈ t, F a b := fun a => fs_eq _ t fun b hb => (h a b hb).2
  have e2 : ∀ b, ∑ᶠ a, F a b = ∑ a ∈ s, F a b := fun b => fs_eq _ s fun a ha => (h a b ha).1
  simp_rw [e1, e2]
  rw [fs_eq _ s, fs_eq _ t, Finset.sum_comm]
  · intro b hb
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
    exact (h a b ha).2
  · intro a ha
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
    exact (h a b hb).1

theorem fs_fibre (g : α → ℤ) (hg : (Function.support g).Finite) (ρ : α → β) (P : β → Prop)
    (h : ∀ b, ∑ᶠ a, (if ρ a = b then g a else 0) = 0) : ∑ᶠ a, (if P (ρ a) then g a else 0) = 0 := by
  set s := hg.toFinset
  have hs : ∀ a, g a ≠ 0 → a ∈ s := fun a ha => hg.mem_toFinset.2 ha
  rw [fs_eq _ s fun a ha => hs a (by intro e; simp [e] at ha),
    ← Finset.sum_fiberwise_of_maps_to (g := ρ) (t := s.image ρ) (fun a ha => Finset.mem_image_of_mem _ ha)]
  refine Finset.sum_eq_zero fun b _ => ?_
  have hb := h b
  rw [fs_eq _ s fun a ha => hs a (by intro e; simp [e] at ha)] at hb
  rw [Finset.sum_filter]
  by_cases hP : P b
  · refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) hb
    by_cases h1 : ρ a = b
    · rw [if_pos h1, if_pos h1, if_pos (h1 ▸ hP)]
    · rw [if_neg h1, if_neg h1]
  · refine Finset.sum_eq_zero fun a _ => ?_
    by_cases h1 : ρ a = b
    · rw [if_pos h1, if_neg (h1 ▸ hP)]
    · rw [if_neg h1]
end

section
variable {Γ : Type} [Group Γ] (K : Subgroup Γ)

def IsRightInvariantUnder₂ {β : Type} (f : Γ → β) : Prop := ∀ g, ∀ a ∈ K, f (g * a) = f g

theorem isRightInvariantUnder_out {β : Type} {f : Γ → β} (hf : IsRightInvariantUnder₂ K f) (g : Γ) : f ((g : Γ ⧸ K).out) = f g := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K g
  rw [e, hf g h h.2]

theorem mk_out_mul (g : Γ) : ∃ a ∈ K, ((g : Γ ⧸ K).out) = g * a := by
  obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul K g
  exact ⟨h, h.2, e⟩

theorem fs_lmul {M : Type} [AddCommMonoid M] {F : Γ → M} (hF : IsRightInvariantUnder₂ K F) (a : Γ) :
    ∑ᶠ δ : Γ ⧸ K, F (a * δ.out) = ∑ᶠ δ : Γ ⧸ K, F δ.out := by
  have e : ∀ δ : Γ ⧸ K, F (a * δ.out) = F ((MulAction.toPerm a : Equiv.Perm (Γ ⧸ K)) δ).out := by
    intro δ
    change _ = F (a • δ).out
    have : a • δ = ((a * δ.out : Γ) : Γ ⧸ K) := by
      conv_lhs => rw [← QuotientGroup.out_eq' δ]
      rfl
    rw [this, isRightInvariantUnder_out K hF]
  simp_rw [e]
  exact finsum_comp_equiv (MulAction.toPerm a) (f := fun δ : Γ ⧸ K => F δ.out)

theorem hr {φ : Γ → ℤ} (h : HFn K φ) : IsRightInvariantUnder₂ K φ := fun g a ha => (h.1 a ha g).2
theorem hl {φ : Γ → ℤ} (h : HFn K φ) (a : Γ) (ha : a ∈ K) (g : Γ) : φ (a * g) = φ g := (h.1 a ha g).1

theorem hfin {φ : Γ → ℤ} (h : HFn K φ) : ∃ s : Finset (Γ ⧸ K), ∀ δ : Γ ⧸ K, φ δ.out ≠ 0 → δ ∈ s :=
  ⟨h.2.toFinset, fun _ hδ => h.2.mem_toFinset.2 hδ⟩

theorem conv_supp {φ φ' : Γ → ℤ} (h : HFn K φ) (h' : HFn K φ') :
    ∃ s : Finset (Γ ⧸ K), ∀ δ γ : Γ ⧸ K, φ δ.out * φ' (δ.out⁻¹ * γ.out) ≠ 0 → δ ∈ s ∧ γ ∈ s := by
  obtain ⟨s, hs⟩ := hfin K h
  obtain ⟨t, ht⟩ := hfin K h'
  refine ⟨s ∪ Finset.image₂ (fun δ ε : Γ ⧸ K => ((δ.out * ε.out : Γ) : Γ ⧸ K)) s t, fun δ γ hne => ?_⟩
  have h1 : φ δ.out ≠ 0 := left_ne_zero_of_mul hne
  have h2 : φ' (δ.out⁻¹ * γ.out) ≠ 0 := right_ne_zero_of_mul hne
  refine ⟨Finset.mem_union_left _ (hs δ h1), Finset.mem_union_right _ ?_⟩
  set ε : Γ ⧸ K := ((δ.out⁻¹ * γ.out : Γ) : Γ ⧸ K)
  have hε : φ' ε.out ≠ 0 := by rw [isRightInvariantUnder_out K (hr K h')]; exact h2
  refine Finset.mem_image₂.2 ⟨δ, hs δ h1, ε, ht ε hε, ?_⟩
  obtain ⟨a, ha, e⟩ := mk_out_mul K (δ.out⁻¹ * γ.out)
  rw [e, ← mul_assoc, mul_inv_cancel_left, QuotientGroup.mk_mul_of_mem _ ha, QuotientGroup.out_eq']

theorem heckeFunction_convolution {φ φ' : Γ → ℤ} (h : HFn K φ) (h' : HFn K φ') : HFn K (conv K φ φ') := by
  refine ⟨fun a ha g => ⟨?_, ?_⟩, ?_⟩
  · unfold conv
    have hF : IsRightInvariantUnder₂ K fun x => φ x * φ' (x⁻¹ * (a * g)) := fun x b hb => by
      dsimp only
      rw [(hr K h) x b hb, mul_inv_rev, mul_assoc, (hl K h') _ (inv_mem hb)]
    rw [← fs_lmul K hF a]
    refine finsum_congr fun δ => ?_
    rw [(hl K h) a ha, mul_inv_rev, mul_assoc, inv_mul_cancel_left]
  · unfold conv
    refine finsum_congr fun δ => ?_
    rw [← mul_assoc, (hr K h') _ a ha]
  · obtain ⟨s, hs⟩ := conv_supp K h h'
    refine s.finite_toSet.subset fun γ hγ => ?_
    simp only [Set.mem_ofPred_eq, conv] at hγ
    obtain ⟨δ, hδ⟩ : ∃ δ : Γ ⧸ K, φ δ.out * φ' (δ.out⁻¹ * γ.out) ≠ 0 := by
      by_contra hc; push Not at hc; exact hγ (by simp [hc])
    exact (hs δ γ hδ).2

def FibreSumsVanish {X Y : Type} (act : X → Γ → X) (ρ : X → Y) (S : Set X) (φ : Γ → ℤ) : Prop :=
  ∀ x ∈ S, ∀ z, ∑ᶠ δ : Γ ⧸ K, (if ρ (act x δ.out) = z then φ δ.out else 0) = 0

theorem kl_conv {X Y : Type} (act : X → Γ → X) (ρ : X → Y) (S : Set X)
    (hmul : ∀ x g g', act x (g * g') = act (act x g) g') (hS : ∀ x ∈ S, ∀ g, act x g ∈ S)
    (hK : ∀ x, ∀ a ∈ K, ρ (act x a) = ρ x) {φ φ' : Γ → ℤ} (h : HFn K φ) (h' : HFn K φ')
    (hk : FibreSumsVanish K act ρ S φ') : FibreSumsVanish K act ρ S (conv K φ φ') := by
  intro x hx z
  obtain ⟨s, hs⟩ := conv_supp K h h'
  have e1 : ∀ γ : Γ ⧸ K, (if ρ (act x γ.out) = z then conv K φ φ' γ.out else 0) =
      ∑ᶠ δ : Γ ⧸ K, if ρ (act x γ.out) = z then φ δ.out * φ' (δ.out⁻¹ * γ.out) else 0 := by
    intro γ; split_ifs <;> simp [conv]
  simp_rw [e1]
  rw [fs_comm _ s s fun γ δ hne => by
    have : φ δ.out * φ' (δ.out⁻¹ * γ.out) ≠ 0 := by intro e; simp [e] at hne
    exact (hs δ γ this).symm]
  refine finsum_eq_zero_of_forall_eq_zero fun δ => ?_
  have hG : IsRightInvariantUnder₂ K fun y => if ρ (act x y) = z then φ δ.out * φ' (δ.out⁻¹ * y) else 0 := by
    intro y a ha; dsimp only; simp only [hmul x y a, hK _ a ha, ← mul_assoc, (hr K h') _ a ha]
  rw [← fs_lmul K hG δ.out]
  simp only [inv_mul_cancel_left, hmul]
  have := hk _ (hS x hx δ.out) z
  have e2 : ∀ γ : Γ ⧸ K, (if ρ (act (act x δ.out) γ.out) = z then φ δ.out * φ' γ.out else 0) =
      φ δ.out * (if ρ (act (act x δ.out) γ.out) = z then φ' γ.out else 0) := fun γ => by
    split_ifs <;> simp
  simp_rw [e2]
  rw [← mul_finsum, this, mul_zero]
end
end B1
end UnitarySimilitudeShimura
end
end
section
open CategoryTheory AlgebraicGeometry IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
open scoped Classical
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1

theorem isSeparated_of_smoothProjective {R : Type} [CommRing R] {X : SmallScheme₃} {f : X ⟶ Sp R} {d : ℕ} (h : SP d f) :
    IsSeparated f := by
  obtain ⟨M, i, hi, e⟩ := h.2
  subst e
  haveI := IsSeparated.of_isAffineHom i
  unfold ProjSpace.π
  infer_instance

theorem toQ_inj (P : Ideal Zb) [P.IsPrime] : Function.Injective (ClosureValuationRing.toQ P) := by
  refine (injective_iff_map_eq_zero _).2 fun y hy => ?_
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  simp only [ClosureValuationRing.toQ, IsLocalization.lift_mk'] at hy
  have hs : algebraMap Zb Qb s ≠ 0 := fun h => s.2 (by
    rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 h]; exact P.zero_mem)
  have ha : algebraMap Zb Qb a = 0 := by
    rcases mul_eq_zero.1 hy with h | h
    · exact h
    · exact absurd (inv_eq_zero.1 (by simpa using h)) hs
  rw [(map_eq_zero_iff _ RingOfIntegers.coe_injective).1 ha]
  exact IsLocalization.mk'_zero _

theorem dom_toQ (P : Ideal Zb) [P.IsPrime] : IsDominant (spectrumMap₂ (ClosureValuationRing.toQ P)) := by
  refine ⟨?_⟩
  change DenseRange (PrimeSpectrum.comap (ClosureValuationRing.toQ P))
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  intro x hx
  rw [RingHom.mem_ker] at hx
  rw [toQ_inj P (hx.trans (map_zero _).symm)]
  exact zero_mem _

theorem red_uniq {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) {X : SmallScheme₃}
    {f : X ⟶ Sp (LocalizedIntegers w)} {d : ℕ} (hf : SP d f) (x : Pts f (LocalizedIntegers.toQ w)) {z z' : Pts f v.toRes}
    (h : v.Red x z) (h' : v.Red x z') : z = z' := by
  obtain ⟨y, hy1, hy2⟩ := h
  obtain ⟨y', hy1', hy2'⟩ := h'
  have := isSeparated_of_smoothProjective hf
  have := dom_toQ v.P
  have e : y.1 = y'.1 := ext_of_isDominant_of_isSeparated f (y.2.trans y'.2.symm)
    (spectrumMap₂ (ClosureValuationRing.toQ v.P)) (hy1.trans hy1'.symm)
  exact Subtype.ext (hy2.symm.trans (e ▸ hy2'))

theorem fr_fun {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)}
    {r : ℕ} {z z₁ z₂ : Pts f v.toRes} (h₁ : v.Fr r z z₁) (h₂ : v.Fr r z z₂) : z₁ = z₂ := by
  obtain ⟨σ, hσ, e⟩ := h₁
  obtain ⟨σ', hσ', e'⟩ := h₂
  have : σ = σ' := RingHom.ext fun a => by rw [hσ, hσ']
  subst this
  exact Subtype.ext (e.trans e'.symm)

theorem mem_range_of_monic {L : Type} [Field L] (σ : L →+* L) (t : L) (f : Polynomial ℤ)
    (hf : f.Monic) (ht : f.eval₂ (Int.castRingHom L) t = 0) : t ∈ σ.range := by
  set R : Finset L := (f.map (Int.castRingHom L)).roots.toFinset
  have hne : f.map (Int.castRingHom L) ≠ 0 := (hf.map _).ne_zero
  have mem : ∀ r, r ∈ R ↔ f.eval₂ (Int.castRingHom L) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, Polynomial.eval_map]
  have hm : Set.MapsTo σ (R : Set L) R := fun r hr => by
    rw [Finset.mem_coe, mem] at hr ⊢
    have := Polynomial.hom_eval₂ f (Int.castRingHom L) σ r
    rw [RingHom.ext_int (σ.comp (Int.castRingHom L)) (Int.castRingHom L)] at this
    rw [← this, hr, map_zero]
  have hb := (R.finite_toSet.injOn_iff_bijOn_of_mapsTo hm).1 (σ.injective.injOn)
  obtain ⟨r, -, hr⟩ := hb.surjOn (show t ∈ (R : Set L) by rw [Finset.mem_coe, mem]; exact ht)
  exact ⟨r, hr⟩

theorem surjective_ringHom_kP (P : Ideal Zb) [P.IsMaximal] (σ : primeResidueField P →+* primeResidueField P) : Function.Surjective σ := by
  have hint : ∀ a : Zb, IsLocalRing.residue (ClosureValuationRing P) (algebraMap Zb (ClosureValuationRing P) a) ∈ σ.fieldRange := by
    intro a
    obtain ⟨f, hf, he⟩ := RingOfIntegers.isIntegral a
    set φ := (IsLocalRing.residue (ClosureValuationRing P)).comp (algebraMap Zb (ClosureValuationRing P))
    have h2 : f.eval₂ (Int.castRingHom (primeResidueField P)) (φ a) = 0 := by
      have := Polynomial.hom_eval₂ f (algebraMap ℤ Zb) φ a
      rw [he, map_zero, RingHom.ext_int (φ.comp (algebraMap ℤ Zb)) (Int.castRingHom (primeResidueField P))] at this
      exact this.symm
    exact σ.mem_fieldRange.2 (mem_range_of_monic σ _ f hf h2)
  intro x
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
  have hs : IsLocalRing.residue (ClosureValuationRing P) (algebraMap Zb (ClosureValuationRing P) s) ≠ 0 := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact IsLocalization.map_units _ s
  have e : IsLocalRing.residue (ClosureValuationRing P) (IsLocalization.mk' (ClosureValuationRing P) a s) =
      IsLocalRing.residue (ClosureValuationRing P) (algebraMap Zb (ClosureValuationRing P) a) /
        IsLocalRing.residue (ClosureValuationRing P) (algebraMap Zb (ClosureValuationRing P) s) := by
    rw [eq_div_iff hs, ← map_mul, IsLocalization.mk'_spec]
  rw [e]
  exact σ.mem_fieldRange.1 (div_mem (hint a) (hint s))

theorem fr_inj {k : Fld} {w : HeightOneSpectrum (𝓞 k)} (v : Over k w) {X : SmallScheme₃} {f : X ⟶ Sp (LocalizedIntegers w)}
    {r : ℕ} {z z₁ z₂ : Pts f v.toRes} (h₁ : v.Fr r z₁ z) (h₂ : v.Fr r z₂ z) : z₁ = z₂ := by
  obtain ⟨σ, hσ, e⟩ := h₁
  obtain ⟨σ', hσ', e'⟩ := h₂
  have : σ = σ' := RingHom.ext fun a => by rw [hσ, hσ']
  subst this
  set eσ := RingEquiv.ofBijective σ ⟨σ.injective, surjective_ringHom_kP v.P σ⟩
  have hinv : spectrumMap₂ (eσ.symm : primeResidueField v.P →+* primeResidueField v.P) ≫ spectrumMap₂ σ = 𝟙 _ := by
    rw [spectrumMap₂, spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have : (eσ.symm : primeResidueField v.P →+* primeResidueField v.P).comp σ = RingHom.id _ := RingHom.ext fun a => by
      change eσ.symm (eσ a) = a
      exact eσ.symm_apply_apply a
    rw [this]; exact Spec.map_id _
  apply Subtype.ext
  have := congrArg (spectrumMap₂ (eσ.symm : primeResidueField v.P →+* primeResidueField v.P) ≫ ·) (e.symm.trans e')
  simpa [← Category.assoc, hinv] using this

section
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] {N : ℕ} {C : AdConj k} {I : Inf k B N} [NeZero N] {T : Tower C I} {E₀ : Fld}
  {K : Subgroup (UnitarySimilitudeGroupType B C)} {w : Pl k} {ψ : Spl B N w}

theorem pt_red (M : Model T E₀ K ψ) (p : T.Pt) :
    (T.pt K p).1 ≫ M.j ≫ M.f = spectrumMap₂ (LocalizedIntegers.toQ w) := by
  rw [M.pb.w, ← Category.assoc, (T.pt K p).2, spectrumMap₂, spectrumMap₂, spectrumMap₂, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

theorem red_K (M : Model T E₀ K ψ) (v : Over k w) (hK : T.sm K) (p : T.Pt) {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) :
    M.red v (T.act p a) = M.red v p := by
  let x : Pts M.f (LocalizedIntegers.toQ w) := ⟨(T.pt K p).1 ≫ M.j, by rw [Category.assoc]; exact pt_red M p⟩
  have e : T.pt K (T.act p a) = T.pt K p := ((T.pt_eq K p (T.act p a) hK).2 ⟨a, ha, rfl⟩).symm
  exact red_uniq v M.sp x (M.red_spec v _ x (by rw [e])) (M.red_spec v p x rfl)
end
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField TensorProduct Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
section mat
variable {F : Type} [Field F] {N : ℕ} [NeZero N]
def IsBlockUpperTriangular₅ (g : Matrix (Fin N) (Fin N) F) : Prop := ∀ i, i ≠ 0 → g i 0 = 0
def IsBlockDiagonal₂ (g : Matrix (Fin N) (Fin N) F) : Prop := IsBlockUpperTriangular₅ g ∧ ∀ j, j ≠ 0 → g 0 j = 0

theorem isBlockUpperTriangular_mul₂ {a b : Matrix (Fin N) (Fin N) F} (ha : IsBlockUpperTriangular₅ a) (hb : IsBlockUpperTriangular₅ b) : IsBlockUpperTriangular₅ (a * b) := by
  intro i hi
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; rw [ha i hi, zero_mul]
  · rw [hb k hk, mul_zero]

theorem mul_zero_zero_of_isBlockUpperTriangular {a b : Matrix (Fin N) (Fin N) F} (hb : IsBlockUpperTriangular₅ b) : (a * b) 0 0 = a 0 0 * b 0 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk => by rw [hb k hk, mul_zero])
    (fun h => absurd (Finset.mem_univ _) h)]

theorem isBlockUpperTriangular_of_mul_eq_one {a b : Matrix (Fin N) (Fin N) F} (hb : IsBlockUpperTriangular₅ b) (e : a * b = 1) : IsBlockUpperTriangular₅ a ∧ b 0 0 ≠ 0 := by
  have h0 : a 0 0 * b 0 0 = 1 := by rw [← mul_zero_zero_of_isBlockUpperTriangular hb, e, Matrix.one_apply_eq]
  refine ⟨fun i hi => ?_, right_ne_zero_of_mul_eq_one h0⟩
  have : (a * b) i 0 = a i 0 * b 0 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk => by rw [hb k hk, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h)]
  rw [e, Matrix.one_apply_ne hi] at this
  exact (mul_eq_zero.1 this.symm).resolve_right (right_ne_zero_of_mul_eq_one h0)

theorem bd_mul {a b : Matrix (Fin N) (Fin N) F} (ha : IsBlockDiagonal₂ a) (hb : IsBlockDiagonal₂ b) : IsBlockDiagonal₂ (a * b) := by
  refine ⟨isBlockUpperTriangular_mul₂ ha.1 hb.1, fun j hj => ?_⟩
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases hk : k = 0
  · subst hk; rw [hb.2 j hj, mul_zero]
  · rw [ha.2 k hk, zero_mul]

theorem bd_inv {a b : Matrix (Fin N) (Fin N) F} (hb : IsBlockDiagonal₂ b) (e : a * b = 1) (e' : b * a = 1) : IsBlockDiagonal₂ a := by
  obtain ⟨h1, h0⟩ := isBlockUpperTriangular_of_mul_eq_one hb.1 e
  refine ⟨h1, fun j hj => ?_⟩
  have : (b * a) 0 j = b 0 0 * a 0 j := by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0 (fun k _ hk => by rw [hb.2 k hk, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
  rw [e', Matrix.one_apply_ne (Ne.symm hj)] at this
  exact (mul_eq_zero.1 this.symm).resolve_left h0

theorem bd_one : IsBlockDiagonal₂ (1 : Matrix (Fin N) (Fin N) F) :=
  ⟨fun i hi => Matrix.one_apply_ne hi, fun j hj => Matrix.one_apply_ne (Ne.symm hj)⟩
end mat

section int
variable {E : Type} [Field E] [NumberField E] {w : Pl E} {m n : Type} [Fintype m] [Fintype n]

theorem isIntegralLocalMatrix_mul {l : Type} [Fintype l] {a : Matrix m l (Ew E w)} {b : Matrix l n (Ew E w)} (ha : IsIntegralLocalMatrix₂ a)
    (hb : IsIntegralLocalMatrix₂ b) : IsIntegralLocalMatrix₂ (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  refine Valuation.map_sum_le _ fun k _ => ?_
  rw [map_mul]; exact mul_le_one' (ha i k) (hb k j)

theorem isIntegralLocalMatrix_one [DecidableEq n] : IsIntegralLocalMatrix₂ (1 : Matrix n n (Ew E w)) := fun i j => by
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

variable (w) (N : ℕ)
theorem mem_integralGLSet {g : GLw w N} : g ∈ IntegralGLSet w N ↔ IsIntegralLocalMatrix₂ g.val ∧ IsIntegralLocalMatrix₂ (g⁻¹).val := Iff.rfl

theorem coe_integralGL_eq_integralGLSet : (KOs w N : Set (GLw w N)) = IntegralGLSet w N := by
  let H : Subgroup (GLw w N) := { carrier := IntegralGLSet w N
                                  mul_mem' := fun ha hb => ⟨isIntegralLocalMatrix_mul ha.1 hb.1, by
                                    rw [mul_inv_rev]; exact isIntegralLocalMatrix_mul hb.2 ha.2⟩
                                  one_mem' := ⟨isIntegralLocalMatrix_one, by rw [inv_one]; exact isIntegralLocalMatrix_one⟩
                                  inv_mem' := fun ha => ⟨ha.2, by rw [inv_inv]; exact ha.1⟩ }
  have : KOs w N = H := le_antisymm ((Subgroup.closure_le _).2 fun _ h => h) Subgroup.subset_closure
  rw [this]; rfl

theorem mem_integralGL₂ {g : GLw w N} : g ∈ KOs w N ↔ IsIntegralLocalMatrix₂ g.val ∧ IsIntegralLocalMatrix₂ (g⁻¹).val := by
  rw [← SetLike.mem_coe, coe_integralGL_eq_integralGLSet]; rfl
end int

section glob
variable {k : Fld} [NumberField k] [IsCMField k] {B : Type} [DivisionRing B] [Algebra k B] [StarRing B]
  [StarModule k B] [FiniteDimensional k B] {N : ℕ} {C : AdConj k} {w : Pl k} (ψ : Spl B N w)

theorem val_splitComponentGL (δ : UnitarySimilitudeGroupType B C) : (cwG ψ δ).val = cw ψ δ := rfl
theorem splitComponent_mul (a b : UnitarySimilitudeGroupType B C) : cw ψ (a * b) = cw ψ a * cw ψ b := by
  rw [← val_splitComponentGL, ← val_splitComponentGL, ← val_splitComponentGL, map_mul, Units.val_mul]
theorem splitComponent_inv_mul (a : UnitarySimilitudeGroupType B C) : cw ψ a⁻¹ * cw ψ a = 1 := by
  rw [← splitComponent_mul, inv_mul_cancel, ← val_splitComponentGL, map_one, Units.val_one]
theorem splitComponent_mul_inv (a : UnitarySimilitudeGroupType B C) : cw ψ a * cw ψ a⁻¹ = 1 := by
  rw [← splitComponent_mul, mul_inv_cancel, ← val_splitComponentGL, map_one, Units.val_one]
theorem splitComponent_one : cw ψ (1 : UnitarySimilitudeGroupType B C) = 1 := by rw [← val_splitComponentGL, map_one, Units.val_one]

structure Inc where
  ι : GLw w N →* UnitarySimilitudeGroupType B C
  inc : IsInc ψ ι
  comm : ∀ g δ, cwG ψ δ = 1 → Commute (ι g) δ
  hw : conjPlace k w ≠ w

variable {ψ} (J : Inc (C := C) ψ)
include J
theorem Inc.splitComponentGL_inclusion (g : GLw w N) : cwG ψ (J.ι g) = g := (J.inc g).2
theorem Inc.splitComponent_inclusion (g : GLw w N) : cw ψ (J.ι g) = g.val := by rw [← val_splitComponentGL, J.splitComponentGL_inclusion]
theorem Inc.atW (g : GLw w N) : AtW w (J.ι g) := (J.inc g).1

theorem Inc.isLocalAtPlace_iff {δ : UnitarySimilitudeGroupType B C} : AtW w δ ↔ δ = J.ι (cwG ψ δ) := by
  refine ⟨fun h => ?_, fun h => h ▸ J.atW _⟩
  obtain ⟨g, hg, e⟩ := h
  obtain ⟨g', hg', e'⟩ := J.atW (cwG ψ δ)
  have hpr : ∀ x y : UnitarySimilitudeGroupType B C, cw ψ x = cw ψ y → pr B w x.1.1 = pr B w y.1.1 :=
    fun x y h => ψ.injective h
  have h2 : g = g' := localUnitarySubgroup_ext C J.hw hg hg' (by
    rw [e, e']; exact hpr _ _ (by rw [J.splitComponent_inclusion, val_splitComponentGL]))
  subst h2
  exact Subtype.ext (e.symm.trans e')

theorem Inc.cwG_eq_one_iff {δ : UnitarySimilitudeGroupType B C} : cwG ψ δ = 1 ↔ cw ψ δ = 1 := by
  rw [← val_splitComponentGL]; exact ⟨fun h => by rw [h]; rfl, fun h => Units.ext h⟩

def Inc.rest (δ : UnitarySimilitudeGroupType B C) : UnitarySimilitudeGroupType B C := (J.ι (cwG ψ δ))⁻¹ * δ
theorem Inc.rest_w (δ : UnitarySimilitudeGroupType B C) : cwG ψ (J.rest δ) = 1 := by
  rw [Inc.rest, map_mul, map_inv, J.splitComponentGL_inclusion, inv_mul_cancel]
theorem Inc.dec (δ : UnitarySimilitudeGroupType B C) : δ = J.ι (cwG ψ δ) * J.rest δ := by rw [Inc.rest, mul_inv_cancel_left]
theorem Inc.comm' (g : GLw w N) (δ : UnitarySimilitudeGroupType B C) : J.ι g * J.rest δ = J.rest δ * J.ι g :=
  J.comm g _ (J.rest_w δ)
theorem Inc.conj (δ : UnitarySimilitudeGroupType B C) (g : GLw w N) : δ * J.ι g * δ⁻¹ = J.ι (cwG ψ δ * g * (cwG ψ δ)⁻¹) := by
  conv_lhs => rw [J.dec δ]
  rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc (J.rest δ), ← J.comm', mul_assoc,
    mul_inv_cancel_left, map_mul, map_mul, map_inv, mul_assoc]

theorem Inc.isLocalAtPlace_mul {a b : UnitarySimilitudeGroupType B C} (ha : AtW w a) (hb : AtW w b) : AtW w (a * b) := by
  rw [J.isLocalAtPlace_iff] at ha hb; rw [ha, hb, ← map_mul]; exact J.atW _
theorem Inc.isLocalAtPlace_inv {a : UnitarySimilitudeGroupType B C} (ha : AtW w a) : AtW w a⁻¹ := by
  rw [J.isLocalAtPlace_iff] at ha; rw [ha, ← map_inv]; exact J.atW _

section K
variable {E₀ : Fld} {K : Subgroup (UnitarySimilitudeGroupType B C)} (hK : GoodAt E₀ K ψ)
include hK
theorem Inc.ι_K {g : GLw w N} (hg : g ∈ IntegralGLSet w N) : J.ι g ∈ K :=
  hK.2.1 _ (J.atW g) (by rw [J.splitComponent_inclusion]; exact hg.1) (by rw [← map_inv, J.splitComponent_inclusion]; exact hg.2)
theorem Inc.w_K {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) : cwG ψ a ∈ IntegralGLSet w N :=
  ⟨by rw [val_splitComponentGL]; exact hK.1 a ha, by rw [← map_inv, val_splitComponentGL]; exact hK.1 _ (inv_mem ha)⟩
theorem Inc.rest_K {a : UnitarySimilitudeGroupType B C} (ha : a ∈ K) : J.rest a ∈ K :=
  mul_mem (inv_mem (J.ι_K hK (J.w_K hK ha))) ha
theorem Inc.ι_K_iff {g : GLw w N} : J.ι g ∈ K ↔ g ∈ IntegralGLSet w N :=
  ⟨fun h => by simpa [J.splitComponentGL_inclusion] using J.w_K hK h, J.ι_K hK⟩
theorem Inc.one_K {δ : UnitarySimilitudeGroupType B C} (h1 : AtW w δ) (h2 : cwG ψ δ = 1) : δ ∈ K := by
  rw [J.isLocalAtPlace_iff, h2, map_one] at h1; rw [h1]; exact one_mem _
end K

variable [NeZero N]
theorem Inc.mem_levi_aux {δ : UnitarySimilitudeGroupType B C} : δ ∈ MM (C := C) ψ ↔ IsBlockDiagonal₂ (cw ψ δ) := by
  constructor
  · intro h
    induction h using Subgroup.closure_induction with
    | mem x hx => exact ⟨hx.1, hx.2⟩
    | one => rw [splitComponent_one]; exact bd_one
    | mul x y _ _ hx hy => rw [splitComponent_mul]; exact bd_mul hx hy
    | inv x _ hx => exact bd_inv hx (splitComponent_inv_mul ψ x) (splitComponent_mul_inv ψ x)
  · intro h
    rw [J.dec δ]
    refine mul_mem (Subgroup.subset_closure ⟨?_, ?_⟩) (Subgroup.subset_closure ⟨?_, ?_⟩)
    · intro i hi; rw [J.splitComponent_inclusion, val_splitComponentGL]; exact h.1 i hi
    · intro j hj; rw [J.splitComponent_inclusion, val_splitComponentGL]; exact h.2 j hj
    · intro i hi; rw [← val_splitComponentGL, J.rest_w]; exact Matrix.one_apply_ne hi
    · intro j hj; rw [← val_splitComponentGL, J.rest_w]; exact Matrix.one_apply_ne (Ne.symm hj)
theorem Inc.rest_mem_levi₂ (δ : UnitarySimilitudeGroupType B C) : J.rest δ ∈ MM (C := C) ψ := by
  rw [J.mem_levi_aux, ← val_splitComponentGL, J.rest_w]; exact bd_one
theorem Inc.iota_mem_levi {g : GLw w N} : J.ι g ∈ MM (C := C) ψ ↔ IsBlockDiagonal₂ g.val := by rw [J.mem_levi_aux, J.splitComponent_inclusion]

end glob
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1

section adapt
variable {E : Type} [Field E] {N : ℕ}
theorem adapt (W : Submodule E (Fin N → E)) : ∃ (h : GL (Fin N) E) (d : ℕ),
    ∀ x, x ∈ W ↔ ∀ r : Fin N, d ≤ r.val → ((h⁻¹ : GL (Fin N) E).val *ᵥ x) r = 0 := by
  obtain ⟨W', hc⟩ := Submodule.exists_isCompl W
  let b1 := Module.finBasis E W
  let b2 := Module.finBasis E W'
  let b := (b1.prod b2).map (Submodule.prodEquivOfIsCompl W W' hc)
  have hN : Module.finrank E W + Module.finrank E W' = N := by
    have := Module.finrank_eq_card_basis b
    simpa using this.symm
  let e : Fin (Module.finrank E W) ⊕ Fin (Module.finrank E W') ≃ Fin N :=
    finSumFinEquiv.trans (finCongr hN)
  let b' := b.reindex e
  let P := Pi.basisFun E (Fin N)
  refine ⟨⟨P.toMatrix b', b'.toMatrix P, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩, Module.finrank E W, fun x => ?_⟩
  have hv : ∀ x, ((⟨P.toMatrix b', b'.toMatrix P, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
      Module.Basis.toMatrix_mul_toMatrix_flip _ _⟩ : GL (Fin N) E)⁻¹ : GL (Fin N) E).val *ᵥ x = b'.repr x := by
    intro x
    change b'.toMatrix P *ᵥ x = _
    have := Module.Basis.toMatrix_mulVec_repr (b := P) (b' := b') x
    rwa [show P.repr x = x from rfl] at this
  simp_rw [hv]
  have key : ∀ r : Fin N, Module.finrank E W ≤ r.val ↔ ∃ j, e.symm r = Sum.inr j := by
    intro r
    constructor
    · intro hr
      refine ⟨⟨r.val - Module.finrank E W, by omega⟩, ?_⟩
      rw [Equiv.symm_apply_eq]
      ext; simp [e]; omega
    · rintro ⟨j, hj⟩
      rw [Equiv.symm_apply_eq] at hj
      rw [hj]; simp [e]
  have hrepr : ∀ x j, b'.repr x (e (Sum.inr j)) = b2.repr ((Submodule.prodEquivOfIsCompl W W' hc).symm x).2 j := by
    intro x j
    simp [b', b]
  constructor
  · intro hx r hr
    obtain ⟨j, hj⟩ := (key r).1 hr
    rw [Equiv.symm_apply_eq] at hj
    rw [hj, hrepr, Submodule.prodEquivOfIsCompl_symm_apply_left W W' hc ⟨x, hx⟩]
    simp
  · intro h
    have h2 : ((Submodule.prodEquivOfIsCompl W W' hc).symm x).2 = 0 :=
      b2.repr.injective (Finsupp.ext fun j => by
        rw [← hrepr, h _ ((key _).2 ⟨j, by simp⟩)]; simp)
    have := (Submodule.prodEquivOfIsCompl W W' hc).apply_symm_apply x
    rw [← this]
    set y := (Submodule.prodEquivOfIsCompl W W' hc).symm x
    rw [show y = (y.1, 0) from Prod.ext rfl h2]
    simp
end adapt

section ut
variable {E : Type} [Field E] {N : ℕ}
def UTr (b : Matrix (Fin N) (Fin N) E) : Prop := ∀ i j, j < i → b i j = 0
theorem upperTriangular_mul₂ {a b : Matrix (Fin N) (Fin N) E} (ha : UTr a) (hb : UTr b) : UTr (a * b) :=
  Matrix.BlockTriangular.mul (b := id) ha hb
theorem upperTriangular_inv {a : GL (Fin N) E} (ha : UTr a.val) : UTr (a⁻¹).val := by
  rw [Matrix.coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular (b := id) ha
theorem upperTriangular_mulVec_eq_zero {b : Matrix (Fin N) (Fin N) E} (hb : UTr b) {d : ℕ} {x : Fin N → E}
    (hx : ∀ j : Fin N, d ≤ j.val → x j = 0) : ∀ r : Fin N, d ≤ r.val → (b *ᵥ x) r = 0 := by
  intro r hr
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j < r
  · rw [hb r j hj, zero_mul]
  · rw [hx j (by rw [not_lt] at hj; exact le_trans hr hj), mul_zero]
theorem upperTriangular_mulVec_congr {b : Matrix (Fin N) (Fin N) E} (hb : UTr b) {d : ℕ} {x y : Fin N → E}
    (hx : ∀ j : Fin N, d ≤ j.val → x j = y j) : ∀ r : Fin N, d ≤ r.val → (b *ᵥ x) r = (b *ᵥ y) r := by
  intro r hr
  have := upperTriangular_mulVec_eq_zero hb (x := x - y) (d := d) (fun j hj => by rw [Pi.sub_apply, hx j hj, sub_self]) r hr
  rwa [Matrix.mulVec_sub, Pi.sub_apply, sub_eq_zero] at this
end ut

section iwa
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}
theorem norm_le_one_iff (x : Ew k w) : ‖x‖ ≤ 1 ↔ Valued.v x ≤ 1 := by
  by_cases h0 : x = 0
  · simp [h0]
  have e : Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) :=
    (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
  rw [SymplecticTransfer.norm_of_val w e, e]
  have hq := SymplecticTransfer.one_lt_residueCard₇ w
  rw [zpow_le_one_iff_right₀ hq, ← WithZero.exp_zero, WithZero.exp_le_exp, WithZero.log_exp]

theorem isIntegralLocalMatrix_iff {m n : Type} (g : Matrix m n (Ew k w)) : SymplecticTransfer.IsIntegralMatrix₃ w g ↔ IsIntegralLocalMatrix₂ g :=
  forall_congr' fun _ => forall_congr' fun _ => norm_le_one_iff _

theorem iwasawa_decomposition₃ (g : GLw w N) : ∃ b : GLw w N, ∃ κ ∈ IntegralGLSet w N, UTr b.val ∧ g = b * κ := by
  obtain ⟨u, μ, κ, hκ, hu, e⟩ := SymplecticTransfer.iwasawa_GL (F := ↥k) (v := w) g
  rw [SymplecticTransfer.mem_integralGLSubgroup, isIntegralLocalMatrix_iff, isIntegralLocalMatrix_iff] at hκ
  refine ⟨u * SymplecticTransfer.tμ N w μ, κ, hκ, fun i j hij => ?_, e⟩
  rw [Units.val_mul, SymplecticTransfer.tμ, SymplecticTransfer.dg, Matrix.mul_diagonal, hu i j hij.le, Matrix.one_apply_ne (ne_of_lt hij).symm,
    zero_mul]
end iwa
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

def IsIntegralVector₇ (y : Fin N → Ew k w) : Prop := ∀ i, Valued.v (y i) ≤ 1

theorem isIntegralVector_mulVec₃ {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) {y : Fin N → Ew k w} (hy : IsIntegralVector₇ y) :
    IsIntegralVector₇ (A *ᵥ y) := fun i => by
  rw [Matrix.mulVec, dotProduct]
  exact Valuation.map_sum_le _ fun j _ => by rw [map_mul]; exact mul_le_one' (hA i j) (hy j)

theorem isIntegralVector_mulVec_single {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) (l : Fin N) : IsIntegralVector₇ (A *ᵥ Pi.single l 1) :=
  isIntegralVector_mulVec₃ hA fun i => by by_cases h : i = l <;> simp [h, Pi.single_apply]

theorem det_le_one {A : Matrix (Fin N) (Fin N) (Ew k w)} (hA : IsIntegralLocalMatrix₂ A) : Valued.v A.det ≤ 1 := by
  rw [Matrix.det_apply]
  refine Valuation.map_sum_le _ fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul, map_prod]; exact Finset.prod_le_one' fun i _ => hA _ _
  · rw [Units.neg_smul, one_smul, Valuation.map_neg, map_prod]; exact Finset.prod_le_one' fun i _ => hA _ _

theorem det_exp {δ : GLw w N} (h : IsIntegralLocalMatrix₂ (δ⁻¹).val) : ∃ a : ℕ, Valued.v δ.val.det = WithZero.exp (a : ℤ) := by
  have h1 := det_le_one h
  have h2 : Valued.v δ.val.det * Valued.v (δ⁻¹).val.det = 1 := by
    rw [← map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, map_one]
  have h0 : Valued.v δ.val.det ≠ 0 := left_ne_zero_of_mul_eq_one h2
  obtain ⟨n, e⟩ : ∃ n : ℤ, Valued.v δ.val.det = WithZero.exp n := ⟨_, (WithZero.exp_log h0).symm⟩
  have hge : 1 ≤ Valued.v δ.val.det := by
    calc (1 : WithZero (Multiplicative ℤ)) = Valued.v δ.val.det * Valued.v (δ⁻¹).val.det := h2.symm
      _ ≤ Valued.v δ.val.det * 1 := by gcongr
      _ = _ := mul_one _
  rw [e, ← WithZero.exp_zero, WithZero.exp_le_exp] at hge
  exact ⟨n.toNat, by rw [e, Int.toNat_of_nonneg hge]⟩

theorem exists_bound (f : Fin N → Fin N → Ew k w) : ∃ m : ℕ, ∀ r l, Valued.v (f r l) ≤ WithZero.exp (m : ℤ) := by
  have h1 : ∀ x : Ew k w, ∃ m : ℕ, Valued.v x ≤ WithZero.exp (m : ℤ) := fun x => by
    by_cases h0 : x = 0
    · exact ⟨0, by simp [h0]⟩
    have e : Valued.v x = WithZero.exp (WithZero.log (Valued.v x)) :=
      (WithZero.exp_log ((Valuation.ne_zero_iff _).2 h0)).symm
    exact ⟨(WithZero.log (Valued.v x)).toNat, by rw [e, WithZero.exp_le_exp, WithZero.log_exp]; exact Int.self_le_toNat _⟩
  choose M hM using h1
  refine ⟨∑ r, ∑ l, M (f r l), fun r l => (hM _).trans (WithZero.exp_le_exp.2 ?_)⟩
  have a1 : M (f r l) ≤ ∑ l, M (f r l) :=
    Finset.single_le_sum (f := fun l => M (f r l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have a2 : ∑ l, M (f r l) ≤ ∑ r, ∑ l, M (f r l) :=
    Finset.single_le_sum (f := fun r => ∑ l, M (f r l)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  exact_mod_cast a1.trans a2

theorem exists_unif : ∃ ϖ : Ew k w, Valued.v ϖ = WithZero.exp (-1 : ℤ) :=
  HeightOneSpectrum.valuedAdicCompletion_surjective (↥k) w _

def diagFirstEntries (s : (Ew k w)ˣ) (d : ℕ) : GLw w N :=
  ⟨Matrix.diagonal fun i => if i.val < d then s.val else 1,
   Matrix.diagonal fun i => if i.val < d then (s⁻¹).val else 1,
   by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; split_ifs <;> simp,
   by rw [Matrix.diagonal_mul_diagonal]; convert Matrix.diagonal_one; split_ifs <;> simp⟩

theorem inv_dgl (s : (Ew k w)ˣ) (d : ℕ) : ((diagFirstEntries s d)⁻¹ : GLw w N) = diagFirstEntries s⁻¹ d := by
  ext i j; rfl
end B1
end UnitarySimilitudeShimura
end
end
section
open scoped NumberField Matrix Classical
open IsDedekindDomain NumberField CharactersWithLocalConditions AutomorphyLiftingStatement DefiniteUnitaryGroup
set_option linter.unusedSectionVars false
noncomputable section
namespace UnitarySimilitudeShimura
namespace B1
variable {k : Fld} [NumberField k] {w : Pl k} {N : ℕ}

theorem mv_mul (A B : GLw w N) (z : Fin N → Ew k w) : (A * B).val *ᵥ z = A.val *ᵥ (B.val *ᵥ z) := by
  rw [Units.val_mul, Matrix.mulVec_mulVec]

theorem mv_inv (A : GLw w N) (z : Fin N → Ew k w) : A.val *ᵥ ((A⁻¹).val *ᵥ z) = z := by
  rw [← mv_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]

theorem lat_sub {W : Submodule (Ew k w) (Fin N → Ew k w)} {g₁ g₂ : GLw w N}
    (hl : W.mkQ '' lat w N g₁ = W.mkQ '' lat w N g₂) {y : Fin N → Ew k w} (hy : IsIntegralVector₇ y) :
    ∃ y', IsIntegralVector₇ y' ∧ g₂.val *ᵥ y - g₁.val *ᵥ y' ∈ W := by
  have : W.mkQ (g₂.val *ᵥ y) ∈ W.mkQ '' lat w N g₁ := hl ▸ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  obtain ⟨x, ⟨y', hy', rfl⟩, hx⟩ := this
  refine ⟨y', hy', ?_⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  rw [← neg_sub]; exact W.neg_mem hx

theorem low_int {W : Submodule (Ew k w) (Fin N → Ew k w)} {h : GLw w N} {d : ℕ}
    (hW : ∀ x, x ∈ W ↔ ∀ r : Fin N, d ≤ r.val → ((h⁻¹).val *ᵥ x) r = 0) {b b' κ κ' : GLw w N}
    (hb : UTr b.val) (hκ : κ ∈ IntegralGLSet w N) (hκ' : κ' ∈ IntegralGLSet w N)
    (hl : ∀ y, IsIntegralVector₇ y → ∃ y', IsIntegralVector₇ y' ∧ (h * b' * κ').val *ᵥ y - (h * b * κ).val *ᵥ y' ∈ W) :
    ∀ r l : Fin N, d ≤ r.val → Valued.v ((b⁻¹ * b').val r l) ≤ 1 := by
  intro r l hr
  obtain ⟨y', hy', hm⟩ := hl _ (isIntegralVector_mulVec_single hκ'.2 l)
  have h1 := (hW _).1 hm
  have e : (h⁻¹).val *ᵥ ((h * b' * κ').val *ᵥ ((κ'⁻¹).val *ᵥ Pi.single l 1) - (h * b * κ).val *ᵥ y') =
      b'.val *ᵥ Pi.single l 1 - b.val *ᵥ (κ.val *ᵥ y') := by
    rw [Matrix.mulVec_sub, ← mv_mul, ← mv_mul, ← mv_mul, ← mv_mul,
      show h⁻¹ * (h * b' * κ') * κ'⁻¹ = b' by group, show h⁻¹ * (h * b * κ) = b * κ by group, mv_mul]
  rw [e] at h1
  have h2 := upperTriangular_mulVec_eq_zero (upperTriangular_inv hb) h1 r hr
  rw [Matrix.mulVec_sub, ← mv_mul, ← mv_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec, Pi.sub_apply, sub_eq_zero,
    Matrix.mulVec_single] at h2
  have h3 : (b⁻¹ * b').val r l = (κ.val *ᵥ y') r := by simpa using h2
  rw [h3]
  exact isIntegralVector_mulVec₃ hκ.1 hy' r

theorem lat_key (W : Submodule (Ew k w) (Fin N → Ew k w)) {Y : Type} (R : GLw w N → Y)
    (Q : ℕ → GLw w N → Y) (Frel : ℕ → Y → Y → Prop)
    (hfrob : ∀ (g δ : GLw w N) (a : ℕ), IsIntegralLocalMatrix₂ (δ⁻¹).val → Valued.v δ.val.det = WithZero.exp (a : ℤ) →
      (∀ y, IsIntegralVector₇ y → ∃ y', IsIntegralVector₇ y' ∧ g.val *ᵥ (δ.val *ᵥ y - y') ∈ W) → Frel a (R g) (Q a (g * δ)))
    (hinj : ∀ a y₁ y₂ z, Frel a y₁ z → Frel a y₂ z → y₁ = y₂) (g₁ g₂ : GLw w N)
    (hl : W.mkQ '' lat w N g₁ = W.mkQ '' lat w N g₂) (hd : Valued.v g₁.val.det = Valued.v g₂.val.det) :
    R g₁ = R g₂ := by
  obtain ⟨h, d, hW⟩ := adapt W
  obtain ⟨b₁, κ₁, hκ₁, hb₁, e₁⟩ := iwasawa_decomposition₃ (h⁻¹ * g₁)
  obtain ⟨b₂, κ₂, hκ₂, hb₂, e₂⟩ := iwasawa_decomposition₃ (h⁻¹ * g₂)
  have eg₁ : g₁ = h * b₁ * κ₁ := by rw [mul_assoc, ← e₁, mul_inv_cancel_left]
  have eg₂ : g₂ = h * b₂ * κ₂ := by rw [mul_assoc, ← e₂, mul_inv_cancel_left]
  have C12 := low_int hW (b := b₁) (b' := b₂) hb₁ hκ₁ hκ₂ fun y hy => by
    obtain ⟨y', hy', hm⟩ := lat_sub hl hy; exact ⟨y', hy', by rwa [← eg₁, ← eg₂]⟩
  have C21 := low_int hW (b := b₂) (b' := b₁) hb₂ hκ₂ hκ₁ fun y hy => by
    obtain ⟨y', hy', hm⟩ := lat_sub hl.symm hy; exact ⟨y', hy', by rwa [← eg₁, ← eg₂]⟩
  obtain ⟨m, hm⟩ := exists_bound fun r l => (b₁⁻¹ * b₂).val r l
  obtain ⟨ϖ, hϖ⟩ := exists_unif (k := k) (w := w)
  have h0 : ϖ ≠ 0 := fun e => by rw [e, map_zero] at hϖ; exact WithZero.zero_ne_coe hϖ
  set S : (Ew k w)ˣ := (Units.mk0 ϖ h0) ^ m
  have hS : Valued.v S.val = WithZero.exp (-(m : ℤ)) := by
    rw [Units.val_pow_eq_pow_val, Units.val_mk0, map_pow, hϖ, ← WithZero.exp_nsmul]; congr 1; ring
  set t : GLw w N := diagFirstEntries S⁻¹ d
  have ht : t⁻¹ = diagFirstEntries S d := by rw [inv_dgl, inv_inv]
  have htv : ∀ y : Fin N → Ew k w, ∀ j : Fin N, d ≤ j.val → (t.val *ᵥ y) j = y j := fun y j hj => by
    simp [t, diagFirstEntries, Matrix.mulVec_diagonal, show ¬ j.val < d by omega]
  have hti : ∀ r l, (t⁻¹).val r l = if r = l then (if r.val < d then S.val else 1) else 0 := fun r l => by
    rw [ht]; simp [diagFirstEntries, Matrix.diagonal_apply]
  have hSle : Valued.v S.val ≤ 1 := by
    rw [hS, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
  have hIt : IsIntegralLocalMatrix₂ (t⁻¹).val := fun r l => by
    rw [hti]; split_ifs <;> simp [hSle]
  set δ₁ := κ₁⁻¹ * t with hδ₁
  set δ₂ := κ₂⁻¹ * b₂⁻¹ * b₁ * t with hδ₂
  have hg : g₁ * δ₁ = g₂ * δ₂ := by rw [eg₁, eg₂, hδ₁, hδ₂]; group
  have hI₁ : IsIntegralLocalMatrix₂ (δ₁⁻¹).val := by
    rw [hδ₁, mul_inv_rev, inv_inv, Units.val_mul]; exact isIntegralLocalMatrix_mul hIt hκ₁.1
  have hI₂ : IsIntegralLocalMatrix₂ (δ₂⁻¹).val := by
    rw [show δ₂⁻¹ = t⁻¹ * (b₁⁻¹ * b₂) * κ₂ by rw [hδ₂]; group, Units.val_mul, Units.val_mul]
    refine isIntegralLocalMatrix_mul (fun r l => ?_) hκ₂.1
    rw [Matrix.mul_apply, Finset.sum_eq_single r (fun j _ hj => by rw [hti, if_neg (Ne.symm hj), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hti, if_pos rfl]
    split_ifs with hr
    · rw [map_mul, hS]
      calc WithZero.exp (-(m : ℤ)) * Valued.v ((b₁⁻¹ * b₂).val r l)
          ≤ WithZero.exp (-(m : ℤ)) * WithZero.exp (m : ℤ) := by gcongr; exact hm r l
        _ = 1 := by rw [← WithZero.exp_add]; simp
    · rw [one_mul]; exact C12 r l (by omega)
  obtain ⟨a, ha⟩ := det_exp hI₁
  have ha₂ : Valued.v δ₂.val.det = WithZero.exp (a : ℤ) := by
    have e := congrArg (fun x : GLw w N => Valued.v x.val.det) hg
    simp only [Units.val_mul, Matrix.det_mul, map_mul] at e
    rw [hd] at e
    have hne : Valued.v g₂.val.det ≠ 0 := (Valuation.ne_zero_iff _).2 g₂.det_ne_zero
    rw [← ha]; exact (mul_left_cancel₀ hne e).symm
  let π : (Fin N → Ew k w) → (Fin N → Ew k w) := fun y j => if d ≤ j.val then y j else 0
  have hπ : ∀ y j, d ≤ j.val → π y j = y j := fun y j hj => if_pos hj
  have hWe : ∀ (g b κ : GLw w N), h⁻¹ * g = b * κ → UTr b.val → ∀ z : Fin N → Ew k w,
      (∀ j : Fin N, d ≤ j.val → (κ.val *ᵥ z) j = 0) → g.val *ᵥ z ∈ W := by
    intro g b κ e hb z hz
    refine (hW _).2 fun r hr => ?_
    rw [← mv_mul, e, mv_mul]
    exact upperTriangular_mulVec_eq_zero hb hz r hr
  have L₁ := hfrob g₁ δ₁ a hI₁ ha fun y hy => by
    refine ⟨(κ₁⁻¹).val *ᵥ π y, isIntegralVector_mulVec₃ hκ₁.2 fun j => ?_, hWe g₁ b₁ κ₁ e₁ hb₁ _ fun j hj => ?_⟩
    · by_cases hj : d ≤ j.val
      · rw [hπ y j hj]; exact hy j
      · simp [π, hj]
    · have : κ₁.val *ᵥ (δ₁.val *ᵥ y - (κ₁⁻¹).val *ᵥ π y) = t.val *ᵥ y - π y := by
        rw [Matrix.mulVec_sub, mv_inv, ← mv_mul, hδ₁, mul_inv_cancel_left]
      rw [this, Pi.sub_apply, htv y j hj, hπ y j hj, sub_self]
  have L₂ := hfrob g₂ δ₂ a hI₂ ha₂ fun y hy => by
    set z := (b₂⁻¹ * b₁).val *ᵥ (t.val *ᵥ y)
    have hz : ∀ j : Fin N, d ≤ j.val → z j = ((b₂⁻¹ * b₁).val *ᵥ y) j := fun j hj =>
      upperTriangular_mulVec_congr (upperTriangular_mul₂ (upperTriangular_inv hb₂) hb₁) (fun j hj => htv y j hj) j hj
    refine ⟨(κ₂⁻¹).val *ᵥ π z, isIntegralVector_mulVec₃ hκ₂.2 fun j => ?_, hWe g₂ b₂ κ₂ e₂ hb₂ _ fun j hj => ?_⟩
    · by_cases hj : d ≤ j.val
      · rw [hπ z j hj, hz j hj, Matrix.mulVec, dotProduct]
        refine Valuation.map_sum_le _ fun l _ => ?_
        rw [map_mul]; exact mul_le_one' (C21 j l hj) (hy l)
      · simp [π, hj]
    · have : κ₂.val *ᵥ (δ₂.val *ᵥ y - (κ₂⁻¹).val *ᵥ π z) = z - π z := by
        rw [Matrix.mulVec_sub, mv_inv, ← mv_mul, hδ₂, show κ₂ * (κ₂⁻¹ * b₂⁻¹ * b₁ * t) = b₂⁻¹ * b₁ * t by group,
          mv_mul]
      rw [this, Pi.sub_apply, hπ z j hj, sub_self]
  rw [hg] at L₁
  exact hinj _ _ _ _ L₁ L₂
end B1
end UnitarySimilitudeShimura
end
end
