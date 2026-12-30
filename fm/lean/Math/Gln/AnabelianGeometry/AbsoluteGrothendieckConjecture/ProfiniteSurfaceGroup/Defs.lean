import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.OneCuspStatement

namespace AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section Gp
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
def PreAll {g n : ℕ} (α β : Fin g → F) (x : Fin n → F) : Prop := rel α β x = 1 ∧
  ∀ (P : Type) [Group P] [Finite P] (a b : Fin g → P) (ξ : Fin n → P), rel a b ξ = 1 →
    ∃! t : F →* P, IsLocallyConstant t ∧ (∀ i : Fin g, t (α i) = a i) ∧ (∀ i : Fin g, t (β i) = b i) ∧
      ∀ c : Fin n, t (x c) = ξ c
def FreeAll {m : ℕ} (e : Fin m → F) : Prop := ∀ (P : Type) [Group P] [Finite P] (a : Fin m → P),
  ∃! t : F →* P, IsLocallyConstant t ∧ ∀ i : Fin m, t (e i) = a i
def Up (l : ℕ) (U : Subgroup F) {F1 : Type} [Group F1] [TopologicalSpace F1] (q : U →* F1) : Prop :=
  Continuous q ∧ Function.Surjective q ∧ ∀ u : U, q u = 1 ↔ ∀ V : Subgroup U, V.Normal → IsOpen (V : Set U) →
    (∃ a : ℕ, V.index = l ^ a) → u ∈ V
def QuotientKernel {U : Subgroup F} {F1 : Type} [Group F1] (q : U →* F1) : Subgroup F := q.ker.map U.subtype
def cu (U : Subgroup F) (t z : F) : F := (t * z * t⁻¹) ^ U.relIndex (Subgroup.zpowers (t * z * t⁻¹))
def ListsCuspDoubleCosets {n n' : ℕ} (x : Fin n → F) (U : Subgroup F) (cb : Fin n' → Fin n) (tb : Fin n' → F) : Prop :=
  ∀ (c : Fin n) (f : F), ∃! b : Fin n', cb b = c ∧ ∃ u ∈ U, ∃ z ∈ Cyc (x c), f = u * tb b * z
def Img {n n' : ℕ} (x : Fin n → F) {U : Subgroup F} {F1 : Type} [Group F1] (q : U →* F1) (cb : Fin n' → Fin n)
    (tb : Fin n' → F) (y : Fin n' → F1) : Prop :=
  ∀ (b : Fin n') (u : U), (u : F) = cu U (tb b) (x (cb b)) → q u = y b
def Mal (N : Subgroup F) {n : ℕ} (x : Fin n → F) : Prop := (∀ c : Fin n, x c ∉ N) ∧
  ∀ (c c' : Fin n) (f : F), (∀ z ∈ Cyc (x c), f * z * f⁻¹ ∈ Cyc (x c') ⊔ N) → c = c' ∧ f ∈ Cyc (x c) ⊔ N
def PreservesCuspClasses₂ {n : ℕ} (x : Fin n → F) (ψ : MulAut F) : Prop :=
  ∀ c : Fin n, ∃ f : F, ∀ z : F, z ∈ Cyc (x c) ↔ ψ z ∈ Cyc (f * x c * f⁻¹)
end Gp

section Fld
variable {k : Type} [Field k] {M : Type} [Field M] [Algebra k M]
def InAll (S : Finset (Place k M)) (γ : GaM M) : Prop := ∀ N : Subgroup (GaM M), N.Normal →
  IsOpen (N : Set (GaM M)) → (∀ (V : Place k M) (O : ValuationSubring (AlgebraicClosure M)) (δ : GaM M), V ∉ S →
    CurveSurfaceGroup.Ine V O δ → δ ∈ N) → γ ∈ N
def Perf (S : Finset (Place k M)) {F : Type} [Group F] (ρ : GaM M →* F) : Prop :=
  ∀ (P : Type) [Group P] [Finite P] [Group.IsSolvable P] (t : ρ.ker →* P), IsLocallyConstant t →
    (∀ γ : ρ.ker, InAll S (γ : GaM M) → t γ = 1) → ∀ γ : ρ.ker, t γ = 1
def IsCompatiblePrimitiveRootSystem₃ (ε : ℕ+ → k) : Prop :=
  (∀ m : ℕ+, IsPrimitiveRoot (ε m) (m : ℕ)) ∧ ∀ m m' : ℕ+, ε (m * m') ^ (m' : ℕ) = ε m
def NuA (ε : ℕ+ → k) (V : Place k M) (γ : GaM M) : Prop := ∃ O : ValuationSubring (AlgebraicClosure M),
  CurveSurfaceGroup.Ine V O γ ∧ ∀ (t : M) (m : ℕ+) (r : AlgebraicClosure M), IsUnif V t →
    r ^ (m : ℕ) = algebraMap M (AlgebraicClosure M) t →
    γ r = algebraMap M (AlgebraicClosure M) (algebraMap k M (ε m)) * r
end Fld

section Tw
variable (k : Type) [Field k] [CharZero k] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {KK : Type} [Field KK] [Algebra k KK] (af : G →* RingAut KK)
variable {k} in
def MapsPlaceTo (f : G) (O O' : Place k KK) : Prop := ∀ z : KK, z ∈ O.1 ↔ af f z ∈ O'.1
def Lin : Prop := (∀ (f : G) (c : k), af f (algebraMap k KK c) = algebraMap k KK c) ∧
  ∀ z : KK, IsOpen {f : G | af f z = z}
variable {k} in
def Fix {M : Type} [Field M] [Algebra k M] (j : M →ₐ[k] KK) : Prop :=
  ∀ z : KK, (∀ f : G, af f z = z) ↔ ∃ m : M, j m = z
variable {k} in
def HasCuspStabilisers (N : Subgroup G) {n : ℕ} (x : Fin n → G) (O : Fin n → Place k KK) : Prop :=
  (∀ (c : Fin n) (f : G), MapsPlaceTo af f (O c) (O c) ↔ f ∈ Cyc (x c) ⊔ N) ∧
  ∀ O' : Place k KK, (∃ (c : Fin n) (f : G), MapsPlaceTo af f (O c) O') ∨ ∀ f : G, MapsPlaceTo af f O' O' → f ∈ N
def IsGaloisTowerRamifiedAtCusps (N : Subgroup G) {n : ℕ} (x : Fin n → G) (g : ℕ) : Prop :=
  Lin k af ∧ (∀ f : G, af f = 1 ↔ f ∈ N) ∧
  (∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc k) M) (_ : FiniteDimensional (RatFunc k) M)
    (_ : Algebra k M) (_ : IsScalarTower k (RatFunc k) M) (j : M →ₐ[k] KK), Fix af j ∧ FunctionFieldAdelesRiemannRoch.gen k M = g) ∧
  ∃ O : Fin n → Place k KK, HasCuspStabilisers af N x O
end Tw

variable (p : ℕ) [Fact p.Prime]

section Ar
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
def MkAll (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) : Prop := ∀ (e : E) (c : Fin n), ∃ f : π.ker,
  ∀ N : Subgroup π.ker, N.Normal → IsOpen (N : Set π.ker) → ∀ a : ℕ,
    (∀ ζ : Qb p, ζ ^ N.index = 1 → (π e : padicAbsGaloisGroup p) ζ = ζ ^ a) →
    f * MulAut.conjNormal e (x c) * f⁻¹ * (x c ^ a)⁻¹ ∈ N
def IsOpenNormalInExtension (π : E →* Γ) (U : Subgroup π.ker) : Prop :=
  IsOpen (U : Set π.ker) ∧ ∀ (e : E), ∀ u ∈ U, MulAut.conjNormal e u ∈ U
def Quo (π : E →* Γ) (U : Subgroup π.ker) (EU : Subgroup E) {Γ1 : Subgroup (padicAbsGaloisGroup p)} {E1 : Type} [Group E1]
    [TopologicalSpace E1] (π1 : E1 →* Γ1) (Q : EU →* E1) (q : U →* π1.ker) : Prop :=
  IsOpen (EU : Set E) ∧ (∀ f : π.ker, (f : E) ∈ EU ↔ f ∈ U) ∧ IsOpen (Γ1 : Set (padicAbsGaloisGroup p)) ∧ Continuous π1 ∧
  Function.Surjective π1 ∧ Continuous Q ∧ Function.Surjective Q ∧
  (∀ e : EU, ((π1 (Q e) : Γ1) : padicAbsGaloisGroup p) = π e) ∧
  (∀ (u : U) (e : EU), (e : E) = (u : π.ker) → Q e = q u) ∧ Up p U q
def QuotientIsMarkedExtension (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) (U : Subgroup π.ker) : Prop :=
  ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1) (_ : CompactSpace E1)
    (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker) (g1 n1 : ℕ) (α1 β1 : Fin g1 → π1.ker) (y : Fin n1 → π1.ker) (cb : Fin n1 → Fin n)
    (tb : Fin n1 → π.ker), Quo p π U EU π1 Q q ∧ ListsCuspDoubleCosets x U cb tb ∧ Img x q cb tb y ∧ MarkSys p α1 β1 y ∧
    CrossedProductExtension.IsMarkedExtension p π1 y ∧ CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π1 ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π1 y
def HypW (π : E →* Γ) {n : ℕ} (x : Fin n → π.ker) (U : Subgroup π.ker) : Prop :=
  ∃ (EU : Subgroup E) (Γ1 : Subgroup (padicAbsGaloisGroup p)) (E1 : Type) (_ : Group E1) (_ : TopologicalSpace E1) (_ : IsTopologicalGroup E1) (_ : CompactSpace E1)
    (_ : T2Space E1) (_ : TotallyDisconnectedSpace E1) (π1 : E1 →* Γ1) (Q : EU →* E1)
    (q : U →* π1.ker) (n1 : ℕ) (y : Fin n1 → π1.ker) (cb : Fin n1 → Fin n)
    (tb : Fin n1 → π.ker), Quo p π U EU π1 Q q ∧ ListsCuspDoubleCosets x U cb tb ∧ Img x q cb tb y ∧
    CrossedProductExtension.KernelHomologyHodgeTateZeroOne p π1 ∧ ClosedSurfaceGroups.NoStableNoncuspidalClassInExtension p π1 y
def IsSemilinearTowerAction₂ (π : E →* Γ) (N : Subgroup π.ker) {n : ℕ} (x : Fin n → π.ker) (g : ℕ) {KK : Type} [Field KK]
    [Algebra (Qb p) KK] (ac : E →* RingAut KK) : Prop :=
  (∀ e : E, ProPCurveIsomorphisms.Semi p (π e : padicAbsGaloisGroup p) (ac e : KK ≃+* KK)) ∧ (∀ z : KK, IsOpen {e : E | ac e z = z}) ∧
  IsGaloisTowerRamifiedAtCusps (Qb p) (ac.comp π.ker.subtype) N x g
def IsQuotW {F : Type} [Group F] [TopologicalSpace F] (ι : F →* E) (pr : E →* Γ) {n : ℕ} (x : Fin n → F) (g : ℕ)
    (M : Type) [Field M] [Algebra (RatFunc (Qb p)) M] [FiniteDimensional (RatFunc (Qb p)) M]
    [Algebra (Qb p) M] [IsScalarTower (Qb p) (RatFunc (Qb p)) M] (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (ρ : GaM M →* F) (a : Γ →* RingAut M) (ε : ℕ+ → Qb p)
    (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)) : Prop :=
  FunctionFieldAdelesRiemannRoch.gen (Qb p) M = g ∧ Function.Injective b ∧ (∀ V : Place (Qb p) M, V ∈ S ↔ ∃ c : Fin n, b c = V) ∧
  Continuous ρ ∧ Function.Surjective ρ ∧ (∀ γ : GaM M, InAll S γ → ρ γ = 1) ∧
  (∀ σ : Γ, (∀ s : Qb p, a σ (algebraMap (Qb p) M s) = algebraMap (Qb p) M ((σ : padicAbsGaloisGroup p) s)) ∧
    ∀ (c : Fin n) (z : M), z ∈ (b c).1 ↔ a σ z ∈ (b c).1) ∧
  Function.Injective Φ ∧ (∀ z : CrossedProductExtension.Fx ρ, IsOpen {e : E | Φ e z = z}) ∧
  (∀ (γ : GaM M) (z : CrossedProductExtension.Fx ρ), ((Φ (ι (ρ γ)) z : CrossedProductExtension.Fx ρ) : AlgebraicClosure M) = γ z) ∧
  (∀ (e : E) (z : M), Φ e (algebraMap M (CrossedProductExtension.Fx ρ) z) = algebraMap M (CrossedProductExtension.Fx ρ) (a (pr e) z)) ∧
  (∀ T : RingAut (CrossedProductExtension.Fx ρ), (∀ z : M, (∀ σ : Γ, a σ z = z) →
    T (algebraMap M (CrossedProductExtension.Fx ρ) z) = algebraMap M (CrossedProductExtension.Fx ρ) z) → ∃ e : E, Φ e = T) ∧
  IsCompatiblePrimitiveRootSystem₃ ε ∧ ∀ c : Fin n, ∃ γ : GaM M, NuA ε (b c) γ ∧ IsConj (ρ γ) (x c)
def IsQuotE {F : Type} [Group F] [TopologicalSpace F] (ι : F →* E) (pr : E →* Γ) {n : ℕ} (x : Fin n → F) (g : ℕ)
    (full : Prop) : Prop :=
  ∃ (M : Type) (_ : Field M) (_ : Algebra (RatFunc (Qb p)) M) (_ : FiniteDimensional (RatFunc (Qb p)) M)
    (_ : Algebra (Qb p) M) (_ : IsScalarTower (Qb p) (RatFunc (Qb p)) M) (b : Fin n → Place (Qb p) M)
    (S : Finset (Place (Qb p) M)) (ρ : GaM M →* F) (a : Γ →* RingAut M) (ε : ℕ+ → Qb p)
    (Φ : E →* RingAut (CrossedProductExtension.Fx ρ)), IsQuotW p ι pr x g M b S ρ a ε Φ ∧ Perf S ρ ∧
    (full → ∀ γ : GaM M, ρ γ = 1 → InAll S γ)
end Ar

section Tr
variable {F1 : Type} [Group F1] {KK : Type} [Field KK] [Algebra (Qb p) KK] (af : F1 →* RingAut KK)
  {D : Type} [Group D] [TopologicalSpace D] (pr : D →* padicAbsGaloisGroup p) (Φ : D →* RingAut KK)
def IsArithmeticSemilinearAction : Prop := Continuous pr ∧ IsOpen (pr.range : Set (padicAbsGaloisGroup p)) ∧
  (∀ d : D, ProPCurveIsomorphisms.Semi p (pr d) (Φ d : KK ≃+* KK)) ∧ (∀ z : KK, IsOpen {d : D | Φ d z = z}) ∧
  (∀ f : F1, ∃ d : D, pr d = 1 ∧ Φ d = af f) ∧ ∀ d : D, pr d = 1 → ∃ f : F1, Φ d = af f
end Tr

end
end AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal
