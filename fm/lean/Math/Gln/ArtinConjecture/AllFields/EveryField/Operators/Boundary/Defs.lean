import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Defs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FaceDefs
import Gln.ArtinConjecture.AllFields.EveryField.Operators.FaceDefs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.GeneralTransferDefs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Op.Bd
open Matrix Ch ArtinAllFields.Cx
open Kron (Site IsTest IsDist kuhn)
export ArtinAllFields.EF.Sh.Face (LeviGroup mat radMat rad split endType endSub faceVertexRetraction leviVertex cellWt pm lcoef IsStep IsProd parCoef parSys Inner leviSys leviAlexanderWhitney cell cellSite cellTr endCap)
export ArtinAllFields.EF.Op.KernelFaceDefs (prodKer cenKer)
export ArtinAllFields.Bd (window)
variable {p n n' : ℕ} [Fact p.Prime] {K R W M : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] (X : Side p K) (S S' : Set (Pl K)) (b : Bool)

variable (n n' K) in
abbrev LA : Type := GA K n × GA K n'

variable (n n' K) in
abbrev LeviMatrix₃ : Type := Mat K n n × Mat K n' n'

variable (n n' K R) in
abbrev LeviKernel : Type := List (Kx n n K × Kx n' n' K) → Set (LeviMatrix₃ n n' K) → R

variable (n n' K) in
abbrev LeviFamily : Type := List (Set (GA K n) × Set (GA K n')) → List (FibreVertex₂ K n × FibreVertex₂ K n') → ℤ

def pr₁ : CoordSubspace K (n + n') →o CoordSubspace K n := ⟨fun F => (F ⊓ if b then endSub n n' K b else ⊤).map (LinearMap.funLeft K K (Fin.castAdd n')),
  fun _ _ h => Submodule.map_mono (inf_le_inf_right _ h)⟩
def pr₂ : CoordSubspace K (n + n') →o CoordSubspace K n' := ⟨fun F => (F ⊓ if b then ⊤ else endSub n n' K b).map (LinearMap.funLeft K K (Fin.natAdd n)),
  fun _ _ h => Submodule.map_mono (inf_le_inf_right _ h)⟩

def frame (g : GeneralLinearOver K (n + n')) : GeneralLinearOver K n × GeneralLinearOver K n' := (split b (toPar (endSub n n' K b) g)).2

def leviFlagPair (v : FibreVertex₂ K (n + n')) : FibreVertex₂ K n × FibreVertex₂ K n' :=
  (v.map (frame b · |>.1) ((pr₁ b).prodMap (window (if b then 0 else n') (if b then n else n + 1))),
    v.map (frame b · |>.2) ((pr₂ b).prodMap (window (if b then n else 0) (if b then n' + 1 else n'))))

def leviKernelPair (v : Kx (n + n') (n + n') K) : Kx n n K × Kx n' n' K :=
  (v.map (fun g => ((frame b g.1).1, (frame b g.2).1)) ((pr₁ b).prodMap (pr₁ b)), v.map (fun g => ((frame b g.1).2, (frame b g.2).2)) ((pr₂ b).prodMap (pr₂ b)))

variable (n n' K) in
abbrev parFib := cut (n + n') (endSub n n' K b) (if b then n else n')

variable (n n' K) in
abbrev leviFib := (fib K n n).prod (fib K n' n')

def leviAct : GeneralLinearOver K n × GeneralLinearOver K n' →* Equiv.Perm (Set (GA K n) × Set (GA K n')) :=
  .mk' (fun γ => (X.latAct γ.1).prodCongr (X.latAct γ.2)) fun _ _ => by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; rfl

abbrev IsLFund (f : LeviFamily n n' K) : Prop := (leviFib n n' K).IsFund (dimX K n + dimX K n') (leviAct X) (X.good ×ˢ X.good) f

variable (𝒮 : Submodule R (LA n n' K → W)) (A : Set (Pos K))

@[simps] def lev : Sys R (GeneralLinearOver K n × GeneralLinearOver K n') (SubspaceFlagVertex K n × SubspaceFlagVertex K n') (LA n n' K → W) :=
  ⟨fun γ => Prod.map (γ.1 • ·) (γ.2 • ·), fun γ h a => h ((X.emb γ.1, X.emb γ.2)⁻¹ * a), fun _ => 𝒮,
    fun r => vanish R W {a | a.1 ∈ X.alive A (r.map Prod.fst) ∧ Inner (r.map Prod.snd)}⟩

def Over (a : GA K (n + n')) (m : LA n n' K) : Prop := ∃ w, ∃ u ∈ cong p K (n + n'), a = cell X b w m * part S'ᶜ u

def infl (k : LA n n' K → W) (x a : GA K (n + n')) : W :=
  if h : ∃ m, Over X S' b a m then if x⁻¹ * a ∈ Zeta.lat p (n + n') S' then k h.choose else 0 else 0

def midCoef : Submodule R (GA K (n + n') → W) := .span R {f | ∃ k ∈ 𝒮, ∃ x, f = infl X S' b k x}

@[simps] def mid : Sys R (par (endSub n n' K b)) (SubspaceFlagVertex K (n + n')) (GA K (n + n') → W) :=
  ⟨(·.1 • ·), fun γ f a => f ((X.emb γ.1)⁻¹ * a), fun s => if Shares s (endSub n n' K b) then midCoef X S' b 𝒮 else ⊥,
    fun s => vanish R W {a | ∃ m, Over X S' b a m ∧ m.1 ∈ X.alive A (s.map fun v => (leviVertex b v).1) ∧ Inner (s.map fun v => (leviVertex b v).2)}⟩

variable (R) in
def tw (m : LA n n' K) : Rˣ := if b then 1 else eps p .univ R (X.cls m.2 ^ n / X.cls m.1 ^ n')

variable (R) in
def midCap (s : List (SubspaceFlagVertex K (n + n'))) (f : GA K (n + n') → W) (a : GA K (n + n')) : W :=
  infl X S' b (fun m => (tw R X b m)⁻¹.val • endCap X S b (cellTr n n' R X S b) s ({x | a⁻¹ * x ∈ Zeta.lat p (n + n') S'}.indicator f) m) a a

variable (R) in
def count (f : GA K (n + n') → W) (m : LA n n' K) : W :=
  (tw R X b m).val • ∑ᶠ x ∈ Set.range fun w => (cell X b w m : GA K (n + n') ⧸ Zeta.lat p (n + n') S'), f (mix S' (levi m, x.out))

def twistedMidCoeffModule : Submodule R (LA n n' K → W) := 𝒮.comap (LinearMap.pi fun m => (tw R X b m).val • .proj m)

theorem mem_mcoef {k} : k ∈ twistedMidCoeffModule X b 𝒮 ↔ (fun m => (tw R X b m).val • k m) ∈ 𝒮 := .rfl

abbrev MiddleSystem := mid X S' b (twistedMidCoeffModule X b 𝒮) A

def toLev := (MiddleSystem X S' b 𝒮 A).map (lev X 𝒮 A) (leviVertex b) (count R X S' b)

variable (R) in
structure Ok : Prop where
  nil : IsNilpotent (p : R)
  low : IsLev p S
  lev : IsLev p S'
  le : S ⊆ S'
  supp : X.IsSupp S A

def cen (z : (Af K)ˣ × (Af K)ˣ) : LA n n' K := (X.nat (Cx.diag fun _ => z.1), X.nat (Cx.diag fun _ => z.2))

def IsCentral (κ : Set ((Af K)ˣ × (Af K)ˣ) → R) (ω : (Af K)ˣ × (Af K)ˣ → R) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : CompactSpace Z) (_ : T2Space Z) (ι : Z → (Af K)ˣ × (Af K)ˣ) (m : Set Z → R), Continuous ι ∧
    (∀ z, part (wild p K)ᶜ (ι z).1 = 1 ∧ part (wild p K)ᶜ (ι z).2 = 1) ∧ IsDist .univ m ∧ (κ = fun U => m (ι ⁻¹' U)) ∧
    IsLocallyConstant (ω ∘ ι) ∧ ∀ z, ∀ f ∈ 𝒮, ∀ a, f (a * cen X (ι z)) = ω (ι z) • f a

def blockMat (y : LeviMatrix₃ n n' K) (z : Fin n × Fin n' → Af K) : Mat K (n + n') (n + n') :=
  blk (fromBlocks y.1 0 0 y.2) + idem X.Pᶜ • (radMat b z - 1) + idem X.P • (radMat (!b) z - 1)

variable (n n') in
def tri : Set (Mat K (n + n') (n + n')) := {y | X.Stable .univ (endSub n n' K b, endSub n n' K b) y}

variable (n n') in
def parSite (χ : Kˣ →* R) : Site (Kx (n + n') (n + n') K) (Mat K (n + n') (n + n')) R :=
  { zetaSite (n + n') X S' χ with
    allowed := (Shares · (endSub n n' K b, endSub n n' K b))
    sym := (fun γ => (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2)), X.mvMat γ, X.orientationGenerator R (X.emb γ.1) (X.emb γ.2) * χ (γ.1.det / γ.2.det))) ''
      (par (endSub n n' K b) : Set (GeneralLinearOver K (n + n'))) ×ˢ (par (endSub n n' K b) : Set (GeneralLinearOver K (n + n'))) }

def onClosed {Y : Type} [TopologicalSpace Y] (O Z : Set Y) (μ : Set Y → R) (V : Set Y) : R :=
  if h : ∃ U, IsTest O U ∧ U ∩ Z = V ∩ Z then μ h.choose else 0

abbrev IsLKer (χ : Kˣ →* R) (cL : LeviKernel n n' K R) : Prop := ((zetaSite n X S' χ).prod (zetaSite n' X S' χ)).IsCocycle (dimX K n + dimX K n') cL

variable (t : Fin (2 * (Cx.deg K * (n * n'))) → Fin n × Fin n' → K)

def IsTorus : Prop := ∀ w, w ∈ Submodule.span ℤ (.range t) ↔ ∀ i, IsIntegral ℤ (w i)

variable (T : List (GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n')) → LeviMatrix₃ n n' K → Set (Fin n × Fin n' → Af K) → R)

def alongRad (s : List (GeneralLinearOver K (n + n') × GeneralLinearOver K (n + n'))) (U : Set (Mat K (n + n') (n + n'))) (y : LeviMatrix₃ n n' K) : R := T s y (blockMat X b y ⁻¹' U)

structure IsRadTrace : Prop where
  deg : ∀ s, s.length ≠ 2 * (Cx.deg K * (n * n')) + 1 → T s = 0
  dist : ∀ s y, IsDist .univ (T s y)
  smooth : ∀ s V, IsTest .univ V → IsLocallyConstant (T s · V)
  closed : ∀ s y V, IsTest .univ V → cob (T · y V) s = 0
  tame : ∀ s y V z, IsTest .univ V → idem (wild p K) • z = 0 → T s y ((z + ·) '' V) = T s (idem (wild p K) • y) V
  eqv : ∀ γ ∈ par (endSub n n' K b), ∀ δ ∈ par (endSub n n' K b), ∀ s y U, IsTest .univ U →
    let g := (split b γ).2
    let h := (split b δ).2
    X.orientationGenerator R (X.emb γ) (X.emb δ) * alongRad X b T (s.map ((γ, δ) * ·)) (X.mvMat (γ, δ) '' U) (X.mvMat (g.1, h.1) y.1, X.mvMat (g.2, h.2) y.2) =
      X.orientationGenerator R (X.emb g.1) (X.emb h.1) * X.orientationGenerator R (X.emb g.2) (X.emb h.2) * alongRad X b T s U y
  period : kuhn (T · 1 {z | ∀ i, z i ∈ ArtinSoluble.Z.K.Ad.integralFiniteAdeles₈ K}) (fun I => (rad b (∑ i ∈ I, t i), 1)) = 1

def inflKer (cL : LeviKernel n n' K R) : Ker (n + n') (n + n') K R :=
  cup (2 * (deg K * (n * n'))) (fun s => integ (cL (s.map (leviKernelPair b)))) fun s => alongRad X b T (s.map Vx.g)

def HasFace (χ : Kˣ →* R) (n n' : ℕ) (κ : Set ((Af K)ˣ × (Af K)ˣ) → R) (c : ∀ N, [NeZero N] → Ker N N K R) [NeZero n] [NeZero n'] : Prop :=
  if b then IsFace X S' χ κ (c _) (c n) (c n') else IsFace X S' χ (fun U => κ (Prod.swap ⁻¹' U)) (c _) (c n') (c n)

def parZetaCo (c : Ker (n + n') (n + n') K R) (la : (Af K)ˣ → R) (η : List (SubspaceFlagVertex K (n + n')) → (GA K (n + n') → W) → M) (s : List (SubspaceFlagVertex K (n + n')))
    (f : GA K (n + n') → W) : M :=
  (parFib n n' K b).pull (dimX K (n + n')) (fun a => (parFib n n' K b).keep (X.fund (n + n') (n + n') a)) (X.zetaLattice S' (cong p K _))
    (cup (dimX K (n + n')) (fun r => η (r.map forget)) (push fun r => onClosed (invOn _ S') (tri n n' X b) (c r))) s
    ({z : Pt _ _ K | z.2 ∈ tri n n' X b}.indicator (X.zetaKernel S' (cong p K _) stdTest la f))

def parZeta (c : Ker (n + n') (n + n') K R) (la : (Af K)ˣ → R) (Ψ : Sys R (par (endSub n n' K b)) (SubspaceFlagVertex K (n + n')) (GA K (n + n') → W)) : Ψ.Ch →ₗ[R] Ψ.Ch :=
  Ψ.desc (parZetaCo X S' b c la Ψ.of)

def leviKer (la : (Af K)ˣ → (Af K)ˣ → R) (h : LA n n' K → W) (z : LA n n' K × LeviMatrix₃ n n' K) : W :=
  X.zetaKernel (R := R) S' (cong p K n) stdTest 1 (fun x₁ => X.zetaKernel S' (cong p K n') stdTest (la (X.cls z.1.1 / X.cls x₁)) (fun x₂ => h (x₁, x₂)) (z.1.2, z.2.2))
    (z.1.1, z.2.1)

def leviLat (j : SubspaceFlagVertex K n × SubspaceFlagVertex K n') (z : LA n n' K × LeviMatrix₃ n n' K) : Set (GA K n) × Set (GA K n') :=
  (X.zetaLattice S' (cong p K n) j.1 (z.1.1, z.2.1), X.zetaLattice S' (cong p K n') j.2 (z.1.2, z.2.2))

def leviPair (v : (FibreVertex₂ K n × FibreVertex₂ K n') × SubspaceFlagVertex K n × SubspaceFlagVertex K n') : Kx n n K × Kx n' n' K := (pairUp (v.1.1, v.2.1), pairUp (v.1.2, v.2.2))

def leviForget {J : Type} (v : (FibreVertex₂ K n × FibreVertex₂ K n') × J) : SubspaceFlagVertex K n × SubspaceFlagVertex K n' := (v.1.1.map id .fst, v.1.2.map id .fst)

def leviZetaCo (f : LeviFamily n n' K) (cL : LeviKernel n n' K R) (la : (Af K)ˣ → (Af K)ˣ → R) (η : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n') → (LA n n' K → W) → M)
    (s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K n')) (h : LA n n' K → W) : M :=
  (leviFib n n' K).pull (dimX K n + dimX K n') f (leviLat X S')
    (cup (dimX K n + dimX K n') (fun r => η (r.map leviForget)) fun r k a => integ (cL (r.map leviPair)) fun y => k (a, y)) s (leviKer X S' la h)

def leviZeta (f : LeviFamily n n' K) (cL : LeviKernel n n' K R) (la : (Af K)ˣ → (Af K)ˣ → R) : (lev X 𝒮 A).Ch →ₗ[R] (lev X 𝒮 A).Ch :=
  Sys.desc _ (leviZetaCo X S' f cL la (Sys.of _))

end ArtinAllFields.EF.Op.Bd
