import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.Bd
open Matrix Ch ArtinAllFields.Cx
open Kron (Site IsTest IsDist kuhn)
variable {p n : ℕ} [Fact p.Prime] {K R W M : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  [AddCommGroup M] (X : Side p K) (S S' : Set (Pl K)) (b : Bool)

variable (n K) in
abbrev LA : Type := GA K n × GA K 1

variable (n K) in
abbrev LeviMatrix₅ : Type := Mat K n n × Mat K 1 1

variable (n K R) in
abbrev LeviKernel₃ : Type := List (Kx n n K × Kx 1 1 K) → Set (LeviMatrix₅ n K) → R

variable (n K) in
abbrev LeviFamily₂ : Type := List (Set (GA K n) × Set (GA K 1)) → List (FibreVertex₂ K n × FibreVertex₂ K 1) → ℤ

def pr₁ : CoordSubspace K (n + 1) →o CoordSubspace K n := ⟨fun F => (F ⊓ if b then endSub n K b else ⊤).map (LinearMap.funLeft K K Fin.castSucc),
  fun _ _ h => Submodule.map_mono (inf_le_inf_right _ h)⟩
def pr₂ : CoordSubspace K (n + 1) →o CoordSubspace K 1 := ⟨fun F => (F ⊓ if b then ⊤ else endSub n K b).map (LinearMap.funLeft K K fun _ => Fin.last n),
  fun _ _ h => Submodule.map_mono (inf_le_inf_right _ h)⟩

def frame (g : GeneralLinearOver K (n + 1)) : GeneralLinearOver K n × GeneralLinearOver K 1 := (split b (toPar (endSub n K b) g)).2

def window (lo m : ℕ) : ℕ →o ℕ := ⟨fun i => min (i - lo) m, fun _ _ _ => by dsimp only; omega⟩

def leviFramedVertex (v : FibreVertex₂ K (n + 1)) : FibreVertex₂ K n × FibreVertex₂ K 1 :=
  (v.map (frame b · |>.1) ((pr₁ b).prodMap (window (if b then 0 else 1) (if b then n else n + 1))), v.map (frame b · |>.2) ((pr₂ b).prodMap (window (if b then n else 0) (if b then 2 else 1))))

def leviPairVertex (v : Kx (n + 1) (n + 1) K) : Kx n n K × Kx 1 1 K :=
  (v.map (fun g => ((frame b g.1).1, (frame b g.2).1)) ((pr₁ b).prodMap (pr₁ b)), v.map (fun g => ((frame b g.1).2, (frame b g.2).2)) ((pr₂ b).prodMap (pr₂ b)))

variable (n K) in
abbrev parFib := cut (n + 1) (endSub n K b) (if b then n else 1)

variable (n K) in
abbrev leviFib := (fib K n n).prod (fib K 1 1)

def leviAct : GeneralLinearOver K n × GeneralLinearOver K 1 →* Equiv.Perm (Set (GA K n) × Set (GA K 1)) :=
  .mk' (fun γ => (X.latAct γ.1).prodCongr (X.latAct γ.2)) fun _ _ => by simp only [Prod.fst_mul, Prod.snd_mul, map_mul]; rfl

abbrev IsLFund (f : LeviFamily₂ n K) : Prop := (leviFib n K).IsFund (dimX K n + dimX K 1) (leviAct X) (X.good ×ˢ X.good) f

def tens (𝒮₁ : Submodule R (GA K n → W)) (𝒮₂ : Submodule R (GA K 1 → R)) : Submodule R (LA n K → W) :=
  .span R {h | ∃ f ∈ 𝒮₁, ∃ g ∈ 𝒮₂, h = fun a => g a.2 • f a.1}

variable (𝒮 : Submodule R (LA n K → W)) (A : Set (Pos K))

@[simps] def lev : Sys R (GeneralLinearOver K n × GeneralLinearOver K 1) (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (LA n K → W) :=
  ⟨fun γ => Prod.map (γ.1 • ·) (γ.2 • ·), fun γ h a => h ((X.emb γ.1, X.emb γ.2)⁻¹ * a), fun _ => 𝒮,
    fun r => vanish R W {a | a.1 ∈ X.alive A (r.map Prod.fst)}⟩

def Over (a : GA K (n + 1)) (m : LA n K) : Prop := ∃ w, ∃ u ∈ cong p K (n + 1), a = X.cell b w m * part S'ᶜ u

def infl (k : LA n K → W) (x a : GA K (n + 1)) : W :=
  if h : ∃ m, Over X S' b a m then if x⁻¹ * a ∈ Zeta.lat p (n + 1) S' then k h.choose else 0 else 0

def midCoef : Submodule R (GA K (n + 1) → W) := .span R {f | ∃ k ∈ 𝒮, ∃ x, f = infl X S' b k x}

@[simps] def mid : Sys R (par (endSub n K b)) (SubspaceFlagVertex K (n + 1)) (GA K (n + 1) → W) :=
  ⟨(·.1 • ·), fun γ f a => f ((X.emb γ.1)⁻¹ * a), fun s => if Shares s (endSub n K b) then midCoef X S' b 𝒮 else ⊥,
    fun s => vanish R W {a | ∃ m, Over X S' b a m ∧ m.1 ∈ X.alive A (s.map fun v => (leviVertex₂ b v).1)}⟩

variable (R) in
def tw (m : LA n K) : Rˣ := if b then 1 else eps p .univ R (X.cls m.2 ^ n / X.cls m.1)

variable (R) in
def midCap (s : List (SubspaceFlagVertex K (n + 1))) (f : GA K (n + 1) → W) (a : GA K (n + 1)) : W :=
  infl X S' b (fun m => (tw R X b m)⁻¹.val • X.endCap S b (X.cellTr n R S b) s ({x | a⁻¹ * x ∈ Zeta.lat p (n + 1) S'}.indicator f) m) a a

variable (R) in
def count (f : GA K (n + 1) → W) (m : LA n K) : W :=
  (tw R X b m).val • ∑ᶠ x ∈ Set.range fun w => (X.cell b w m : GA K (n + 1) ⧸ Zeta.lat p (n + 1) S'), f (mix S' (levi m, x.out))

def blockMat (y : LeviMatrix₅ n K) (z : Fin n → Af K) : Mat K (n + 1) (n + 1) :=
  blocks (fromBlocks y.1 0 0 y.2) + idem X.Pᶜ • (radMat b z - 1) + idem X.P • (radMat (!b) z - 1)

variable (n) in
def tri : Set (Mat K (n + 1) (n + 1)) := {y | X.Stable .univ (endSub n K b, endSub n K b) y}

variable (n R) in
def parSite : Site (Kx (n + 1) (n + 1) K) (Mat K (n + 1) (n + 1)) R :=
  { X.site (n + 1) (n + 1) R with
    allowed := (Shares · (endSub n K b, endSub n K b))
    sym := (fun γ => (Vx.map (γ * ·) ((CoordSubspace.move γ.1).prodMap (CoordSubspace.move γ.2)), X.mvMat γ, X.orientationGenerator R (X.emb γ.1) (X.emb γ.2))) ''
      (par (endSub n K b) : Set (GeneralLinearOver K (n + 1))) ×ˢ (par (endSub n K b) : Set (GeneralLinearOver K (n + 1))) }

def onClosed {Y : Type} [TopologicalSpace Y] (Z : Set Y) (μ : Set Y → R) (V : Set Y) : R :=
  if h : ∃ U, IsTest .univ U ∧ U ∩ Z = V ∩ Z then μ h.choose else 0

def prodKer (c₁ : Ker n n K R) (c₂ : Ker 1 1 K R) : LeviKernel₃ n K R :=
  cup (dimX K 1) (fun s => integ (c₁ (s.map Prod.fst))) fun s U y => c₂ (s.map Prod.snd) {y' | (y, y') ∈ U}

variable (T : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1)) → LeviMatrix₅ n K → Set (Fin n → Af K) → R)

def alongRad (s : List (GeneralLinearOver K (n + 1) × GeneralLinearOver K (n + 1))) (U : Set (Mat K (n + 1) (n + 1))) (y : LeviMatrix₅ n K) : R := T s y (blockMat X b y ⁻¹' U)

structure IsRadTrace : Prop where
  deg : ∀ s, s.length ≠ 2 * (Cx.deg K * n) + 1 → T s = 0
  dist : ∀ s y, IsDist .univ (T s y)
  smooth : ∀ s V, IsTest .univ V → IsLocallyConstant (T s · V)
  closed : ∀ s y V, IsTest .univ V → cob (T · y V) s = 0
  tame : ∀ s y V z, IsTest .univ V → idem (wild p K) • z = 0 → T s y ((z + ·) '' V) = T s (idem (wild p K) • y) V
  eqv : ∀ γ ∈ par (endSub n K b), ∀ δ ∈ par (endSub n K b), ∀ s y U, IsTest .univ U →
    let g := (split b γ).2
    let h := (split b δ).2
    X.orientationGenerator R (X.emb γ) (X.emb δ) * alongRad X b T (s.map ((γ, δ) * ·)) (X.mvMat (γ, δ) '' U) (X.mvMat (g.1, h.1) y.1, X.mvMat (g.2, h.2) y.2) =
      X.orientationGenerator R (X.emb g.1) (X.emb h.1) * X.orientationGenerator R (X.emb g.2) (X.emb h.2) * alongRad X b T s U y
  monic : ∃ (t : Fin (2 * (Cx.deg K * n)) → Fin n → K) (V : AddSubgroup (Fin n → Af K)), IsTest .univ (V : Set (Fin n → Af K)) ∧
    (∀ i, (idem X.P - idem X.Pᶜ) • (algebraMap K (Af K) ∘ t i) ∈ V) ∧ (p : R) ∣ kuhn (T · 1 V) (fun I => (rad b (∑ i ∈ I, t i), 1)) - 1

def inflKer (cL : LeviKernel₃ n K R) : Ker (n + 1) (n + 1) K R :=
  cup (2 * (deg K * n)) (fun s => integ (cL (s.map (leviPairVertex b)))) fun s => alongRad X b T (s.map Vx.g)

def parZetaCo (c : Ker (n + 1) (n + 1) K R) (la : (Af K)ˣ → R) (η : List (SubspaceFlagVertex K (n + 1)) → (GA K (n + 1) → W) → M) (s : List (SubspaceFlagVertex K (n + 1)))
    (f : GA K (n + 1) → W) : M :=
  (parFib n K b).pull (dimX K (n + 1)) (fun a => (parFib n K b).keep (X.fund (n + 1) (n + 1) a)) (X.zetaLattice S' (cong p K _))
    (cup (dimX K (n + 1)) (fun r => η (r.map forget)) (push fun r => onClosed (tri n X b) (c r))) s
    ({z : Pt _ _ K | z.2 ∈ tri n X b}.indicator (X.zetaKernel S' (cong p K _) stdTest la f))

def parZeta (c : Ker (n + 1) (n + 1) K R) (la : (Af K)ˣ → R) (Ψ : Sys R (par (endSub n K b)) (SubspaceFlagVertex K (n + 1)) (GA K (n + 1) → W)) : Ψ.Ch →ₗ[R] Ψ.Ch :=
  Ψ.desc (parZetaCo X S' b c la Ψ.of)

def leviKer (la : (Af K)ˣ → (Af K)ˣ → R) (h : LA n K → W) (z : LA n K × LeviMatrix₅ n K) : W :=
  X.zetaKernel (R := R) S' (cong p K n) stdTest 1 (fun x₁ => X.zetaKernel S' (cong p K 1) stdTest (la (X.cls z.1.1 / X.cls x₁)) (fun x₂ => h (x₁, x₂)) (z.1.2, z.2.2))
    (z.1.1, z.2.1)

def leviLat (j : SubspaceFlagVertex K n × SubspaceFlagVertex K 1) (z : LA n K × LeviMatrix₅ n K) : Set (GA K n) × Set (GA K 1) :=
  (X.zetaLattice S' (cong p K n) j.1 (z.1.1, z.2.1), X.zetaLattice S' (cong p K 1) j.2 (z.1.2, z.2.2))

def leviPair (v : (FibreVertex₂ K n × FibreVertex₂ K 1) × SubspaceFlagVertex K n × SubspaceFlagVertex K 1) : Kx n n K × Kx 1 1 K := (pairUp (v.1.1, v.2.1), pairUp (v.1.2, v.2.2))

def leviForget {J : Type} (v : (FibreVertex₂ K n × FibreVertex₂ K 1) × J) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := (v.1.1.map id .fst, v.1.2.map id .fst)

def leviZetaCo (f : LeviFamily₂ n K) (cL : LeviKernel₃ n K R) (la : (Af K)ˣ → (Af K)ˣ → R) (η : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1) → (LA n K → W) → M)
    (s : List (SubspaceFlagVertex K n × SubspaceFlagVertex K 1)) (h : LA n K → W) : M :=
  (leviFib n K).pull (dimX K n + dimX K 1) f (leviLat X S')
    (cup (dimX K n + dimX K 1) (fun r => η (r.map leviForget)) fun r k a => integ (cL (r.map leviPair)) fun y => k (a, y)) s (leviKer X S' la h)

def leviZeta (f : LeviFamily₂ n K) (cL : LeviKernel₃ n K R) (la : (Af K)ˣ → (Af K)ˣ → R) : (lev X 𝒮 A).Ch →ₗ[R] (lev X 𝒮 A).Ch :=
  Sys.desc _ (leviZetaCo X S' f cL la (Sys.of _))

end ArtinAllFields.Bd
