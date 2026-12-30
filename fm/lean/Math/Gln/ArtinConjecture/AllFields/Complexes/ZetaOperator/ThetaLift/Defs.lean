import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.Defs
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
noncomputable section
open scoped Classical TensorProduct Pointwise
namespace ArtinAllFields.Zeta.ZetaThetaLift
open Matrix Ch ArtinAllFields.Cx
open Lc (IsSch)

section
variable {R G Γ 𝔾 I J B : Type} [CommRing R] [Group G] [Group Γ] [Group 𝔾] [TopologicalSpace 𝔾] [AddCommGroup B] [Module R B]

def schwartzOnQuotient (V : Subgroup 𝔾) (𝒮 : Submodule R B) : Submodule R (𝔾 → B) where
  carrier := {φ | IsSch .univ φ ∧ (∀ y, φ y ∈ 𝒮) ∧ ∀ u ∈ V, ∀ y, φ (y * u) = φ y}
  zero_mem' := ⟨.zero, fun _ => zero_mem _, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, fun y => add_mem (a.2.1 y) (b.2.1 y), fun u m => by simp [a.2.2 u m, b.2.2 u m]⟩
  smul_mem' r _ a := ⟨a.1.const_smul r, fun y => 𝒮.smul_mem r (a.2.1 y), fun u m => by simp [a.2.2 u m]⟩

variable (R) in
@[simps] def triv (act : Γ → J → J) : Sys R Γ J R := ⟨act, fun _ x => x, fun _ => ⊤, fun _ => ⊥⟩

variable (R) in
def permutationRep {Y : Type} (mv : G →* Equiv.Perm Y) : Representation R G (Y → R) := ⟨⟨fun γ => LinearMap.funLeft R R (mv γ).symm, by ext; simp [← Equiv.Perm.inv_def]⟩,
  fun _ _ => by dsimp only; rw [map_mul]; rfl⟩

variable (G Γ 𝔾 I) in
structure CorrespondenceFibre₃ where
  𝔉 : Fib G I
  l : G →* 𝔾
  r : Γ →* 𝔾
  V : Subgroup 𝔾

namespace CorrespondenceFibre₃
variable (C : CorrespondenceFibre₃ G Γ 𝔾 I) (Ψ : Sys R Γ J B) (act : Γ → J → J)

structure Valid : Prop where
  fib : C.𝔉.Valid
  comm : ∀ γ, ∀ u ∈ C.V, Commute (C.r γ) u

@[simps] def tot : Sys R (G × Γ) (I × J) (𝔾 → B) where
  act γ := Prod.map (C.𝔉.act γ.1) (Ψ.act γ.2)
  ρ γ φ y := Ψ.ρ γ.2 (φ ((C.l γ.1)⁻¹ * y * C.r γ.2))
  sub t := if C.𝔉.ok (t.map Prod.fst) then schwartzOnQuotient C.V (Ψ.sub (t.map Prod.snd)) else ⊥
  null t := if C.𝔉.bd (t.map Prod.fst) then ⊤ else .pi .univ fun _ => Ψ.null (t.map Prod.snd)

def mv : G →* Equiv.Perm 𝔾 := (MulAction.toPermHom 𝔾 𝔾).comp C.l

@[simp] theorem prep_mv_eq_apply_inv_mul (γ) (h : 𝔾 → R) (y) : permutationRep R C.mv γ h y = h ((C.l γ)⁻¹ * y) := rfl

variable (R)

abbrev cov : Sys R G (I × J) (𝔾 → R) := (C.tot (triv R act)).res (MonoidHom.inl G Γ)

abbrev fibre (V : Subgroup 𝔾) : Sys R G I (𝔾 → R) := C.𝔉.sys (fun γ => permutationRep R C.mv γ) (schwartzOnQuotient V ⊤)

variable {R} (e : ℤ) (F : List J → (C.cov R act).Ch)

structure IsLoc : Prop where
  nil : F [] = 0
  deg : ∀ s, F s ∈ DifferentialGrading.X (s.length - 1 + e)
  mem : ∀ s, F s ∈ Sys.chainsOnVertices _ {i | i.2 ∈ s}
  eqv : ∀ γ s, F (List.map (act γ) s) = Sys.deck _ _ (1, γ) (F s)

structure IsLift : Prop extends C.IsLoc act e F where
  closed : ∀ s, d (F s) = cob F s
  const : ∀ j (m : 𝔾), ∃ x, Sys.map _ (C.fibre R ⊥) Prod.fst (fun h y => h (y * m)) (F [j]) = Sys.map _ _ Prod.fst id (F [j]) + d x

variable {act} in
def real : Ψ.Ch →ₗ[R] (C.tot Ψ).Ch := Ψ.desc fun s b => Sys.map _ _ id (fun h y => h y • b) (F s)

variable {P : Subgroup G} (𝔎 : Fib P I)

abbrev piece : CorrespondenceFibre₃ P Γ 𝔾 I := ⟨𝔎, C.l.comp P.subtype, C.r, C.V⟩

def onFace (t : List (I × J)) (φ : 𝔾 → B) : ((C.piece 𝔎).tot Ψ).Ch :=
  if h : ∃ γ, 𝔎.ok ((t.map Prod.fst).map (C.𝔉.act γ)) then Sys.of _ (t.map ((C.tot Ψ).act (h.choose, 1))) ((C.tot Ψ).ρ (h.choose, 1) φ) else 0

def toFace : (C.tot Ψ).Ch →ₗ[R] ((C.piece 𝔎).tot Ψ).Ch :=
  Sys.desc _ fun t φ => (-1 : ℤ) ^ t.length • (cob (C.onFace Ψ 𝔎 · φ) t - d (C.onFace Ψ 𝔎 t φ))

end CorrespondenceFibre₃
end

variable {p : ℕ} (n : ℕ) [Fact p.Prime] {K R W J : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] [AddCommGroup W] [Module R W]
  (X : Side p K) (S : Set (Pl K)) (χ : (Af K)ˣ →* Rˣ) (O : Subgroup (GA K 1)) (b : Bool)

variable (p) in
abbrev congruenceAwayFromPlaces : Subgroup (GA K n) := (cong p K n).map (part Sᶜ)

def right : GeneralLinearOver K n × GA K 1 →* GA K n × GA K 1 := ((part S).comp X.emb).prodMap (part S)

@[simps] def one : CorrespondenceFibre₃ (GeneralLinearOver K 1) (GA K 1) (GA K 1) (SubspaceFlagVertex K 1) := ⟨tits K 1, X.emb, part S, O⟩

@[simps] def lev : CorrespondenceFibre₃ (GeneralLinearOver K n × GeneralLinearOver K 1) (GeneralLinearOver K n × GA K 1) (GA K n × GA K 1) (FibreVertex₂ K n × SubspaceFlagVertex K 1) :=
  ⟨(fib K n n).prod (tits K 1), X.emb.prodMap X.emb, right n X S, (congruenceAwayFromPlaces p n S).prod O⟩

@[simps] def big : CorrespondenceFibre₃ (GeneralLinearOver K (n + 1)) (GeneralLinearOver K n × GA K 1) (GA K (n + 1)) (FibreVertex₂ K (n + 1)) :=
  ⟨fib K (n + 1) n, X.emb, levi.comp (right n X S), O.map (levi.comp (.inr _ _)) ⊔ congruenceAwayFromPlaces p (n + 1) S⟩

variable (K) in
abbrev faceFib := cut n (endSub n K b) (if b then n else 0)

abbrev face := (big n X S O).piece (faceFib n K b)

def chr : GA K 1 →* R := (Units.coeHom R).comp (χ.comp ((part S).comp X.cls))

structure IsLastVectorLevel : Prop where
  isOpen : IsOpen (O : Set (GA K 1))
  le : O ≤ cong 1 K 1
  off : congruenceAwayFromPlaces p 1 S ≤ O
  triv : ∀ u ∈ O, chr X S χ u = 1

def avg (φ : GA K 1 → W) : W := ∑ᶠ x : GA K 1 ⧸ O.comap (part S), chr X S χ x.out • φ (part S x.out)

@[simps] def line : Sys R (GA K 1) (GA K 1) R := ⟨(· * ·), fun t x => chr X S χ t • x, fun _ => ⊤, fun _ => ⊥⟩

def push₁ : ((one X S O).tot (line X S χ)).Ch →ₗ[R] (X.one S χ).Ch := Sys.map _ _ Prod.fst fun φ a => avg X S χ O fun t => φ (a * t)

variable (K R) in
def radSite : Kron.Site (GeneralLinearOver K (n + 1)) (Fin n → Af K) R :=
  ⟨fun _ => True, .univ, fun _ => .univ, Set.range fun γ : par (endSub n K b) => ((γ.1 * ·), fun w => (split b (rat γ.1 * rad b w)).1, 1)⟩

variable {n} (tr : List (GeneralLinearOver K (n + 1)) → Set (Fin n → Af K) → R)

structure IsRadTr : Prop where
  cocycle : (radSite n K R b).IsCocycle (2 * (deg K * n)) tr
  unit : ∃ (t : Fin (2 * (deg K * n)) → Fin n → K) (U : _), Kron.IsTest .univ U ∧ (∀ i, (algebraMap K (Af K) ∘ t i + ·) '' U = U) ∧
    IsUnit (Kron.kuhn (tr · U) fun T => rad b (∑ i ∈ T, t i))

def pr : CoordSubspace K (n + 1) →o CoordSubspace K n := ⟨Submodule.map (LinearMap.funLeft K K Fin.castSucc), fun _ _ => Submodule.map_mono⟩

def toLev (v : FibreVertex₂ K (n + 1)) : FibreVertex₂ K n × SubspaceFlagVertex K 1 :=
  let m := (split b (toPar (endSub n K b) v.g)).2
  (v.map (fun _ => m.1) ((if endSub n K b ∈ Prod.fst '' v.fl then pr else ⊥).prodMap .id), .plain m.2)

def trCap (s : List (FibreVertex₂ K (n + 1) × J)) (φ : GA K (n + 1) → W) (m : GA K n × GA K 1) : W := integ (tr (s.map (·.1.g))) fun w => φ (X.cell b w m)

def trace (Ψ : Sys R (GeneralLinearOver K n × GA K 1) J W) : ((face n X S O b).tot Ψ).Ch →ₗ[R] ((lev n X S O).tot Ψ).Ch :=
  Sys.cap _ _ (Prod.map (toLev b) id) (2 * (deg K * n)) (trCap X b tr)

def ker (φ : GA K (n + 1) → GA K n → W) (z : Pt (n + 1) n K) : W := ∑ᶠ x : GA K n ⧸ congruenceAwayFromPlaces p n S,
  if idem S • x.out.val = idem S • (z.2 * z.1.val).submatrix id Fin.castSucc then
    (stdTest (idem Sᶜ • (x.out⁻¹.val * z.2 * z.1.val)) : R) •
      avg X S χ O fun t => φ (z.1 * (part S (rad true ((z.2 * z.1.val) · (.last n)) * levi (x.out, 1)))⁻¹ * levi (1, t)) x.out else 0

def leviThetaKernel (φ : GA K n × GA K 1 → GA K n → W) (m : GA K n × GA K 1) (y : Mat K n n) : W :=
  X.zetaKernel (R := R) S (cong p K n) stdTest 1 (fun x => avg X S χ O fun t => φ (m.1 * (part S x)⁻¹, m.2 * t) x) (m.1, y)

def faceCap (c : Ker (n + 1) n K R) (s : List (FibreVertex₂ K (n + 1) × SubspaceFlagVertex K n × GA K 1)) (φ : GA K (n + 1) → GA K n → W) : GA K (n + 1) → W :=
  push c (s.map (Prod.map id Prod.fst)) (ker X S χ O φ)

def leviCap (c : Ker n n K R) (s : List ((FibreVertex₂ K n × SubspaceFlagVertex K 1) × SubspaceFlagVertex K n × GA K 1)) (φ : GA K n × GA K 1 → GA K n → W) (m : GA K n × GA K 1) : W :=
  integ (c (s.map fun v => pairUp (v.1.1, v.2.1))) (leviThetaKernel X S χ O φ m)

def forgetL (v : (FibreVertex₂ K n × SubspaceFlagVertex K 1) × J) : SubspaceFlagVertex K n × SubspaceFlagVertex K 1 := (forget v.1, v.1.2)

variable (n K) in
def baseAct (γ : GeneralLinearOver K n × GA K 1) : SubspaceFlagVertex K n × GA K 1 → SubspaceFlagVertex K n × GA K 1 := Prod.map (γ.1 • ·) (γ.2 * ·)

variable {X S} (H : Hyp n R X S)

@[simps] def base : Sys R (GeneralLinearOver K n × GA K 1) (SubspaceFlagVertex K n × GA K 1) (GA K n → H.W) :=
  ⟨baseAct n K, fun γ f => chr X S χ γ.2 • H.low.ρ γ.1 f, fun _ => coef S (cong p K n) H.π, fun s => H.low.null (s.map Prod.fst)⟩

def facePushforward (c : Ker (n + 1) n K R) : ((face n X S O b).tot (base χ H)).Ch →ₗ[R] (X.parSys S b H.π χ H.𝓘).Ch :=
  Sys.cap _ _ forget (deg K * (n + 1) * n) (faceCap X S χ O c)

def leviPushforward (c : Ker n n K R) : ((lev n X S O).tot (base χ H)).Ch →ₗ[R] (X.leviSys S H.π χ H.𝓘).Ch := Sys.cap _ _ forgetL (dimX K n) (leviCap X S χ O c)

end ArtinAllFields.Zeta.ZetaThetaLift
