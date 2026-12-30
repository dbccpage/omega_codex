import Gln.ArtinConjecture.SolubleLayers.LinearMethod.ZetaOperator.Defs
noncomputable section
open Matrix Filter Topology NumberField IsDedekindDomain
namespace ArtinSoluble.L.Op
open Z.K (cob)
open ArtinGalois.Z (FiniteAdeles₈ FiniteAdelicGeneralLinear₂ iK cpt finitePlaceInclusion₂)
open C.Rec (Pole M)
open Loc
variable {p : ℕ} [Fact p.Prime] {𝔈 : Curve p} {k : Type} [Field k] [NumberField k] {Q : Quad p k 𝔈}
  {K : IntermediateField ℚ Qb} [NumberField K] [Algebra k K] {P : Type} [Fintype P] [DecidableEq P] {𝒦 : P → PField p}
  [∀ v, FiniteDimensional ℚ_[p] (𝒦 v)] {F : ∀ v, Model 𝔈 (𝒦 v)} {N : ℕ}
  {R δ δ' : Type} [CommRing R] [Fintype δ] [DecidableEq δ] [Fintype δ'] [DecidableEq δ']

def smoothing (w : RamanujanSelberg.Pl K) (x : Matrix (Fin N) (Fin N) (w.adicCompletion K)) : R :=
  ∑ i ∈ .range (N + 1), (-1) ^ i * Ring.inverse (Ideal.absNorm w.asIdeal : R) ^ (N * i - i.choose 2) *
    ({y ∈ MulAction.orbit (RamanujanSelberg.KO w N) (((RamanujanSelberg.blockScalarDiagonal i (Classical.epsilon (RamanujanSelberg.Unif w)))⁻¹ : GL (Fin N) _) : _ ⧸ RamanujanSelberg.KO w N) |
      ∀ a b, ‖(y.out⁻¹.val * x) a b‖ ≤ 1}.ncard : R)

open Classical in
variable (p) in
def outside (S : Set (RamanujanSelberg.Pl K)) (q' : RamanujanSelberg.Pl K) (x : AdelicMatrix K N) : R :=
  if ∀ w ∈ tame p K \ insert q' S, ∀ a b, ‖x a b w‖ ≤ 1 then smoothing q' (x.map (· q')) else 0

variable (p K) in
structure Aux where
  S : Set (RamanujanSelberg.Pl K)
  finite : S.Finite
  sub : S ⊆ tame p K
  q' : RamanujanSelberg.Pl K
  notMem : q' ∉ S
  cut : Cut p
  freq : (cut.c : 𝓞 K) ∈ q'.asIdeal
  supp : ∃ q ∈ S, (cut.d : 𝓞 K) ∉ q.asIdeal

variable (p) in
structure Level.IsStd (L : Level K N R δ) (S : Set (RamanujanSelberg.Pl K)) (ϰ : L.U →* Rˣ) : Prop where
  le : ∀ u ∈ L.U, ∀ w, cpt w u ∈ RamanujanSelberg.KO w N
  prod : ∀ T : Set (RamanujanSelberg.Pl K), ∀ u ∈ L.U, part T u ∈ L.U
  full : ∀ a : FiniteAdelicGeneralLinear₂ K N, (∀ w, cpt w a ∈ RamanujanSelberg.KO w N) → ∃ u : L.U, u.1 = part (tame p K \ S) a ∧ ϰ u = 1
  smooth : IsLocallyConstant ϰ
  σ_eq : ∀ u : L.U, part (tame p K) u.1 = u.1 → L.σ u = (ϰ u : R) • 1

def Aux.fn (A : Aux p K) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* Rˣ) (x : AdelicMatrix K N) : R :=
  ext0 (nebentypusIndicator U ϰ) (pr A.S x) * outside p A.S A.q' x

abbrev Zeta.std {𝔭 : Periods Q} {X : Frame Q K 𝒦} (Z : Zeta F N 𝔭 X) [Algebra (Witt p) R] [TopologicalSpace R] (A : Aux p K)
    {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* Rˣ) (f : (FiniteAdeles₈ K)ˣ → R) (t : Pole p (Idx F N) → Matrix δ' δ R) : AdelicCochain K N R δ' → AdelicCochain K N R δ :=
  Z.op A.cut A.S f (A.fn ϰ) t U

def Frame.level (X : Frame Q K 𝒦) (𝒱 : Weight N) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (h : IsNeat U) (ϰ : U →* ℂ_[p]ˣ) :
    Level K N ℂ_[p] (AllEmbeddings 𝒦 → 𝒱.d) := ⟨U, h,
  { toFun u := (ϰ u : ℂ_[p]) • X.rep 𝒱 u
    map_one' := by simp
    map_mul' u v := by rw [smul_mul_smul_comm]; simp }⟩

structure Frame.IsCrit (X : Frame Q K 𝒦) (s : Bool) (𝒱 : Weight N) (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) (f f' : Z.Form) : Prop where
  alg : ∀ v, IsAlg (χ.comp (X.inc v))
  crit : ∀ v σ i, 1 ≤ 𝒱.wt i + integerWeights (χ.comp (X.inc v)) σ ↔ side σ = s
  wt : ArtinGalois.Z.HasWeights₂ f K fun _ => 𝒱.wt
  wt' : ArtinGalois.Z.HasWeights₂ f' K fun σ i => 𝒱.wt i + integerWeights (χ.comp (X.inc (X.emb.symm σ).1)) (X.emb.symm σ).2
  twist : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ →
    (eulerAt K f' w).map Q.ι = ((eulerAt K f w).map Q.ι).comp (.C (χ (idele w ϖ) : ℂ_[p]) * .X)

def Val (ι : ℂ →+* ℂ_[p]) (Ω : ℂ_[p]) (f : Z.Form) (Φ : Set GQ) (S : Set QPlace) : ℂ_[p] :=
  (∏ᶠ (σ : GQ ⧸ f.G) (_ : σ.out ∈ Φ), ∏ k ∈ f.wt (Qb.conj * σ.out), (-1) ^ k) * f.Val ι Φ (fun _ => Ω) S ∅

variable (p) in
def above (S : Set (RamanujanSelberg.Pl K)) : Set QPlace := {v | v.char = p ∨ ∃ w ∈ S, ArtinGalois.Z.Under K v w}

def DualHeckeEulerFactor (w : RamanujanSelberg.Pl K) (H : Polynomial ℂ) : ℂ := H.reverse.eval (Ideal.absNorm w.asIdeal : ℂ)⁻¹ / H.leadingCoeff

structure IsCentral (ι : ℂ →+* ℂ_[p]) (f : Z.Form) (z : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) : Prop where
  global : ∀ x : Kˣ, z (x.map (algebraMap K (FiniteAdeles₈ K)).toMonoidHom) = 1
  unif : ∀ᶠ w in cofinite, ∀ ϖ, RamanujanSelberg.Unif w ϖ → (z (idele w ϖ) : ℂ_[p]) = ι (eigen w (eulerAt K f w) f.N)

variable (K) in
def up (b : (FiniteAdeles₈ k)ˣ) : (FiniteAdeles₈ K)ˣ := Classical.epsilon fun c =>
  Tendsto (fun x : k => algebraMap K (FiniteAdeles₈ K) (algebraMap k K x)) ((𝓝 b.val).comap (algebraMap k _)) (𝓝 c.val)

def Periods.value (𝔭 : Periods Q) (s : Bool) (A : Aux p K) (f : Z.Form) : ℂ_[p] :=
  (Classical.epsilon (IsCentral (K := K) Q.ι f) (up K (𝔭.b s)) : ℂ_[p]) * Q.ι (DualHeckeEulerFactor A.q' (eulerAt K f A.q')) *
    Val Q.ι (𝔭.Ω s) f {g | ∀ w ∈ f.wt g, 1 ≤ w} (above p A.S)

def Frame.cor (X : Frame Q K 𝒦) (𝒱 : Weight N) {U : Subgroup (FiniteAdelicGeneralLinear₂ K N)} (ϰ : U →* ℂ_[p]ˣ) (Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p])
    (a : FiniteAdelicGeneralLinear₂ K N) : Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] :=
  (nebentypusIndicator U ϰ (part (tame p K) a) * ∏ v, Φ v (a.map (X.π v))) • X.rep 𝒱 a⁻¹

variable (F) in
def Frame.t (X : Frame Q K 𝒦) (s : Bool) (𝒱 : Weight N) (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) (Φ : ∀ v, GL (Fin N) (𝒦 v) → ℂ_[p]) :
    Pole p (Idx F N) → Matrix (AllEmbeddings 𝒦 → 𝒱.d) (AllEmbeddings 𝒦 → 𝒱.d) ℂ_[p] :=
  Op.tprod fun v => (F v).t s 𝒱 (χ.comp (X.inc v)) (Φ v)

abbrev toChar (χ : (FiniteAdeles₈ K)ˣ →ₜ* ℂ_[p]ˣ) : (FiniteAdeles₈ K)ˣ →* ℂ_[p] := (Units.coeHom _).comp χ.toMonoidHom

end ArtinSoluble.L.Op
