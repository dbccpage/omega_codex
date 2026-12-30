import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.IntegralSumExchange
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
set_option linter.unusedSectionVars false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
structure MpR (n : ℕ) (α : ℝ) where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  pr : G →* Sp n ℝ
  cov : IsCoveringMap pr
  surj : Function.Surjective pr
  zz : G
  ker : ∀ x, pr x = 1 ↔ x = 1 ∨ x = zz
  central : ∀ x, zz * x = x * zz
  mt : GL (Fin n) ℝ → G
  proj_auxMap_eq : ∀ a, pr (mt a) = mS a
  nt : Sym n ℝ → G
  proj_unipotentLift : ∀ b, pr (nt b) = nS b
  wt : G
  proj_weylLift : pr wt = wSp n _
  γψ : ℝ → ℂ
  γψ_norm : ∀ x, x ≠ 0 → ‖γψ x‖ = 1
  γψ_pos : ∀ x, 0 < x → γψ x = 1
  γ0 : ℂ
  γ0_ne : γ0 ≠ 0
  ω : Representation ℂ G (SchwartzMap (Fin n → ℝ) ℂ)
  weilRep_central_eq_neg : ∀ Φ, ω zz Φ = -Φ
  ω_n : ∀ b Φ x, ω (nt b) Φ x =
    Complex.exp (2 * Real.pi * Complex.I * (α * ((x ᵥ* b.1) ⬝ᵥ x / 2) : ℝ)) * Φ x
  ω_m : ∀ a Φ x, ω (mt a) Φ x = (γψ a.val.det)⁻¹ * (|a.val.det| ^ (1 / 2 : ℝ) : ℝ) * Φ (x ᵥ* a.val)
  ω_w : ∀ Φ y, ω wt Φ y = γ0 * ∫ x, Φ x * Complex.exp (2 * Real.pi * Complex.I * (α * (x ⬝ᵥ y) : ℝ))
  ω_unit : ∀ g Φ, ∫⁻ x, ‖ω g Φ x‖ₑ ^ 2 = ∫⁻ x, ‖Φ x‖ₑ ^ 2
  ω_cont : Continuous fun p : G × SchwartzMap (Fin n → ℝ) ℂ => ω p.1 p.2
attribute [instance] MpR.grp MpR.top MpR.tg
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ} {κ : ℝ}
  {ψ : GlobalAddCharacter F S0}
def Ghf (M : Mps ψ n) : Subgroup (FiniteAdelicSymplecticGroup F S0 n × ∀ v, (M v).G) := Subgroup.closure
  {x | (∀ v, (M v).pr (x.2 v) = spMap (finiteAdeleEval v) x.1) ∧ ∀ᶠ v in cofinite, ∃ k, x.2 v = (M v).s k}
structure SemilocalMetaplecticCovers (ψ : GlobalAddCharacter F S0) (n : ℕ) where
  re : ∀ w, MpR n (ψ.α w)
  fin : ∀ v : S0, Mp n v.1 (ψ.ψS v)
abbrev SemilocalMetaplecticCovers.G (C : SemilocalMetaplecticCovers ψ n) := (∀ w, (C.re w).G) × ∀ v, (C.fin v).G
def SemilocalMetaplecticCovers.pr (C : SemilocalMetaplecticCovers ψ n) (y : C.G) : SAdicSymplecticGroup F S0 n := (fun w => (C.re w).pr (y.1 w), fun v => (C.fin v).pr (y.2 v))
def SemilocalMetaplecticCovers.lift (C : SemilocalMetaplecticCovers ψ n) (g : SAdicSymplecticGroup F S0 n) : C.G := Classical.epsilon fun y => C.pr y = g
abbrev AdelicMetaplecticGroup (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n) := C.G × Ghf M
abbrev SemilocalMetaplecticCovers.S (_ : SemilocalMetaplecticCovers ψ n) := (InfinitePlace F → SchwartzMap (Fin n → ℝ) ℂ) × ∀ v : S0, SchwartzBruhatSpace n v.1
def evR (w : InfinitePlace F) : RR F S0 →+* ℝ := (Pi.evalRingHom _ w).comp (RingHom.fst _ _)
def evS (v : S0) : RR F S0 →+* Fv F v.1 :=
  (Pi.evalRingHom (fun v : S0 => Fv F v.1) v).comp (RingHom.snd _ _)
variable (C : SemilocalMetaplecticCovers ψ n) (M : Mps ψ n)
def prH (x : AdelicMetaplecticGroup C M) : GA F S0 n := (C.pr x.1, x.2.1.1)
def liftH (g : GA F S0 n) : AdelicMetaplecticGroup C M := Classical.epsilon fun x => prH C M x = g
def mH (a : AdelicGL F S0 (Fin n)) : AdelicMetaplecticGroup C M := Classical.epsilon fun x =>
  (∀ w, x.1.1 w = (C.re w).mt (GeneralLinearGroup.map (evR w) a.1)) ∧
  (∀ v, x.1.2 v = (C.fin v).mt (GeneralLinearGroup.map (evS v) a.1)) ∧ x.2.1.1 = mS a.2 ∧
  ∀ v, x.2.1.2 v = (M v).mt (GeneralLinearGroup.map (finiteAdeleEval v) a.2)
def nH (u : GA F S0 n) : AdelicMetaplecticGroup C M := Classical.epsilon fun x => prH C M x = u ∧
  (∀ w, ∃ b, x.1.1 w = (C.re w).nt b) ∧ (∀ v, ∃ b, x.1.2 v = (C.fin v).nt b) ∧ ∀ v, ∃ b, x.2.1.2 v = (M v).nt b
def longWeylElementLift : AdelicMetaplecticGroup C M := liftH C M (ιG S0 (mS (Jn n F) * wSp n F))
def IsKernelSign (z : AdelicMetaplecticGroup C M) (e : ℂ) : Prop := open Classical in prH C M z = 1 ∧
  e = (∏ w, if z.1.1 w = 1 then 1 else -1) * (∏ v, if z.1.2 v = 1 then 1 else -1) *
    ∏ᶠ v, if z.2.1.2 v = 1 then 1 else -1
def γH (a : AdelicGL F S0 (Fin n)) : ℂ := (∏ w, (C.re w).γψ (evR w a.1.val.det)) *
  (∏ v, (C.fin v).γψ (evS v a.1.val.det)) * ∏ᶠ v, (M v).γψ (finiteAdeleEval v a.2.val.det)
def ωR (Φ : C.S) (y : C.G) (r : Fin n → F) : ℂ := (∏ w, (C.re w).ω (y.1 w) (Φ.1 w) fun i => re w (r i)) *
  ∏ v, ((C.fin v).ω (y.2 v) (Φ.2 v)).1 fun i => toV v.1 (r i)
def ωH (ΦR : C.S) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (x : AdelicMetaplecticGroup C M) (r : Fin n → F) : ℂ :=
  ωR C ΦR x.1 r * ∏ᶠ v, ((M v).ω (x.2.1.2 v) (Φ v)).1 fun i => toV v.1 (r i)
def theta (ΦR : C.S) (Φ : ∀ v : Pf F S0, SchwartzBruhatSpace n v.1) (x : AdelicMetaplecticGroup C M) : ℂ := ∑' r, ωH C M ΦR Φ x r
def IsEps (ε : AdelicMetaplecticGroup C M → ℂ) : Prop := ∀ γ, prH C M γ ∈ ΓG S0 n → (ε γ = 1 ∨ ε γ = -1) ∧
  ∀ ΦR Φ x, IsPureSchwartzTensor Φ → theta C M ΦR Φ (γ * x) = ε γ * theta C M ΦR Φ x
def AdelicMaximalCompactSp (S0 : Finset (Pl F)) (n : ℕ) : Set (GA F S0 n) :=
  {g | (∀ w, g.1.1 w ∈ Kre n) ∧ (∀ v : S0, g.1.2 v ∈ Kv n v.1) ∧ g.2 ∈ Kf S0 n}
def mA (a : AdelicGL F S0 (Fin n)) : GA F S0 n := ((fun w => mS (GeneralLinearGroup.map (evR w) a.1),
  fun v => mS (GeneralLinearGroup.map (evS v) a.1)), mS a.2)
def AdelicIwasawaHeight (g : GA F S0 n) : ℝ := Classical.epsilon fun r => ∃ a, ∃ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∃ k ∈ AdelicMaximalCompactSp S0 n,
  g = mA a * u * k ∧ r = abDet a
def LocalIwasawaHeight {v : Pl F} (g : Sp n (Fv F v)) : ℝ := Classical.epsilon fun r => ∃ a b, ∃ k ∈ Kv n v,
  g = mS a * nS b * k ∧ r = ‖a.val.det‖
def GenFn (f : AdelicMetaplecticGroup C M → ℂ) : Prop := (∀ z e x, IsKernelSign C M z e → f (z * x) = e * f x) ∧
  (∀ x : AdelicMetaplecticGroup C M, Continuous fun y => f (x * ((y, 1), 1))) ∧
  ∃ (J0 : ∀ v : S0, Subgroup (C.fin v).K') (J : ∀ v, Subgroup (M v).K'),
    (∀ v, IsOpen (J0 v : Set (C.fin v).K')) ∧ (∀ v, IsOpen (J v : Set (M v).K')) ∧ (∀ᶠ v in cofinite, J v = ⊤) ∧
    ∀ k : AdelicMetaplecticGroup C M, k.1.1 = 1 → (∀ v, ∃ j ∈ J0 v, k.1.2 v = (C.fin v).s j) →
      (∀ v, ∃ j ∈ J v, k.2.1.2 v = (M v).s j) → rt k f = f
abbrev NormOneAdelicGL (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :=
  G1 F S0 (Fin n)
def pj (a : AdelicGL F S0 (Fin n)) : NormOneAdelicGL F S0 n := Classical.epsilon fun g => g.1.2 = a.2 ∧ ∃ t : ℝ, 0 < t ∧
  a.1.val = (diagonal fun _ => ((fun _ => t), 1)) * g.1.1.val
def ex (φ : NormOneAdelicGL F S0 n → ℂ) (a : AdelicGL F S0 (Fin n)) : ℂ := φ (pj a)
abbrev LeviUnipotentRadical (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) :=
  adelicUnipotentRadicalGL F S0 (Fin n) fun i => -(i : ℤ)
structure LeviMeasureData (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ) where
  m : GeneralLinearMeasureData F S0 (Fin n)
  ν : Measure (LeviUnipotentRadical F S0 n)
  E : Set (LeviUnipotentRadical F S0 n)
  q : IsQ (ΓL F S0 (Fin n)) _ ν E
def LeviMeasureData.Cusp (l : LeviMeasureData F S0 n) (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) : Prop :=
  CuspRep ((ΓL F S0 _).subgroupOf (G1 F S0 _)) (𝒩L F S0 _) l.m.μ l.m.D ρ
def ψL (ψ : GlobalAddCharacter F S0) (u : AdelicGL F S0 (Fin n)) : ℂ := (∏ w, ψ.re w (evR w (supA u.1.val))) *
  (∏ v, (ψ.ψS v (evS v (supA u.1.val)) : ℂ)) * ∏ᶠ v, (ψ.loc v (finiteAdeleEval v (supA u.2.val)) : ℂ)
def WL (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) (φ : AdelicGL F S0 (Fin n) → ℂ) (a : AdelicGL F S0 (Fin n)) : ℂ :=
  ∫ u in l.E, φ (u.1 * a) * (ψL ψ u.1)⁻¹ ∂l.ν
def MaxCompactSemilocalGL (S0 : Finset (Pl F)) (n : ℕ) : Set (GL (Fin n) (RR F S0)) :=
  {g | (∀ w, g.val.map (evR w) * (g.val.map (evR w))ᵀ = 1) ∧
    ∀ v, GeneralLinearGroup.map (evS v) g ∈ IntegralGLSubgroup v.1 (Fin n)}
def IsSmoothKFiniteGL (φ : AdelicGL F S0 (Fin n) → ℂ) : Prop := FinSmooth φ ∧
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt ((k, 1) : AdelicGL F S0 (Fin n)) φ) '' MaxCompactSemilocalGL S0 n))
def IsSmoothKFiniteSp (φ : GA F S0 n → ℂ) : Prop := IsOpen {h : FiniteAdelicSymplecticGroup F S0 n | rt (1, h) φ = φ} ∧
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k φ) '' {k ∈ AdelicMaximalCompactSp S0 n | k.2 = 1}))
abbrev PMs (S0 : Finset (Pl F)) (n : ℕ) := (v : Pf F S0) → Submodule ℂ (GL (Fin n) (Fv F v.1) → ℂ)
def IsWhittakerSpace {v : Pl F} (χ : AddChar (Fv F v) Circle) (P : Submodule ℂ (GL (Fin n) (Fv F v) → ℂ)) : Prop :=
  ∀ W ∈ P, ∀ u, UniT u → ∀ a, W (u * a) = (χ (supA u.val) : ℂ) * W a
def IsPureWhittakerTensorGL (𝒰 : PMs S0 n) (W : (v : Pf F S0) → GL (Fin n) (Fv F v.1) → ℂ) : Prop :=
  (∀ v, W v ∈ 𝒰 v) ∧ ∀ᶠ v in cofinite, IsNormalizedSphericalGL (W v)
def IsCompL (ψ : GlobalAddCharacter F S0) (l : LeviMeasureData F S0 n) (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (𝒰 : PMs S0 n) : Prop :=
  (∀ v, IrrAdmFn (𝒰 v) ∧ IsWhittakerSpace (ψ.loc v) (𝒰 v)) ∧ (∀ᶠ v in cofinite, ∃ W ∈ 𝒰 v, IsNormalizedSphericalGL W) ∧
  ∀ φ ∈ ρ, FinSmooth (ex φ) → ∀ g, (fun h => WL ψ l (ex φ) (g, h)) ∈
    Submodule.span ℂ {P | ∃ W, IsPureWhittakerTensorGL 𝒰 W ∧ P = whittakerEulerProduct W}
def Sec (ρ : Submodule ℂ (NormOneAdelicGL F S0 n → ℂ)) (du : Bool) (f : AdelicMetaplecticGroup C M → ℂ) : Prop := GenFn C M f ∧
  FiniteDimensional ℂ (Submodule.span ℂ ((fun k => rt k f) '' {k | prH C M k ∈ AdelicMaximalCompactSp S0 n})) ∧
  (∀ u ∈ adelicUnipotentRadicalSp S0 (maximalParabolicWeight n n), ∀ x, f (nH C M u * x) = f x) ∧ ∀ x, ∃ φ ∈ ρ, ∀ a, f (mH C M a * x) =
    γH C M a * (abDet a ^ (((n : ℝ) + 1) / 2) : ℝ) * ex φ (if du then (starGL a.1, starGL a.2) else a)
def fl (s : ℂ) (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ := (AdelicIwasawaHeight (prH C M x) : ℂ) ^ s * f x
def localFlatTwist {v : Pl F} {χ : AddChar (Fv F v) Circle} (N : Mp n v χ) (s : ℂ) (f : N.G → GL (Fin n) (Fv F v) → ℂ)
    (x : N.G) : GL (Fin n) (Fv F v) → ℂ := (LocalIwasawaHeight (N.pr x) : ℂ) ^ s • f x
def Wh (l : LeviMeasureData F S0 n) (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ := WL ψ l (fun a => (γH C M a)⁻¹ * f (mH C M a * x)) 1
def IsRepsP (Rp : Set (Sp n F)) : Prop := ∀ γ, ∃! r, r ∈ Rp ∧ ∃ a b, γ = mS a * nS b * r
def eisT (ε f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) (γ : Sp n F) : ℂ :=
  ε (liftH C M (ιG S0 γ)) * f (liftH C M (ιG S0 γ) * x)
def eis (ε : AdelicMetaplecticGroup C M → ℂ) (Rp : Set (Sp n F)) (f : AdelicMetaplecticGroup C M → ℂ) (x : AdelicMetaplecticGroup C M) : ℂ := ∑' γ : Rp, eisT C M ε f x γ
def Fam.IsSupercuspidalFamily₂ {v : Pl F} (𝔤 : Fam n v) : Prop := ∀ i x y, ∃ K, IsCompact K ∧ ∀ g,
  ‖g.val.det‖ = 1 → (𝔤.δ i).ip x ((𝔤.δ i).π g y) ≠ 0 → g ∈ K
end SymplecticTransfer
