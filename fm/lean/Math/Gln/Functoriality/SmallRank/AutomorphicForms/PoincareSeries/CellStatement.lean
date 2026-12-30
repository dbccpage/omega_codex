import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.Statement
open NumberField IsDedekindDomain Matrix
noncomputable section
namespace AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} {n : ℕ}
def symplecticWeylMatrix (n : ℕ) (R : Type) [Field R] : Mat n R := fromBlocks 0 1 (-1) 0
def superdiagSum {R : Type} [Field R] (ν : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if (j : ℕ) = i + 1 then ν i j else 0
def qf (b : Matrix (Fin n) (Fin n) F) (x : Fin n → F) : F := (x ᵥ* b) ⬝ᵥ x / 2
def Psi.R (ψ : Psi F S0) (q : F) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (∑ w, ψ.α w * re w q : ℝ)) * ∏ v, (ψ.ψS v (toV v.1 q) : ℂ)
def wR (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ) (γ : Mat n F)
    (x : SAdicSymplecticGroup F S0 n) : ℂ :=
  (∏ w, wre w (γ.map (re w) * (x.1 w).val)) * ∏ v, wS v (γ.map (toV v.1) * (x.2 v).val)
def IsWhittakerEquivariant (ψ : Psi F S0) (wre : InfinitePlace F → Mat n ℝ → ℂ)
    (wS : (v : S0) → Mat n (Fv F v) → ℂ) : Prop :=
  ∀ (ν : GL (Fin n) F) (b : Matrix (Fin n) (Fin n) F) (x : SAdicSymplecticGroup F S0 n), UpperUni ν.val → b.IsSymm →
    wR wre wS (siegelLeviBlockMatrix ν * siegelUnipotentMatrix b) x = ψ.R (superdiagSum ν.val + qf b (lastBasisVector n F)) * wR wre wS 1 x
structure Cover (F : Type) [Field F] (n : ℕ) where
  G : Type
  grp : Group G
  pr : G → Mat n F
  projMapMul : ∀ x y, pr (grp.mul x y) = pr x * pr y
  proj_mem₂ : ∀ x, pr x ∈ Sp n F
  ε : G → ℂ
  ε_sign : ∀ z, pr z = 1 → ε z = 1 ∨ ε z = -1
  mt : GL (Fin n) F → G
  proj_auxMap_eq : ∀ a, pr (mt a) = siegelLeviBlockMatrix a
  nt : Matrix (Fin n) (Fin n) F → G
  proj_unipotentLift : ∀ b, b.IsSymm → pr (nt b) = siegelUnipotentMatrix b
  wt : G
  proj_weylLift : pr wt = symplecticWeylMatrix n F
  γψ : F → ℂ
  γψ_norm : ∀ x, x ≠ 0 → ‖γψ x‖ = 1
instance (C : Cover F n) : Group C.G := C.grp
structure Sec (ψ : Psi F S0) (C : Cover F n) (sg : ℤ) (ς : ℝ) where
  V : Type
  addCommGroup₂ : AddCommGroup V
  mod : Module ℂ V
  rep : GL (Fin n) F →* Module.End ℂ V
  Λ : V →ₗ[ℂ] ℂ
  whittakerEquivariant : ∀ (ν : GL (Fin n) F) ξ, UpperUni ν.val → Λ (rep ν ξ) = ψ.f (superdiagSum ν.val) * Λ ξ
  f : ℝ → C.G → V
  law : ∀ τ (a : GL (Fin n) F) b x, b.IsSymm → f τ (C.mt a * C.nt b * x) =
    (C.γψ a.val.det * (finiteAbsAway S0 a.val.det : ℂ) ^
      (sg * (sg * ς + τ * Complex.I) + (n + 1) / 2 : ℂ)) • rep a (f τ x)
  gen : ∀ τ z x, C.pr z = 1 → f τ (z * x) = C.ε z • f τ x
  cont : ∀ x a, Continuous fun τ => Λ (rep a (f τ x))
instance {ψ : Psi F S0} {C : Cover F n} {sg : ℤ} {ς : ℝ} (σ : Sec ψ C sg ς) : AddCommGroup σ.V := σ.addCommGroup₂
instance {ψ : Psi F S0} {C : Cover F n} {sg : ℤ} {ς : ℝ} (σ : Sec ψ C sg ς) : Module ℂ σ.V := σ.mod
def Sec.W {ψ : Psi F S0} {C : Cover F n} {sg : ℤ} {ς : ℝ} (σ : Sec ψ C sg ς) (x : C.G) (τ : ℝ)
    (a : GL (Fin n) F) : ℂ := σ.Λ (σ.rep a (σ.f τ x))
def representativeCoefficient (Rep : (Fin n → F) → Set (GL (Fin n) F))
    (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (gL : Mat n F) (WL : ℝ → GL (Fin n) F → ℂ) (γ : ℝ → ℂ) (sg : ℤ) (ς : ℝ)
    (T : ℕ) (y : Fin n → F) (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, Complex.exp ((sg * ς + τ * Complex.I) ^ 2) *
    ((u * (absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (sg * ς + τ * Complex.I : ℂ) * γ τ *
    ∑' a : Rep y, term wre wS gL WL sg ς T g τ a
structure Base (𝓕 : Frames F S0 n) (b0 b1 ς κ : ℝ) where
  ψ : Psi F S0
  ψ_cond : ∃ f0 : SIntegerRing F S0, f0 ≠ 0 ∧ ∀ y : F, (∀ z ∈ SIntegerRing F S0, ψ.f (y * z) = 1) → (f0 : F) * y ∈ SIntegerRing F S0
  Rep : (Fin n → F) → Set (GL (Fin n) F)
  hRep : IsReps Rep
  wre : InfinitePlace F → Mat n ℝ → ℂ
  wS : (v : S0) → Mat n (Fv F v) → ℂ
  wN : IsWhittakerEquivariant ψ wre wS
  C : Cover F n
  sA : Sec ψ C 1 ς
  sB : Sec ψ C (-1) ς
  lift : 𝓕.Lag → C.G
  projLiftEqFrame : ∀ L, C.pr (lift L) = 𝓕.g L
  γ : ℝ → ℂ
  w1A : W1 𝓕 (fun L => sA.W (lift L)) b1
  w1B : W1 𝓕 (fun L => sB.W (lift L)) b1
  cellRealTorusDecay : ∀ w, RealTorusDecayBound (wre w) κ
  w2fin : ∀ v, LocalWhittakerBound (wS v)
  γ_cont : Continuous γ
  γ_growth : ∃ C m : ℝ, ∀ τ, ‖γ τ‖ ≤ C * (1 + |τ|) ^ m
  ωf : ℕ → ℂ
  ωf_bd : ∀ T, IsPrimeToPlaces S0 T → ωf T ≠ 0 ∧ ‖ωf T‖ ≤ absR S0 (T : F) ^ (n * b0) ∧
    ‖ωf T‖⁻¹ ≤ absR S0 (T : F) ^ (n * b0)
  cen : ∀ T, IsPrimeToPlaces S0 T → ∀ t : GL (Fin n) F, t.val = (T : F) • 1 → ∀ ξ, sA.rep t ξ = ωf T • ξ
  γ0 : ℂ
open Classical in
structure Data' (𝓕 : Frames F S0 n) (b0 b1 ς κ : ℝ) extends Base 𝓕 b0 b1 ς κ where
  Ω : 𝓕.Lag → (Fin n → F) → 𝓞 F → (Fin n → F) → ℂ
  ΩX : ∀ r' N y, PrimeTo S0 N →
    Ω 𝓕.X r' N y = if ∀ i, (y i - r' i) / (N : F) ∈ SIntegerRing F S0 then 1 else 0
  l43 : WeilRepIndicatorProperties 𝓕 Ω
  AB : ∀ T g u r' N, IsPrimeToPlaces S0 T → 0 < u → PrimeTo S0 N →
    ∑' L, ∑' y : {y : Fin n → F // y ≠ 0},
      Ω L r' N y * representativeCoefficient Rep wre wS (𝓕.g L) (sA.W (lift L)) 1 1 ς T y g u =
    ∑' β : {β : Matrix (Fin n) (Fin n) F // β.IsSymm}, ∑' y : {y : Fin n → F // y ≠ 0},
      γ0 * gaussFourierIntegral ψ β r' N y *
        representativeCoefficient Rep wre wS (symplecticWeylMatrix n F * siegelUnipotentMatrix β) (sB.W (C.wt * C.nt β)) γ (-1) ς T y g u
open Classical in
def Base.c {𝓕 : Frames F S0 n} {b0 b1 ς κ : ℝ} (𝒟 : Base 𝓕 b0 b1 ς κ) (r : Fin n → F)
    (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ :=
  if r = 0 then 0 else representativeCoefficient 𝒟.Rep 𝒟.wre 𝒟.wS 1 (𝒟.sA.W (𝒟.lift 𝓕.X)) 1 1 ς 1 r g u
open Classical in
structure Weil (ψ : Psi F S0) (C : Cover F n) (γ0 : ℂ) where
  𝒮 : Type
  act : C.G → 𝒮 → 𝒮
  act_one : ∀ Φ, act 1 Φ = Φ
  act_mul : ∀ x y Φ, act (x * y) Φ = act x (act y Φ)
  ev : 𝒮 → (Fin n → F) → ℂ
  gen : ∀ z Φ y, C.pr z = 1 → ev (act z Φ) y = C.ε z * ev Φ y
  ev_n : ∀ b Φ x, b.IsSymm → ev (act (C.nt b) Φ) x = ψ.f (qf b x) * ev Φ x
  ev_m : ∀ (a : GL (Fin n) F) Φ x, ev (act (C.mt a) Φ) x =
    (C.γψ a.val.det)⁻¹ * (finiteAbsAway S0 a.val.det ^ (1 / 2 : ℝ) : ℝ) * ev Φ (x ᵥ* a.val)
  ev_w : ∀ Φ (r' : Fin n → F) (N : 𝓞 F) y, PrimeTo S0 N →
    (∀ x, ev Φ x ≠ 0 → ∀ i, (x i - r' i) / (N : F) ∈ SIntegerRing F S0) →
    ev (act C.wt Φ) y = γ0 * (((absR S0 (N : F) ^ n)⁻¹ : ℝ) * hatInt fun z : Fin n → SIntegerRing F S0 =>
      ev Φ (fun i => r' i + (N : F) * z i) * ψ.f ((fun i => r' i + (N : F) * z i) ⬝ᵥ y))
  ind : (Fin n → F) → 𝓞 F → 𝒮
  ev_ind : ∀ r' N y, PrimeTo S0 N →
    ev (ind r' N) y = if ∀ i, (y i - r' i) / (N : F) ∈ SIntegerRing F S0 then 1 else 0
def whittakerSectionProduct {ψ : Psi F S0} {C : Cover F n} {sg : ℤ} {ς : ℝ} {γ0 : ℂ} (ω : Weil ψ C γ0) (σ : Sec ψ C sg ς)
    (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ) (Φ : ω.𝒮) (T : ℕ)
    (g : SAdicSymplecticGroup F S0 n) (τ : ℝ) (x : C.G) : ℂ :=
  (∏ w, wre w ((C.pr x).map (re w) * scalarLeviMatrix n ℝ T * (g.1 w).val)) *
  (∏ v, wS v ((C.pr x).map (toV v.1) * scalarLeviMatrix n _ T * (g.2 v).val)) *
  (ω.ev (ω.act x Φ) (lastBasisVector n F) * σ.Λ (σ.f τ x))
def poincare {ψ : Psi F S0} {C : Cover F n} {sg : ℤ} {ς : ℝ} {γ0 : ℂ} (ω : Weil ψ C γ0)
    (σ : Sec ψ C sg ς) (wre : InfinitePlace F → Mat n ℝ → ℂ) (wS : (v : S0) → Mat n (Fv F v) → ℂ)
    (RG : Set C.G) (γ : ℝ → ℂ) (Φ : ω.𝒮) (T : ℕ) (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ :=
  ∑' x : RG, (2 * Real.pi : ℂ)⁻¹ * ∫ τ : ℝ, Complex.exp ((sg * ς + τ * Complex.I) ^ 2) *
    ((u * (absR S0 (T : F) ^ n)⁻¹ : ℝ) : ℂ) ^ (sg * ς + τ * Complex.I : ℂ) * γ τ *
    whittakerSectionProduct ω σ wre wS Φ T g τ x
structure Data'' (𝓕 : Frames F S0 n) (b0 b1 ς κ : ℝ) extends Base 𝓕 b0 b1 ς κ where
  ω : Weil ψ C γ0
  liftX : lift 𝓕.X = 1
  l43 : WeilRepIndicatorProperties 𝓕 fun L r' N => ω.ev (ω.act (lift L) (ω.ind r' N))
  RG : Set C.G
  hRG : ∀ x : C.G, ∃! r, r ∈ RG ∧ ∃ ν, MemMaximalUnipotent ν ∧ C.pr x = ν * C.pr r
  absA : ∀ Φ T g, IsPrimeToPlaces S0 T → ∃ K : ℝ, ∀ τ (s : Finset RG), ∑ x ∈ s, ‖whittakerSectionProduct ω sA wre wS Φ T g τ x‖ ≤ K
  absB : ∀ Φ T g, IsPrimeToPlaces S0 T → ∃ K : ℝ, ∀ τ (s : Finset RG), ∑ x ∈ s, ‖whittakerSectionProduct ω sB wre wS Φ T g τ x‖ ≤ K
  v2 : Pl F
  supp : ∀ τ x, sB.f τ x ≠ 0 → ∃ (a : GL (Fin n) (Fv F v2)) (b β : Matrix (Fin n) (Fin n) (Fv F v2)),
    b.IsSymm ∧ β.IsSymm ∧ (C.pr x).map (toV v2) = siegelLeviBlockMatrix a * siegelUnipotentMatrix b * symplecticWeylMatrix n _ * siegelUnipotentMatrix β
  AB : ∀ Φ T g u, IsPrimeToPlaces S0 T → 0 < u →
    poincare ω sA wre wS RG 1 Φ T g u = poincare ω sB wre wS RG γ Φ T g u
def leviWhittakerSum (Rep : (Fin n → F) → Set (GL (Fin n) F)) (wre : InfinitePlace F → Mat n ℝ → ℂ)
    (wS : (v : S0) → Mat n (Fv F v) → ℂ) (k : ℝ → ℂ) (W : GL (Fin n) F → ℂ) (r : Fin n → F)
    (γ : GL (Fin n) F) (g : SAdicSymplecticGroup F S0 n) (u : ℝ) : ℂ :=
  ∑' a : Rep r, wR wre wS (siegelLeviBlockMatrix a.1 * siegelLeviBlockMatrix γ) g * (finiteAbsAway S0 a.1.val.det ^ (1 + n / 2 : ℝ) : ℝ) *
    k (u * finiteAbsAway S0 a.1.val.det) * W a
end AdelicSymplecticBasics
namespace AdelicSymplecticBasics
def WhittakerCoeffTranslation : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)) (n : ℕ)
    (ψ : Psi F S0) (Rep : (Fin n → F) → Set (GL (Fin n) F)) (wre : InfinitePlace F → Mat n ℝ → ℂ)
    (wS : (v : S0) → Mat n (Fv F v) → ℂ) (k : ℝ → ℂ) (W : GL (Fin n) F → ℂ),
    IsReps Rep → IsWhittakerEquivariant ψ wre wS → (∀ ν a, UpperUni ν.val → W (ν * a) = ψ.f (superdiagSum ν.val) * W a) →
    ∀ r (γ : GL (Fin n) F) g u, leviWhittakerSum Rep wre wS k W r 1 g u =
      (finiteAbsAway S0 γ.val.det ^ (1 + n / 2 : ℝ) : ℝ) *
        leviWhittakerSum Rep wre wS k (fun a => W (a * γ)) (r ᵥ* (γ⁻¹).val) γ g (u * finiteAbsAway S0 γ.val.det)
def PoincareCellProperties : Prop :=
  ∀ (n d n0 : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 →
    ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 M : ℝ, ∀ κ ≥ κ0,
      ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
      Module.finrank ℚ F = d → S0.card = n0 → ∀ (𝓕 : Frames F S0 n), LeviPartRealBound 𝓕 →
      ∀ 𝒟 : Data' 𝓕 b0 b1 ς κ,
        DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) ∧ PoincareCoefficientExtension 𝒟.toBase.c M
def PoincareCellPropertiesVariant : Prop :=
  ∀ (n d n0 : ℕ) (b0 b1 : ℝ), 1 ≤ n → 0 ≤ b0 → 0 ≤ b1 →
    ∃ ς0 : ℝ, ∀ ς ≥ ς0, ∃ κ0 M : ℝ, ∀ κ ≥ κ0,
      ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (S0 : Finset (Pl F)),
      Module.finrank ℚ F = d → S0.card = n0 → ∀ (𝓕 : Frames F S0 n), LeviPartRealBound 𝓕 →
      ∀ 𝒟 : Data'' 𝓕 b0 b1 ς κ,
        DenseRange (emb S0 : (Fin n → F) → Rn F S0 n) ∧ PoincareCoefficientExtension 𝒟.toBase.c M
end AdelicSymplecticBasics
