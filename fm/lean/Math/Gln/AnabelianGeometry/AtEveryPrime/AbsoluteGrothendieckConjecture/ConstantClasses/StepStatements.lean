import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.StepStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.GenusZero.Statements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.Defs

namespace AbsoluteGrothendieck.ConstantClassPlane
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup
  Filter Topology Matrix

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def AlmostInvariantFunctionsSmallAtEveryPrime : Prop := ∀ (h : ℕ) (D : PBAtEveryPrime p h), D.AlmostInvariantIsSmall

def CocycleTrivialModPowAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PlaneClassDataAtEveryPrime p h R) (m : ℕ) (e : Fin m → Fin R → IteratedPowerSeries D.K)
    (c : D.Γ → Matrix (Fin m) (Fin m) (PowerSeries D.K)), (∀ i, ThP D.T (e i) = e i) →
    LinearIndependent D.K (fun i => fun r => restrictYZero (e i r)) →
    (∀ σ i, (kC (D.ck σ)⁻¹ : IteratedPowerSeries D.K) • (D.U σ *ᵥ fun r => D.a2 σ (e i r)) =
      ∑ l, (PowerSeries.C (c σ l i) : IteratedPowerSeries D.K) • e l) →
    ∀ k : ℕ, ∃ (H : Subgroup D.Γ) (g : Matrix (Fin m) (Fin m) (PowerSeries D.K)), H.FiniteIndex ∧
      (k = 1 → H = ⊤) ∧ (g.map (PowerSeries.constantCoeff (R := D.K))).det ≠ 0 ∧ ∀ σ ∈ H, ∀ i l, ∀ j < k,
        PowerSeries.coeff j
          ((c σ * g.map (PowerSeries.map (MulSemiringAction.toRingHom D.Γ D.K σ)) - g) i l) = 0

def Free_Cut_atEveryPrime : Prop := ∀ (h R : ℕ) (D : PlaneClassDataAtEveryPrime p h R), ∃ (CE : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∃ (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n n ⊤ CE e g ∧ ∀ w, D.IsHorizontalCycle₃ n ⊤ w → ∃ f : Fin D.m → TT D.K (D.ρ n),
        w = ∑ i, (PowerSeries.C (f i : PowerSeries D.K) : IteratedPowerSeries D.K) • e i

def Inv_Cut_atEveryPrime : Prop := ∀ (h R : ℕ) (D : PlaneClassDataAtEveryPrime p h R), ∃ (CE : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∃ (n' : ℕ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n n' D.F CE e g ∧ ∀ σ i, D.star σ (e i) = e i

def GramInverseNormBoundAtEveryPrime : Prop := ∀ (h R : ℕ) (D : PlaneClassDataAtEveryPrime p h R) (CE : ℝ), ∃ (C : ℝ) (n0 : ℕ), ∀ n, n0 ≤ n →
    ∀ (n' : ℕ) (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))),
      D.Frame n n' D.F CE e g → (∀ σ i, D.star σ (e i) = e i) → ∃ V q, D.Tri n C e g V q

def Line_Cut_atEveryPrime : Prop := ∀ (h R : ℕ) (D : PlaneClassDataAtEveryPrime p h R) (CE C : ℝ), ∃ C' : ℝ, ∀ (n n' : ℕ)
    (e : Fin D.m → Fin R → IteratedPowerSeries D.K) (g : Matrix (Fin D.m) (Fin D.m) (TT D.K (D.ρ n))) V q,
      D.Frame n n' D.F CE e g → D.Tri n C e g V q →
      ∀ (Y : Matrix (Fin D.m) (Fin R) D.K) (g0 : Matrix (Fin D.m) (Fin D.m) D.K),
      (∀ i r, Y i r = co (e i r) 0 0) → (∀ i k, g0 i k = PowerSeries.constantCoeff (g i k : PowerSeries D.K)) →
      (∀ r r', ‖(Yᵀ * g0⁻¹ * Y) r r'‖ * (p : ℝ) ^ n ≤ C') ∧
      ∀ (r0 : Fin R) (v : Fin R → PowerSeries D.K),
        (∀ r, v r = ∑ k, PowerSeries.C ((Yᵀ * g0⁻¹) r0 k) * restrictYZero (e k r)) →
        (∀ r, ∃ v', IsHolomorphicOverRadius D.β (D.r n) v' ∧ v r = PowerSeries.X * v') →
        ∀ r, ‖PowerSeries.coeff 1 (v r)‖ * (p : ℝ) ^ n ≤ C'
variable {p}

structure SrcAtEveryPrime {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} (z : PtAtEveryPrime M) where
  act : OpenInertiaAction p M.h
  c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])
  up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p])
  U : padicInertiaSubgroup p → Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h)
  pair : Pair p X.ρ M.V act M.ab
  fox : IsFoxDerivationMatrix (R := M.R) (m := 0) p X.ρ M.V M.V act M.ab M.b Fin.elim0 M.D U
  ht : openActionHodgeTateData p M.d M.e act c up
  H0 : Subgroup (padicInertiaSubgroup p)
  H1 : Subgroup (padicInertiaSubgroup p)
  n1 : ℕ
  c' : ℝ
  gal : galoisOpenActionCocycleData p M.h M.R act H0 U
  sen : isSenOperatorOnSeries p M.d M.e act c up H0 H1 U M.T n1 c'
  c_eq : ∀ j a, c j (toV p a) = form (z.c j) a
  G : GaussField₂ p (M.d + 1 + M.e)
  φ : z.G.CC →+* G.CC
  φ_norm : ∀ a, ‖φ a‖ = ‖a‖
  mapCompEmbedding : ∀ a, φ (z.G.io a) = G.io a
  φ_θ : ∀ j, φ (z.G.θ j) = G.θ (Fin.castAdd M.e j)
  Γ : Type
  [iG : Group Γ]
  [iT : TopologicalSpace Γ]
  [iTG : IsTopologicalGroup Γ]
  [iA : MulSemiringAction Γ G.CC]
  S : W4Base p G.CC Γ
  O : openImageBaseOver M.d M.e act c up S
  io_eq : O.io = G.io
  hN : W4Norm S
  hD : S.sDom
  hM : S.taAreMonomialVariables
  hF : S.F' = G.FF
  ta_eq : ∀ j, S.ta (Fin.cast (congrArg (· + 1) O.hd).symm j) = G.θ (Fin.castAdd M.e j) / G.θ (Fin.castAdd M.e 0)
  θ_fix : ∀ (σ : Γ) k, σ • G.θ k = G.θ k
  actB : Γ →* (M.B ≃ₗ[ℤ_[p]] M.B)
  actB_eq : ∀ σ a, toV p (actB σ a) = act (O.res σ) (toV p a)
attribute [instance] SrcAtEveryPrime.iG SrcAtEveryPrime.iT SrcAtEveryPrime.iTG SrcAtEveryPrime.iA

namespace SrcAtEveryPrime
open AbsoluteGrothendieck.ConstantClassPlane.Src
variable {X : CtxAtEveryPrime p} {M : ModAtEveryPrime X} {z : PtAtEveryPrime M} (s : SrcAtEveryPrime z)

def β (a : M.B) : s.G.CC := beta p s.G.io (fun j => s.G.θ (Fin.castAdd M.e j)) s.c a

def γ (a : M.B) : s.G.CC :=
  ∑ l, s.G.θ (Fin.natAdd (M.d + 1) l) * s.S.vr' (Fin.cast s.O.he.symm l) * s.G.io (s.up l (toV p a))

def onP (f : padicComplexPowerSeries p M.h) : IteratedPowerSeries s.G.CC :=
  toPlaneSeries (MvPowerSeries.subst (fun i : Fin M.h => exM (s.β (Pi.single i 1)) (s.γ (Pi.single i 1)) - 1)
    (MvPowerSeries.map s.G.io f))

def iwasawaToPlane (f : padicIntMvPowerSeries p M.h) : IteratedPowerSeries s.G.CC := s.onP (MvPowerSeries.map (GaussFieldAbelConverse.zc p) f)

def ck (σ : s.Γ) : s.G.CC := s.G.io (GaussFieldAbelConverse.zc p (s.S.chi σ : ℤ_[p]))

def a2 (σ : s.Γ) : IteratedPowerSeries s.G.CC →+* IteratedPowerSeries s.G.CC := coeffMapRescale (MulSemiringAction.toRingHom s.Γ s.G.CC σ) (s.ck σ)

def δ (_ : SrcAtEveryPrime z) (r : Fin M.R) : M.B := M.ab (M.b r)

def T : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC) := M.T.map s.onP

def TateBoundCyclotomicPowers₂ (H : Subgroup s.Γ) : Prop := ∀ i : ℕ, 1 ≤ i → ∃ cT : ℝ, ∀ (ν : ℕ), ∀ c ∈ s.G.FF, ∀ ε : ℝ,
    (∀ σ : H, (∀ a j, ‖(s.actB σ a - a) j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) →
      ‖(s.S.chi σ : ℤ_[p]) - 1‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) →
      ‖s.ck σ ^ i * (σ : s.Γ) • c - c‖ ≤ ε) → ‖c‖ ≤ (p : ℝ) ^ ((ν : ℝ) + cT) * ε

structure BaseProperties₂ (H : Subgroup s.Γ) : Prop where
  p3 : 2 ≤ p
  hFun : FunAuxiliaryStatement p
  hInd : IndependenceStatement p
  F_closed : IsClosed (s.G.FF : Set s.G.CC)
  io_mem_field : ∀ a, s.G.io a ∈ s.G.FF
  β_lin : ∀ a, s.β a = ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.β (Pi.single i 1)
  γ_lin : ∀ a, s.γ a = ∑ i, s.G.io (GaussFieldAbelConverse.zc p (a i)) * s.γ (Pi.single i 1)
  β_F : ∀ a, s.β a ∈ s.G.FF
  γ_F : ∀ a, s.γ a ∈ s.G.FF
  β_low : ∃ c : ℝ, 0 < c ∧ ∀ a, c * ‖a‖ ≤ ‖s.β a‖
  radius_mem_field : s.S.vr ∈ s.G.FF
  dom : ∀ a, ‖s.γ a‖ ≤ ‖s.S.vr‖ * ‖s.β a‖
  ne_expConvergenceRadius : ∀ (n : ℕ) (a : M.B), (p : ℝ) ^ n * ‖s.S.vr‖ * ‖s.β a‖ ≠ expConvergenceRadius p
  padicIntFixed₂ : ∀ (σ : s.Γ) (a : ℤ_[p]), σ • s.G.io (GaussFieldAbelConverse.zc p a) = s.G.io (GaussFieldAbelConverse.zc p a)
  F_stab : ∀ (σ : s.Γ), ∀ c ∈ s.G.FF, σ • c ∈ s.G.FF
  β_act : ∀ σ a, s.β (s.actB σ a) = s.ck σ * σ • s.β a
  γ_act : ∀ σ a, s.γ (s.actB σ a) = σ • s.γ a
  Mem_field_of_fixed : ∀ c : s.G.CC, (∀ σ ∈ s.S.De.subgroupOf H, σ • c = c) → c ∈ s.G.FF
  Chi_act_trivial_on_De : ∀ σ ∈ s.S.De, s.S.chi σ = 1 ∧ s.actB σ = 1 ∧ s.O.res σ = 1
  ax : AxLemmaProperty s.G.CC H ((p : ℝ) ^ 3)
  tf : s.TateBoundCyclotomicPowers₂ H
  gen : ∃ y : ℕ → s.G.CC, (∀ k, y k ∈ s.G.FF ∧ ‖y k‖ = 1 ∧ ∀ σ : s.Γ, σ • y k = y k) ∧
    ∀ k l, k ≠ l → ‖y k - y l‖ = 1

def pb (H : Subgroup s.Γ) (b : s.BaseProperties₂ H) : PBAtEveryPrime p M.h where
  K := s.G.CC
  p3 := b.p3
  hFun := b.hFun
  hInd := b.hInd
  norm_p := s.G.norm_p
  io := s.G.io
  io_norm := s.G.io_norm
  F := s.G.FF
  F_closed := b.F_closed
  io_mem_field := b.io_mem_field
  β := s.β
  γ := s.γ
  β_lin := b.β_lin
  γ_lin := b.γ_lin
  β_F := b.β_F
  γ_F := b.γ_F
  β_low := b.β_low
  cr := s.S.vr
  radius_mem_field := b.radius_mem_field
  planeConstantNeZero := s.S.baseElementNeZero
  dom := b.dom
  ne_expConvergenceRadius := b.ne_expConvergenceRadius
  Γ := H
  isom := fun σ c => s.S.isom σ c
  planePadicIntFixed := fun σ a => b.padicIntFixed₂ σ a
  F_stab := fun σ => b.F_stab σ
  χ := s.S.chi.comp H.subtype
  act := s.actB.comp H.subtype
  β_act := fun σ a => b.β_act σ a
  γ_act := fun σ a => b.γ_act σ a
  De := s.S.De.subgroupOf H
  Mem_field_of_fixed := b.Mem_field_of_fixed
  Chi_act_trivial_on_De := fun σ hσ => ⟨(b.Chi_act_trivial_on_De σ hσ).1, (b.Chi_act_trivial_on_De σ hσ).2.1⟩
  ax := b.ax
  tf := b.tf
  gen := by
    obtain ⟨y, h1, h2⟩ := b.gen
    exact ⟨y, fun k => ⟨(h1 k).1, (h1 k).2.1, fun σ => (h1 k).2.2 σ⟩, h2⟩

def OnP : Prop :=
  (∃ j : padicComplexPowerSeries p M.h →+* IteratedPowerSeries s.G.CC, (∀ f, j f = s.onP f) ∧ ∀ a, j (MvPowerSeries.C a) = kC (s.G.io a)) ∧
  (∀ a, s.iwasawaToPlane (th p a) = ex (s.β a) (s.γ a)) ∧ (∀ f, restrictYZero (s.onP f) = onS s.G.io s.β f) ∧
  (∀ f, s.onP (groupInversionSubst p f) = io2 (s.onP f)) ∧
  (∀ t u, isLogHodgeTateDecomposition p M.d M.e s.c s.up t u → ∀ f, s.onP (senDerivation₂ p M.d M.e s.c t f) = PlaneEulerOperator (s.onP f)) ∧
  (∀ (σ : s.Γ) f, s.onP (semilinearSeriesAction₂ p s.act (s.O.res σ) f) = s.a2 σ (s.onP f)) ∧
  (∀ (σ : s.Γ) f, s.iwasawaToPlane (openActionSubst p s.act (s.O.res σ) f) = s.a2 σ (s.iwasawaToPlane f)) ∧
  (∀ (k : ℕ) f, (∀ I, multiIndexTotalDegree I ≤ k → MvPowerSeries.coeff I f = 0) → Deg k (s.onP f)) ∧
  ∀ f, co (s.onP f) 0 0 = s.G.io (MvPowerSeries.constantCoeff f)

end SrcAtEveryPrime
variable (p)

def ConstantClassBaseExistsAtEveryPrime : Prop := GenusZeroDataExistAtEveryPrime p → EmbeddingStatement p → LeafBaseOverGaussFieldAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M), Nonempty (SrcAtEveryPrime z)

def TateBoundNoTwistedInvariants₃AtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ), IsOpen (H : Set s.Γ) →
    s.TateBoundCyclotomicPowers₂ H ∧ ∀ y : s.G.CC, (∀ σ ∈ H, s.ck σ * σ • y = y) → y = 0

def ConstantClassBasePropertiesAtEveryPrime : Prop := FunAuxiliaryStatement p → IndependenceStatement p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ),
    IsOpen (H : Set s.Γ) → s.S.De ≤ H → s.BaseProperties₂ H

def Onp_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ), s.BaseProperties₂ H → s.OnP

def Ona_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (b : s.BaseProperties₂ H), s.OnP →
    ∀ n : ℕ, (∀ f : padicComplexPowerSeries p M.h, (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] M.h r) →
      (s.pb H b).A n s.G.FF (s.onP f)) ∧
    ∀ f : padicIntMvPowerSeries p M.h, (s.pb H b).A n s.G.FF (s.iwasawaToPlane f) ∧ (s.pb H b).gn n (s.iwasawaToPlane f) ≤ 1

def Grp_Cut_atEveryPrime : Prop := FunAuxiliaryStatement p → IndependenceStatement p → EtaEmbeddingNaturality p → BaseChangeStatement p → ClassesOfPointAtEveryPrime p →
    ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (x : z.G.CC), z.Cl x → z.eta x = 0 →
    ∀ W : Subgroup (padicInertiaSubgroup p), IsOpen (W : Set (padicInertiaSubgroup p)) →
    ∃ (H : Subgroup s.Γ) (κ : s.Γ → M.B), IsOpen (H : Set s.Γ) ∧ s.S.De ≤ H ∧ (∀ σ ∈ H, s.O.res σ ∈ W) ∧
      s.φ x ∈ s.G.FF ∧ (∀ σ ∈ H, s.β (κ σ) = s.ck σ * σ • s.φ x - s.φ x) ∧ ∀ σ ∈ s.S.De, κ σ = 0

def Dth_Cut_atEveryPrime : Prop := ThetaEigenvalueOnJetsAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) t u,
    isLogHodgeTateDecomposition p M.d M.e s.c s.up t u → ∀ r : Fin M.R,
      ∑ i, M.T i r * (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.δ i)) - 1) =
        senDerivation₂ p M.d M.e s.c t (MvPowerSeries.map (GaussFieldAbelConverse.zc p) (th p (s.δ r)))

def Norm_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (b : s.BaseProperties₂ H),
    (s.pb H b).Norm

open Classical in
def PlaneSplittingProjectorBound₂AtEveryPrime : Prop := LeafExists p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ) (b : s.BaseProperties₂ H),
    s.OnP → (∃ C : Matrix (Fin M.R) (Fin M.R) (IteratedPowerSeries s.G.CC), (1 - s.T) * s.T = (PowerSeries.X : IteratedPowerSeries s.G.CC) • C) ∧
    ∀ x : s.G.CC, ∃ (CE : ℝ) (n0 : ℕ) (XX : Finset s.G.CC), (∀ y ∈ XX, ∀ y' ∈ XX, Eqv s.β y y' → y = y') ∧
    (∀ y ∈ XX, Eqv s.β x y → y = x) ∧ ∀ n, n0 ≤ n →
    ∃ (N : ℕ) (w : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (xs : Fin N → s.G.CC),
      (∀ j, xs j ∈ XX ∧ (∀ r, (s.pb H b).A n ⊤ (w j r)) ∧ IsThetaEigenvector s.T (xs j) (w j)) ∧
      (∀ k : Fin M.R, ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H b).A n ⊤ (f j)) ∧ ∀ r, s.T r k = ∑ j, f j * w j r) ∧
      ∀ k : Fin M.R, ∃ f : Fin N → IteratedPowerSeries s.G.CC, (∀ j, (s.pb H b).A n ⊤ (f j)) ∧
        (∀ r, (if r = k then (PowerSeries.X : IteratedPowerSeries s.G.CC) else 0) = ∑ j, f j * w j r) ∧
        ∀ r, (s.pb H b).sp n (∑ j ∈ Finset.univ.filter (fun j => xs j = x), f j * w j r) ≤ CE * (p : ℝ) ^ n

def Jets_Cut_atEveryPrime : Prop := ThetaEigenvalueOnJetsAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z), s.OnP →
    ∃ W : Subgroup (padicInertiaSubgroup p), IsOpen (W : Set (padicInertiaSubgroup p)) ∧ ∀ H : Subgroup s.Γ, IsOpen (H : Set s.Γ) → s.BaseProperties₂ H →
    (∀ σ ∈ H, s.O.res σ ∈ W) → ∀ k : ℕ, ∃ H' : Subgroup H, H'.FiniteIndex ∧ (k = 1 → H' = ⊤) ∧
    ∃ (N : ℕ) (v : Fin N → Fin M.R → IteratedPowerSeries s.G.CC) (w : Fin N → ℕ),
      (∀ σ ∈ H', ∀ l r, Deg k (((s.U (s.O.res σ)).map s.iwasawaToPlane *ᵥ fun r' => s.a2 σ (v l r')) r -
        kC (s.ck σ ^ w l) * v l r)) ∧
      (∀ l r, Deg k (ThP s.T (v l) r - (w l : IteratedPowerSeries s.G.CC) * v l r)) ∧
      ∀ u : Fin M.R → IteratedPowerSeries s.G.CC, ∃ c : Fin N → s.G.CC, ∀ r, Deg k (u r - ∑ l, kC (c l) * v l r)

def Dual_Cut_atEveryPrime : Prop := DualityThetaCompatibilityAtEveryPrime p → ClassDualityAtEveryPrime p → BaseChangeStatement p → ClassesOfPointAtEveryPrime p → Dth_Cut_atEveryPrime p →
    ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (s : SrcAtEveryPrime z) (H : Subgroup s.Γ), s.BaseProperties₂ H → s.OnP → M.Perfect →
    ∃ Bz : Matrix (Fin M.R) (Fin M.R) (padicIntMvPowerSeries p M.h),
      (∀ v v', dP s.β s.γ s.δ v = 0 → dP s.β s.γ s.δ v' = 0 →
        PlaneEulerOperator (bP (Bz.map s.iwasawaToPlane) v v') + bP (Bz.map s.iwasawaToPlane) v v' =
          bP (Bz.map s.iwasawaToPlane) (ThP s.T v) v' + bP (Bz.map s.iwasawaToPlane) v (ThP s.T v')) ∧
      (∃ (nc : ℕ) (xc : Fin nc → M.B), (∀ c, xc c ≠ 0) ∧ ∀ (kk : Fin nc → ℕ) (r0 : Fin M.R),
        ∃ η : Fin M.R → padicIntMvPowerSeries p M.h, dP s.β s.γ s.δ (fun r => s.iwasawaToPlane (η r)) = 0 ∧
          ∀ v, dP s.β s.γ s.δ v = 0 → bP (Bz.map s.iwasawaToPlane) v (fun r => s.iwasawaToPlane (η r)) =
            (∏ c, (ex (s.β ((p : ℤ_[p]) ^ kk c • xc c)) (s.γ ((p : ℤ_[p]) ^ kk c • xc c)) - 1)) * v r0) ∧
      ∀ x : z.G.CC, ∀ w ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x),
        ((∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = 0) → w = 0) ∧
        ∀ w' ∈ KK s.β (s.T.map restrictYZero) s.δ (s.φ x), b0 (Bz.map s.iwasawaToPlane) w w' = b0 (Bz.map s.iwasawaToPlane) w' w ∧
          ((∀ r, PowerSeries.constantCoeff (w r) = 0) → (∀ r, PowerSeries.constantCoeff (w' r) = 0) →
            b0 (Bz.map s.iwasawaToPlane) w w' = 0)

def Lft_Cut_atEveryPrime : Prop := ThetaEigenvalueOnJetsAtEveryPrime p → ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (_ : SrcAtEveryPrime z), M.IsFull →
    ∃ L : Matrix (Fin M.R) (Fin M.h) ℂ_[p],
      L * (Matrix.of fun (i : Fin M.h) (r : Fin M.R) => GaussFieldAbelConverse.zc p (M.ab (M.b r) i)) *
        M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p])) =
        M.T.map (MvPowerSeries.constantCoeff (σ := Fin M.h) (R := ℂ_[p]))

def HypAtEveryPrime : Prop := LeafExists p ∧ GenusZeroDataExistAtEveryPrime p ∧ EmbeddingStatement p ∧ LeafBaseOverGaussFieldAtEveryPrime p ∧ EtaEmbeddingNaturality p ∧ FunAuxiliaryStatement p ∧ IndependenceStatement p ∧
  ThetaEigenvalueOnJetsAtEveryPrime p ∧ BaseChangeStatement p ∧ ClassesOfPointAtEveryPrime p ∧ ClassDualityAtEveryPrime p ∧ DualityThetaCompatibilityAtEveryPrime p

def Build_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : z.G.CC), M.IsFull → M.Perfect → z.Cl x →
    z.eta x = 0 → ∃ (D : PlaneClassDataAtEveryPrime p M.h M.R) (φ : z.G.CC →+* D.K), (∀ a, ‖φ a‖ = ‖a‖) ∧ (∀ a, D.β a = φ (z.β a)) ∧
      D.T.map restrictYZero = z.T.map (PowerSeries.map φ) ∧ (∀ r, D.δ r = M.ab (M.b r)) ∧ D.x = φ x

def ConstantClassDimensionBoundAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (M : ModAtEveryPrime X) (z : PtAtEveryPrime M) (x : z.G.CC), M.IsFull → M.Perfect → z.Cl x →
    z.eta x = 0 → z.m x ≤ 2 * Module.finrank z.G.CC (z.KY x) ∧
      ∃ k0 : ℕ, ∀ k, k0 ≤ k → 2 * Module.finrank z.G.CC (z.TorsionVanishingSections k x) < z.m x

def ConstantClassDimensionBoundOfHypothesesAtEveryPrime : Prop := HypAtEveryPrime p → ConstantClassDimensionBoundAtEveryPrime p

def MultiplicityDropsOfStepAtEveryPrime : Prop := HypAtEveryPrime p → StepPropertiesAtEveryPrime p → MultiplicityDropsAtEveryPrime p

def NoConstantClassOfStepAtEveryPrime : Prop := HypAtEveryPrime p → StepPropertiesAtEveryPrime p → FamilyContainsLevelAtEveryPrime p

end

end AbsoluteGrothendieck.ConstantClassPlane
