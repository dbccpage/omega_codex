import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LettersMovesCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.MeasureTheory.HullPoints.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open MumfordTateTateForms.AS (hd)
section
variable {k : ℕ} {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {A : Arith} {𝕂 : Fld} {V σ : Type} [Fintype V] [Fintype σ]
  {c : Rc A 𝕂 k ℛ 𝒞} (v : Win c.F) (ρ : ∀ j, TaylorIndex₂ k V σ → c.LevelRowIndex j) (a : BoxSides c.b V)
abbrev NodeModuleSystem := (c.g.r.mZ v).ms
abbrev qK := pw v (2 * k - 1)
def tT {R : Type} [CommRing R] (j : ℕ) (y : V → R) : c.LevelAffineMap j R := .lin (1 + ∑ x, ∑ x', if x.1 = x'.1 ∧ x ≠ x' then
  single (ρ j x) (ρ j x') (∏ u, ((x'.2 u : ℕ).choose (x.2 u) : R) * y u ^ (x'.2 u - x.2 u : ℕ)) else 0)
def tG {R : Type} [CommRing R] (j : ℕ) (y : V → R) (ξ : c.Co j) (g : σ → PolynomialsIn V) : c.LevelAffineMap j R :=
  ⟨1, ∑ x, single (ρ j x) ξ (MvPolynomial.aeval y (hd (mon x.2) (g x.1)))⟩
def WittPointCoordinate (j : ℕ) (u : V) : Wt v j (MvPolynomial V (v j).k) := WittVector.teichmuller _ (.X u)
abbrev WittJetSpace := (NodeModuleSystem v).X ((WindowMonomialIndex v).mul a.ix)
def tp (h : ∀ j, c.LevelAffineMap j (Wt v j (MvPolynomial V (v j).k))) : WittJetSpace v a → WittJetSpace v a :=
  (NodeModuleSystem v).op (ι := (WindowMonomialIndex v).mul a.ix) (κ := (WindowMonomialIndex v).mul a.ix) fun j => truncatedMulMatrix _ _ (tauM v j (h j))
def jb : Mat (fun j => (v j).k) ((WindowMonomialIndex v).mul a.ix) ((WindowMonomialIndex v).mul a.ix) := fun j => jet v j (v j).k ⊗ₖ Matrix.of fun e' e : ExponentBox₅ (a.e j) =>
  ∏ y, (((e y : ℕ).choose (e' y % qK v j) * (e' y / qK v j) ^ (e y - e' y % qK v j) : ℕ) : (v j).k)
def nb {τ : Type} [Fintype τ] (d : τ → ℕ) (W : ∀ j, (c.LevelEntryIndex j → ℤ) → (V → ℤ) → τ → NameSampleSpace → ℤ) : WittJetSpace v a := inv _ ((c.pl v).S.op (jb v a))
  ((c.pl v).S.par (ι := (WindowMonomialIndex v).mul a.ix) fun j y => zq v j d (W j (node v j y.1) fun u => (y.2 u / qK v j : ℕ)))
def NodeIntegerValue (G : Nam V σ) (j : ℕ) (u : c.LevelEntryIndex j → ℤ) (s : V → ℤ) (x : TaylorIndex₂ k V σ) : NameSampleSpace → ℤ := Rc.form j u ((tT ρ j s).a (ρ j x)) - taylorCoeffAt₂ (G j) s x
abbrev dw (k : ℕ) (o : Bool) : TaylorIndex₂ k V σ → ℕ := dp o fun _ => 2 * k
def NodesInWittJets (G : Nam V σ) : WittJetSpace v a := tp v a (fun j => tT ρ j (-WittPointCoordinate v j)) (nb v a (dw k false) (NodeIntegerValue ρ G))
def XX (o : Bool) : WittJetSpace v a := (NodeModuleSystem v).cp 1 (nz v (dw k o) (c.sg ρ) 0)
def New {τ : Type} [Fintype τ] (I : ℕ → Finset Name) (W : ∀ j, (c.LevelEntryIndex j → ℤ) → (V → ℤ) → τ → NameSampleSpace → ℤ) : Prop := ∀ᶠ j in c.UU, ∀ u s,
  ∃ E : τ → NameSampleSpace → ZMod (pw v (2 * k) j), U.Hat (c.lg j) E (W j u s) ∧ JetTheory.Indep (fun ω α => E α ω) (JetTheory.CoordinateRestriction₂ (I j))
def IsPowerMultipleOfSide (a₀ q : BoxSides c.b V) : Prop := ∀ᶠ j in c.UU, ∀ u, q.e j u = qK v j ∧ a.e j u = qK v j * a₀.e j u ∧ c.sc 1 j ≤ a₀.e j u ∧ a₀.e j u * c.τ j ≤ c.Q j
structure Nod (N : c.PartialDegreeName V σ) (a₀ q : BoxSides c.b V) (y : c.K.S.X (c.O a₀)) (hb : WittJetSpace v a) : Prop where
  eq : hb = nb v a (dw k false) fun j _ => taylorCoeffAt₂ (N.G j)
  md : (NodeModuleSystem v).Mod a (NodesInWittJets v ρ a N.G) ∧ nrm (NodesInWittJets v ρ a N.G) = nrm y ∧ nrm (XX v ρ a false) = nrm y
  new : ∀ I, c.DisjointNames N.I I → New v I (NodeIntegerValue ρ N.G) ∧ New (k := k) v I fun j _ => taylorCoeffAt₂ (k := k) (N.G j)
  box : NodesInWittJets v ρ a N.G ⊞₂ XX v ρ a false = hb ⊞₂ XX v ρ a false ∧ NodesInWittJets v ρ a N.G ⊞₂ hb = XX v ρ a false ⊞₂ hb
  ren : ∀ g, c.KeepsNames N.I g → (∀ j s, c.ξ j s ∘ (g j).1 = c.ξ j s) → (NodeModuleSystem v).ren g (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a N.G
  wrap : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → (NodeModuleSystem v).ren (N.add R) (NodesInWittJets v ρ a N.G) = NodesInWittJets v ρ a N.G
  off : ∀ N' N'' : c.PartialDegreeName V σ, c.DisjointNames N'.I N''.I → N.Fit N'.G → N.Fit N''.G → (∀ M ∈ [N', N''], c.Fr M.I fun j ω s => c.ξ j s ω) →
    ip ((NodeModuleSystem v).ren (N.add N'.G) (NodesInWittJets v ρ a N.G)) ((NodeModuleSystem v).ren (N.add N''.G) (NodesInWittJets v ρ a N.G)) = 0
  mov : ∀ (ξ : ∀ j, c.Co j) (g : ℕ → σ → PolynomialsIn V), (∃ C, ∀ᶠ j in c.UU, ((ξ j).2 : ℕ) < C) → N.Fit (fun j ω p => c.ξ j (ξ j) ω • g j p) → (∀ᶠ j in c.UU, ∀ p, (g j p).totalDegree * c.τ j ≤ c.κ j ^ c.E) →
    tp v a (fun j => tG ρ j (WittPointCoordinate v j) (ξ j) (g j)) ((NodeModuleSystem v).ren (N.add fun j ω p => c.ξ j (ξ j) ω • g j p) (NodesInWittJets v ρ a N.G)) = NodesInWittJets v ρ a N.G
  pas : (NodeModuleSystem v).Into (RenamingMatrixPairSets.of (ι := (WindowMonomialIndex v).mul a.ix) (κ := (WindowMonomialIndex v).mul a.ix) fun j => {t | ∃ h : c.LevelAffineMap j (Wt v j (v j).k), IsUnit h ∧
    (∀ x, h.a (ρ j x) = Pi.single (ρ j x) 1 ∧ h.b (ρ j x) = 0) ∧ t = tauM v j h ⊗ₖ (1 : Matrix (a.ix.ι j) (a.ix.ι j) (v j).k)}) (NodesInWittJets v ρ a N.G) (NodesInWittJets v ρ a N.G)
def Deg : Prop := ∀ᶠ j in c.UU, Nat.card (v j).k = (v j).p.1
end
def NodesStatement : Prop := AllH fun {k _ _ _ _ _ _ _ _ c V _} _ => ∀ (σ : Type) [Fintype σ] (N : c.PartialDegreeName V σ) (a₀ : BoxSides c.b V) y,
  (∀ᶠ j in c.UU, ∀ s, nm (c.μ s.1 j) (c.nc j s) ∉ N.I j) → IsG (dw k false) N.G a₀ y → ∀ᶠ v in c.most, Deg v → ∀ ρ a q, (∀ᶠ j in c.UU, Function.Injective (ρ j)) → IsPowerMultipleOfSide v a a₀ q → Nod v ρ a N a₀ q y
    ((NodeModuleSystem v).op (frM _ (WindowMonomialIndex v) a a₀ q) ((NodeModuleSystem v).cp 1 ((NodeModuleSystem v).op (ι := (c.O a₀).mul (WindowMonomialIndex v)) (κ := (WindowMonomialIndex v).mul a₀.ix) (fun _ => mx _ fun x => (x.2, x.1.2)) ((NodeModuleSystem v).cp 1 (c.red v y)))))

variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
namespace Cx
variable (c : Cx A Φ K l k δ Ax)
def IntegralFunctionSubring (j : ℕ) : Subring (c.cov.S j) := .closure (Set.range (fun f : (c.X j).S => c.em j f) ∪ Set.range fun u => c.cov.y j (.X u))
def yo (j : ℕ) (P : MvPolynomial c.V (𝓞 K)) : c.cov.S j := c.cov.y j (P.map (algebraMap _ K))
variable {c} {ι κ ν ν' μ M : ExponentialSizeIndexSets c.b}
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily) (ρ : ∀ j, 𝓞 K →+* R j) (e : BoxSides c.b c.V)
abbrev ChartMatrixType (c : Cx A Φ K l k δ Ax) (κ ι : ExponentialSizeIndexSets c.b) := PM (fun _ => 𝓞 K) c.V (κ.mul c.β) (ι.mul c.β)
abbrev mo (θ : c.ChartMatrixType κ ι) : Mat R ((κ.mul c.β).mul e.ix) ((ι.mul c.β).mul e.ix) := fun j => truncatedMulMatrix _ _ ((θ j).map (MvPolynomial.map (ρ j)))
def RepresentsInCoordinates (p : ℕ → ℕ) (t : Mat c.cov.S κ ι) (θ : c.ChartMatrixType κ κ × c.ChartMatrixType κ ι) : Prop := e.HasLittleODegrees θ.1 ∧ e.HasLittleODegrees θ.2 ∧ S.AsymptoticMatrixCondition (mo ρ e θ.1) ∧ S.AsymptoticMatrixCondition (mo ρ e θ.2) ∧
  ∀ᶠ j in c.UU, ∃ f, ∀ a x, (∀ i, (if a = i then f else 0) * c.cov.fr j x = ∑ x', c.yo j (θ.1 j (a, x') (i, x)) * c.cov.fr j x') ∧
    ∀ i, f * t j a i * c.cov.fr j x ^ p j = ∑ x', c.yo j (θ.2 j (a, x') (i, x)) * c.cov.fr j x'
def gt (p : ℕ → ℕ) (t : Mat c.cov.S κ ι) (y : S.X ((ι.mul c.β).mul e.ix)) : S.X ((κ.mul c.β).mul e.ix) :=
  @Function.invFun _ _ ⟨0⟩ (S.op (mo ρ e (epsilon (RepresentsInCoordinates S ρ e p t)).1)) (S.op (mo ρ e (epsilon (RepresentsInCoordinates S ρ e p t)).2) y)
def MoO (ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (R j)) : Prop := ∀ j r h, ψ j ⟨c.yo j (.C r), h⟩ = ρ j r • 1
def ap {j : ℕ} {T : Type} [Ring T] (ψ : c.IntegralFunctionSubring j →+* T) (f : c.cov.S j) : T := if h : f ∈ c.IntegralFunctionSubring j then ψ ⟨f, h⟩ else 0
def cy (ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (R j)) (ι : ExponentialSizeIndexSets c.b) (w : Mat R ν μ) : Mat R (ι.mul ν) (((ι.mul c.β).mul e.ix).mul μ) := fun j z x =>
  if z.1 = x.1.1.1 then (ap (ψ j) (c.cov.fr j x.1.1.2 * c.cov.y j (.monomial (mon x.1.2) 1)) * w j) z.2 x.2 else 0
def St (𝒜 : ∀ j, Set (Matrix (ι.ι j) (ι.ι j) (R j))) (y : S.X ((ι.mul c.β).mul e.ix)) : Prop := S.Mod e y ∧
  S.Into (RenamingMatrixPairSets.of fun j => {t | ∃ i θ, Matrix.map θ (MvPolynomial.map (algebraMap (𝓞 K) K)) = c.cov.a j (some i) ∧
    t = truncatedMulMatrix (e.e j) (e.e j) ((1 : Matrix (ι.ι j) (ι.ι j) _) ⊗ₖ θ.map (MvPolynomial.map (ρ j)))}) y y ∧
  S.Into (RenamingMatrixPairSets.of fun j => {t | ∃ a ∈ 𝒜 j, t = (a ⊗ₖ (1 : Matrix (c.β.ι j) (c.β.ι j) (R j))) ⊗ₖ (1 : Matrix (e.ix.ι j) (e.ix.ι j) (R j))}) y y
def IsInducedFromFullModule (ψ : ∀ j, c.IntegralFunctionSubring j →+* Matrix (ν.ι j) (ν.ι j) (R j)) (w : Mat R ν μ) : Prop := MoO ρ ψ ∧
  ∃ (ν₀ : ExponentialSizeIndexSets c.b) (ψ₀ : PolynomialModuleFamily R c.V ν₀) (w₀ : Mat R ν₀ μ) (i : Mat R ν ν₀) (E : Mat R ν (c.β.mul ν₀)) (E' : Mat R (c.β.mul ν₀) ν), S.AsymptoticMatrixCondition E ∧ S.AsymptoticMatrixCondition E' ∧
    S.AsymptoticMatrixCondition (ι := ((one c.b).mul e.ix).mul μ) (κ := (one c.b).mul ν₀) (fun j => cyc _ _ (ψ₀ j) (w₀ j)) ∧ ∀ᶠ j in c.UU, w j = i j * w₀ j ∧
      (∀ y x, E j y x = (ap (ψ j) (c.cov.fr j x.1) * i j) y x.2) ∧ (∀ f, Commute (E j * E' j) (ψ j f)) ∧ ∀ u,
        i j * ψ₀ j (.X u) = ap (ψ j) (c.cov.y j (.X u)) * i j ∧
        E' j * ap (ψ j) (c.cov.y j (.X u)) = (1 : Matrix (c.β.ι j) (c.β.ι j) (R j)) ⊗ₖ ψ₀ j (.X u) * E' j
def ex (M : ExponentialSizeIndexSets c.b) (y : S.X (c.SideAuxiliaryType (one c.b) e)) : S.X (c.SideAuxiliaryType M e) :=
  S.op (ι := (c.SideAuxiliaryType (one c.b) e).mul M) (fun _ => mx _ fun x => (((x.1.1.1.1, x.2), x.1.1.2), x.1.2)) (S.cp 1 y)
def wid (y : S.X (M.mul e.ix)) : S.X (c.SideAuxiliaryType M e) :=
  S.op (ι := (c.Fx.mul (M.mul e.ix)).mul c.β) (fun _ => mx _ fun x => (((x.1.1, x.1.2.1), x.2), x.1.2.2)) (S.cp 1 (ind S y))
def pmM (M : ExponentialSizeIndexSets c.b) (E : ∀ j, c.AffineMapsAtLevel j → Prop) (j : ℕ) : Set (Matrix ((c.Fx.mul M).ι j) ((c.Fx.mul M).ι j) (R j)) :=
  {t | ∃ h, IsUnit h ∧ E j h ∧ t = c.pm (R j) h ⊗ₖ (1 : Matrix (M.ι j) (M.ι j) (R j))}
def Spl (y : S.X (c.SideAuxiliaryType M e)) : Prop := S.gr (ι := c.SideAuxiliaryType M e) (fun _ x => equivFin _ x.1.1.1) 1 y = y
end
def Keeps {j : ℕ} {C R : Type} [CommRing R] (y : Lt) (h : Aff (c.LevelRowIndex j) C R) : Prop := ∀ α : y.σ g δ, h.a (y.at _ α) = Pi.single (y.at _ α) 1 ∧ h.b (y.at _ α) = 0
variable (v : Win c.F) (a a₀ q : BoxSides c.b c.V)
abbrev ρq (j : ℕ) : 𝓞 K →+* (v j).k := (v j).ρ
def frobeniusPowerSum (y : (NodeModuleSystem v).X ((ι.mul c.β).mul a₀.ix)) : (NodeModuleSystem v).X ((ι.mul c.β).mul a.ix) :=
  gt (NodeModuleSystem v) (ρq v) a (qK v) (fun _ => 1) ((NodeModuleSystem v).op (frM _ (ι.mul c.β) a a₀ q) ((NodeModuleSystem v).cp 1 y))
structure Lift : Prop where
  iso : ∀ ι, Iso (frobeniusPowerSum (ι := ι) v a a₀ q) ∧ (∀ r y, frobeniusPowerSum (ι := ι) v a a₀ q ((NodeModuleSystem v).ren r y) = (NodeModuleSystem v).ren r (frobeniusPowerSum v a a₀ q y)) ∧
    (∀ κ (t : Mat _ κ ι) y, IsQuasiIsomorphism₂ t → frobeniusPowerSum v a a₀ q (o₂ (NodeModuleSystem v) a₀ t y) = o₂ (NodeModuleSystem v) a t (frobeniusPowerSum v a a₀ q y)) ∧
    ∀ 𝒜 y, St (ι := ι) (NodeModuleSystem v) (ρq v) a₀ 𝒜 y → St (NodeModuleSystem v) (ρq v) a 𝒜 (frobeniusPowerSum v a a₀ q y)
  wid : ∀ M y, (NodeModuleSystem v).Mod (ι := M) a₀ y → frobeniusPowerSum v a a₀ q (wid (NodeModuleSystem v) a₀ y) = wid (NodeModuleSystem v) a ((NodeModuleSystem v).op (frM _ M a a₀ q) ((NodeModuleSystem v).cp 1 y))
  st : ∀ e : BoxSides c.b c.V, c.cov.Good e → (∀ M y, (NodeModuleSystem v).Mod (ι := M) e y → St (NodeModuleSystem v) (ρq v) e (fun _ => {1}) (Cx.wid (NodeModuleSystem v) e y)) ∧
    ∀ M (Γ : ∀ j, Subgroup (c.AffineMapsAtLevel j)ˣ) (y : c.S.X (c.SideAuxiliaryType M e)), Fam e y →
      (∀ h : ∀ j, Γ j, o₂ c.S e (ι := c.Fx.mul M) (κ := c.Fx.mul M) (fun j => c.pm K (h j).1.1 ⊗ₖ (1 : Matrix (M.ι j) (M.ι j) K)) y = y) →
      St (NodeModuleSystem v) (ρq v) e (pmM M fun j h => ∃ x ∈ Γ j, h = x.1) (c.red v y)
  mod : ∀ (e : BoxSides c.b c.V) (ι ν μ : ExponentialSizeIndexSets c.b) 𝒜 ψ (w : Mat _ ν μ), c.cov.Good e → IsInducedFromFullModule (NodeModuleSystem v) (ρq v) e ψ w → IsQuasiIsomorphism₂ (cy e ψ ι w) ∧ ∀ y z, St (ι := ι) (NodeModuleSystem v) (ρq v) e 𝒜 y →
    z = (NodeModuleSystem v).op (cy e ψ ι w) ((NodeModuleSystem v).cp 1 y) →
    (NodeModuleSystem v).Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν) fun j => {t | ∃ a ∈ 𝒜 j, ∃ s, (∀ f, Commute s (ψ j f)) ∧ t = a ⊗ₖ s}) z z
  val : ∀ (ι ν ν' μ : ExponentialSizeIndexSets c.b) ψ ψ' (w : Mat _ ν μ) (i : Mat _ ν' ν) (t : Mat _ (ι.mul ν') ((ι.mul ν).mul q.ix)), MoO (ρq v) ψ → MoO (ρq v) ψ' →
    (∀ᶠ j in c.UU, (∀ f, i j * ψ j f = ψ' j f ^ qK v j * i j) ∧ ∀ y x, t j y x =
      if y.1 = x.1.1 then (ap (ψ' j) (c.cov.y j (.monomial (mon x.2) 1)) * i j) y.2 x.1.2 else 0) → IsQuasiIsomorphism₂ t → IsQuasiIsomorphism₂ (cy a₀ ψ ι w) →
    IsQuasiIsomorphism₂ (cy a ψ' ι fun j => i j * w j) ∧ ∀ y, (NodeModuleSystem v).op (cy a ψ' ι fun j => i j * w j) ((NodeModuleSystem v).cp 1 (frobeniusPowerSum v a a₀ q y)) =
      (NodeModuleSystem v).op t ((NodeModuleSystem v).cp 1 ((NodeModuleSystem v).op (cy a₀ ψ ι w) ((NodeModuleSystem v).cp 1 y)))
structure Mov (H : ℕ → ℕ) : Type 1 where
  I : Type
  f : I → c.S.X (c.SideAuxiliaryType (one c.b) a₀) → c.S.X (c.SideAuxiliaryType (one c.b) a₀)
  iso : ∀ i, Iso (f i) ∧ Set.BijOn (f i) (c.BoundedElements₂ H _) (c.BoundedElements₂ H _) ∧ Function.Surjective (f i) ∧ (∀ r y, f i (c.S.ren r y) = c.S.ren r (f i y)) ∧
    ∀ t y, IsQuasiIsomorphism₂ t → f i (o₂ c.S a₀ t y) = o₂ c.S a₀ t (f i y)
  fix : ∀ y, Fam a₀ y ↔ ∀ i, f i y = y
  red : ∀ i, ∀ᶠ v in c.most, Deg v → ∀ a q, IsPowerMultipleOfSide v a a₀ q → ∀ y z, St (NodeModuleSystem v) (ρq v) a (fun _ => {1}) z →
    dist (frobeniusPowerSum v a a₀ q (ex (NodeModuleSystem v) a₀ (P v) (c.red v (f i y)))) z = dist (frobeniusPowerSum v a a₀ q (ex (NodeModuleSystem v) a₀ (P v) (c.red v y))) z
abbrev onP (t : Mat c.cov.S (P v) (P v)) : Mat c.cov.S (FrameProductIndex v) (FrameProductIndex v) := fun j => (1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (c.cov.S j)) ⊗ₖ t j
def IsGhostChartMultiple (y : Lt) (T : Mat c.cov.S (P v) (P v)) : Prop := (∃ θ, Rep a (onP v T) θ) ∧ ∀ᶠ j in c.UU,
  ∃ (f : FractionRing (c.cov.S j)) (m : ℕ → LetterRow g δ → LetterRow g δ → FractionRing (c.cov.S j)), f ≠ 0 ∧ (∀ r, IsUnit (1 + arr (J := c.J j) y y (m r))) ∧
    (T j).map (algebraMap _ (FractionRing (c.cov.S j))) = f • (gamM v j (FractionRing (c.cov.S j)) * affM v j fun r => .lin (1 + arr y y (m r)))
def dq (T : Mat c.cov.S (P v) (P v)) (y : c.S.X (c.SideAuxiliaryType (P v) a)) : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a) := c.red v (mv a (onP v T) y)
abbrev ChartAuxiliaryType := ∀ j, c.LevelAffineMap j (Wt v j (c.cov.S j))
abbrev tw' (h : ChartAuxiliaryType v) := onP v fun j => tauM v j (h j)
def tb (h : ChartAuxiliaryType v) : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a) → (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a) := gt (NodeModuleSystem v) (ρq v) a 1 (tw' v h)
def Base (j : ℕ) : Finset Name := (Finset.univ.image fun e => nm (l ^ c.ν j) (c.nl j (.inl e))) ∪
  (Finset.univ.image fun s => nm (c.μ' j) (c.nl j (.inr s))) ∪ Finset.univ.image fun s => nm (c.μ () j) (c.nc j s)
structure Deep (y : Lt) (T : Mat c.cov.S (P v) (P v)) (z : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a)) : Prop where
  flat : dq v a T (cn c.S a (letterAtom v 1 y)) = cn (NodeModuleSystem v) a (nz v (fun _ => 2 * k) (c.sg fun _ => y.at _) 0) ∧
    ∀ x, Fam a x → dq v a T (ex c.S a (P v) x) = ex (NodeModuleSystem v) a (P v) (c.red v x)
  st : St (NodeModuleSystem v) (ρq v) a (pmM (P v) fun _ => Keeps y) z ∧ Spl (NodeModuleSystem v) a z ∧ ∀ r, c.KeepsNames (Base (c := c)) r → (NodeModuleSystem v).ren r z = z
  nil : ∀ (o : c.CommutativeCoefficients₂ (c.pl v).K) (μ : ExponentialSizeIndexSets c.b) ψ (w : Mat _ o.ν μ) (C : ℕ) (ε : ∀ j, Fin C → o.𝔞 j) (h : ∀ j, c.LevelAffineMap j (Wt v j (o.𝔞 j))) (t : Mat _ ((FrameProductIndex v).mul o.ν) ((FrameProductIndex v).mul o.ν)),
    IsInducedFromFullModule (NodeModuleSystem v) (ρq v) a ψ w → IsQuasiIsomorphism₂ t → (∀ᶠ j in c.UU, (∀ f x, Commute (o.r j x) (ψ j f)) ∧ (∀ i, ε j i ^ (C * qK v j) = 0) ∧
      t j = thr (o.r j) ((1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (o.𝔞 j)) ⊗ₖ tauM v j (h j)) ∧ ∀ α : y.σ g δ, (h j).a (y.at _ α) = Pi.single (y.at _ α) 1 ∧
        ∀ s, (h j).b (y.at _ α) s ∈ Ideal.span (Set.range fun i => WittVector.teichmuller _ (ε j i))) →
    (NodeModuleSystem v).op t ((NodeModuleSystem v).op (cy a ψ _ w) ((NodeModuleSystem v).cp 1 z)) = (NodeModuleSystem v).op (cy a ψ _ w) ((NodeModuleSystem v).cp 1 z)
  rows : ∀ (σ : Type) [Fintype σ] (d : σ → ℕ) (ρ : ∀ j, σ → c.LevelRowIndex j), HullContext.DepthCondition k d → (∀ᶠ j in c.UU, Function.Injective (ρ j)) →
    0 ≤ ip z (cn (NodeModuleSystem v) a (nz v d (c.sg ρ) 0)) ∧ ∀ (τ : Type) [Fintype τ] (d' : τ → ℕ) W h, HullContext.DepthCondition k d' → New v (Base (c := c)) W →
      (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v h) θ) → ∀ x ∈ ({z, cn (NodeModuleSystem v) a (nz v d (c.sg ρ) 0)} : Set _), 0 ≤ ip (tb v a h x) (wid (NodeModuleSystem v) a (nb v a d' W))
end Cx
open Cx
def NodeLiftStatement : Prop := All fun c => (∀ᶠ v in c.most, Deg v → ∀ a a₀ q, IsPowerMultipleOfSide v a a₀ q → Lift v a a₀ q) ∧
  ∀ (a₀ : BoxSides c.b c.V) (H : ℕ → ℕ), (∀ᶠ j in c.UU, ∀ u, c.sc 1 j ≤ a₀.e j u ∧ a₀.e j u * c.τ j ^ 4 ≤ H j ∧ H j ≤ c.Q j / c.τ j) → Nonempty (Mov a₀ H)
def DeepLevelStatement : Prop := All fun {_ _ _ _ _ _ _ _ _ δ _ _ _} c => ∀ᶠ v in c.most, Deg v → ∀ a a₀ q e s M N (y : Lt) T (x₀ : c.S.X (c.SideAuxiliaryType (P v) e)) x, IsPowerMultipleOfSide v a a₀ q → y.IsAdmissibleLetter₃ δ →
  Thin v e s → Le' (c := c) 8 (s ·) (M ·) → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → IsPowerInCellRange (c := c) N → Car s M (letterAtom v N y) x₀ → Up x₀ x → IsGhostChartMultiple v a y T → Deep v a y T (dq v a T x)

end TranscendenceDegreeOne.E
