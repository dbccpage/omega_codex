import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.ModuleSystems.LawStatements

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Rel Up Lo Sol mx Tri)

open MvPolynomial
variable {b : Base} {R G : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Group (G j)]
section
variable {k V ι κ ν μ : Type} [CommRing k] [Fintype V] [DecidableEq V] [Fintype ν] [DecidableEq ν] [DecidableEq ι]
abbrev ExponentBox₅ (e : V → ℕ) := ∀ v, Fin (e v)
def mon {e : V → ℕ} (a : ExponentBox₅ e) : V →₀ ℕ := Finsupp.equivFunOnFinite.symm fun v => a v
def lex {e : V → ℕ} (a : ExponentBox₅ e) : ℕ := finPiFinEquiv (n := fun i => e ((equivFin V).symm i)) fun i => a _
abbrev PolynomialModuleStructure (V k ν : Type) [CommRing k] [Fintype ν] [DecidableEq ν] := MvPolynomial V k →ₐ[k] Matrix ν ν k
def truncatedMulMatrix (e' e : V → ℕ) (θ : Matrix κ ι (MvPolynomial V k)) : Matrix (κ × ExponentBox₅ e') (ι × ExponentBox₅ e) k :=
  fun y x => (θ y.1 x.1 * monomial (mon x.2) 1).coeff (mon y.2)
def atM (ψ : PolynomialModuleStructure V k ν) (θ : Matrix κ ι (MvPolynomial V k)) : Matrix (κ × ν) (ι × ν) k := fun y x => ψ (θ y.1 x.1) y.2 x.2
def cyc (ι : Type) [DecidableEq ι] (e : V → ℕ) (ψ : PolynomialModuleStructure V k ν) (w : Matrix ν μ k) : Matrix (ι × ν) ((ι × ExponentBox₅ e) × μ) k :=
  fun y x => if y.1 = x.1.1 then (ψ (monomial (mon x.1.2) 1) * w) y.2 x.2 else 0
def tau (ι : Type) [DecidableEq ι] (e : V → ℕ) (ψ : PolynomialModuleStructure V k ν) : Matrix ((ι × ν) × ExponentBox₅ e) ((ι × ExponentBox₅ e) × ν) k := fun y x =>
  if y.1.1 = x.1.1 then ψ (monomial (mon x.1.2 - mon y.2) (∏ v, ((x.1.2 v : ℕ).choose (y.2 v) : k))) y.1.2 x.2 else 0
end
structure BoxSides (b : Base) (V : Type) [Fintype V] [DecidableEq V] where
  e : ℕ → V → ℕ
  pos : ∀ j v, 0 < e j v
  small : ∃ C : ℝ, ∀ᶠ j in (b.U : Filter ℕ), Real.log (card (ExponentBox₅ (e j))) ≤ C * b.H₀ j
variable {V : Type} [Fintype V] [DecidableEq V] {ι κ ν μ : ExponentialSizeIndexSets b}
abbrev BoxSides.ix (e : BoxSides b V) : ExponentialSizeIndexSets b := { ι := fun j => ExponentBox₅ (e.e j), ne := fun j => ⟨fun v => ⟨0, e.pos j v⟩⟩, small := e.small }
abbrev PM (R : ℕ → Type) [∀ j, CommRing (R j)] (V : Type) (κ ι : ExponentialSizeIndexSets b) := Mat (fun j => MvPolynomial V (R j)) κ ι
abbrev PolynomialModuleFamily (R : ℕ → Type) [∀ j, CommRing (R j)] (V : Type) (ν : ExponentialSizeIndexSets b) := ∀ j, PolynomialModuleStructure V (R j) (ν.ι j)
def BoxSides.HasLittleODegrees (e : BoxSides b V) (θ : PM R V κ ι) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ j in (b.U : Filter ℕ), ∀ a' a v, ((θ j a' a).degreeOf v : ℝ) ≤ ε * e.e j v
def upM (ι : ExponentialSizeIndexSets b) (e' e : BoxSides b V) (p : ∀ j, μ.ι j → MvPolynomial V (R j)) : Mat R (ι.mul e'.ix) ((ι.mul e.ix).mul μ) :=
  fun j y x => if y.1 = x.1.1 then (p j x.2 * monomial (mon x.1.2) 1).coeff (mon y.2) else 0
def blk (R : ℕ → Type) [∀ j, CommRing (R j)] (e r : BoxSides b V) (j : ℕ) (c : r.ix.ι j) : MvPolynomial V (R j) := ∏ v, X v ^ (e.e j v * c v)
def frM (R : ℕ → Type) [∀ j, CommRing (R j)] (ι : ExponentialSizeIndexSets b) (e' e q : BoxSides b V) : Mat R (ι.mul e'.ix) ((ι.mul e.ix).mul q.ix) :=
  fun j y x => if y.1 = x.1.1 ∧ ∀ v, (y.2 v : ℕ) = x.2 v + q.e j v * x.1.2 v then 1 else 0
def swM (R : ℕ → Type) [∀ j, CommRing (R j)] (ι ν μ : ExponentialSizeIndexSets b) : Mat R ((ι.mul μ).mul ν) ((ι.mul ν).mul μ) := fun _ => mx _ fun a => ((a.1.1, a.2), a.1.2)
namespace UltrafilterModuleSystem
variable (S : UltrafilterModuleSystem b R G)
def Mod (e : BoxSides b V) (u : S.X (ι.mul e.ix)) : Prop := ∃ r n : BoxSides b V, (∀ j v, n.e j v = r.e j v * e.e j v) ∧ (∀ v, Tendsto (r.e · v) b.U atTop) ∧
  ∀ (a : ℕ → ℕ) (v : V), (∀ j, a j ≤ e.e j v) → S.op (ι := ι.mul n.ix) (κ := ι.mul n.ix) (fun j => truncatedMulMatrix _ _ (diagonal fun _ => MvPolynomial.X v ^ a j))
    (S.op (upM ι n e (blk R e r)) (S.cp 1 u)) = S.op (upM ι n e (blk R e r)) (S.cp 1 u)
def IsVal (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (u : S.X (ι.mul e.ix)) (y : S.X (ι.mul ν)) : Prop :=
  S.gr (ι := (ι.mul ν).mul e.ix) (fun _ a => lex a.2) 1 (S.op (ι := (ι.mul e.ix).mul ν) (fun j => tau _ _ (ψ j)) (S.cp 1 u)) = S.cp 1 y
open Classical in
def vl (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (u : S.X (ι.mul e.ix)) : S.X (ι.mul ν) := if h : ∃ y, S.IsVal e ψ u y then h.choose else 0
def IsGeneralForDegrees {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] (e : ∀ j, V j → ℕ) (ψ : ∀ j, PolynomialModuleStructure (V j) (R j) (ν.ι j)) : Prop :=
  ∃ (n : ∀ j, V j → ℕ) (m : ℕ → ℕ) (w : ∀ j, Matrix (ν.ι j) (Fin (m j)) (R j)), ν.Lil (fun j => card (ν.ι j) - ((∏ v, n j v) * m j : ℕ)) ∧
    ν.Lil fun j => ((∏ v, (n j v + e j v)) * m j : ℕ) - S.rk (cyc Unit (n j + e j) (ψ j) (w j))
structure GenLaws : Prop where
  gen : ∀ {V : ℕ → Type} [∀ j, Fintype (V j)] [∀ j, DecidableEq (V j)] {ι ι' κ ν ν' : ExponentialSizeIndexSets b} (e : ∀ j, V j → ℕ) (ψ : ∀ j, PolynomialModuleStructure (V j) (R j) (ν.ι j))
    (ψ' : ∀ j, PolynomialModuleStructure (V j) (R j) (ν'.ι j)) (θ : Mat (fun j => MvPolynomial (V j) (R j)) κ ι) (θ' : Mat (fun j => MvPolynomial (V j) (R j)) κ ι')
    (t : Mat R (κ.mul ν) (ι.mul ν)) (t' : Mat R (κ.mul ν) (ι'.mul ν)) (s : Mat R (κ.mul ν') (ι.mul ν')) (s' : Mat R (κ.mul ν') (ι'.mul ν')),
    (∀ᶠ j in (b.U : Filter ℕ), (∀ a' v, (∀ a, (θ j a' a).degreeOf v ≤ e j v) ∧ ∀ a, (θ' j a' a).degreeOf v ≤ e j v) ∧ t j = atM (ψ j) (θ j) ∧
      t' j = atM (ψ j) (θ' j) ∧ s j = atM (ψ' j) (θ j) ∧ s' j = atM (ψ' j) (θ' j)) → S.IsGeneralForDegrees e ψ' → S.AsymptoticMatrixCondition t → S.AsymptoticMatrixCondition t' →
    S.AsymptoticMatrixCondition s ∧ S.AsymptoticMatrixCondition s' ∧ ∀ x y, dist (S.op t (S.cp 1 x)) (S.op t' (S.cp 1 y)) ≤ dist (S.op s (S.cp 1 x)) (S.op s' (S.cp 1 y))
  ct : ∀ {ι ν : ExponentialSizeIndexSets b} (n : ℕ → ℕ) (en : ∀ j, ν.ι j ≃ Fin (n j)) (D : ∀ j, ℕ → Matrix (ι.ι j) (ι.ι j) (R j)) (ϱ : Mat R ι ι) (m : ℕ → ℕ) (x : S.X ι),
    (∀ᶠ j in (b.U : Filter ℕ), D j 0 = 1 ∧ (∀ i i', D j i * D j i' = (i + i').choose i • D j (i + i')) ∧ (∀ i, Commute (ϱ j) (D j i)) ∧ ϱ j ^ m j = 0) →
    ν.Lil (fun j => m j) → S.Into (RenamingMatrixPairSets.of fun j => Set.range fun i : ℕ => ϱ j ^ i) x x →
    S.op (ι := ι.mul ν) (κ := ι.mul ν) (fun j y z => if en j z.2 ≤ en j y.2 then D j (en j y.2 - en j z.2) y.1 z.1 else 0) (S.cp 1 x) = S.cp 1 x →
    S.op (fun j => ∑ i ∈ Finset.range (m j), ϱ j ^ i * D j i) x = x
structure ValLaws (V : Type) [Fintype V] [DecidableEq V] where
  cn : ∀ (ι : ExponentialSizeIndexSets b) (e : BoxSides b V), IsClosedUnderAddSmul {u | S.Mod (ι := ι) e u} ∧ IsClosed {u | S.Mod (ι := ι) e u}
  const : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (x : S.X ι), S.Mod e (S.cp 1 x) ∧ S.vl e ψ (S.cp 1 x) = S.cp 1 x
  up : ∀ {ι ν : ExponentialSizeIndexSets b} (e' e r : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) u, S.AsymptoticMatrixCondition (upM ι e' e (blk R e r)) → S.Mod e u →
    S.Mod e' (S.op (upM ι e' e (blk R e r)) (S.cp 1 u)) ∧ S.vl e' ψ (S.op (upM ι e' e (blk R e r)) (S.cp 1 u)) = S.vl e ψ u
  of_up : ∀ {ι : ExponentialSizeIndexSets b} (e' e r : BoxSides b V) u, S.AsymptoticMatrixCondition (upM ι e' e (blk R e r)) → S.Mod e' (S.op (upM ι e' e (blk R e r)) (S.cp 1 u)) → S.Mod e u
  down : ∀ {ι : ExponentialSizeIndexSets b} (e : BoxSides b V) u, S.Mod (ι := ι) e u → ∀ᶠ k in Slow b, ∀ e₀ r : BoxSides b V, (∀ᶠ j in (b.U : Filter ℕ), ∀ v, r.e j v ≤ k j) →
    S.AsymptoticMatrixCondition (upM ι e e₀ (blk R e₀ r)) → (∀ v, Tendsto (e₀.e · v) b.U atTop ∨ ∀ j, r.e j v = 1) → ∃ u₀, u = S.op (upM ι e e₀ (blk R e₀ r)) (S.cp 1 u₀)
  fr : ∀ {ι : ExponentialSizeIndexSets b} (e' e q : BoxSides b V) u, S.AsymptoticMatrixCondition (frM R ι e' e q) → S.Mod e u → S.Mod e' (S.op (frM R ι e' e q) (S.cp 1 u))
  isVal : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) u, S.Mod (ι := ι) e u → S.IsVal e ψ u (S.vl e ψ u) ∧ (S.vl e ψ u).law = u.law ∧
    nrm (S.vl e ψ u) = nrm u ∧ (∀ c : ℝ≥0, S.vl e ψ (c • u) = c • S.vl e ψ u) ∧ ∀ u', S.Mod e u' → dist (S.vl e ψ u) (S.vl e ψ u') ≤ dist u u'
  qi : ∀ {ι κ ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (θ : PM R V κ ι), e.HasLittleODegrees θ → S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) (fun j => atM (ψ j) (θ j)) →
    S.AsymptoticMatrixCondition (ι := ι.mul e.ix) (κ := κ.mul e.ix) fun j => truncatedMulMatrix _ _ (θ j)
  op : ∀ {ι κ : ExponentialSizeIndexSets b} (e : BoxSides b V) (θ : PM R V κ ι) (t : Mat R (κ.mul e.ix) (ι.mul e.ix)) u, e.HasLittleODegrees θ → (∀ j, t j = truncatedMulMatrix _ _ (θ j)) → S.AsymptoticMatrixCondition t →
    (S.Mod e (S.op t u) ↔ S.Mod e u) ∧ ∀ {ν} (ψ : PolynomialModuleFamily R V ν), S.Mod e u → S.AsymptoticMatrixCondition (ι := ι.mul ν) (κ := κ.mul ν) (fun j => atM (ψ j) (θ j)) →
      S.vl e ψ (S.op t u) = S.op (fun j => atM (ψ j) (θ j)) (S.vl e ψ u)
  ren : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) g u, S.Mod (ι := ι) e u → S.Mod e (S.ren g u) ∧ S.vl e ψ (S.ren g u) = S.ren g (S.vl e ψ u)
  cp : ∀ {ι ν μ : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (ρ : Rg G μ) u, S.Mod (ι := ι) e u → S.Mod e (S.op (swM R ι e.ix μ) (S.cp ρ u)) ∧
    S.vl e ψ (S.op (swM R ι e.ix μ) (S.cp ρ u)) = S.op (swM R ι ν μ) (S.cp ρ (S.vl e ψ u))
  gr : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) d (ρ : Rg G ι) u, IsConstantOnFibres d ρ → S.Mod (ι := ι) e u →
    S.Mod e (S.gr (ι := ι.mul e.ix) (fun j a => d j a.1) (fun j a => ρ j a.1) u) ∧ (S.gr (ι := ι.mul e.ix) (fun j a => d j a.1) 1 u = u →
      S.vl e ψ (S.gr (ι := ι.mul e.ix) (fun j a => d j a.1) (fun j a => ρ j a.1) u) =
        S.gr (ι := ι.mul ν) (fun j a => d j a.1) (fun j a => ρ j a.1) (S.vl e ψ u))
  into : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) u, S.Mod (ι := ι) e u → S.Into (RenamingMatrixPairSets.of (κ := ι.mul ν) fun j => Set.range fun w : Matrix (ν.ι j) Unit (R j) =>
    (cyc _ _ (ψ j) w).submatrix id fun x => (x, ())) u (S.vl e ψ u)
  hom : ∀ {ι ν ν' : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (ψ' : PolynomialModuleFamily R V ν') u, S.Mod (ι := ι) e u → S.Into (RenamingMatrixPairSets.of (ι := ι.mul ν) (κ := ι.mul ν') fun j =>
    {t | ∃ c : Matrix (ν'.ι j) (ν.ι j) (R j), (∀ p, c * ψ j p = ψ' j p * c) ∧ t = (1 : Matrix (ι.ι j) (ι.ι j) (R j)) ⊗ₖ c}) (S.vl e ψ u) (S.vl e ψ' u)
  full : ∀ {ι ν μ : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (w : Mat R ν μ) (t : Mat R (ι.mul ν) ((ι.mul e.ix).mul μ)) u, (∀ j, t j = cyc _ _ (ψ j) (w j)) → S.AsymptoticMatrixCondition t →
    S.Mod e u → S.vl e ψ u = S.op t (S.cp 1 u)
  pc : ∀ {ι ν μ : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : ∀ j, μ.ι j → PolynomialModuleStructure V (R j) (ν.ι j)) (Ψ : PolynomialModuleFamily R V (ν.mul μ)) u, (∀ j p, Ψ j p = blockDiagonal fun q => ψ j q p) →
    S.Mod (ι := ι) e u → S.IsDirectSumOfPieces (S.op (ι := ι.mul (ν.mul μ)) (κ := (ι.mul ν).mul μ) (fun _ => mx _ fun a => ((a.1, a.2.1), a.2.2)) (S.vl e Ψ u))
      fun q => S.vl e (fun j => ψ j (q j)) u
  Fu : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V), PolynomialModuleFamily R V ν → S.X (ι.mul e.ix) → Prop
  full_of_quasiIso : ∀ {ι ν μ : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : PolynomialModuleFamily R V ν) (w : Mat R ν μ) u, S.AsymptoticMatrixCondition (ι := (ι.mul e.ix).mul μ) (κ := ι.mul ν) (fun j => cyc _ _ (ψ j) (w j)) →
    S.Mod e u → Fu (ι := ι) e ψ u
  full_directSum : ∀ {ι ν μ : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ : ∀ j, μ.ι j → PolynomialModuleStructure V (R j) (ν.ι j)) (Ψ : PolynomialModuleFamily R V (ν.mul μ)) u, (∀ j p, Ψ j p = blockDiagonal fun q => ψ j q p) →
    Fu (ι := ι) e Ψ u → ∀ᶠ q in most μ, Fu e (fun j => ψ j (q j)) u
  full_triangular : ∀ {ι ν : ExponentialSizeIndexSets b} (e : BoxSides b V) (ψ ψ₀ : PolynomialModuleFamily R V ν) (d : ∀ j, ν.ι j → ℕ) u, (∀ j p, Tri (d j) (d j) (ψ j p) (ψ₀ j p)) → Fu (ι := ι) e ψ₀ u →
    Fu e ψ u ∧ S.gr (ι := ι.mul ν) (fun j a => d j a.2) 1 (S.vl e ψ u) = S.vl e ψ₀ u
  full_frobenius : ∀ {ι ν : ExponentialSizeIndexSets b} (e' e q : BoxSides b V) (ψ ψ' : PolynomialModuleFamily R V ν) u, S.AsymptoticMatrixCondition (frM R ι e' e q) → (∀ j v, ψ' j (MvPolynomial.X v) = ψ j (MvPolynomial.X v) ^ q.e j v) →
    Fu e ψ' u → Fu e' ψ (S.op (frM R ι e' e q) (S.cp 1 u)) ∧ S.vl e' ψ (S.op (frM R ι e' e q) (S.cp 1 u)) = S.vl e ψ' u
end UltrafilterModuleSystem
def GenericModularStatement : Prop := ForAllModuleSystems fun S => S.GenLaws
def ValStmt : Prop := ForAllModuleSystems fun {b _ _ _ _} S => Tendsto b.H₀ b.U atTop → ∀ (V : Type) [Fintype V] [DecidableEq V], Nonempty (S.ValLaws V)

end JetModuleSystems
