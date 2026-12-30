import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LettersMovesCarriers

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (Ren)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime]
namespace Cx
variable (c : Cx A Φ K l k δ Ax)
structure Pt (p : ℕ) [Fact p.Prime] where
  io : K →+* ℂ_[p]
  r : ℕ → ℕ
  o : Pw io r
  w : FixedPlaceWindow c.g.m o
  φ₀ : RegK Φ K →+* ℂ_[p]
  φ : ∀ j, (c.X j).S →+* ℂ_[p]
  ok : ∀ᶠ j in c.UU, (φ j).comp (Subring.inclusion (c.X j).le) = φ₀ ∧ (∀ f, φ j f ∈ PadicFieldIntegerSubring (o.k j)) ∧ (∀ f (x : K), f.1 = (fun _ => (x : ℂ)) → φ j f = io x) ∧
    Module.finrank ℚ_[p] (o.k j) ≤ c.Q j ^ c.τ j ∧ ∀ φ' : (c.X j).S →+* ℂ_[p], (∀ f, f.1 ∈ Pol Φ K → φ' f = φ j f) → (c.fr j).Tame (c.X j) φ' ∧ ∀ f, φ' f ∈ PadicFieldIntegerSubring (o.k j)
variable {c} (π : c.Pt p) {ι κ ν : ExponentialSizeIndexSets c.b}
namespace Pt
def tay {j : ℕ} (f : (c.X j).S) : MvPowerSeries (Fin n) ℂ_[p] := fun β => π.φ j ((c.X j).D β f) / (∏ i, (β i).factorial : ℕ)
def Red {j : ℕ} {I I' : Type} (t : Matrix I' I ℂ_[p]) (t' : Matrix I' I (π.o.O j)) : Prop := ∀ y x, ∃ h, t' y x = π.o.π j ⟨t y x, h⟩
structure Loc where
  Sh : ExponentialSizeIndexSets c.b
  sh : ∀ j, Sh.ι j ↪ (c.X j).G
  o : BoxSides c.b (Fin n)
  a : BoxSides c.b Ax
  w : ℕ → Ax → MvPowerSeries (Fin n) ℂ_[p]
  ψ : ∀ j, c.cov.S j →+* Matrix ((o.ix.mul (Sh.mul a.ix)).ι j) ((o.ix.mul (Sh.mul a.ix)).ι j) ℂ_[p]
  N : ℕ → ℕ
  share : ∃ C, ∀ᶠ j in c.UU, card (c.X j).G ≤ C * card (Sh.ι j)
  tame : ∀ u, Lil c.b (fun j => (N j + 1) * a.e j u) (π.r ·)
  eq : ∀ᶠ j in c.UU, (∀ f : (c.X j).S, ψ j (c.em j f) = blockDiagonal fun q : (Sh.mul a.ix).ι j => jm (o.e j) (π.tay ((sh j q.1).1 f))) ∧ ∀ u,
    (ψ j (c.cov.y j (.X (Sum.inr u))) = blockDiagonal fun q : (Sh.mul a.ix).ι j => jm (o.e j) (w j u + ((q.2 u : ℕ) : MvPowerSeries (Fin n) ℂ_[p]))) ∧ ∀ β, (p : ℂ_[p]) ^ N j * MvPowerSeries.coeff β (w j u) ∈ PadicFieldIntegerSubring (π.o.k j)
variable {π} (Λ : π.Loc)
abbrev Loc.B := Λ.Sh.mul Λ.a.ix
abbrev Loc.I (ι : ExponentialSizeIndexSets c.b) := (ι.mul Λ.o.ix).mul Λ.B
def Loc.ev (ι μ : ExponentialSizeIndexSets c.b) (e : BoxSides c.b c.V) : RenamingMatrixPairSets π.o.O CoverAuxTypeFamily ((Λ.I ι).mul μ) ((ι.mul c.β).mul e.ix) := RenamingMatrixPairSets.of fun j => {t | ∃ w : μ.ι j → _ → ℂ_[p], (∀ m x, w m x ∈ PadicFieldIntegerSubring (π.o.k j)) ∧ π.Red
  (fun z x => if z.1.1.1 = x.1.1 then (Λ.ψ j (c.cov.fr j x.1.2 * c.cov.y j (.monomial (mon x.2) 1)) *ᵥ w z.2) (z.1.1.2, z.1.2) else 0) t}
def Loc.Val {e : BoxSides c.b c.V} (u : c.S.X ((ι.mul c.β).mul e.ix)) (z : π.w.S.X (Λ.I ι)) : Prop := z.law = u.law ∧
  ∀ μ z', π.w.S.Into (Λ.ev ι μ e) (π.w.D.red u) z' ∧ z'.mean ≤ u.mean ↔ z' = π.w.S.cp 1 z
def Loc.SidesAgreeExceptOrderOne (e : BoxSides c.b c.V) (E : Fin n → Prop) : Prop := c.cov.Good e ∧ ∀ᶠ j in c.UU, (∀ u, Λ.a.e j u = e.e j (Sum.inr u)) ∧
  ∀ i, Λ.o.e j i = if E i then 1 else e.e j (Sum.inl i)
def Loc.Fit (e : BoxSides c.b c.V) (E : Fin n → Prop) : Prop := c.cov.Good e ∧ ∃ e' r : BoxSides c.b c.V, Λ.SidesAgreeExceptOrderOne e' E ∧
  (∀ᶠ j in c.UU, ∀ i, E i → e'.e j (Sum.inl i) = e.e j (Sum.inl i)) ∧ ∀ ι, c.S.AsymptoticMatrixCondition (upM ι e' e (blk (fun _ => K) e r))
def Loc.Grd {e : BoxSides c.b c.V} (u : c.S.X ((ι.mul c.β).mul e.ix)) (z : π.w.S.X (Λ.I ι)) : Prop := ∀ (Λ' : π.Loc) (t : BoxSides c.b (Fin n)) (f : ∀ j, Λ'.B.ι j ≃ Λ.B.ι j)
  (d : ∀ j, Λ'.o.ix.ι j ≃ Λ.o.ix.ι j × t.ix.ι j) (e' : BoxSides c.b c.V) (u' : c.S.X ((ι.mul c.β).mul e'.ix)) z', Up u u' → Λ'.SidesAgreeExceptOrderOne e' (fun _ => False) → Λ'.Val u' z' →
  (Λ.Fit e (fun _ => False) ∨ ∀ᶠ j in c.UU, ∀ i, e.e j (Sum.inl i) ≤ Λ.o.e j i → t.e j i = 1) →
  (∀ᶠ j in c.UU, (∀ q, Λ.sh j (f j q).1 = Λ'.sh j q.1 ∧ ∀ u, ((f j q).2 u : ℕ) = q.2 u) ∧ (∀ x i, (x i : ℕ) = (d j x).1 i + Λ.o.e j i * (d j x).2 i) ∧
    ∀ u, jm (Λ.o.e j) (Λ'.w j u) = jm _ (Λ.w j u)) → π.w.S.gr (ι := (Λ.I ι).mul t.ix) (fun _ x => lex x.2) 1
    (π.w.S.op (ι := Λ'.I ι) (fun j => mx _ fun x => (((x.1.1, (d j x.1.2).1), f j x.2), (d j x.1.2).2)) z') = π.w.S.cp 1 z
def Loc.bar {e : BoxSides c.b c.V} (u : c.S.X ((ι.mul c.β).mul e.ix)) : π.w.S.X (Λ.I ι) := @epsilon _ ⟨0⟩ (Λ.Grd u)
structure Bar (e : BoxSides c.b c.V) (𝒦 : ∀ ι : ExponentialSizeIndexSets c.b, Set (c.S.X ((ι.mul c.β).mul e.ix))) : Prop where
  val : ∀ ι, ∀ u ∈ 𝒦 ι, Λ.Grd u (Λ.bar u) ∧ (Λ.bar u).law = u.law ∧ (∃ y, π.w.S.IsDirectSumOfPieces (Λ.bar u) y) ∧
    ∀ κ r (t : Mat (fun _ => ℤ) κ ι) (t' : Mat (fun _ => ℤ) ι κ), (∀ j, t j * t' j = 1 ∧ t' j * t j = 1) → Λ.bar (o₂ c.S e (fun j => (t j).map (↑)) (c.S.ren r u)) =
      (o₁ π.w.S (ι := ι.mul Λ.o.ix) (κ := κ.mul Λ.o.ix) Λ.B (fun j => (t j).map (Int.cast : ℤ → π.o.O j) ⊗ₖ (1 : Matrix (Λ.o.ix.ι j) (Λ.o.ix.ι j) (π.o.O j))) (π.w.S.ren r (Λ.bar u)))
  const : ∀ ι (x : c.S.X ι), Λ.bar (e := e) (c.S.cp 1 (c.S.cp 1 x)) = π.w.S.cp 1 (π.w.S.cp 1 (π.w.D.red x))
  blk : ∀ ι, ∀ u ∈ 𝒦 ι, ∀ u' ∈ 𝒦 ι, ∀ y y', π.w.S.IsDirectSumOfPieces (Λ.bar u) y → π.w.S.IsDirectSumOfPieces (Λ.bar u') y' → ∀ᶠ q in JetModuleSystems.most Λ.B, ∀ r (t : ∀ j, Equiv.Perm (ι.ι j)),
    dist (y q) (o₁ π.w.S Λ.o.ix (fun j => mx _ (t j)) (π.w.S.ren r (y' q))) ≤ dist u (o₂ c.S e (fun j => mx _ (t j)) (c.S.ren r u'))
  chg : ∀ Λ' : π.Loc, Λ'.o = Λ.o → Λ'.a = Λ.a → ((∀ j, Set.range (Λ'.sh j) = Set.range (Λ.sh j)) →
    ∃ t : Mat π.o.O (Λ'.o.ix.mul Λ'.B) (Λ.o.ix.mul Λ.B), π.w.S.AsymptoticMatrixCondition t ∧ (∀ᶠ j in c.UU, ∀ y x, t j y x ≠ 0 → Λ'.sh j y.2.1 = Λ.sh j x.2.1 ∧
      ∀ u, Λ'.w j u = Λ.w j u → (y.2.2 u : ℕ) = x.2.2 u) ∧ ∀ ι, ∀ u ∈ 𝒦 ι, Λ'.bar u = π.w.S.op (ι := Λ.I ι) (κ := Λ'.I ι)
        (fun j y x => if y.1.1 = x.1.1 then t j (y.1.2, y.2) (x.1.2, x.2) else 0) (Λ.bar u))
  sub : ∀ (Λ' : π.Loc) (f : ∀ j, Λ'.B.ι j ↪ Λ.B.ι j) (ho : Λ'.o = Λ.o), Λ'.a = Λ.a → Λ'.w = Λ.w → (∀ j q, Λ.sh j (f j q).1 = Λ'.sh j q.1 ∧ ∀ u, ((f j q).2 u : ℕ) = q.2 u) →
    ∀ ι, ∀ u ∈ 𝒦 ι, ∀ y, π.w.S.IsDirectSumOfPieces (Λ.bar u) y → π.w.S.IsDirectSumOfPieces (Λ'.bar u) fun q => ho ▸ y fun j => f j (q j)
def JetsTransferToDiscPoint (e : BoxSides c.b c.V) : Prop := ∀ (ι ν : ExponentialSizeIndexSets c.b) (Ψ : c.cov.CoverModuleFamily ν) u z z' (μ : ExponentialSizeIndexSets c.b), c.bk.Val (ι := ι) (e := e) Ψ u z → Λ.Val u z' →
  ∀ t : Mat π.o.O ((Λ.I ι).mul μ) (ι.mul ν), π.w.S.AsymptoticMatrixCondition t → (∀ᶠ j in c.UU, ∀ s ∈ Λ.ev ι μ e j, ∃ s' ∈ (Ψ.ev (G := CoverAuxTypeFamily) ι e).sp j, ∃ s'',
    π.Red (s'.2.map π.io) s'' ∧ t j * s'' = (p : π.o.O j) ^ (π.r j / c.τ j) • s.2) → π.w.S.op t (π.w.D.red z) = π.w.S.cp 1 z'
variable (π)
def Kx : IntermediateField ℚ ℂ_[p] := .adjoin ℚ (Set.range π.φ₀)
def Fre (i : Fin n) (x : ℂ_[p]) (H : ℕ → ℕ) : Prop := (∀ f, f.1 = yy Φ i → π.φ₀ f = x) ∧ Algebra.trdeg ℚ π.Kx ≠ 0 ∧ ∃ (C : ℕ) (s ρ₀ : ℕ → ℕ), π.w.Gen C ∧
  ∀ᶠ j in c.UU, Free x (s j) (ρ₀ j) ∧ H j ^ (C + 1) ≤ s j ∧ s j * (ρ₀ j + s j) ≤ π.r j ∧ π.r j ≤ c.Q j ∧ c.τ j ^ c.C ≤ H j
variable {π}
abbrev Lw (e : BoxSides c.b c.V) (H : ℕ → ℕ) (ι : ExponentialSizeIndexSets c.b) : Set (c.S.X ((ι.mul c.β).mul e.ix)) := {u | Fam e u ∧ u ∈ c.BoundedElements₂ H _}
def Loc.SideSmallnessCondition (e : BoxSides c.b c.V) (H : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, (∀ u, e.e j u * c.τ j ^ 4 ≤ H j) ∧ (∀ i, Λ.o.e j i * c.τ j ^ 4 ≤ H j) ∧ ∀ u, Λ.a.e j u * c.τ j ≤ H j
def Loc.Rat (H : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, ∃ (s : ℕ) (d : (c.X j).S), (∀ u, s * Λ.a.e j u * c.τ j ≤ H j) ∧ π.φ j d ≠ 0 ∧ ∀ u β, ∃ f : (c.X j).S,
  (∀ x ∈ [d, f], x.1 ∈ RegK Φ K ∧ (c.X j).HasIntegralSize s x) ∧ π.φ j d * MvPowerSeries.coeff β (Λ.w j u) = π.φ j f
def Loc.Cls (rep : ∀ j, (c.X j).G → (c.X j).G) (L : IntermediateField π.Kx ℂ_[p]) (τ : ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]) : Prop := ∀ᶠ j in c.UU, ∀ σ,
  σ ∈ Set.range (Λ.sh j) ↔ ∃ τ' : ℂ_[p] ≃ₐ[π.Kx] ℂ_[p], (∀ x ∈ L, τ' x = τ x) ∧ ∀ f, π.φ j (σ.1 f) = τ' (π.φ j ((rep j σ).1 f))
variable (π)
def Rep' (rep : ∀ j, (c.X j).G → (c.X j).G) (L : IntermediateField π.Kx ℂ_[p]) : Prop := FiniteDimensional π.Kx L ∧ Normal π.Kx L ∧ ∀ᶠ j in c.UU,
  (∀ σ σ', rep j σ = rep j σ' ↔ ∃ τ : ℂ_[p] ≃ₐ[π.Kx] ℂ_[p], ∀ f, π.φ j (σ.1 f) = τ (π.φ j (σ'.1 f))) ∧ (∀ σ, rep j (rep j σ) = rep j σ) ∧
  ∀ τ : ℂ_[p] ≃ₐ[π.Kx] ℂ_[p], (∀ f, τ (π.φ j f) = π.φ j f) → ∀ x ∈ L, τ x = x
def One (e : BoxSides c.b c.V) (i : Fin n) (x : ℂ_[p]) (H : ℕ → ℕ) : Prop := ∀ rep L (Λ₀ : π.Loc) (ι : ExponentialSizeIndexSets c.b) (t : ∀ j, (c.X j).G → Equiv.Perm (ι.ι j)),
  π.Rep' rep L → Λ₀.Fit e (· = i) → Λ₀.SideSmallnessCondition e H → Λ₀.Rat H →
  (∀ᶠ j in c.UU, (∀ u, Λ₀.a.e j u = e.e j (Sum.inr u)) ∧ ∀ i' ≠ i, Λ₀.o.e j i' = e.e j (Sum.inl i')) → ∃ (f : MvPolynomial Bool (𝓞 K)) (κ : ExponentialSizeIndexSets c.b) (wd : _ → LowPointMatrixWord c.g.K ((ι.mul Λ₀.a.ix).mul κ)),
    Prime (f.map (algebraMap _ K)) ∧ (∃ m, 0 < m ∧ (f - .X true ^ m).degreeOf true < m) ∧ ∀ τ (Λ : π.Loc) (hx : ∀ j, x ∈ PadicFieldIntegerSubring (π.o.k j)), Λ.o = Λ₀.o → Λ.a = Λ₀.a →
      Λ.w = Λ₀.w → Λ.Cls rep L τ → ∃ ψ μ, ∃ θ : Mat π.o.O ((Λ.I ι).mul μ) (((ι.mul Λ₀.a.ix).mul κ).mul (one c.b)),
        (π.w.fixedPlaceWindowReading (one c.b) ψ).IsModuleOnCurveFibre f π.o.ρ₀ (fun j => π.o.π j ⟨x, hx j⟩) ∧ π.w.S.AsymptoticMatrixCondition θ ∧
        (∀ᶠ j in c.UU, ∀ y z, θ j y z ≠ 0 → y.1.1.1 = z.1.1.1 ∧ ∀ u, (y.1.2.2 u : ℕ) = z.1.1.2 u) ∧ ∀ u ∈ Lw e H ι, (π.w.fixedPlaceWindowReading _ ψ).Fit (fun j => max (c.b.H₀ j ^ 2) (H j)) (wd u) ∧
          π.w.S.op θ ((π.w.fixedPlaceWindowReading _ ψ).ev (wd u)) = π.w.S.cp 1 (π.w.S.op (ι := Λ.I ι) (κ := Λ.I ι)
            (fun j => mx _ fun y => ((t j (rep j (Λ.sh j y.2.1)) y.1.1, y.1.2), y.2)) (Λ.bar u))
end Pt
end Cx
open Cx Pt
def AllP (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} {p} [Fact p.Prime], c.Pt p → BoxSides c.b c.V → Prop) : Prop := All fun c => ∀ (p : ℕ) [Fact p.Prime] (π : c.Pt p) e, P π e
def WholeJetsIsometricOnLow : Prop := AllP fun {_ _ _ _ _ _ _ _ _ _ _ _ _ c _ _} π e => ∀ Λ : π.Loc, Λ.Fit e (fun _ => False) → Le' (c := c) 4 1 (π.r ·) →
  Bar Λ e (fun _ => {u | Fam e u}) ∧ (Λ.SidesAgreeExceptOrderOne e (fun _ => False) → ∀ ι u, Fam (ι := ι) e u → Λ.Val u (Λ.bar u)) ∧ ∀ H ι, Lil c.b (fun j => max (c.b.H₀ j ^ 2) (H j)) (π.r ·) → IsoOn (Lw e H ι) Λ.bar
def ValueAlongCurveStatement : Prop := AllP fun π e => ∀ i x H, π.Fre i x H → (Algebra.trdeg ℚ π.Kx = 1 → π.One e i x H) ∧ ∀ Λ : π.Loc, Λ.SidesAgreeExceptOrderOne e (· = i) → Λ.SideSmallnessCondition e H →
  Bar Λ e (fun _ => {u | Fam e u}) ∧ ((∀ j, x ∈ PadicFieldIntegerSubring (π.o.k j)) → ∀ ι, IsoOn (Lw e H ι) Λ.bar)
def JetTransferStatement : Prop := AllP fun π e => ∀ Λ : π.Loc, JetsTransferToDiscPoint Λ e

end TranscendenceDegreeOne.E
