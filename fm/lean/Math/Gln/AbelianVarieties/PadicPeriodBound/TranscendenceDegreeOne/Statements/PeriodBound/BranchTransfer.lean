import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.TwistedInducedPoint
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.CarriersInCharts.SplitPointsStatement
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.SingleMatrix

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
open MumfordTateTateForms.AW (VI)
def MoveTrivialOffSmallPart : Prop := ForAllModuleSystems fun {b R G _ _} S => ∀ (ι κ : ExponentialSizeIndexSets b) (e : ∀ j, κ.ι j ↪ ι.ι j) (d₀ : ℕ) (θ : Mat R ι ι) (d : ∀ j, ι.ι j → ℕ) (ρ : Rg G ι) Z z, IsConstantOnFibres d ρ →
  (∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j) = d₀ * card (κ.ι j) ∧ IsUnit (θ j) ∧ ∀ x ∉ Set.range (e j), ρ j x = 1 ∧ (∀ y, d j (e j y) ≠ d j x) ∧
    ∀ y, θ j x y = (if x = y then 1 else 0) ∧ θ j y x = if y = x then 1 else 0) → S.gr d 1 Z = Z → S.MatrixCarriesInto (fun j => mx _ (e j)) z Z → S.MatrixCarriesInto (fun j => (mx _ (e j))ᵀ) Z z →
  √d₀ * dist (S.op θ (S.gr d ρ Z)) Z = dist (S.op (ι := κ) (κ := κ) (fun j => (θ j).submatrix (e j) (e j)) (S.gr (fun j => d j ∘ e j) (fun j => ρ j ∘ e j) z)) z
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax]
abbrev Aj (Ax : Type) (n : ℕ) (R : Type) [CommRing R] := MvPolynomial Ax (PS n R)
def jetMatrixRepresentation {R : Type} [CommRing R] (p : Ax → ℕ) (o : Fin n → ℕ) : Aj Ax n R →+* Matrix (ExponentBox₅ p × ExponentBox₅ o) (ExponentBox₅ p × ExponentBox₅ o) R := (blockMatrixHom (jH o) _).comp (Vl.J (PS n R) p).toRingHom
abbrev mA {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : Aj Ax n R →+* Aj Ax n R' := MvPolynomial.map (MvPowerSeries.map f)
namespace Cx
variable (c : Cx A Φ K l k δ Ax)
structure NodeFrameData (j : ℕ) (R : Type) where
  y : Fin n → R
  w : Ax → PS n R
  U : Matrix (c.β.ι j) (c.β.ι j) (PS n R)
  V : Matrix (c.β.ι j) (c.β.ι j) (PS n R)
  e : (c.AffineMapsAtLevel j)ˣ → Matrix (c.β.ι j) (c.β.ι j) (PS n R)
variable {c} {j : ℕ}
def br (x : c.β.ι j) : Prop := ((c.eβ j x).2 : ℕ) = 0
section
variable {R R' : Type} [CommRing R] [CommRing R'] (D : c.NodeFrameData j R)
instance : Nonempty (c.NodeFrameData j R) := ⟨⟨0, 0, 0, 0, 0⟩⟩
def NodeFrameData.map (f : R →+* R') : c.NodeFrameData j R' := ⟨f ∘ D.y, MvPowerSeries.map f ∘ D.w, D.U.map (MvPowerSeries.map f), D.V.map (MvPowerSeries.map f), fun h => (D.e h).map (MvPowerSeries.map f)⟩
def NodeFrameData.pt (s : Ax → ℕ) : c.V → Aj Ax n R := Sum.elim (fun i => .C (.C (D.y i) + .X i)) fun u => .C (D.w u + s u) + .X u
def NodeFrameData.ev (s : Ax → ℕ) : MvPolynomial c.V R →+* Aj Ax n R := MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPowerSeries.C) (D.pt s)
structure NodeFrameData.IsSplitFramedModule (S : Subring (c.cov.S j)) (κ : 𝓞 K →+* R) (ε : RegK Φ K →+* PS n R) (ψ : (Ax → ℕ) → S →+* Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n R)) (ω : c.β.ι j → PS n R) : Prop where
  y : ∀ s P h, ψ s ⟨c.yo j P, h⟩ = D.ev s (P.map κ) • 1
  fr : (∀ s h, ψ s ⟨c.cov.h j, h⟩ = (D.U * D.V).map MvPolynomial.C) ∧ ∀ s x h, ψ s ⟨c.cov.fr j x, h⟩ *ᵥ (MvPolynomial.C ∘ ω) = fun x' => .C (D.U x' x)
  blk : ∀ s f x x', ¬(br x ↔ br x') → ψ s f x x' = 0
  cst : ∀ (f : (c.X j).S) h, ∃ t : Matrix _ _ (PS n R), ∀ s, ψ s ⟨c.em j f, h⟩ = t.map MvPolynomial.C
  reg : ∀ s (f : RegK Φ K) h x x', br x → ψ s ⟨c.em j f, h⟩ x x' = if x = x' then .C (ε f) else 0
  idm : ∑ h : c.Fx.ι j, D.e (c.eF j h) = 1 ∧ ∀ h, (∀ h', D.e h * D.e h' = if h = h' then D.e h else 0) ∧ (∀ s f, Commute ((D.e h).map MvPolynomial.C) (ψ s f)) ∧
    ∀ x x', ¬br x ∨ ¬br x' → D.e h x x' = if h = 1 ∧ x = x' then 1 else 0
end
section
variable {R : ℕ → Type} [∀ j, CommRing (R j)] (S : UltrafilterModuleSystem c.b R CoverAuxTypeFamily) (D : ∀ j, c.NodeFrameData j (R j)) (p : BoxSides c.b Ax) (o : BoxSides c.b (Fin n)) (a : BoxSides c.b Ax) {ι κ : ExponentialSizeIndexSets c.b}
abbrev BranchTransferAuxiliary := c.β.mul ((p.ix.mul o.ix).mul a.ix)
def bk' (t : ∀ j, (Ax → ℕ) → κ.ι j → ι.ι j → Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n (R j))) : Mat R (κ.mul (BranchTransferAuxiliary p o a)) (ι.mul (BranchTransferAuxiliary p o a)) := fun j y x =>
  if y.2.2.2 = x.2.2.2 then jetMatrixRepresentation _ _ (t j (y.2.2.2 ·) y.1 x.1 y.2.1 x.2.1) y.2.2.1 x.2.2.1 else 0
def xi (ι : ExponentialSizeIndexSets c.b) (e : BoxSides c.b c.V) : Mat R (ι.mul (BranchTransferAuxiliary p o a)) ((ι.mul c.β).mul e.ix) := fun j y x => if y.1 = x.1.1 then
  jetMatrixRepresentation _ _ (.C ((D j).U y.2.1 x.1.2) * (D j).ev (y.2.2.2 ·) (.monomial (mon x.2) 1)) y.2.2.1 (fun u => ⟨0, p.pos j u⟩, fun i => ⟨0, o.pos j i⟩) else 0
def Fil' (e : BoxSides c.b c.V) : Prop := ∀ᶠ j in c.UU, (∀ i, e.e j (.inl i) = o.e j i) ∧ ∀ u, e.e j (.inr u) = p.e j u * a.e j u
def sM {M : ExponentialSizeIndexSets c.b} (τ : ∀ j, (Ax → ℕ) → Matrix (M.ι j) (M.ι j) (Aj Ax n (R j))) := bk' p o a (ι := c.Fx.mul M) (κ := c.Fx.mul M) fun j s y x b b' =>
  .C ((D j).e ((c.eF j x.1)⁻¹ * c.eF j y.1) b b') * (if br b' then τ j s else 1) y.2 x.2
def dB (ι : ExponentialSizeIndexSets c.b) (j : ℕ) (x : (ι.mul (BranchTransferAuxiliary p o a)).ι j) : ℕ := 2 * equivFin _ x.2.2.2 + if br x.2.1 then 1 else 0
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} (r : s.JetGridPresentation W m m' h) (N : c.PartialDegreeName c.V c.σU) (i : ℕ)
def NodeClassWithJet.JetGridPresentation.AuxiliaryBranchFamily (j : ℕ) (t : Ax → ℕ) (α : c.σU) : PolynomialsIn c.V :=
  MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => (t u : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (r.F j α)
def ρB (ι : ExponentialSizeIndexSets c.b) : RenamingFamily (ι.mul (BranchTransferAuxiliary p o r.a)) := fun j x => if br x.2.1 then N.add (fun j' ω α => col (c := c) (true, i, 1) j' ω • r.AuxiliaryBranchFamily j' (x.2.2.2 ·) α) j else 1
def mvB {M : ExponentialSizeIndexSets c.b} (τ) (z : S.X ((c.Fx.mul M).mul (BranchTransferAuxiliary p o r.a))) := S.op (sM D p o r.a (M := M) τ) (S.gr (dB p o r.a _) (ρB p o r N i _) z)
end
variable {s : c.NodeClassWithJet} {W : Set Ax} {m m' h : ℕ → ℕ} (r : s.JetGridPresentation W m m' h) (N : c.PartialDegreeName c.V c.σU) (i : ℕ) (D₀ : NodeJetData Φ K s.z)
structure BranchDataOverField where
  D : ∀ j, c.NodeFrameData j K
  Ψ : ∀ j, (Ax → ℕ) → c.cov.S j →+* Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n K)
  ω : ∀ j, c.β.ι j → PS n K
  J : JetsOnAllBranches c s.z 0
  is : ∀ j, IsUnit (D j).U ∧ (∀ t (f : (c.X j).S), Ψ j t (c.em j f) * (D j).U.map MvPolynomial.C = ((D j).U * J.M j (c.em j f)).map MvPolynomial.C) ∧ (D j).y = s.y ∧ (D j).w = r.w j ∧ (D j).IsSplitFramedModule ⊤ (algebraMap _ K) D₀.s (fun t => (Ψ j t).comp (Subring.subtype _)) (ω j) ∧ ∀ t P, Ψ j t (c.cov.y j P) = (D j).ev t P • 1
  ι : ∀ j, c.Gx.ι j ↪ c.β.ι j
  on : ∀ j, (∀ x, br x ↔ x ∈ Set.range (ι j)) ∧ (∀ t (f : (c.X j).S), (Ψ j t (c.em j f)).submatrix (ι j) (ι j) = (J.Λ j (c.em j f)).map MvPolynomial.C) ∧
    ∀ u, c.SheetFrameMatrix s.z j * (((D j).e u).submatrix (ι j) (ι j)).map toC = diagonal (fun σ => if PeriodBoundGradedLattices.unitOrOne₂ (s.tr (true, i, 1) j σ) = u then 1 else 0) * c.SheetFrameMatrix s.z j
  G : ∀ j, Matrix (c.β.ι j) (c.β.ι j) (PS n K)
  hur : ∃ B ≠ 0, ∀ᶠ j in c.UU, IsUnit (G j) ∧ ∀ M x x', Hur M (B ^ (c.τ j * lb M)) (c.τ j ^ 3) (toC ((D j).U x x')) ∧ Hur M (B ^ (c.τ j * lb M)) (c.τ j ^ 3) (toC (G j x x')) ∧
    ∀ u, Hur M (B ^ (c.τ j * lb M)) (c.τ j ^ 3) (toC ((G j * (D j).e u) x x'))
variable {r i D₀} (𝒥 : BranchDataOverField r i D₀)
def BranchDataOverField.IsTransferOverField {a₀ : BoxSides c.b c.V} (p : BoxSides c.b Ax) (f : X₁ a₀ → X₁ a₀) : Prop := ∀ y, c.S.op (xi 𝒥.D p r.o r.a _ a₀) (f y) = mvB c.S 𝒥.D p r.o r N i 1 (c.S.op (xi 𝒥.D p r.o r.a _ a₀) y)
structure IntegralFormWithFrobenius (j : ℕ) {v : Plc K} {L : Lcl v} (E : JetsIntegralAt L D₀) where
  D : c.NodeFrameData j L.O
  κ : 𝓞 K →+* L.O
  ψ : (Ax → ℕ) → c.IntegralFunctionSubring j →+* Matrix (c.β.ι j) (c.β.ι j) (Aj Ax n L.O)
  ω : c.β.ι j → PS n L.O
  B : Matrix (c.β.ι j) (c.β.ι j) (PS n K)
  up : (D.map L.O.subtype).pt = (𝒥.D j).pt ∧ D.y = E.y ∧ (∀ x, (κ x : K) = x) ∧ IsUnit B ∧ (∀ x x', ¬(br x ↔ br x') → B x x' = 0) ∧ D.U.map L.up = B * (𝒥.D j).U ∧
    (∀ γ, (D.e γ).map L.up * B = B * (𝒥.D j).e γ) ∧ ∀ t f, (ψ t f).map (mA L.O.subtype) * B.map MvPolynomial.C = B.map MvPolynomial.C * 𝒥.Ψ j t f
  is : D.IsSplitFramedModule _ κ E.s ψ ω ∧ (Ax → IsUnit (κ (r.d j)))
  pow : ∀ (a : ℕ) (F : PS n L.O →+* PS n v.k), (∀ x, F x = L.dn x ^ v.p.1 ^ a) → ∃ u : Matrix (c.β.ι j) (c.β.ι j) (PS n v.k), IsUnit u ∧ (∀ x x', ¬(br x ↔ br x') → u x x' = 0) ∧
    u *ᵥ (F ∘ ω) = L.dn ∘ ω ∧ (∀ γ, u * (D.e γ).map F = (D.e γ).map L.dn * u) ∧
    ∀ (f : (c.X j).S) h (t : Matrix _ _ (PS n L.O)), ψ 0 ⟨c.em j f, h⟩ = t.map MvPolynomial.C → u * t.map F = t.map L.dn ^ v.p.1 ^ a * u
variable (v : Win c.F)
def auxiliaryJetCoordinate (R : Type) [CommRing R] (M : ℕ) : c.V → Aj Ax n R := Sum.elim (fun i => .C (.X i ^ M)) .X
variable (r) in
def bW {R : Type} [CommRing R] (D : c.NodeFrameData j R) (t : Ax → ℕ) (x : TaylorIndex₂ k c.V c.σU) : Wt v j (Aj Ax n R) :=
  MvPolynomial.aeval (fun u => WittVector.teichmuller _ (D.pt t u)) (hd (mon x.2) (r.AuxiliaryBranchFamily j t x.1))
variable {𝒥} in
def ChartAndConnectionAlongPresentation {L : Lcl (K := K) (v j)} {E : JetsIntegralAt L D₀} (o : IntegralFormWithFrobenius 𝒥 j E) (T : Matrix ((P v).ι j) ((P v).ι j) (c.cov.S j)) (D : TaylorIndex₂ k c.V c.σU → c.σU → Wt v j (c.cov.S j)) : Prop :=
  ∃ (ε : RegK Φ K →+* c.cov.S j) (D' : TaylorIndex₂ k c.V c.σU → c.σU → Wt v j (RegK Φ K)) (φ : ℕ → LetterRow g δ → LetterRow g δ → RegK Φ K) (u : ℕ → RegK Φ K) (f : c.cov.S j),
    (∀ x, ε x = c.em j x) ∧ (∀ x α, D x α = WittVector.map ε (D' x α)) ∧ (∀ a < 2 * k, IsUnit (D₀.s (u a))) ∧
    T * affM v j (fun a => onL j (Uz δ) fun x x' => if x = x' then ε (u a) else 0) = f • (gamM v j _ * affM v j fun a => onL j (Uz δ) fun x x' => ε (φ a x x')) ∧
    ∀ t z, (∀ u, (z u : ℕ) = 0) → (∀ x, lex x.2 ≠ 0 → bW r v (o.D.map L.ρ) t x - ∑ α, WittVector.map (MvPolynomial.C.comp (L.dn.comp E.s)) (D' x α) * bW r v (o.D.map L.ρ) t (α, z) ∈
        VI (v j).p.1 (Aj Ax n (v j).k) (dw k true x) ⊔ Ideal.span (Set.range fun u => WittVector.teichmuller _ (auxiliaryJetCoordinate (c := c) (v j).k (m j / 2) u))) ∧
      ∃ B : c.σU → Wt v j (Aj Ax n L.O), (∀ α, WittVector.map (mA L.ρ) (B α) - bW r v (o.D.map L.ρ) t (α, z) ∈ VI _ _ (2 * k)) ∧ ∀ a < 2 * k, ∀ α,
        ∑ α', .C (D₀.s (φ a α.1 α'.1)) * mA L.O.subtype (WittVector.ghostComponent a (B α')) - .C (D₀.s (u a) * s.f α) ∈
          Ideal.span (Set.range fun u => auxiliaryJetCoordinate (c := c) K (m j / 2) u ^ pw v a j)
structure Sc (T : Mat c.cov.S (P v) (P v)) (D : ∀ j, TaylorIndex₂ k c.V c.σU → c.σU → Wt v j (c.cov.S j)) (a a₀ q : BoxSides c.b c.V) where
  Dk : ∀ j, c.NodeFrameData j (v j).k
  p : BoxSides c.b Ax
  o : BoxSides c.b (Fin n)
  π : ∀ j, c.LevelRowIndex j → Option (TaylorIndex₂ k c.V c.σU)
  ok : c.WindowInRange v ∧ Deg v ∧ IsPowerMultipleOfSide v a a₀ q ∧ Sid a₀ m ∧ Side p (fun _ => qK v) ∧ Side o (fun _ => qK v * m) ∧ IsGhostChartMultiple v a (Uz δ) T ∧ (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v (nab v D)) θ) ∧
    (NodeModuleSystem v).AsymptoticMatrixCondition (ι := c.β) (κ := c.β) (fun j => ((Dk j).U * (Dk j).V).map MvPowerSeries.constantCoeff) ∧ ∀ᶠ j in c.UU, (∀ x, π j (rw 0 j x) = some x) ∧ ∃ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L D₀) (o : IntegralFormWithFrobenius 𝒥 j E), Dk j = o.D.map L.ρ ∧ ChartAndConnectionAlongPresentation v o (T j) (D j)
variable {𝒥 v} {T D} {a a₀ q : BoxSides c.b c.V} (ς : Sc 𝒥 v T D a a₀ q)
def Sc.Ξ (z : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a)) := (NodeModuleSystem v).op (xi ς.Dk ς.p ς.o r.a (FrameProductIndex v) a) z
def Sc.τ (j : ℕ) (t : Ax → ℕ) := tauM v j ⟨1, fun x y => if y = ((), Fin.ofNat _ i) then (ς.π j x).elim 0 (bW r v (ς.Dk j) t) else 0⟩
def Sc.mv := mvB (NodeModuleSystem v) ς.Dk ς.p ς.o r N i (M := P v) ς.τ
abbrev St₁ (z : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a)) := St (NodeModuleSystem v) (ρq v) a (fun _ => {1}) z
end Cx
open Cx
def AllJ (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} {s : c.NodeClassWithJet} {W m m' h} {r : s.JetGridPresentation W m m' h} {i D₀}, c.PartialDegreeName c.V c.σU → BranchDataOverField r i D₀ → (ℕ → ℕ) → Prop) : Prop :=
  AllS fun c N _ => ∀ (s : c.NodeClassWithJet) W m m' h (r : s.JetGridPresentation W m m' h) i D₀ (𝒥 : BranchDataOverField r i D₀) H, SizeConditions (c := c) m m' h H → P N 𝒥 H
def BranchTransferFirstStatement : Prop := AllS fun c _ _ => ∀ (s : c.NodeClassWithJet) W m m' h (r : s.JetGridPresentation W m m' h) i D₀, Nonempty (BranchDataOverField r i D₀)
def BranchTransferSecondStatement : Prop := AllJ fun {_ _ _ _ K _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ D₀} _ 𝒥 _ => ∀ᶠ v in c.most, (∀ᶠ j in c.UU, ∀ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L D₀), Nonempty (IntegralFormWithFrobenius 𝒥 j E)) ∧
  ∀ Dk : ∀ j, c.NodeFrameData j (v j).k, (∀ᶠ j in c.UU, ∃ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L D₀) (o : IntegralFormWithFrobenius 𝒥 j E), Dk j = o.D.map L.ρ) →
    (NodeModuleSystem v).AsymptoticMatrixCondition (ι := c.β) (κ := c.β) fun j => ((Dk j).U * (Dk j).V).map MvPowerSeries.constantCoeff
def BranchChartStatement : Prop := AllS fun {_ _ _ Φ K _ _ _ k δ _ _ _ _} c _ _ => ∀ (J : Type) [Fintype J] (s : J → c.NodeClassWithJet), Φ.Frob K (fun i => (s i).z) (fun i => (s i).e) →
  ∃ (D₀ : ∀ t, NodeJetData Φ K (s t).z) (T : ∀ v, Mat c.cov.S (P v) (P v)) (D : ∀ v j, TaylorIndex₂ k c.V c.σU → c.σU → Rc.Wt v j (c.cov.S j)), ∀ v, c.WindowInRange v → Deg v →
    (∀ a a₀ q, IsPowerMultipleOfSide v a a₀ q → IsGhostChartMultiple v a (Uz δ) (T v) ∧ (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v (nab v (D v))) θ) ∧
      ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v fun j => nab v (D v) j * tT (rw 0) j fun u => WittVector.teichmuller _ (c.cov.y j (.X u))) θ) ∧
    ∀ t W m m' h H (r : (s t).JetGridPresentation W m m' h) i (𝒥 : BranchDataOverField r i (D₀ t)), SizeConditions (c := c) m m' h H →
      ∀ᶠ j in c.UU, ∃ (L : Lcl (K := K) (v j)) (E : JetsIntegralAt L (D₀ t)), ∀ o : IntegralFormWithFrobenius 𝒥 j E, ChartAndConnectionAlongPresentation v o (T v j) (D v j)
def BranchTransferProperty : Prop := AllJ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ r i _} N 𝒥 H => ∀ a₀ p, Sid a₀ m → E.Cx.Side p 1 → ∃ σ : r.Sig N i a₀ H, 𝒥.IsTransferOverField N p σ.f
def ThinMapOnBranches : Prop := AllJ fun {_ _ _ _ _ _ _ _ _ δ _ _ _ _ c s _ _ _ _ r i _} _ 𝒥 _ => ∀ p o a, Fil' p o r.a a → c.cov.Good a → ∃ Ψ : c.cov.CoverModuleFamily (BranchTransferAuxiliary p o r.a),
  (∀ (ι κ : ExponentialSizeIndexSets c.b) (t : Mat c.cov.S κ ι), onM Ψ t = bk' p o r.a fun j u y x => 𝒥.Ψ j u (t j y x)) ∧
  (∀ ι, IsQuasiIsomorphism₂ (xi 𝒥.D p o r.a ι a) ∧ ∀ x, Fam (ι := ι) a x → c.bk.Val Ψ x (c.S.op (xi 𝒥.D p o r.a ι a) x) ∧ ∀ t : Mat c.cov.S ι ι, (∃ θ, Rep a t θ) →
    IsQuasiIsomorphism₂ (onM Ψ t) ∧ c.S.op (xi 𝒥.D p o r.a ι a) (mv a t x) = c.S.op (onM Ψ t) (c.S.op (xi 𝒥.D p o r.a ι a) x)) ∧
  ∀ v e u M (x₀ : c.S.X (c.SideAuxiliaryType (P v) e)) x η z, Thin v e u → E.Cx.Side o (fun _ => M) → E.Cx.Up x₀ x → s.Thn v x₀ M η → z = c.S.op (xi 𝒥.D p o r.a _ a) x →
    dist (c.S.op (sM 𝒥.D p o r.a (M := P v) fun j _ => tq v j ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (.C (s.f α))⟩) z) z ≤ η
def AllQ (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} {s : c.NodeClassWithJet} {W m m' h} {r : s.JetGridPresentation W m m' h} {i D₀} {𝒥 : BranchDataOverField r i D₀} {v T D a a₀ q}, c.PartialDegreeName c.V c.σU → Sc 𝒥 v T D a a₀ q → Prop) : Prop :=
  AllJ fun {_ _ _ _ _ _ _ _ k _ _ _ _ _ c _ _ _ _ _ _ _ _} N 𝒥 _ => ∀ a₀ y₀, Rc.IsG (dw k false) N.G a₀ y₀ → ∀ᶠ v in c.most, ∀ T D a q (ς : Sc 𝒥 v T D a a₀ q), P N ς
def StablePointsAreSplitModules : Prop := AllQ fun {_ n _ _ _ _ _ _ _ _ _ Ax _ _ c _ _ _ _ _ r _ _ _ v _ _ a _ _} _ ς => (∀ p o e ι, Fil' p o r.a e → IsQuasiIsomorphism₂ (xi ς.Dk p o r.a ι e)) ∧
  (∀ (M : ExponentialSizeIndexSets c.b) τ, ∀ᶠ j in c.UU, (∀ t, IsUnit (τ j t)) → IsUnit (sM ς.Dk ς.p ς.o r.a (M := M) τ j)) ∧ ∀ z, St₁ z → (NodeModuleSystem v).gr (dB ς.p ς.o r.a _) 1 (ς.Ξ z) = ς.Ξ z ∧
    (NodeModuleSystem v).Into (RenamingMatrixPairSets.of fun j => {t | ∃ f : ∀ j, (Ax → ℕ) → Prop → Aj Ax n (v j).k, t = bk' ς.p ς.o r.a (fun j u y x => if y = x then diagonal fun b => f j u (br b) else 0) j}) (ς.Ξ z) (ς.Ξ z)
def BranchTransferPhiStatement : Prop := AllQ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒥 v _ _ a a₀ q} N ς => ∀ p f y, E.Cx.Side p 1 → 𝒥.IsTransferOverField N p f → Fam a₀ y →
  St₁ (lf v a a₀ q y) ∧ ς.Ξ (lf v a a₀ q (f y)) = ς.mv N (ς.Ξ (lf v a a₀ q y))
def BranchTransferFourthStatement : Prop := AllQ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v _ _ a _ _} N ς => ∀ z, z = wid (NodeModuleSystem v) a (NodesInWittJets v (rw 0) a N.G) → St₁ z ∧ ς.mv N (ς.Ξ z) = ς.Ξ z
def BranchTransferFifthStatement : Prop := AllQ fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v _ D a _ _} N ς => ∀ z, z = tb v a (nab v D) (wid (NodeModuleSystem v) a (XX v (rw 0) a true)) → St₁ z ∧ ς.mv N (ς.Ξ z) = ς.Ξ z
def BranchTransferSixthStatement : Prop := AllQ fun {_ _ _ _ _ _ _ _ _ δ _ _ _ _ c s _ m _ _ _ _ _ _ v T _ a _ _} N ς => ∀ e u M N' (x₀ : c.S.X (c.SideAuxiliaryType (P v) e)) x η, Thin v e u → Le' (c := c) 8 (u ·) (M ·) →
  Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → IsPowerInCellRange (c := c) N' → Car u M (letterAtom v N' (Uz δ)) x₀ → E.Cx.Up x₀ x → s.Thn v x₀ (qK v * m) η →
  St₁ (dq v a T x) ∧ dist (ς.mv N (ς.Ξ (dq v a T x))) (ς.Ξ (dq v a T x)) ≤ η

end TranscendenceDegreeOne.E
