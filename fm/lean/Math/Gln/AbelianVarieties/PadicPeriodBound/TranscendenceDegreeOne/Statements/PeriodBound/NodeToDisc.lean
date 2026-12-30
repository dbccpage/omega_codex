import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.LocalValues.LocalDataStatementEnv

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
def Cx.Pt.Loc.mv {π : c.Pt p} (Λ : π.Loc) (N : c.PartialDegreeName c.V c.σU) (h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) (x : ℕ → NameSampleSpace → ℤ) (F : ℕ → c.σU → PolynomialsIn c.V)
    (y : π.w.S.X (Λ.I (c.Fx.mul (one c.b)))) : π.w.S.X (Λ.I (c.Fx.mul (one c.b))) :=
  π.w.S.op (ι := Λ.I (c.Fx.mul (one c.b))) (κ := Λ.I (c.Fx.mul (one c.b)))
    (fun j => mx _ fun a => ((((c.eF j).symm (c.eF j a.1.1.1 * PeriodBoundGradedLattices.unitOrOne₂ (h j (Λ.sh j a.2.1))), a.1.1.2), a.1.2), a.2))
    (π.w.S.gr (ι := Λ.I (c.Fx.mul (one c.b))) (fun _ a => equivFin _ a.2) (fun j a => N.add (fun j' ω α => x j' ω •
      MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((a.2.2 u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (F j' α)) j) y)
def Cx.Pt.Ovr (π : c.Pt p) (io : ℂ →+* ℂ_[p]) (z : Φ.T) (x : Fin n → ℂ_[p]) (t : ∀ j, (c.X j).G) : Prop := ((∀ f ∈ RegK Φ K, ‖io (f z)‖ ≤ 1) ∧ Φ.OnEtaleSheet io z) ∧ Φ.Near io z x ∧
  (∀ y : K, π.io y = io y) ∧ ∀ᶠ j in c.UU, ∀ f, π.φ j f = Φ.val io z x (ext Φ ((t j).1 f))
def Cx.NodeClassWithJet.JetGridPresentation.At {s : c.NodeClassWithJet} {W m m' h} (r : s.JetGridPresentation W m m' h) {π : c.Pt p} (Λ : π.Loc) : Prop := (∀ j, Function.Surjective (Λ.sh j)) ∧
  (∀ i, Lil c.b (fun j => m j - Λ.o.e j i) (m ·)) ∧ ∀ᶠ j in c.UU, (∀ i, Λ.o.e j i ≤ m j) ∧
    ∀ u ∈ W, π.io (r.d j) • Λ.w j u = (r.b j u).eval₂ (MvPowerSeries.C.comp (π.io.comp (algebraMap _ K))) (π.xs j)
def Cx.Pas (N : c.PartialDegreeName c.V c.σU) (e : BoxSides c.b c.V) : Prop := ∀ (p : ℕ) [Fact p.Prime] (π : c.Pt p) io (s : c.NodeClassWithJet) x t W m m' h (r : s.JetGridPresentation W m m' h) (Λ : π.Loc) a u η,
  π.Ovr io s.z x t → r.Int π.io → (∀ᶠ j in c.UU, ∀ u, Λ.a.e j u = c.sc 1 j) → Lil c.b (π.r ·) (m ·) → Le' (c := c) 4 (c.sc 1 ·) (π.r ·) → WholeJets Λ e → r.At Λ → r.ShiftMovesValuesAtMost N a (e := e) u η →
  dist (Λ.mv N (fun j σ => s.tr a j ((c.eG j).symm (t j * σ))) (col (c := c) a) r.F (Λ.bar u)) (Λ.bar u) ≤ η
def NodeToDiscPassage : Prop := AllS fun _ N e => Pas N e
def ExistsPointOverDiscCentre : Prop := AllS fun {_ _ _ Φ _ _ _ _ _ _ _ _ _ _} c _ e => ∀ m' h (S : Spn c c.Q₀ m' h) (r : ℕ → ℕ), (∀ j, 0 < r j) → Le' (c := c) 4 (c.sc 1 ·) (r ·) →
  ∃ (π : c.Pt S.p) (Λ : π.Loc) (t : _ → ∀ j, (c.X j).G), π.r = r ∧ (∀ j f, π.φ j f = S.j (f.1 S.y₀)) ∧ Λ.SidesAgreeExceptOrderOne e (fun _ => False) ∧
    ∀ i, π.Ovr S.j (S.s i).z (S.j ∘ Φ.y S.y₀) (t i) ∧ (S.r i).At Λ ∧
      ∀ᶠ j in c.UU, (c.X j).r (t i j)⁻¹ = (S.γ i).map (PadicInt.toZModPow (c.ν j)) ∧ (c.X j).χ (t i j) = 1

end TranscendenceDegreeOne.E
