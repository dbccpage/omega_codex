import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part13
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.SmallJets.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.Branches.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Chain
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.Statement

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc Cx Cx.Pt
open JetTheory (NameSampleSpace Ren coord iv nm)
open HadamardCones (IsometryFamily)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime] {c : Cx A Φ K l k δ Ax}
def HullContext.Two {ℛ 𝒞 : Type} [Fintype ℛ] [DecidableEq ℛ] [Fintype 𝒞] [DecidableEq 𝒞] {𝕂 : Fld} {c : Rc A 𝕂 k ℛ 𝒞} {V : Type} [Fintype V] (h : HullContext c V) : Prop :=
  h.AllB fun {_ _ _ _ act β} B => ∀ (σ σ' : Type) [Fintype σ] [Fintype σ'] (N M : c.PartialDegreeName V σ) (N' : c.PartialDegreeName V σ') (ξ : c.BoxesWithCopies σ') I y t z, y ∈ (B.kp I).Fix →
    (∀ᶠ j in c.UU, N.I j ⊆ I j ∧ ξ.m j = c.Q j ^ (2 * k + 2)) → (∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → act (N.add R) y = y) → c.DisjointNames N'.I I → c.DisjointNames M.I I → ξ.Off I → ξ.Off N'.I → ξ.Off M.I →
    0 ≤ ip y (β (h.hp false (fun _ => 2 * k) N'.G)) → 0 ≤ ip y (β (h.hp false (fun _ => 2 * k) M.G)) → B.IsHullArrow N y t false (fun _ => 2 * k) N' →
    B.IsHullArrow N y 1 false (fun _ => 2 * k) M → z = (B.sw ξ).av (act (N.add (t.ap (ξ.x V 1 0))) y) → dist y z ^ 2 ≤ 16 * card σ' * (2 * k * h.s2) ∧
      ∀ R R', M.Fit R → N'.Fit R' → c.Fr N.I R → c.Fr N.I R' → act (M.add R) (β (h.hp false (fun _ => 2 * k) M.G)) = β (h.hp false (fun _ => 2 * k) M.G) →
        act (N'.add R') (β (h.hp true (fun _ => 2 * k) N'.G)) = β (h.hp true (fun _ => 2 * k) N'.G) → act (N.add (R + t.ap R')) z = z
abbrev Cx.F₁ (c : Cx A Φ K l k δ Ax) := c.Fx.mul (one c.b)
def Cx.hy (h : HullContext c.toRc c.V) (e t : BoxSides c.b c.V) {σ : Type} [Fintype σ] (G : Nam c.V σ) : c.K.S.X (c.O e) :=
  c.S.op (upM (one c.b) e h.e (blk _ h.e t)) (c.S.cp 1 (h.hp false (fun _ => 2 * k) G))
def Cx.rt (c : Cx A Φ K l k δ Ax) {j : ℕ} (h : c.AffineMapsAtLevel j) (x : c.F₁.ι j) : c.F₁.ι j := ((c.eF j).symm (c.eF j x.1 * PeriodBoundGradedLattices.unitOrOne₂ h), x.2)
def Cx.auxiliaryTransform (s : Ax → ℕ) (F : PolynomialsIn c.V) : PolynomialsIn c.V :=
  MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((s u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) F
namespace Cx.Pt.Loc
variable {π : c.Pt p} (Λ : π.Loc)
abbrev Y := π.w.S.X (Λ.I c.F₁)
def sheetwiseRightProduct (h : ∀ j, (c.X j).G → c.AffineMapsAtLevel j) : Λ.Y → Λ.Y :=
  π.w.S.op (ι := Λ.I c.F₁) (κ := Λ.I c.F₁) fun j => mx _ fun x => ((c.rt (h j (Λ.sh j x.2.1)) x.1.1, x.1.2), x.2)
def BlockRenamingsPassToValues (e : BoxSides c.b c.V) : Prop := ∀ (ι : ExponentialSizeIndexSets c.b) (d : ∀ j, ι.ι j → ℕ) (ρ : RenamingFamily ι) u u', (∀ j, Function.Injective (d j)) → Fam e u →
  c.S.gr (ι := (ι.mul c.β).mul e.ix) (fun j x => d j x.1.1) 1 u = u → u' = c.S.gr (ι := (ι.mul c.β).mul e.ix) (fun j x => d j x.1.1) (fun j x => ρ j x.1.1) u →
  Fam e u' ∧ Λ.bar u' = π.w.S.gr (ι := Λ.I ι) (fun j x => d j x.1.1) (fun j x => ρ j x.1.1) (Λ.bar u)
end Cx.Pt.Loc
def BlockRenamingLemma : Prop := ∀ K₀ n g (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) [NumberField K] A l k δ (Ax : Type) [Fintype Ax] [DecidableEq Ax] (c : Cx A Φ K l k δ Ax)
  (p : ℕ) [Fact p.Prime] (π : c.Pt p) e i (Λ : π.Loc), WholeJetLaws π e → Λ.SidesAgreeExceptOrderOne e (· = i) → Bar Λ e (fun _ => {u | Fam e u}) → Λ.BlockRenamingsPassToValues e

structure Bse (c : Cx A Φ K l k δ Ax) (p : ℕ) [Fact p.Prime] where
  π : c.Pt p
  h : HullContext c.toRc c.V
  e : BoxSides c.b c.V
  t : BoxSides c.b c.V
  i : Fin n
  x : ℂ_[p]
  b : ℕ
  N : c.PartialDegreeName c.V ((Uz δ).σ g δ)
  W : Set Ax
  lam : ∀ j, (Uz δ).σ g δ → c.Zn j
  f : (Uz δ).σ g δ → MvPowerSeries (Fin n) ℂ_[p]
  η : ℝ
  T : E.Cx.Tie e π N (hy h e t N.G) (c.Q₀ ^ 4) W lam f η
  up : c.S.AsymptoticMatrixCondition (upM (one c.b) e h.e (blk _ h.e t))
  dj : c.DisjointNames N.I (Base (c := c))
  fre : π.Fre i x (c.Q₀ ^ 4) ∧ ∀ j, x ∈ PadicFieldIntegerSubring (π.o.k j)
  s2 : Tendsto (fun j => Real.log (c.sc 4 j) / c.lg j) c.UU (𝓝 h.s2) ∧ 2 * c.h ≤ c.C
  num : ∃ C, ∀ᶠ j in c.UU, c.Q₀ j = c.κ j ^ (8 * c.E) ∧ (c.κ j ^ b ≤ π.r j ∧ π.r j ≤ c.κ j ^ (b + 1) ∧ π.r j ^ 6 ≤ c.Q j) ∧ c.κ j ^ 70 ≤ N.K j ∧
    (∀ u, e.e j u = Sum.elim (fun _ => c.Q₀ j) (fun _ => c.sc 1 j) u) ∧ c.sc 4 j ^ (2 * k) ≤ c.μ' j ∧ c.μ' j ≤ (c.sc 4 j * c.τ j ^ C) ^ (2 * k)
  law : π.w.S.Laws
  hul : h.Nms ∧ h.Hul ∧ h.HullReadingLaws ∧ h.Prd ∧ h.OLaw ∧ h.Ats (n := n) π.w
  loc : π.HasLoc ∧ True
  bar : ∀ Λ : π.Loc, Λ.SidesAgreeExceptOrderOne e (· = i) → Bar Λ e (fun _ => {u | Fam e u}) ∧ (∀ ι, IsoOn (Lw e (c.Q₀ ^ 4) ι) Λ.bar) ∧ Λ.Brg e h ∧ Λ.BlockRenamingsPassToValues e
namespace Bse
variable (s : Bse c p)
abbrev L := Lw s.e (c.Q₀ ^ 4) c.F₁
def lo : X₁ s.e := par s.e fun j ω α => letterCount₂ (c := c) s.T.n₁ (Uz δ) j α ω
abbrev hw {σ : Type} [Fintype σ] (G : Nam c.V σ) : X₁ s.e := wid c.S s.e (hy s.h s.e s.t G)
structure Kf : Prop where
  cn : IsClosedUnderAddSmul s.L
  kp : ∀ r, c.KeepsNames s.N.I r → c.KeepsNames (Base (c := c)) r → c.S.ren r s.T.u = s.T.u
  hw : ∀ (σ : Type) [Fintype σ] (M : c.PartialDegreeName c.V σ), c.DisjointNames M.I (Base (c := c)) → s.hw M.G ∈ s.L ∧ Spl c.S s.e (s.hw M.G) ∧ IsG (dw k false) M.G s.e (hy s.h s.e s.t M.G) ∧
    s.hw M.G = renamedCopies c.S (ι := c.F₁.mul c.β) 1 (hy s.h s.e s.t M.G) ∧ unt s.e (s.hw M.G) = s.hw M.G ∧ (∀ r, c.KeepsNames M.I r → c.S.ren r (s.hw M.G) = s.hw M.G) ∧
    ∀ t : ∀ j, Equiv.Perm (c.F₁.ι j), o₂ c.S s.e (fun j => mx _ (t j)) (s.hw M.G) = s.hw M.G
  par : ∀ {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), (∀ᶠ j in c.UU, JetTheory.Loc (Y j) ∧ JetTheory.H (Y j) ≤ C * c.lg j) → par s.e Y ∈ s.L ∧ Spl c.S s.e (par s.e Y) ∧
    unt s.e (par s.e Y) = c.S.cp 1 (c.S.cp 1 (c.K.pt c.F₁ Y)) ∧ unt s.e (par s.e Y) ∈ s.L ∧ (∀ Y', (∀ᶠ j in c.UU, Y' j = Y j) → par s.e Y' = par s.e Y) ∧
    (∀ h : ∀ j, c.AffineMapsAtLevel j, o₂ c.S s.e (fun j => mx _ (c.rt (h j))) (par s.e Y) = par s.e fun j => Y j ∘ (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (h j))).1) ∧ (∀ Λ : s.π.Loc, Λ.SidesAgreeExceptOrderOne s.e (· = s.i) →
      Λ.bar (unt s.e (par s.e Y)) = s.π.w.pt c.lg _ Y) ∧ ∀ (ι κ : ExponentialSizeIndexSets c.b) (θ : Mat s.π.o.O κ ι) d (ρ : RenamingFamily ι) r, s.π.w.S.AsymptoticMatrixCondition θ → IsConstantOnFibres d ρ → (∀ᶠ j in c.UU, ∀ a, ρ j a = r j) →
      s.π.w.S.op θ (s.π.w.pt c.lg ι Y) = s.π.w.pt c.lg κ Y ∧ s.π.w.S.gr d ρ (s.π.w.pt c.lg ι Y) = s.π.w.pt c.lg ι (vm r Y)
structure Cut where
  J : Type
  [fin : Fintype J]
  ξ : c.BoxesWithCopies J
  Λ : s.π.Loc
  Λ' : s.π.Loc
  S : NameMap₂ c.V ((Uz δ).σ g δ) J
  G : ℕ → J → PolynomialsIn c.V
  z : Cen c.toRc c.V (Fin n)
  w : ℕ → c.V → MvPowerSeries (Fin n) ℂ_[p]
  U : Fin ((card (Fin n) + 2) * (3 * s.b + 1) + 3) ↪ c.V
  off : ξ.Off s.N.I ∧ ξ.Off (Base (c := c)) ∧ ∀ᶠ j in c.UU, ξ.m j = c.Q j ^ (2 * k + 2)
  ex : Λ.SidesAgreeExceptOrderOne s.e (· = s.i) ∧ Λ'.o = Λ.o ∧ Λ'.a = Λ.a ∧ Λ.Rat (c.Q₀ ^ 4) ∧ ∀ j, Function.Surjective (Λ.sh j) ∧ Function.Surjective (Λ'.sh j)
  ok : ∀ᶠ j in c.UU, (∀ u ∈ s.W, Λ'.w j u = s.T.pr.w j u) ∧ (∀ u, Λ'.w j u = Λ.w j u ∨ ∀ α m, (S j α m).degreeOf (Sum.inr u) = 0) ∧ Λ'.N j ≤ c.Q₀ j ^ 3 ∧
    (∀ w' ∈ [w j, Sum.elim (s.π.xs j) (Λ'.w j)], InC s.π.io (Λ'.N j) w' ∧ Nr' s.π.io (s.π.r j) (Λ'.o.e j) w' (z.w j)) ∧
    (∀ m, Low (c.κ j ^ 5) (G j m) ∧ Ord (z.w j) true (2 * k) (G j m) ∧ ∀ α, Low (c.κ j ^ 5) (S j α m)) ∧
    ∀ α i, ((s.T.pr.F j - S j *ᵥ G j) α).degreeOf (U i) = 0
  tiny : ∀ C, ∀ᶠ j in c.UU, ∀ α, MumfordTateTateForms.LU.S.Tiny (w j) (2 * k) (4 * k * Λ'.o.e j ·) ((p : ℝ) ^ (C * (s.π.r j + 1)))⁻¹ ((s.T.pr.F j - S j *ᵥ G j) α)
attribute [instance] Cut.fin
variable {s} (χ : s.Cut)
def Cut.sh (i j : ℕ) (a : Ax → ℕ) : Ren := s.N.add (NameMap₂.ap (fun j' => (χ.S j').map (auxiliaryTransform a)) (χ.ξ.x c.V 1 i)) j
def Cut.E (ι : ExponentialSizeIndexSets c.b) : IsometryFamily (s.π.w.S.X ι) := .of (fun q : ℕ × ℕ => s.π.w.S.ren (χ.ξ.sw q.1 q.2)) fun _ => s.law.rename_iso _
def Cut.um (Λ : s.π.Loc) : Λ.Y := (χ.E _).av (s.π.w.S.gr (ι := Λ.I c.F₁) (fun _ x => equivFin _ x.2) (fun j x => χ.sh 0 j (x.2.2 ·)) (Λ.bar s.T.u))
def Cut.Nea (Λ : s.π.Loc) : Prop := dist (Λ.bar s.T.u) (χ.um Λ) ^ 2 ≤ 16 * card χ.J * (2 * k * s.h.s2) ∧
  ∀ i, dist (Λ.sheetwiseRightProduct (fun j σ => trs i σ (s.T.n₁ j • s.lam j)) (χ.um Λ)) (χ.um Λ) ≤ s.η
end Bse
structure Trn [Fact l.Prime] (π : c.Pt p) (lam : ∀ j, (Uz δ).σ g δ → c.Zn j) (ϱ : ℕ) where
  rep : ∀ j, (c.X j).G → (c.X j).G
  m : ℕ
  cl : ∀ j, (c.X j).G → Fin m
  d : ∀ j, Fin m → (c.X j).G
  s : Option (Fin ϱ) → Equiv.Perm (Fin m)
structure GaloisSheetClassesAndTurns [Fact l.Prime] (π : c.Pt p) (lam : ∀ j, (Uz δ).σ g δ → c.Zn j) (ϱ : ℕ) extends Trn π lam ϱ where
  Γ : Fin ϱ → (Uz δ).σ g δ → ℤ_[l]
  ind : LinearIndependent ℤ_[l] Γ
  L : IntermediateField π.Kx ℂ_[p]
  ok : π.Rep' rep L
  τ : Fin m → ℂ_[p] ≃ₐ[π.Kx] ℂ_[p]
  cls : ∀ᶠ j in c.UU, ∀ a, Set.ncard {σ | cl j σ = a} * m = card (c.X j).G ∧ ∀ σ, cl j σ = a ↔
    ∃ τ' : ℂ_[p] ≃ₐ[π.Kx] ℂ_[p], (∀ x ∈ L, τ' x = τ a x) ∧ ∀ f, π.φ j (σ.1 f) = τ' (π.φ j ((rep j σ).1 f))
  vec : ∀ᶠ j in c.UU, ∀ σ (a : Fin ϱ), ∃ α : Fin ϱ → ℤ_[l], ∀ i (u : ℕ), trs i σ (u • lam j) =
    trs i (d j (s a (cl j σ)) * rep j σ) (u • fun x => PadicInt.toZModPow (c.ν j) (Γ a x + (l : ℤ_[l]) * ∑ a', α a' * Γ a' x))
section
variable [Fact l.Prime] {s : Bse c p} {ϱ : ℕ} (T : Trn s.π s.lam ϱ) (Λ : s.π.Loc)
def Trn.θ (a : Option (Fin ϱ)) (j : ℕ) (σ : (c.X j).G) : c.AffineMapsAtLevel j := Cx.θ j ((c.eG j).symm (T.d j (T.s a (T.cl j σ)) * T.rep j σ))
def Trn.rd (a : Option (Fin ϱ)) (ρ : RenamingFamily (c.F₁.mul Λ.a.ix)) (y : Λ.Y) : Λ.Y :=
  s.π.w.S.gr (ι := Λ.I c.F₁) (fun j x => equivFin ((c.F₁.mul Λ.a.ix).ι j) (x.1.1, x.2.2)) (fun j x => ρ j (x.1.1, x.2.2)) (Λ.sheetwiseRightProduct (T.θ a) y)
def Trn.tw (a : Option (Fin ϱ)) : Λ.Y → Λ.Y := T.rd Λ a fun j x => (c.π j (c.eF j x.1.1))⁻¹
inductive Trn.TwoReadings₂ (a : Option (Fin ϱ)) : Λ.Y → Λ.Y → Prop
  | atom (ρ u) : u ∈ s.L → TwoReadings₂ a (T.rd Λ a ρ (Λ.bar u)) (T.rd Λ none ρ (Λ.bar u))
  | box (r : ℝ≥0) (x x' y y') : TwoReadings₂ a x x' → TwoReadings₂ a y y' → TwoReadings₂ a (r • (x ⊞₂ y)) (r • (x' ⊞₂ y'))
def Alike (x y x' y' : Λ.Y) : Prop := dist x y = dist x' y' ∧ ∀ ch : Chain, (∀ᶠ j in c.UU, ch.n j * c.b.H₀ j ≤ c.Q₀ j ^ 4) →
  dist ((s.π.w.g ch).D.red x) ((s.π.w.g ch).D.red y) = dist ((s.π.w.g ch).D.red x') ((s.π.w.g ch).D.red y')
def Trn.One : Prop := ∀ a x x' y y', T.TwoReadings₂ Λ a x x' → T.TwoReadings₂ Λ a y y' → Alike Λ x y x' y'
variable (χ : s.Cut)
def Trn.M (a : Option (Fin ϱ)) (y : χ.Λ.Y) : χ.Λ.Y := T.tw χ.Λ a ((y ⊞₂ χ.Λ.bar s.lo) ⊞₂ (χ.Λ.bar (s.hw s.N.G) ⊞₂ χ.Λ.bar s.lo))
def Trn.Spt : Prop := ∃ D : Set χ.Λ.Y, IsClosed D ∧ IsClosedUnderAddSmul D ∧ (∀ u ∈ s.L, Spl c.S s.e u → χ.Λ.bar u ∈ D) ∧ χ.um χ.Λ ∈ D ∧ (∀ h, ∀ y ∈ D, χ.Λ.sheetwiseRightProduct h y ∈ D) ∧
  (∀ y ∈ D, ∃ y', s.π.w.S.IsDirectSumOfPieces y y') ∧ ∀ a, IsoOn D (T.tw χ.Λ a) ∧ (∀ y ∈ D, T.tw χ.Λ a y ∈ D) ∧
    T.tw χ.Λ a (χ.um χ.Λ) = (χ.E _).av (T.rd χ.Λ a (fun j x => (c.π j (c.eF j x.1.1))⁻¹ * χ.sh 0 j (x.2 ·)) (χ.Λ.bar s.T.u))
def Trn.Eq : Prop := ∀ a {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), (∀ᶠ j in c.UU, JetTheory.Loc (Y j) ∧ JetTheory.H (Y j) ≤ C * c.lg j) →
  Alike χ.Λ (T.M χ a (χ.um χ.Λ)) (s.π.w.pt c.lg _ Y) (T.M χ none (χ.um χ.Λ)) (s.π.w.pt c.lg _ Y)
def Trn.Low : Prop := ∀ {Γ : ℕ → Type} (t : ∀ j, _ → Γ j) z, z = s.π.w.pt c.lg _ (fun j ω => t j fun α => letterCount₂ (c := c) (s.T.n₁ * c.μ') (Uz δ) j α ω) →
  nrm z ^ 2 ≤ ip (T.M χ none (χ.Λ.bar s.T.u)) z
def Trn.ChangesOneShortColumn : Prop := ∀ (a : Fin ϱ) (i : ℕ) (r : ℕ → Ren) (v : ∀ j, (c.X j).G → (Uz δ).σ g δ → c.Zn j) y,
  (∀ᶠ j in c.UU, Renaming (r j).1 {nm (c.μ' j) (c.nl j (.inr (Fin.ofNat _ i)))} ∧
    ∀ σ, trs i σ (s.T.n₁ j • s.lam j) = trs i (T.d j (T.s a (T.cl j σ)) * T.rep j σ) (v j σ)) → y = T.M χ a (χ.um χ.Λ) →
  dist (χ.Λ.sheetwiseRightProduct (fun j σ => trs i 1 (v j σ)) (s.π.w.S.gr (ι := χ.Λ.I c.F₁) (fun _ x => equivFin _ x.2)
    (fun j x => (c.π j (PeriodBoundGradedLattices.unitOrOne₂ (trs i 1 (v j (χ.Λ.sh j x.2.1)))))⁻¹ * r j) y)) y ≤ s.η
end
def ForAllBases (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} {p} [Fact p.Prime], Bse c p → Prop) : Prop := ∀ K₀ n g (Φ : Raw K₀ n g) (K : IntermediateField ℚ ℂ) [NumberField K] A l k δ
  (Ax : Type) [Fintype Ax] [DecidableEq Ax] (c : Cx A Φ K l k δ Ax) (p : ℕ) [Fact p.Prime] (s : Bse c p), P s
def AllTr (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} {p} [Fact p.Prime] [Fact l.Prime] {s : Bse c p} {ϱ}, Trn s.π s.lam ϱ → s.Cut → Prop) : Prop :=
  ForAllBases fun {_ _ _ _ _ _ _ l _ _ _ _ _ _ _ _} s => ∀ [Fact l.Prime] ϱ (T : Trn s.π s.lam ϱ) χ, s.Kf → P T χ
def AllTrGalois (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    {c : Cx A Φ K l k δ Ax} {p} [Fact p.Prime] [Fact l.Prime] {s : Bse c p} {ϱ}, GaloisSheetClassesAndTurns s.π s.lam ϱ → s.Cut → Prop) : Prop :=
  ForAllBases fun {_ _ _ _ _ _ _ l _ _ _ _ _ _ _ _} s => ∀ [Fact l.Prime] ϱ (T : GaloisSheetClassesAndTurns s.π s.lam ϱ) χ, s.Kf → P T χ
def TwoObjectsStatement : Prop := ForAllBases fun s => s.h.Two
def TieToChainAuxiliaryLemma : Prop := ForAllBases fun s => s.Kf
def NearnessStatement : Prop := MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty → ForAllBases fun s => s.Kf → s.h.Two → ∀ χ : s.Cut, χ.Nea χ.Λ'
def ChangeOfCentresStatement : Prop := ForAllBases fun s => ∀ χ : s.Cut, χ.Nea χ.Λ' → χ.Nea χ.Λ
def PairStatement : Prop := AllTrGalois fun {_ _ _ _ _ _ _ _ _ _ _ _ _ c _ _ _ s _} T χ => s.π.One s.e s.i s.x (c.Q₀ ^ 4) → T.One χ.Λ
def TurnedReadingsStatement : Prop := AllTr fun T χ => T.Spt χ
def TieToChainComparisonStatement : Prop := AllTr fun T χ => T.Spt χ → T.One χ.Λ → T.Eq χ
def TieToChainLowerBoundStatement : Prop := AllTr fun T χ => T.Spt χ → T.Low χ
def ShortColumnMoveLemma : Prop := AllTr fun T χ => T.Spt χ → χ.Nea χ.Λ → T.ChangesOneShortColumn χ
def Cx.Pt.Over (π : c.Pt p) (io : ℂ →+* ℂ_[p]) (z : Fin n → ℂ) (x : Fin n → ℂ_[p]) : Prop := z ∈ Φ.T ∧ Φ.fld z ≤ K ∧ Φ.Point io K z x ∧ (∀ t : K, π.io t = io t) ∧
  ∀ᶠ j in c.UU, ∀ f, π.φ j f = Φ.val io z x (ext Φ f)
def Bse.Pure (s : Bse c p) : Prop := ∃ (io : ℂ →+* ℂ_[p]) (z : _) (x : _) (e : TensorCoordinates₂ g δ ℤ), s.π.Over io z x ∧ s.lam = (fun j => tn fun t => (e t : c.Zn j)) ∧
  s.f = tn fun t β => Φ.val io z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) / (∏ i, (β i).factorial : ℕ)
def ChainFromTieStatement : Prop := AllTrGalois fun {_ _ _ _ _ _ _ l k _ _ _ _ c _ _ _ s ϱ} T χ => s.Pure → T.Spt χ → χ.Nea χ.Λ → T.Eq χ → T.Low χ → T.ChangesOneShortColumn χ →
  Nonempty (Chn c.g.m s.π.io s.π.r l ϱ (card χ.J) (2 * k * s.h.s2) s.η)
def ValuesAtPointStatement : Prop := AllF fun {_ _ _} Φ K _ _ => ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) z x, z ∈ Φ.T → Φ.fld z ≤ K → Φ.Point io K z x →
  (∃ i, Transcendental ℚ (x i)) ∧ (∀ i, ‖x i‖ ≤ 1) ∧ (∃ k₀ : IntermediateField ℚ_[p] ℂ_[p], FiniteDimensional ℚ_[p] k₀ ∧ (∀ y ∈ K, io y ∈ k₀) ∧ ∀ i, x i ∈ k₀) ∧
  ∃ φ₀ : RegK Φ K →+* ℂ_[p], (∀ f, ‖φ₀ f‖ ≤ 1 ∧ φ₀ f = Φ.val io z x (ext Φ f) ∧ (∀ y : K, f.1 = (fun _ => (y : ℂ)) → φ₀ f = io y) ∧ ∀ i, f.1 = yy Φ i → φ₀ f = x i) ∧
    IntermediateField.adjoin ℚ (Set.range φ₀) = Φ.Kx io K z x ∧ ∀ N (X : Tow Φ K N), ∃ φ : X.S →+* ℂ_[p], ∀ f, φ f = Φ.val io z x (ext Φ f)
def SheetTurnsStatement : Prop := ValuesAtPointStatement → ForAllBases fun {_ _ g Φ K _ _ l _ δ _ _ _ _ _ _} s => ∀ [Fact l.Prime] io z x (e : TensorCoordinates₂ g δ ℤ) (ρ : ℕ) (γ : Fin ρ → Mx g ℤ_[l]), s.π.Over io z x →
  (∀ t, γ t ∈ Φ.Gal io K z x) → LinearIndependent ℤ_[l] (fun t => act (γ t) e) → ∃ ϱ ≥ ρ, Nonempty (GaloisSheetClassesAndTurns s.π (fun _ => tn fun t => (e t : _)) ϱ)
def TieToChainCutStatement : Prop := MumfordTateTateForms.LU.S.TruncatedSeriesAuxProperty → MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial → MumfordTateTateForms.LU.S.GeneratorAndPrimePowerElement → OrdStmt → ValuesAtPointStatement → AllF fun {_ n g} Φ K l _ => ∀ [NumberField K] (p k δ E b : ℕ) [Fact p.Prime]
  (io : ℂ →+* ℂ_[p]) z x (e : TensorCoordinates₂ g δ ℤ) (i : Fin n) (U : Submodule (Φ.Kx io K z x) (TensorCoordinates₂ g δ (Φ.Kx io K z x))), z ∈ Φ.T → Φ.fld z ≤ K → Φ.PointDegOne io K z x → Transcendental ℚ (x i) → (∀ t, Φ.deRhamFormOfTensor e t z ∈ K) →
  (fun s => Φ.val io z x (Φ.deRhamFormOfTensor e s)) ∈ Submodule.span ℂ_[p] ((fun w s => (w s : ℂ_[p])) '' (U : Set (TensorCoordinates₂ g δ (Φ.Kx io K z x)))) →
  ∃ m, ∀ A (Ax : Type) [Fintype Ax] [DecidableEq Ax] (c : Cx A Φ K l k δ Ax) (s : Bse c p) (W : Fin m ↪ Ax), c.E = E → s.b = b → s.i = i → s.π.Over io z x →
    (∀ u, W u ∉ s.W) → s.f = tn (fun t β => Φ.val io z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor e t τ)) / (∏ i, (β i).factorial : ℕ)) →
    ∃ χ : s.Cut, card χ.J = 2 * k * Module.finrank (Φ.Kx io K z x) U
def TieToChainScales : Prop := ∀ (K : Type) [Field K] [NumberField K] (p : ℕ) [Fact p.Prime] (x : ℂ_[p]) (a : ℕ), ‖x‖ ≤ 1 → Transcendental ℚ x → 0 < a →
  ∃ (𝒰 : Ultrafilter ℕ) (Q κ s r : ℕ → ℕ), ↑𝒰 ≤ (atTop : Filter ℕ) ∧ Tendsto κ 𝒰 atTop ∧ (∀ j, 0 < r j) ∧ (∀ᶠ j in (𝒰 : Filter ℕ), Free x (s j) (s j ^ 4) ∧ κ j ^ a ≤ s j ∧
    s j * (s j ^ 4 + s j) ≤ r j ∧ κ j ^ (5 * a) ≤ r j ∧ r j ≤ κ j ^ (5 * a + 1) ∧ r j ^ 6 ≤ Q j ∧ Q j ≤ κ j ^ (72 * a)) ∧
    ∃ u > (0 : ℝ), ∀ᶠ j in (𝒰 : Filter ℕ), u * Q j / Real.log (Q j) ≤ Set.ncard {q ∈ Set.Icc (Q j) (2 * Q j) | q.Prime ∧ Nonempty (𝓞 K →+* ZMod q)}
def SharpTieToChainLemma : Prop := ∀ a, Bound (fun Φ l K z _ e => ∀ [Fact l.Prime], Φ.PeriodBoundDef1 l K z e) a → Sharp a
structure Eng : Prop where
  cx : TameFramesAlongScalesExist ∧ ScaleDataExist ∧ PtStmt ∧ LocalDataExist₂
  hul : AllH fun h => h.Nms ∧ h.Hul ∧ h.HullReadingLaws ∧ h.Prd ∧ h.OLaw ∧ h.Star
  bar : ValueAlongCurveStatement ∧ BranchesFirstProperty ∧ SmallJetsStatement ∧ AtomsStatement ∧ OrdStmt ∧ PeriodBoundChainProperty
  sec : MumfordTateTateForms.LU.S.TruncatedSeriesAuxProperty ∧ MumfordTateTateForms.LU.S.TruncatedSeriesPolynomial ∧ MumfordTateTateForms.LU.S.GeneratorAndPrimePowerElement ∧ MumfordTateTateForms.LU.S.TruncationLowPolynomialProperty
structure Rows : Prop where
  a : BlockRenamingLemma ∧ TwoObjectsStatement ∧ TieToChainAuxiliaryLemma ∧ NearnessStatement ∧ ChangeOfCentresStatement ∧ PairStatement ∧ TurnedReadingsStatement
  b : TieToChainComparisonStatement ∧ TieToChainLowerBoundStatement ∧ ShortColumnMoveLemma ∧ ChainFromTieStatement ∧ SheetTurnsStatement ∧ TieToChainCutStatement ∧ ValuesAtPointStatement ∧ TieToChainScales
def TieToChainAssemblyStatement : Prop := Eng → Rows → FinStmt

end TranscendenceDegreeOne.E
