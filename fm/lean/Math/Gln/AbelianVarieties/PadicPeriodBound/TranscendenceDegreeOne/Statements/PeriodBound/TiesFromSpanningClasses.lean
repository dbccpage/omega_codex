import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part13
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets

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
open HadamardCones (co)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {p : ℕ} [Fact p.Prime]
namespace Cx
variable (c : Cx A Φ K l k δ Ax)
abbrev σU (_ : Cx A Φ K l k δ Ax) := (Uz δ).σ g δ
structure NodeClassWithJet where
  z : Φ.T
  mem : z ∈ c.Z
  e : TensorCoordinates₂ g δ ℤ
  cls : Φ.Class l K z e
  y : Fin n → K
  f : c.σU → MvPowerSeries (Fin n) K
  eq : (∀ i, (y i : ℂ) = Φ.y z i) ∧ ∀ α, (f α).map (algebraMap K ℂ) = tn (fun t => Φ.ser z (Φ.deRhamFormOfTensor e t)) α
  slow : ∃ N ≠ 0, ∃ s, ∀ M α, Hur M (N ^ lb M) s (toC (f α))
variable {c} (s : c.NodeClassWithJet) {M : ExponentialSizeIndexSets c.b}
abbrev Src := Bool × ℕ × (ℕ → ℕ)
def col (x : Src) (j : ℕ) (ω : NameSampleSpace) : ℤ := x.2.2 j * cond x.1 (c.ξ j ((), Fin.ofNat _ x.2.1) ω) (sho (c := c) x.2.1 j ω)
def NodeClassWithJet.tr (x : Src) (j : ℕ) (σ : c.Gx.ι j) : c.AffineMapsAtLevel j := ⟨1, (θ j σ).a * ∑ α, single ((Uz δ).at _ α) (x.1, Fin.ofNat _ x.2.1) (x.2.2 j * tn (fun t => (s.e t : c.Zn j)) α)⟩
abbrev JetIndexSet (M : ExponentialSizeIndexSets c.b) (o : BoxSides c.b (Fin n)) := (c.Fx.mul M).mul (c.Gx.mul o.ix)
def NodeClassWithJet.IsSheetwiseShift (o : BoxSides c.b (Fin n)) (x : Src) (τ : Mat (fun _ => MvPowerSeries (Fin n) K) M M) (t : Mat (fun _ => K) (JetIndexSet M o) (JetIndexSet M o)) : Prop := ∀ᶠ j in c.UU,
  IsUnit (t j) ∧ ((1 : Matrix ((c.Fx.mul M).ι j) ((c.Fx.mul M).ι j) ℂ) ⊗ₖ Sh s.z o 1) * (t j).map (algebraMap K ℂ) =
    (Matrix.of fun a b : (JetIndexSet M o).ι j => if a.2.1 = b.2.1 then c.pm ℂ (s.tr x j a.2.1) a.1.1 b.1.1 * (jm (o.e j) (τ j a.1.2 b.1.2) a.2.2 b.2.2 : K) else 0) *
      ((1 : Matrix ((c.Fx.mul M).ι j) ((c.Fx.mul M).ι j) ℂ) ⊗ₖ Sh s.z o 1)
def NodeClassWithJet.Thn (v : Win c.F) {e : BoxSides c.b c.V} (y : c.S.X (c.SideAuxiliaryType (P v) e)) (m : ℕ → ℕ) (η : ℝ) : Prop := ∀ o Ψ i, Side o (fun _ => m) → IsJet s.z o 0 Ψ →
  ∃ t z, s.IsSheetwiseShift o (true, i, 1) (M := P v) (fun j => tq v j ⟨1, ∑ α, single ((Uz δ).at _ α) ((), Fin.ofNat _ i) (s.f α)⟩) t ∧ c.bk.Val Ψ y z ∧ dist (c.S.op t z) z ≤ η
def Map (C : ℝ) : Prop := ∀ v e u M R R' N', c.WindowInRange v → Lev v e u M R R' → (∀ᶠ j in c.UU, N' j ∣ AuxiliaryLevelNumber (c := c) R' (2 * δ) j ∧ c.μ () j ≤ N' j * c.τ j ^ 2) →
  (∃ y : c.S.X (c.SideAuxiliaryType (P v) e), Car u M (letterAtom v N' (Uz δ)) y) ∧ ∀ (y : c.S.X (c.SideAuxiliaryType (P v) e)) m, Car u M (letterAtom v N' (Uz δ)) y →
  Le' (c := c) 4 (u ·) (m ·) → ∀ s : c.NodeClassWithJet, (Le' (c := c) 4 (m ·) (M ·) → s.Thn v y m 0) ∧
    (Le' (c := c) 8 (M ·) (m ·) → Le' (c := c) 12 (m ·) (R' ·) → (∀ᶠ j in c.UU, R' j ≤ m j * c.τ j ^ 14 ∧ R' j * c.τ j ^ c.C ≤ c.Q j ^ (2 * k)) → s.Thn v y m √(C * (δ + 1)))
structure NodeClassWithJet.JetGridPresentation (W : Set Ax) (m m' h : ℕ → ℕ) where
  o : BoxSides c.b (Fin n)
  a : BoxSides c.b Ax
  side : Side o (fun _ => m) ∧ Side a fun _ => c.sc 1
  F : ℕ → c.σU → PolynomialsIn c.V
  d : ℕ → 𝓞 K
  b : ℕ → Ax → MvPolynomial (Fin n) (𝓞 K)
  w : ℕ → Ax → MvPowerSeries (Fin n) K
  Ψ : c.cov.CoverModuleFamily ((c.Gx.mul o.ix).mul a.ix)
  φ : (∀ j, a.ix.ι j) → c.cov.CoverModuleFamily (c.Gx.mul o.ix)
  blk : ∀ q, IsJet s.z o (fun j u => w j u + ((q j u : ℕ) : MvPowerSeries (Fin n) K)) (φ q) ∧
    ∀ j f x x' q', Ψ.ψ j f (x, q j) (x', q') = if q' = q j then (φ q).ψ j f x x' else 0
  ok : ∀ᶠ j in c.UU, d j ≠ 0 ∧ (∀ u, (d j : K) • w j u = (b j u).eval₂ (MvPowerSeries.C.comp (algebraMap _ K)) (fun i => .C (s.y i) + .X i) ∧
      (b j u).totalDegree ≤ h j ∧ ∀ x ∈ insert (d j) (Set.range (b j u).coeff), ∀ t : K →+* ℂ, ‖t x‖ ≤ Real.exp (h j)) ∧ ∀ α, Low (c.κ j ^ 5) (F j α) ∧
    (∀ u ∉ W, (F j α).degreeOf (Sum.inr u) = 0) ∧ ∀ (γ : Fin n →₀ ℕ) (γ' : Ax →₀ ℕ) (β : Fin n →₀ ℕ), γ.degree + γ'.degree < 2 * k → β.degree ≤ m' j →
      MvPowerSeries.coeff β (MvPolynomial.aeval (σ := c.V) (Sum.elim (fun i => .C (s.y i) + .X i) (w j)) (hd (Finsupp.sumElim γ γ') (F j α))) =
        if γ' = 0 then (∏ i, (β i + γ i).choose (γ i) : ℕ) * MvPowerSeries.coeff (β + γ) (s.f α) else 0
variable {s} {W : Set Ax} {m m' h : ℕ → ℕ} (r : s.JetGridPresentation W m m' h) (N : c.PartialDegreeName c.V c.σU) {e : BoxSides c.b c.V}
def NodeClassWithJet.JetGridPresentation.Int (io : K →+* ℂ_[p]) : Prop := ∀ᶠ j in c.UU, ∀ u x, ‖(p : ℂ_[p]) ^ c.τ j ^ 2 * io ((r.b j u).coeff x)‖ ≤ ‖io (r.d j)‖
abbrev NodeClassWithJet.JetGridPresentation.I := (c.Fx.mul (one c.b)).mul ((c.Gx.mul r.o.ix).mul r.a.ix)
def NodeClassWithJet.JetGridPresentation.ShiftMovesValuesAtMost (x : Src) (u : X₁ e) (η : ℝ) : Prop := ∃ t z, s.IsSheetwiseShift r.o x (M := one c.b) 1 t ∧ c.bk.Val r.Ψ u z ∧ dist (c.S.op (ι := r.I) (κ := r.I)
  (fun j a b => if a.2.2 = b.2.2 then t j (a.1, a.2.1) (b.1, b.2.1) else 0) (c.S.gr (ι := r.I) (fun _ a => equivFin _ a.2.2) (fun j a => N.add (fun j' ω α => col (c := c) x j' ω •
    MvPolynomial.aeval (fun u : c.V => (.X u - Sum.elim (fun _ : Fin n => (0 : PolynomialsIn c.V)) (fun u : Ax => ((a.2.2 u : ℕ) : PolynomialsIn c.V)) u : PolynomialsIn c.V)) (r.F j' α)) j) z)) z ≤ η
def Sid (e : BoxSides c.b c.V) (m : ℕ → ℕ) : Prop := Side e (Sum.elim (fun _ => m) fun _ => c.sc 1)
structure NodeClassWithJet.JetGridPresentation.Sig (i : ℕ) (e : BoxSides c.b c.V) (H : ℕ → ℕ) where
  f : X₁ e → X₁ e
  lip : LipschitzWith 1 f ∧ (∀ y, nrm (f y) = nrm y) ∧ Set.MapsTo f (c.BoundedElements₂ H _) (c.BoundedElements₂ H _)
  val : ∀ y, Fam e y → r.ShiftMovesValuesAtMost N (true, i, 1) y (√c.d₀ * dist (f y) y) ∧ ∀ η, r.ShiftMovesValuesAtMost N (true, i, 1) y η → dist (f y) y ≤ η
variable (v : Win c.F) (a : BoxSides c.b c.V)
def rw (i j : ℕ) (x : TaylorIndex₂ k c.V c.σU) : c.LevelRowIndex j := (x.1.1, Fin.ofNat _ (i * card (c.V → Fin (2 * k)) + lex x.2))
def sw (i : ℕ) : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a) → (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) a) := o₂ (NodeModuleSystem v) a (ι := FrameProductIndex v) (κ := FrameProductIndex v) fun j => (1 : Matrix (c.Fx.ι j) (c.Fx.ι j) (v j).k) ⊗ₖ
  tq v j (.lin (mx (v j).k fun x : c.LevelRowIndex j => (x.1, x.2 + Fin.ofNat _ (i * card (c.V → Fin (2 * k)))))ᵀ)
def nab (D : ∀ j, TaylorIndex₂ k c.V c.σU → c.σU → Wt v j (c.cov.S j)) : ChartAuxiliaryType v := fun j => .lin (1 - ∑ x, ∑ α, if lex x.2 = 0 then 0 else single (rw 0 j x) ((Uz δ).at _ α) (D j x α))
def vp (T) (D) (x : c.S.X (c.SideAuxiliaryType (P v) a)) := dq v a T x ⊞₂ tb v a (nab v D) (wid (NodeModuleSystem v) a (XX v (rw 0) a true))
def tt (T) (D) (x : c.S.X (c.SideAuxiliaryType (P v) a)) := vp v a T D x ⊞₂ wid (NodeModuleSystem v) a (NodesInWittJets v (rw 0) a N.G)
def lf (a₀ q : BoxSides c.b c.V) (y : X₁ a₀) := frobeniusPowerSum v a a₀ q (ex (NodeModuleSystem v) a₀ (P v) (c.red v y))
def SizeConditions (m m' h H : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, c.Q₀ j ≤ m j ∧ n * m j ≤ m' j ∧ (m j + h j * c.sc 1 j) * c.τ j ^ 4 ≤ H j ∧ H j * c.τ j ≤ c.Q j
def Nok (E : ℕ) : Prop := c.DisjointNames N.I (Base (c := c)) ∧ ∀ᶠ j in c.UU, c.κ j ^ E ≤ N.K j ∧ N.K j ^ E ≤ c.κ j ^ c.E
def Trf {J : Type} (s : J → c.NodeClassWithJet) : Prop := ∃ (T : ∀ v, Mat c.cov.S (P v) (P v)) (D : ∀ v j, TaylorIndex₂ k c.V c.σU → c.σU → Wt v j (c.cov.S j)),
  (∀ᶠ v in c.most, Deg v → ∀ a a₀ q m, Sid a₀ m → Le' (c := c) 0 (c.Q₀ ·) (m ·) → IsPowerMultipleOfSide v a a₀ q → IsGhostChartMultiple v a (Uz δ) (T v) ∧ (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v (nab v (D v))) θ) ∧
    ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v fun j => nab v (D v) j * tT (rw 0) j fun u => WittVector.teichmuller _ (c.cov.y j (.X u))) θ) ∧
  ∀ t W m m' h H (r : (s t).JetGridPresentation W m m' h) i a₀, SizeConditions (c := c) m m' h H → Sid a₀ m → (∃ y₀, IsG (dw k false) N.G a₀ y₀) → ∃ σ : r.Sig N i a₀ H, ∀ y ∈ c.BoundedElements₂ H _, Fam a₀ y → ∀ᶠ v in c.most, Deg v → ∀ a q e u M N' (x₀ : c.S.X (c.SideAuxiliaryType (P v) e)) x η,
    IsPowerMultipleOfSide v a a₀ q → Thin v e u → Le' (c := c) 8 (u ·) (M ·) → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → IsPowerInCellRange (c := c) N' → Car u M (letterAtom v N' (Uz δ)) x₀ → Up x₀ x →
    (s t).Thn v x₀ (qK v * m) η → ∀ I : ℕ, ∃ (𝒟 : Set _) (f : _ → _), IsClosedUnderAddSmul 𝒟 ∧ IsClosed 𝒟 ∧ IsoOn 𝒟 f ∧ (∀ z, St (NodeModuleSystem v) (ρq v) a (fun _ => {1}) z → z ∈ 𝒟) ∧
      (∀ i' < I, dist (f (sw v a i' (vp v a (T v) (D v) x))) (sw v a i' (vp v a (T v) (D v) x)) ≤ η) ∧
      (∀ i' < I, f (sw v a i' (wid (NodeModuleSystem v) a (NodesInWittJets v (rw 0) a N.G))) = sw v a i' (wid (NodeModuleSystem v) a (NodesInWittJets v (rw 0) a N.G))) ∧
      ∀ z ∈ 𝒟, dist (lf v a a₀ q (σ.f y)) (f z) ≤ dist (lf v a a₀ q y) z
abbrev FZ' (e : BoxSides c.b c.V) (N' : ℕ → ℕ) : X₁ e := par e fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω
structure Spn (c : Cx A Φ K l k δ Ax) (m m' h : ℕ → ℕ) where
  p : ℕ
  [pr : Fact p.Prime]
  odd : p ≠ 2
  j : ℂ →+* ℂ_[p]
  y₀ : Φ.T
  J : ℕ
  s : Fin J → c.NodeClassWithJet
  γ : Fin J → Mx g ℤ_[l]
  pt : y₀ ∈ c.Z ∧ Φ.Good j y₀ ∧ ∀ i, Φ.Near j (s i).z (j ∘ Φ.y y₀) ∧ Φ.val j (s i).z (j ∘ Φ.y y₀) Φ.a = j (Φ.a y₀) ∧
    Φ.Sends (Φ.val j (s i).z (j ∘ Φ.y y₀)) (fun F => j (F y₀)) (γ i)
  span : Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (s i).e t : ℚ_[l])) = ⊤ ∧
    Submodule.span ℂ_[p] (Set.range fun i t => Φ.val j (s i).z (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (s i).e t)) = ⊤
  tame : ∀ᶠ i in c.UU, ∀ φ : (c.X i).S →+* ℂ_[p], (∀ f, ‖φ f‖ ≤ 1) → (fun t => φ ((c.X i).y t)) = j ∘ Φ.y y₀ → (c.fr i).Tame _ φ
  W : Fin J → Set Ax
  dj : Pairwise (Function.onFun Disjoint W)
  r : ∀ i, (s i).JetGridPresentation (W i) m m' h
  int : ∀ i, (r i).Int (j.comp (algebraMap K ℂ)) ∧ ∀ᶠ t in c.UU, ∀ u ∉ W i, (r i).b t u = 0
attribute [instance] Spn.pr
def Spn.Fix (S : Spn c m m' h) (b : Bool) (I : ℕ) (μ : ℕ → ℕ) (e : BoxSides c.b c.V) : Set (X₁ e) := {z | Fam e z ∧ ∀ i, ∀ x ≥ I, (S.r i).ShiftMovesValuesAtMost N (b, x, μ) z 0}
structure Cor (e : BoxSides c.b c.V) (y : c.K.S.X (c.O e)) (H N' : ℕ → ℕ) (u : X₁ e) : Prop where
  mem : u ∈ Pt.Lw e H _ ∧ Spl c.S e u
  nrm : nrm u = nrm y ∧ ip u (FZ' e N') = 0 ∧ u ⊞₂ FZ' e N' = wid c.S e y ⊞₂ FZ' e N'
  kk : ∀ t : ∀ j, (c.AffineMapsAtLevel j)ˣ, (∀ᶠ j in c.UU, ∀ α : c.σU, (∀ x, (N' j : c.Zn j) ∣ ((t j).1.a - 1) ((Uz δ).at _ α) x) ∧ ∀ x, (N' j : c.Zn j) ∣ (t j).1.b ((Uz δ).at _ α) x) →
    o₂ c.S e (ι := c.Fx.mul (one c.b)) (κ := c.Fx.mul (one c.b)) (fun j => c.pm K (t j).1 ⊗ₖ (1 : Matrix Unit Unit K)) u = u
  ren : ∀ r, c.KeepsNames N.I r → c.KeepsNames (Bas (c := c)) r → c.S.ren r (unt e u) = unt e u
  wrap : ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → c.S.ren (N.add R) u = u
  pos : (∀ {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), c.Fr N.I Y → (∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) → 0 ≤ ip u (par e Y)) ∧
    ∀ (σ : Type) [Fintype σ] (N'' : c.PartialDegreeName c.V σ) d y', c.DisjointNames N''.I N.I → c.DisjointNames N''.I (Base (c := c)) → HullContext.DepthCondition k d → IsG (dp false d) N''.G e y' → 0 ≤ ip u (wid c.S e y') ∧
      ∀ t : NameMap₂ c.V _ σ, (∀ x, d x = 2 * k) → c.toRc.Lo N.K (t.ap N''.G) → c.S.ren (N.add (t.ap N''.G)) (u ⊞₂ wid c.S e y') = u ⊞₂ wid c.S e y'
  src : ∀ (s : c.NodeClassWithJet) W m m' h (r : s.JetGridPresentation W m m' h) η i μ, (∀ᶠ j in c.UU, μ j * c.μ' j ∣ N' j) → (∀ x, r.ShiftMovesValuesAtMost N (true, x, 1) u η) → r.ShiftMovesValuesAtMost N (false, i, μ) u (2 * η)
end Cx
open Cx
def AllS (P : ∀ {K₀ n g} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A l k δ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax]
    (c : Cx A Φ K l k δ Ax), c.PartialDegreeName c.V c.σU → BoxSides c.b c.V → Prop) : Prop := All fun {_ _ _ _ _ _ _ l _ _ _ _ _} c => ∀ [Fact l.Prime] [Nonempty c.V] N e, c.Deg → Nok N 8 → Sid e c.Q₀ →
  (∀ᶠ j in c.UU, (c.μ () j ∣ l ^ c.ν j ∧ c.μ () j ≤ c.Q j ^ (2 * c.lam) * c.τ j) ∧ c.Q₀ j ^ 18 ≤ c.Q j) → P c N e
abbrev Sp₀ (c : Cx A Φ K l k δ Ax) := Spn c c.Q₀ (c.Q₀ * c.τ) (c.Q₀ * c.κ ^ 2)
def SpanningClassesStatement : Prop := AllS fun {_ _ g Φ K _ _ l _ δ _ _ _ _} c _ _ => ∀ z ∈ c.Z, ∀ e : TensorCoordinates₂ g δ ℤ, Φ.Class l K z e → ∃ s : c.NodeClassWithJet, s.z = z ∧ s.e = e
def JetGridPresentationStatement : Prop := ∀ n B : ℕ, ∃ w, AllS fun {_ n' _ Φ K _ _ _ _ _ _ Ax _ _} c _ _ => n' = n → c.B = B → ∀ (s : c.NodeClassWithJet) (W : Fin w ↪ Ax) m m' (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]),
  Φ.Good io s.z → (∀ᶠ j in c.UU, c.Q₀ j ≤ m j ∧ m j ≤ m' j ∧ m' j ^ 2 ≤ c.Q j) → ∃ r : s.JetGridPresentation (Set.range W) m m' (fun j => m' j / c.τ j * c.κ j ^ 2),
    r.Int (io.comp (algebraMap K ℂ)) ∧ ∀ᶠ t in c.UU, ∀ u ∉ Set.range W, r.b t u = 0
def TiesMapStatement : Prop := ∃ C, AllS fun c _ _ => Map (c := c) C
def TieTransferStatement : Prop := AllS fun {_ _ _ Φ K _ _ _ _ _ _ _ _ _} c N _ => ∀ (J : Type) [Fintype J] (s : J → c.NodeClassWithJet), Φ.Frob K (fun i => (s i).z) (fun i => (s i).e) → Trf N s
def SpanningClassesTieStatement : Prop := AllS fun c N e => ∀ (S : Sp₀ c) N' I, (∀ᶠ j in c.UU, N' j ∣ c.μ () j) → ∀ z ∈ S.Fix N true I 1 e, ip z (FZ' e N') ≤ 0
def SpanningClassesCorollaryStatement : Prop := AllS fun {_ _ _ _ _ _ _ _ k δ _ _ _ _} c N e => ∀ (S : Sp₀ c) (s : c.NodeClassWithJet) C y m, Map (c := c) C → Trf N (fun i : Option _ => i.elim s S.s) → IsG (dw k false) N.G e y →
  2 * k * (8 * δ + 8) ≤ c.lam → (∀ᶠ j in c.UU, c.Q₀ j ^ 3 ≤ m j ∧ m j ^ 5 ≤ c.Q j) → ∃ N' u, (∀ᶠ j in c.UU, N' j ∣ c.μ () j ∧ N' j * c.τ j ≤ c.μ () j ∧ c.μ () j ≤ N' j * c.τ j ^ 2) ∧ IsPowerInCellRange (c := c) N' ∧
    Cor N e y (c.Q₀ ^ 2 * c.τ ^ 4) N' u ∧ u ∈ S.Fix N true 0 1 e ∧ ∀ W m' h H (r : s.JetGridPresentation W m m' h) x, SizeConditions (c := c) m m' h H → r.ShiftMovesValuesAtMost N (true, x, 1) u √(c.d₀ * (C * (δ + 1)))
def SpanningClassesAuxStatement : Prop := ∀ n B : ℕ, ∃ w, AllS fun {_ n' _ _ _ _ _ _ k δ _ Ax _ _} c N e => n' = n → c.B = B → ∀ (S : Sp₀ c) (W : Fin w ↪ Ax) y n₁ u, (∀ i x, W x ∉ S.W i) →
  IsG (dw k false) N.G e y → IsPowerInCellRange (c := c) (n₁ * c.μ') → Cor N e y (c.Q₀ ^ 2 * c.τ ^ 4) (n₁ * c.μ') u → u ∈ S.Fix N false 0 n₁ e →
  (∃ C₁, ∀ᶠ j in c.UU, (c.sc 4 j * c.a₀ j) ^ (2 * k) ≤ c.μ' j ∧ c.μ' j ≤ (c.sc 4 j * c.τ j ^ C₁) ^ (2 * k)) → ∀ (Γ : ℕ → Type) (t : ∀ j, _ → Γ j) z,
    z = par e (fun j ω => t j fun α => letterCount₂ (c := c) (n₁ * c.μ') (Uz δ) j α ω) → nrm z ^ 2 ≤ ip ((u ⊞₂ FZ' e n₁) ⊞₂ (wid c.S e y ⊞₂ FZ' e n₁)) z
def JetsAtNodeToIntervalValues : Prop := AllS fun {_ _ g Φ K _ _ _ k δ _ _ _ _} c N e => ∀ (p : ℕ) [Fact p.Prime] (io : ℂ →+* ℂ_[p]) x (π : c.Pt p) (s : c.NodeClassWithJet) W
  (r : s.JetGridPresentation W (π.r * c.τ) (π.r * c.τ ^ 2) (π.r * c.τ * c.κ ^ 2)) y n₁ u η, Φ.Point io K s.z x → (∀ t : K, π.io t = io t) → r.Int π.io → (∀ᶠ t in c.UU, ∀ u ∉ W, r.b t u = 0) →
  (∀ᶠ j in c.UU, (∀ f, π.φ j f = Φ.val io s.z x (ext Φ f)) ∧ π.r j ^ 6 ≤ c.Q j ∧ c.Q₀ j ^ 3 ≤ π.r j) → IsPowerInCellRange (c := c) (n₁ * c.μ') →
  Cor N e y (c.Q₀ ^ 2 * c.τ ^ 4) (n₁ * c.μ') u → (∀ i, r.ShiftMovesValuesAtMost N (false, i, n₁) u η) → (∀ (Γ : ℕ → Type) (t : ∀ j, _ → Γ j) z,
    z = par e (fun j ω => t j fun α => letterCount₂ (c := c) (n₁ * c.μ') (Uz δ) j α ω) → nrm z ^ 2 ≤ ip ((u ⊞₂ FZ' e n₁) ⊞₂ (wid c.S e y ⊞₂ FZ' e n₁)) z) →
  Nonempty (E.Cx.Tie e π N y (c.Q₀ ^ 2 * c.τ ^ 4) W (fun _ => tn fun t => (s.e t : _))
    (tn fun t β => Φ.val io s.z x (ext Φ (dy Φ β fun τ => Φ.deRhamFormOfTensor s.e t τ)) / (∏ i, (β i).factorial : ℕ)) η)
def TiesOfSpanningClasses : Prop := Ties (fun Φ l K z _ e => ∀ [Fact l.Prime], Φ.PeriodBoundDef1 l K z e) 1

end TranscendenceDegreeOne.E
