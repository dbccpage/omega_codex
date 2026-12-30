import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.TiesFromSpanningClasses

open Filter Topology Matrix Fintype NumberField
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E
open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems Classical
open PeriodBoundJetGap (Fld)
open MumfordTateTateForms.N (Up Lo mx Tri)
open JetModuleSystems.S MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Rc
open JetTheory (NameSampleSpace Ren coord iv nm FZ)
open HadamardCones (co IsClosedConvex)
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K]
  {A : Arith} {l k δ : ℕ} [Fact l.Prime] {Ax : Type} [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
namespace Cx
structure ThinCarrierChartShear (N' : ℕ → ℕ) (v : Win c.F) where
  e : BoxSides c.b c.V
  s : ℕ → ℕ
  M : ℕ → ℕ
  x : c.S.X (c.SideAuxiliaryType (P v) e)
  T : Mat c.cov.S (P v) (P v)
  D : ∀ j, TaylorIndex₂ k c.V c.σU → c.σU → Wt v j (c.cov.S j)
  ok : Thin v e s ∧ Le' (c := c) 8 (s ·) (M ·) ∧ Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) ∧ IsPowerInCellRange (c := c) N' ∧ Car s M (letterAtom v N' (Uz δ)) x
variable {N' : ℕ → ℕ} {v : Win c.F}
structure ThinCarrierChartShear.ThinCarrierOverSide (κ : ThinCarrierChartShear N' v) (a₀ : BoxSides c.b c.V) where
  a : BoxSides c.b c.V
  q : BoxSides c.b c.V
  x : c.S.X (c.SideAuxiliaryType (P v) a)
  hi : IsPowerMultipleOfSide v a a₀ q ∧ Up κ.x x
  ch : IsGhostChartMultiple v a (Uz δ) κ.T ∧ (∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v (nab v κ.D)) θ) ∧
    ∃ θ, RepresentsInCoordinates (NodeModuleSystem v) (ρq v) a 1 (tw' v fun j => nab v κ.D j * tT (rw 0) j fun u => WittVector.teichmuller _ (c.cov.y j (.X u))) θ
variable {κ : ThinCarrierChartShear N' v} {e : BoxSides c.b c.V} (t : κ.ThinCarrierOverSide e) (N : c.PartialDegreeName c.V c.σU)
abbrev ThinCarrierChartShear.ThinCarrierOverSide.V (i : ℕ) := sw v t.a i (vp v t.a κ.T κ.D t.x)
abbrev ThinCarrierChartShear.ThinCarrierOverSide.L (i : ℕ) := sw v t.a i (wid (NodeModuleSystem v) t.a (NodesInWittJets v (rw 0) t.a N.G))
abbrev ThinCarrierChartShear.ThinCarrierOverSide.co := HadamardCones.co (Set.range t.V ∪ Set.range (t.L N))
abbrev ThinCarrierChartShear.ThinCarrierOverSide.lf := Cx.lf v t.a e t.q
abbrev ThinCarrierChartShear.ThinCarrierOverSide.pt {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) := cn (NodeModuleSystem v) t.a ((c.pl v).pt (P v) Y)
def IsIdentityModOnWeightZero (N' : ℕ → ℕ) (h : ∀ j, (c.AffineMapsAtLevel j)ˣ) : Prop := ∀ᶠ j in c.UU, ∀ α : c.σU,
  (∀ x, (N' j : c.Zn j) ∣ ((h j).1.a - 1) ((Uz δ).at _ α) x) ∧ ∀ x, (N' j : c.Zn j) ∣ (h j).1.b ((Uz δ).at _ α) x
structure CarrierChartLaws (d : (NodeModuleSystem v).X (c.SideAuxiliaryType (P v) t.a)) : Prop where
  box : ∀ F, F = t.pt (fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) → ip d F ≤ 0 →
    d ⊞₂ F = cn (NodeModuleSystem v) t.a (nz v (fun _ => 2 * k) (c.sg fun _ => (Uz δ).at _) 0) ⊞₂ F
  pos : ∀ {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), (∀ᶠ j in c.UU, JetTheory.Loc (Y j) ∧ JetTheory.H (Y j) ≤ C * c.lg j) → 0 ≤ ip d (t.pt Y)
  kk : ∀ h, IsIdentityModOnWeightZero N' h → o₂ (NodeModuleSystem v) t.a (ι := FrameProductIndex v) (κ := FrameProductIndex v) (fun j => c.pm (v j).k (h j).1 ⊗ₖ (1 : Matrix ((P v).ι j) ((P v).ι j) (v j).k)) d = d
def LiftsAndTestPointProducts : Prop := (∀ i, St (NodeModuleSystem v) (ρq v) t.a (fun _ => {1}) (t.V i) ∧ St (NodeModuleSystem v) (ρq v) t.a (fun _ => {1}) (t.L N i)) ∧
  ∀ {Γ : ℕ → Type} (Y : ∀ j, NameSampleSpace → Γ j) (C : ℝ), c.Fr N.I Y → (∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C * c.lg j) → (∀ H, par e Y ∈ c.BoundedElements₂ H _) ∧ t.lf (par e Y) = t.pt Y ∧
    0 ≤ ip (tb v t.a (nab v κ.D) (wid (NodeModuleSystem v) t.a (XX v (rw 0) t.a true))) (t.pt Y) ∧ ∀ i, 0 ≤ ip (t.V i) (t.pt Y) ∧ 0 ≤ ip (t.L N i) (t.pt Y)
def RowAtomsProperty : Prop := ∀ X : ℕ → _, (X = fun i => sw v t.a i (wid (NodeModuleSystem v) t.a (XX v (rw 0) t.a false))) →
  cn (NodeModuleSystem v) t.a (nz v (fun _ => 2 * k) (c.sg fun _ => (Uz δ).at _) 0) ⊞₂ tb v t.a (nab v κ.D) (wid (NodeModuleSystem v) t.a (XX v (rw 0) t.a true)) = wid (NodeModuleSystem v) t.a (XX v (rw 0) t.a false) ∧
  tb v t.a (nab v κ.D) (wid (NodeModuleSystem v) t.a (XX v (rw 0) t.a false)) = wid (NodeModuleSystem v) t.a (XX v (rw 0) t.a false) ∧ HadamardCones.Flat (Set.range X) ∧ ∀ i i', i ≠ i' → ip (X i) (X i') = 0
def Key (y : c.K.S.X (c.O e)) : Prop := (∀ z ∈ t.co N, ip z (t.lf (FZ' e N')) ≤ 0) → ∃ w, (∀ B, IsClosedConvex B → (∀ i, t.V i ⊞₂ t.L N i ∈ B) → w ∈ B) ∧
  nrm w ≤ nrm y ∧ nrm y ^ 2 ≤ ip w (t.lf (wid c.S e y) ⊞₂ t.lf (FZ' e N'))
variable (N' e)
def AtQ (p : ∀ {v} {κ : ThinCarrierChartShear (c := c) N' v}, κ.ThinCarrierOverSide e → Prop) : Prop := ∀ᶠ v in c.most, Deg v → ∀ (κ : ThinCarrierChartShear N' v) (t : κ.ThinCarrierOverSide e), p t
variable {e}
def IsLowInTestPointCone (u : X₁ e) : Prop := u ∈ Pt.Lw e (c.Q₀ ^ 2 * c.τ ^ 4) _ ∧ ∀ᶠ v in c.most, Deg v → ∃ (κ : ThinCarrierChartShear N' v) (t : κ.ThinCarrierOverSide e), t.lf u ∈ t.co N
structure Nst (S : Sp₀ c) (y : c.K.S.X (c.O e)) (u : X₁ e) : Prop where
  pw : IsPowerInCellRange (c := c) N' ∧ IsG (dw k false) N.G e y
  cn : ∀ I, IsClosed (S.Fix N true I 1 e) ∧ IsClosedUnderAddSmul (S.Fix N true I 1 e) ∧ u ∈ S.Fix N true I 1 e ∧ ∀ z ∈ S.Fix N true I 1 e, ip z (FZ' e N') ≤ 0
  eq : nrm u = nrm y ∧ ip u (FZ' e N') = 0 ∧ u ⊞₂ FZ' e N' = wid c.S e y ⊞₂ FZ' e N'
def Lft (u : X₁ e) : Prop := (∀ h : ∀ j, (c.AffineMapsAtLevel j)ˣ, o₂ c.S e (ι := c.Fx.mul (one c.b)) (κ := c.Fx.mul (one c.b))
    (fun j => mx K fun x => ((c.eF j).symm (h j * c.eF j x.1), x.2)) (c.S.ren (fun j => c.π j (h j)) u) = u) ∧
  ∀ (I : ℕ) (r : ℕ → Ren), c.KeepsNames N.I r → (∀ᶠ j in c.UU, (∀ α : c.σU, c.LetterResidueMap j ((Uz δ).at _ α) ∘ (r j).1 = c.LetterResidueMap j ((Uz δ).at _ α)) ∧
    ∀ s : c.Co j, I ≤ s.2 → c.ξ j s ∘ (r j).1 = c.ξ j s) → c.S.ren r (unt e u) = unt e u
def Nm' (N' : ℕ → ℕ) : Prop := ∀ᶠ j in c.UU, N' j ∣ c.μ () j ∧ N' j * c.τ j ≤ c.μ () j ∧ c.μ () j ≤ N' j * c.τ j ^ 2
end Cx
open Cx
def TieOverFieldFirstPart : Prop := AllS fun {_ n _ _ _ _ _ _ k δ _ _ _ _} c N e => ∀ C m y, IsG (dw k false) N.G e y → Map (c := c) C → 2 * k * (8 * δ + 8) ≤ c.lam → (∀ᶠ j in c.UU, c.Q₀ j ^ 3 ≤ m j ∧ m j ^ 5 ≤ c.Q j) →
  SizeConditions (c := c) c.Q₀ (c.Q₀ * c.τ) (c.Q₀ * c.κ ^ 2) (c.Q₀ ^ 2 * c.τ ^ 4) ∧ Nonempty (Mov e (c.Q₀ ^ 2 * c.τ ^ 4)) ∧ ∃ N' e', Nm' (c := c) N' ∧ IsPowerInCellRange (c := c) N' ∧ Sid e' m ∧
    (∃ y', IsG (dw k false) N.G e' y') ∧ wid c.S e y ∈ c.BoundedElements₂ (c.Q₀ ^ 2 * c.τ ^ 4) _ ∧ (∀ Y, (Y = fun j ω α => letterCount₂ (c := c) N' (Uz δ) j α ω) →
      c.Fr N.I Y ∧ ∃ C' : ℝ, ∀ᶠ j in c.UU, JetTheory.H (Y j) ≤ C' * c.lg j) ∧ c.cov.Good e ∧ c.cov.Good e' ∧ (∀ u ∈ Pt.Lw e (c.Q₀ ^ 2 * c.τ ^ 4) (c.Fx.mul (one c.b)), ∃ u' : X₁ e', Up u u' ∧ Fam e' u' ∧ ∀ m' h H, SizeConditions (c := c) m m' h H → u' ∈ c.BoundedElements₂ H _) ∧
    ∀ v, c.WindowInRange v → ∃ κ : ThinCarrierChartShear N' v, (∀ s : c.NodeClassWithJet, s.Thn v κ.x (qK v * c.Q₀) 0 ∧ s.Thn v κ.x (qK v * m) √(C * (δ + 1))) ∧
      ∀ a₀ ∈ [e, e'], ∃ (a q : _) (x : c.S.X (c.SideAuxiliaryType (P v) a)), IsPowerMultipleOfSide v a a₀ q ∧ Up κ.x x
def TieOverFieldSecondPart : Prop := AllS fun c _ e => ∀ N', AtQ (c := c) N' e fun {v κ} t => CarrierChartLaws t (dq v t.a κ.T t.x)
def TieOverFieldThirdPart : Prop := AllS fun {_ _ _ _ _ _ _ _ k _ _ _ _ _} c N e => ∀ N' y, IsG (dw k false) N.G e y → AtQ (c := c) N' e fun {v κ} t => CarrierChartLaws t (dq v t.a κ.T t.x) → LiftsAndTestPointProducts t N
def TieOverFieldFourthPart : Prop := AllS fun c _ e => ∀ N', AtQ (c := c) N' e fun t => RowAtomsProperty t
def TieOverFieldKeyStatement : Prop := AllS fun {_ _ _ _ _ _ _ _ k _ _ _ _ _} c N e => ∀ N' y, IsG (dw k false) N.G e y →
  Nm' (c := c) N' → AtQ (c := c) N' e fun {v κ} t => CarrierChartLaws t (dq v t.a κ.T t.x) → LiftsAndTestPointProducts t N → RowAtomsProperty t → Key t N y
def TieOverFieldUpwardStatement : Prop := AllS fun c N e => ∀ N' e' (u : X₁ e) (u' : X₁ e'), Up u u' → AtQ (c := c) N' e fun {_ κ} t => LiftsAndTestPointProducts t N → ∀ t' : κ.ThinCarrierOverSide e',
  ∃ φ, Iso φ ∧ φ (t.lf u) = t'.lf u' ∧ ∀ i, φ (t.V i) = t'.V i ∧ φ (t.L N i) = t'.L N i ∧
    St (NodeModuleSystem _) (ρq _) t'.a (fun _ => {1}) (t'.V i) ∧ St (NodeModuleSystem _) (ρq _) t'.a (fun _ => {1}) (t'.L N i)
def TieOverFieldSymmetryStatement : Prop := AllS fun {_ _ _ _ K _ _ _ k _ _ _ _ _} c N e => ∀ N' y (u : X₁ e), IsG (dw k false) N.G e y →
  (AtQ (c := c) N' e fun {v κ} t => CarrierChartLaws t (dq v t.a κ.T t.x)) → IsLowInTestPointCone N' N u → Spl c.S e u ∧
    (∀ h, IsIdentityModOnWeightZero N' h → o₂ c.S e (ι := c.Fx.mul (one c.b)) (κ := c.Fx.mul (one c.b)) (fun j => c.pm K (h j).1 ⊗ₖ (1 : Matrix Unit Unit K)) u = u) ∧
    (∀ r, c.KeepsNames N.I r → c.KeepsNames (Base (c := c)) r → c.S.ren r u = u) ∧
    ∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → c.S.ren (N.add R) u = u
def TieOverFieldPositivityStatement : Prop := AllS fun {_ _ _ _ _ _ _ _ k _ _ _ _ _} c N e => ∀ N' S y (u : X₁ e), Nst N' N S y u → (∀ r, c.KeepsNames N.I r → c.KeepsNames (Base (c := c)) r → c.S.ren r u = u) →
  ∀ (σ : Type) [Fintype σ] (N'' : c.PartialDegreeName c.V σ) d y', c.DisjointNames N''.I N.I → c.DisjointNames N''.I (Base (c := c)) → HullContext.DepthCondition k d → IsG (dp false d) N''.G e y' → 0 ≤ ip u (wid c.S e y') ∧
    ∀ t : NameMap₂ c.V _ σ, (∀ x, d x = 2 * k) → c.toRc.Lo N.K (t.ap N''.G) → c.S.ren (N.add (t.ap N''.G)) (u ⊞₂ wid c.S e y') = u ⊞₂ wid c.S e y'
def TieOverFieldLiftStatement : Prop := AllS fun c N e => ∀ N' S y (u : X₁ e) H, Nst N' N S y u → u ∈ c.BoundedElements₂ H _ → Spl c.S e u → Lft N u
def TieOverFieldSourceStatement : Prop := AllS fun {_ _ _ _ K _ _ _ _ _ _ _ _ _} c N e => ∀ N' (u : X₁ e), Nm' (c := c) N' → Fam e u → Spl c.S e u → Lft N u →
  (∀ h, IsIdentityModOnWeightZero N' h → o₂ c.S e (ι := c.Fx.mul (one c.b)) (κ := c.Fx.mul (one c.b)) (fun j => c.pm K (h j).1 ⊗ₖ (1 : Matrix Unit Unit K)) u = u) →
  (∀ R, c.Fr N.I R → c.AlmostEverywhereEqual R 0 → c.S.ren (N.add R) u = u) →
  ∀ (s : c.NodeClassWithJet) W m m' h (r : s.JetGridPresentation W m m' h) η i μ, (∀ᶠ j in c.UU, μ j * c.μ' j ∣ N' j) → (∀ x, r.ShiftMovesValuesAtMost N (true, x, 1) u η) → r.ShiftMovesValuesAtMost N (false, i, μ) u (2 * η)

end TranscendenceDegreeOne.E
