import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.LettersMovesCarriers
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Parts.Part11
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Analysis.Carriers.ClosedConvexHull

open Filter Topology Matrix Fintype
open scoped NNReal Kronecker
noncomputable section
namespace TranscendenceDegreeOne.E.Ca
open AbcFoundations HCone HeightLimitLattices PeriodBoundConeSystems HadamardCones
open JetTheory (NameSampleSpace Ren coord variableMap₂ Loc Indep FunOf pair finsetBoxSum)
open JetModuleSystems MumfordTateTateForms.LG Classical Cx
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} [NumberField K] {A : Arith} {l k δ : ℕ} {Ax : Type}
  [Fintype Ax] [DecidableEq Ax] {c : Cx A Φ K l k δ Ax}
variable (v : Win c.F)
abbrev CarrierSpace (e : BoxSides c.b c.V) := c.S.X (c.SideAuxiliaryType (P v) e)
abbrev Tm (e : BoxSides c.b c.V) (h : c.IntegralMapPair) : CarrierSpace v e → CarrierSpace v e := o₂ c.S e (both v K h)
def CarriesTo (h : c.IntegralMapPair) (w w' : c.S.X (P v)) : Prop := c.S.op (both v K h) (ind c.S w) = ind c.S w'
def Id' {R C : Type} [CommRing R] (x : Finset ℕ) {j : ℕ} (h : Aff (c.LevelRowIndex j) C R) : Prop :=
  ∀ r, ∀ i ∈ x, h.a (r, Fin.ofNat _ i) = Pi.single (r, Fin.ofNat _ i) 1 ∧ h.b (r, Fin.ofNat _ i) = 0
def DependsOnlyOnCopies (x : Finset ℕ) (w : c.S.X (P v)) : Prop := (∀ h : ∀ j, (c.AffineMapsAtLevel j)ˣ, (∀ᶠ j in c.UU, Id' x (h j).1) → c.S.ren (fun j => c.π j (h j)⁻¹) w = w) ∧
  ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (h : ∀ j, c.LevelAffineMap j (o.𝔞 j)), IsQuasiIsomorphism₂ (o.on (M := P v) fun j => tq v j (h j)) → (∀ᶠ j in c.UU, Id' x (h j)) →
    c.S.op (o.on (M := P v) fun j => tq v j (h j)) (c.S.cp 1 w) = c.S.cp 1 w
def IsFixedByMove₂ (e : BoxSides c.b c.V) (m : SignedMove) (D : ℕ → ℕ) (y : CarrierSpace v e) : Prop := ∀ f ∈ Hat v e m D, f y = y
structure More : Prop where
  side : ∀ s : ℕ → ℕ, (∀ᶠ j in c.UU, 0 < s j ∧ s j ≤ c.Q j ^ (2 * k)) → ∃ e : BoxSides c.b c.V, Side e (Sum.elim (fun _ => s) 1)
  cone : ∀ e s, Thin v e s → IsClosedUnderAddSmul {y : CarrierSpace v e | Fam e y} ∧ IsClosed {y : CarrierSpace v e | Fam e y}
  lift : ∀ e s e' s', Thin v e s → Thin v e' s' → Le' (c := c) 1 (s ·) (s' ·) → ∃ U : CarrierSpace v e → CarrierSpace v e', Iso U ∧
    (∀ y, Fam e y → Fam e' (U y) ∧ ∀ y', Up y y' ↔ y' = U y) ∧ ∀ h y, IntegralMapPairCondition h → U (Tm v e h y) = Tm v e' h (U y)
  trans : ∀ e s e' s' e'' s'' (y : CarrierSpace v e) (y' : CarrierSpace v e') (y'' : CarrierSpace v e''), Thin v e s → Thin v e' s' → Thin v e'' s'' →
    Le' (c := c) 1 (s ·) (s' ·) → Le' (c := c) 1 (s' ·) (s'' ·) → Up y y' → Up y' y'' → Up y y''
  mul : ∀ e h h', IntegralMapPairCondition h → IntegralMapPairCondition h' → (∀ y, Tm v e (h * h') y = Tm v e h' (Tm v e h y)) ∧ ∀ h'', (∀ᶠ j in c.UU, ∀ t, h t j = h'' t j) → Tm v e h = Tm v e h''
  cen : ∀ e s M (α : At (c := c) s M) h y w w', Thin v e s → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → Cen h → Fam e y → CarriesTo v h w w' →
    dist (α.see (Tm v e h y)) (α.pl w') = dist (α.see y) (α.pl w)
  conj : ∀ e s (m m' : SignedMove) D h y, Thin v e s → m.IsAdmissibleMove δ → m'.IsAdmissibleMove δ → Le' (c := c) 0 (c.wt (Rc.pw v 1) ·) (D ·) → Le' (c := c) 4 (D ·) (s ·) → Cen h → Fam e y →
    (∀ᶠ j in c.UU, ∀ B μ t, m.nil B μ * h t j = h t j * m'.nil B μ) → IsFixedByMove₂ v e m D y → IsFixedByMove₂ v e m' D (Tm v e h y)
  to1 : ∀ h w, IntegralMapPairCondition h → CarriesTo v h w (c.S.op (ι := P v) (κ := P v) (fun j => tq v j (.lin ((h false j).map (↑))))
    (c.S.ren (fun j => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (.lin ((h true j).map (↑))))⁻¹) w))
  pm : ∀ (h : ∀ j, c.AffineMapsAtLevel j) (w : c.S.X (P v)), o₁ c.S (ι := c.Fx) (κ := c.Fx) (P v) (fun j => c.pm K (h j)) (ind c.S w) =
    ind c.S (c.S.ren (fun j => c.π j (PeriodBoundGradedLattices.unitOrOne₂ (h j))⁻¹) w)
  unit : ∀ (o : c.CommutativeCoefficients₂ fun _ => K) (h : ∀ j, c.LevelAffineMap j (o.𝔞 j)), (∀ᶠ j in c.UU, IsUnit (h j)) → IsQuasiIsomorphism₂ (o.on (M := P v) fun j => tq v j (h j))
  one : ∃ (o : c.CommutativeCoefficients₂ fun _ => K) (f : ∀ j, K ≃+* o.𝔞 j), ∀ (h : ∀ j, c.LevelAffineMap j K) w, (∀ᶠ j in c.UU, IsUnit (h j)) → IsQuasiIsomorphism₂ (ι := P v) (κ := P v) (fun j => tq v j (h j)) ∧
    c.S.op (o.on (M := P v) fun j => tq v j (Aff.map (f j).toRingHom (h j))) (c.S.cp 1 w) = c.S.cp 1 (c.S.op (ι := P v) (κ := P v) (fun j => tq v j (h j)) w)
  ind : Iso (ind (M := P v) c.S) ∧ ∀ w ∈ K₁ v, ind c.S w ∈ c.BoundedElements₂ (fun j => c.wt (Rc.pw v 1) j * c.τ j ^ 2) _
  fix : ∀ e D (u : Und v e D) (T : Type) [Fintype T] (m : T → SignedMove) (μ : T → ℕ → Fin (g + g) → ℤ) y, (∀ t, (m t).IsAdmissibleMove δ ∧ IsFixedByMove₂ v e (m t) D y ∧
    (∀ i, Le' (c := c) 5 (|μ t · i|) (D ·)) ∧ ∀ t', ∀ x ∈ m t, ∀ x' ∈ m t', x.2.2 ≠ x'.2.1) → Le' (c := c) 0 (D ·) (c.Q · ^ c.lam) → Fam e y →
    IntegralMapPairCondition (c := c) (fun _ j => 1 + ∑ t, (m t).nil Φ.E (μ t j)) ∧ u.act (fun _ j => 1 + ∑ t, (m t).nil Φ.E (μ t j)) (u.f y) = u.f y
def Ort : Prop := ∀ e s M e' s' M' x x', ∀ w ∈ K₁ v, ∀ w' ∈ K₁ v, ∀ (y₀ : CarrierSpace v e) (y y' : CarrierSpace v e'), Thin v e s → Thin v e' s' → Le' (c := c) 1 (s ·) (s' ·) →
  Le' (c := c) 8 (s ·) (M ·) → Le' (c := c) 8 (s' ·) (M' ·) → Le' (c := c) 0 (M ·) (c.Q · ^ c.lam) → Le' (c := c) 0 (M' ·) (c.Q · ^ c.lam) →
  Car s M w y₀ → Up y₀ y → Car s' M' w' y' → DependsOnlyOnCopies v x w → DependsOnlyOnCopies v x' w' → Disjoint x x' → ip y y' = ip w w'
def CarrierOrthogonalityProperty : Prop := All fun c => ∀ v, c.WindowInRange v → More (c := c) v
def CarrierOrthogonality : Prop := All fun c => ∀ v, c.WindowInRange v → Ort (c := c) v

end TranscendenceDegreeOne.E.Ca
