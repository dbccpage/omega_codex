import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.MovingPointInvolution
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.RamifiedTowerDefs

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine.G
open IntermediateField Multiplicative ProPGrothendieck.CuspidalExtension ProPGrothendieck.SurfaceActionWeightCriterion AbsoluteGrothendieck.ResiduesAndForms.C.Res
open ProPGrothendieck.MeasureValuedCocycles (Pf)
section
variable {p : ℕ} [Fact p.Prime] {k Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (S : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (T : BranchedGaloisCover k Q) (x : k) (u : T.KK) (P : Fin 4 → Place k T.KK)
def IsTowerOverFourPuncturedLine : Prop := x ≠ 0 ∧ x ≠ 1 ∧ Transcendental k u ∧ k⟮u⟯ = fx k T.af ⊤ ∧ MarkedSurfaceGroups.IsRamifiedOnlyAtMarks T (fun i => S.c i (ofAdd 1)) P ∧ ∀ i, (P i).1.valuation (cu u (algebraMap k _ x) i) < 1
def IsIntegralAwayFromCuspsAndP (p : ℕ) (O : ValuationSubring k) : Prop := O.valuation (p * x * (1 - x)) = 1 ∧ x ∈ O
end
def ForallFourPlaceTowers (R : ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (_ : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (T : BranchedGaloisCover k Q) (_ : k) (_ : T.KK), (Fin 4 → Place k T.KK) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Pf Q] S (T : BranchedGaloisCover k Q) x u P, p ≠ 2 → Nonempty (k →+* PadicAlgCl p) → IsTowerOverFourPuncturedLine S T x u P → R p k Q S T x u P
def FourPuncturedTowerExistence : Prop := ∀ (q : ℕ) [Fact q.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (x : k), q ≠ 2 → Nonempty (k →+* PadicAlgCl q) → x ≠ 0 → x ≠ 1 →
  ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (S : CuspidalExtension.ProPSurfaceGroup q 0 4 Q) (T : BranchedGaloisCover k Q) (u : _) (P : _), IsTowerOverFourPuncturedLine S T x u P
def CoordinateRootsInTower₂ : Prop := ForallFourPlaceTowers fun p _ k _ _ _ _ _ _ _ S T x u _ => ∀ m, ∃ (ζ : k) (y : Fin 4 → T.KK), IsPrimitiveRoot ζ (p ^ m) ∧ ∀ i ≠ 2, y i ^ p ^ m = cu u (algebraMap k _ x) i ∧ ∀ l ≠ 2,
  T.af (S.c l (ofAdd 1)) (y i) = if l = i then ζ • y i else y i
def G0 : Prop := ForallFourPlaceTowers fun p _ _ _ _ _ _ _ _ _ _ T x u _ => ∀ O, IsIntegralAwayFromCuspsAndP x p O → (∃ R, LiesOverGaussPoint O u R) ∧ ∀ R d, LiesOverGaussPoint O u R → PreservesValuationSubring₃ (T.af d) R ∧ ((∀ z ∈ R, R.valuation (T.af d z - z) < 1) → d = 1)
def LF : Prop := ForallFourPlaceTowers fun p _ k _ _ _ _ _ _ _ S T x u P => (∀ σ : k ≃+* k, σ x = x → (∃ τ κ, T.LiesOverWithActionFixing σ τ κ {u} ∧ PreservesValuationSubring₃ τ (P 3).1) ∧ ∀ τ κ i, T.LiesOverWithActionFixing σ τ κ {u} →
  ∃ w, κ (S.c i (ofAdd 1)) = w * S.c i (ofAdd (cyclotomicCharacter k p σ : ℤ_[p]ˣ)) * w⁻¹ ∧ (PreservesValuationSubring₃ τ (P i).1 → w = 1)) ∧
  ∃ τ κ, T.LiesOverWithActionFixing id τ κ ∅ ∧ τ u = algebraMap k _ x / u ∧ ∀ i, IsConj (S.c (i + 2) (ofAdd 1)) (κ (S.c i (ofAdd 1)))
def InertiaLiftsToCentraliser : Prop := ForallFourPlaceTowers fun p _ k _ _ _ _ _ _ _ _ T x u _ => ∀ O (s : k ≃+* k), IsIntegralAwayFromCuspsAndP x p O → s x = x → (∀ a, s a ∈ O ↔ a ∈ O) → (∀ a ∈ O, O.valuation (s a - a) < 1) → ∃ τ, T.LiesOverWithActionFixing s τ 1 {u}
def TowerReduces : Prop := ForallFourPlaceTowers fun p _ k Q _ _ _ _ _ _ S T x u _ => ∀ (k₀ : Type) [Field k₀] [CharZero k₀] [IsAlgClosed k₀] O (π : k → k₀), Nonempty (k₀ →+* PadicAlgCl p) → NodalCurveReduction.IsResidueMap₂ O π → IsIntegralAwayFromCuspsAndP x p O →
  ∃ (R : _) (T₀ : BranchedGaloisCover k₀ Q) (r : T.KK → T₀.KK) (P₀ : _), (∀ R', LiesOverGaussPoint O u R' ↔ R' = R) ∧ NodalCurveReduction.IsResidueMap₂ R r ∧ (∀ a ∈ O, r (algebraMap k _ a) = algebraMap k₀ _ (π a)) ∧ IsTowerOverFourPuncturedLine S T₀ (π x) (r u) P₀ ∧ ∀ d, ∀ z ∈ R, r (T.af d z) = T₀.af d (r z)
def TowerOverMoreConstants : Prop := ForallFourPlaceTowers fun p _ k Q _ _ _ _ _ _ S T x u _ => ∀ (ι : k →+* PadicAlgCl p) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (v y : F), y = algebraMap _ F (ι x) → Cv (PadicAlgCl p)⟮v⟯ ∅ →
  ∃ (ε : T.KK →+* F) (h : Ge (PadicAlgCl p)⟮v⟯ →* Q), ε u = v ∧ (∀ a, ε (algebraMap k _ a) = algebraMap _ F (ι a)) ∧ (∀ s z, ε (T.af (h s) z) = s.1 (ε z)) ∧ Continuous h ∧ Function.Surjective h ∧
    h.ker = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : (PadicAlgCl p)⟮v⟯, z.1 = cu v y i ∧ W.valuation z < 1} p ∧
    (∀ i W, IsPlaceTrivialOnConstants (PadicAlgCl p) W → W.valuation (cu v y i) < 1 → ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * S.c i a * q⁻¹) ∧
    ∀ (a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (PadicAlgCl p) F) (σ : k ≃+* k), (∀ c, a.1.2 (ι c) = ι (σ c)) → σ x = x → a.1.1 v = v ∨ a.1.1 v = y / v → ∃ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ ∀ z, ε (τ z) = a.1.1 (ε z)
def ForallTranscendentalFourPlaceTowers (R : ∀ (p : ℕ) [Fact p.Prime] (Ω Q : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] (_ : CuspidalExtension.ProPSurfaceGroup p 0 4 Q) (T : BranchedGaloisCover Ω Q) (_ : Ω) (_ : T.KK), (Fin 4 → Place Ω T.KK) → Prop) : Prop :=
  ForallFourPlaceTowers fun p _ Ω Q _ _ _ _ _ _ S T t u P => Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → R p Ω Q S T t u P
def A1 : Prop := ForallTranscendentalFourPlaceTowers fun p _ _ _ _ _ _ _ _ _ _ T t u _ => (ThricePuncturedProPKernel p t).Normal ∧ ∀ n ∈ ThricePuncturedProPKernel p t, ∃ τ, T.LiesOverWithActionFixing n τ 1 {u}
def DiagonalPointTowerInclusion : Prop := ForallTranscendentalFourPlaceTowers fun p _ Ω Q _ _ _ _ _ _ S T t u P => ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : Pf G) (S₀ : CuspidalExtension.ProPSurfaceGroup p 0 3 G) (φ : Q →ₜ* G) (h : Ge ℚ⟮t⟯ →* G) (ε : fixedField (ThricePuncturedProPKernel p t) →+* T.KK),
  Function.Surjective φ ∧ (φ.toMonoidHom.ker : Set Q) = closure (Subgroup.normalClosure {S.c 3 (ofAdd 1)} : Set Q) ∧ (∀ i a, φ (S.c i.castSucc a) = S₀.c i a) ∧ Continuous h ∧ Function.Surjective h ∧
  h.ker.map (Ge ℚ⟮t⟯).subtype = ThricePuncturedProPKernel p t ∧ (∀ z, (z.1 = t → ε z = u) ∧ (IsAlgebraic ℚ z.1 → ε z = algebraMap Ω _ z.1) ∧ (P 3).1.valuation (ε z - algebraMap Ω _ z.1) < 1 ∧
    ∀ s d (z' : fixedField (ThricePuncturedProPKernel p t)), h s = φ d → z'.1 = s.1 z.1 → ε z' = T.af d (ε z)) ∧ (∀ w, w ∈ ε.range ↔ IsAlgebraic (Subfield.closure {u}) w ∧ ∀ d, φ d = 1 → T.af d w = w) ∧
  ∀ (i : Fin 3) W, IsPlaceTrivialOnConstants ℚ W → W.valuation (cu t 0 i.castSucc) < 1 → ∃ q, h '' {s | ∀ z ∈ W, W.valuation (s.1 z - z) < 1} = Set.range fun a => q * S₀.c i a * q⁻¹
def InertiaLiftsToGaussPoint : Prop := ∀ (p : ℕ) (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (t : Ω) (w : Ideal (NumberField.RingOfIntegers (algebraicClosure ℚ Ω))) (σ : algebraicClosure ℚ Ω ≃ₐ[ℚ] algebraicClosure ℚ Ω),
  Transcendental ℚ t → Algebra.IsAlgebraic ℚ⟮t⟯ Ω → w.IsMaximal → (p : NumberField.RingOfIntegers _) ∉ w → σ ∈ w.inertia _ → ∃ (O : ValuationSubring Ω) (s : Ω ≃ₐ[ℚ⟮t⟯] Ω), IsIntegralAwayFromCuspsAndP t p O ∧ (∀ z, s z.1 = (σ z).1) ∧
    (∀ a, s a ∈ O ↔ a ∈ O) ∧ ∀ a ∈ O, O.valuation (s a - a) < 1
def OfG : Prop := (CoordinateRootsInTower₂ → G0 ∧ LF) ∧ (G0 → LF → InertiaLiftsToCentraliser) ∧ (CoordinateRootsInTower₂ → G0 → TowerReduces) ∧ (LF → InertiaLiftsToCentraliser → A1) ∧ (FourPuncturedTowerExistence → LF → InertiaLiftsToCentraliser → TowerReduces → TowerOverMoreConstants → A1 → DiagonalPointTowerInclusion → InertiaLiftsToGaussPoint → ExistsFunctionFieldModel)
end ProPGrothendieck.FourPuncturedLine.G
