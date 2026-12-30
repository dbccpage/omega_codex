import Gln.AnabelianGeometry.ProPGrothendieckConjecture.TwistSteps

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
section
variable (p : ℕ) [Fact p.Prime] (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
variable (K : Type) [Field K] [Algebra K k] [Algebra.IsAlgebraic K k]
def StabilityUnderConstantExtension : Prop := IsOddProPSurfaceGroup p a b → ∀ (ι : k →+* Qb p) (T T' : BranchedGaloisCover k Q) (U U' : BranchedGaloisCover (Qb p) Q) J J' R,
  FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c))) → T.Ext ι U J → T'.Ext ι U' J' →
  (T.SmallAutomorphismsLiftToTowers p T' K R → U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] R) ∧ (T.Mvd p a b ι → U.Mvd p a b (RingHom.id _))
def DescentToCountableConstants : Prop := IsOddProPSurfaceGroup p a b → ∀ (T T' : BranchedGaloisCover k Q) R, T.SmallAutomorphismsLiftToTowers p T' K R → ∃ (K0 k0 : Type) (_ : Field K0) (_ : Field k0) (_ : CharZero k0)
  (_ : IsAlgClosed k0) (_ : Algebra K0 k0) (_ : Algebra.IsAlgebraic K0 k0) (_ : Countable K0) (_ : K0 →+* K) (ι : k0 →+* k)
  (T0 T0' : BranchedGaloisCover k0 Q) (J : T0.KK →+* T.KK) (J' : T0'.KK →+* T'.KK), T0.Ext ι T J ∧ T0'.Ext ι T' J' ∧ T0.SmallAutomorphismsLiftToTowers p T0' K0 R
def ConstantsEmbedInPadicClosure : Prop := IsSubPadic p K → Nonempty (k →+* Qb p) ∧ (Countable K →
  ∃ ι : k →+* Qb p, FiniteDimensional ℚ_[p] (adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap K k c))))
def SubPadicSurfaceTowerHasSolution : Prop := IsOddProPSurfaceGroup p a b → IsSubPadic p K → ∀ T : BranchedGaloisCover k Q, T.SmallAutomorphismsLiftToTowers p T K (fun u κ => ActsOnSecondHomologyBy p a b κ u) → ∃ K1, T.Sol g K1
def SurfaceTowerTheorem : Prop := IsOddProPSurfaceGroup p a b → IsSubPadic p K → ∀ T T' : BranchedGaloisCover k Q, T'.IsFreeOnPlacesWithGenus g → T.SmallAutomorphismsLiftToTowers p T' K (Tr p) → ∃ θ, T'.Mor T θ
end
section
variable {K Ω Q : Type} [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] (L : IntermediateField K Ω) [Group Q] [TopologicalSpace Q]
abbrev tp {g : ℕ} (a : Fin g → Q) : Fin g → (⊤ : Subgroup Q) := fun i => ⟨a i, trivial⟩
def Rep [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)] (h : Ge L →* Q) (T : BranchedGaloisCover (algebraicClosure K Ω) Q)
    (e : T.KK →ₐ[algebraicClosure K Ω] Ω) : Prop := (∀ x, x ∈ Set.range e ↔ ∀ s ∈ h.ker, s.1 x = x) ∧ ∀ s z, e (T.af (h s) z) = s.1 (e z)
end
def SurfaceQuotientIsProfinite : Prop := ForallSurfaceQuotients fun p _ _ _ Q _ _ _ _ _ _ _ a b _ => CompactSpace Q ∧ TotallyDisconnectedSpace Q ∧ IsOddProPSurfaceGroup p (tp a) (tp b)
def SurfaceQuotientTowerComparison : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ _ a b h => ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
  (∃ T e, Rep L h T e) ∧ (∀ σ : algebraicClosure K Ω ≃ₐ[K] algebraicClosure K Ω, ∃ s : Ω ≃ₐ[L] Ω, ∀ c : algebraicClosure K Ω, s (c : Ω) = (σ c : Ω)) ∧ ∀ T e, Rep L h T e →
    ∀ s : Ω ≃ₐ[L] Ω, ∃ σ τ κ, T.LiesOverWithActionFixing σ τ κ ∅ ∧ (∀ z, e (τ z) = s (e z)) ∧ ∀ u, ActsOnSecondHomologyBy₂ L p a b h s u ↔ ActsOnSecondHomologyBy p (tp a) (tp b) κ u
def GenusOverAlgebraicClosure : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ g _ _ h => ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (T.IsFreeOnPlacesWithGenus g ↔ h.ker = MaxProPUnramifiedKernel L ∅ p)
def SurfaceQuotientCurveDescent : Prop := ForallSurfaceQuotients fun p _ K Ω _ _ _ _ L _ _ g _ _ h => ∀ [CharZero (algebraicClosure K Ω)] [IsAlgClosed (algebraicClosure K Ω)],
  Nonempty (algebraicClosure K Ω →+* Qb p) → ∀ T e, Rep L h T e → (IsGroupOfUniqueCompleteCurve L p h ↔ ∃ K1, T.Sol g K1)
end ProPGrothendieck
