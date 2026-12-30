import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.Statements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HomologyCharacter.SecondHomologyWeight.AutomorphismActionOnForm

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy)
variable (p : ℕ) [Fact p.Prime] {k k' Q : Type} [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {g : ℕ} (a b : Fin g → (⊤ : Subgroup Q))
omit [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] in
theorem tower_stable_self_of_stable {K : Type} [Field K] [Algebra K k] {T T' : BranchedGaloisCover k Q} {R : ℤ_[p]ˣ → MulAut Q → Prop} (h : T.SmallAutomorphismsLiftToTowers p T' K R) :
    T.SmallAutomorphismsLiftToTowers p T K (Tr p) := by
  classical
  intro B B'
  obtain ⟨c, hc⟩ := h (B ∪ B') ∅
  refine ⟨c, fun σ hσ => ?_⟩
  obtain ⟨τ, -, κ, ⟨h1, h2, h4⟩, -, -⟩ := hc σ hσ
  exact ⟨τ, τ, κ, ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_left _ hz)⟩,
    ⟨h1, h2, fun z hz => h4 z (Finset.mem_union_right _ hz)⟩, trivial⟩

theorem mvd_of_st_actsOnSecondHomology (hi : PadicInertiaDescription p) (hs : IsOddProPSurfaceGroup p a b) {U U' : BranchedGaloisCover (Qb p) Q} (h : U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] (fun u κ => ActsOnSecondHomologyBy p a b κ u)) :
    U.Mvd p a b (RingHom.id _) := by
  intro B
  obtain ⟨c, hc⟩ := h B ∅
  obtain ⟨σ, hσ, hx, hne⟩ := hi.2 c
  obtain ⟨τ, -, κ, h1, -, h3⟩ := hc σ hx
  refine ⟨σ, σ, τ, κ, hσ, fun _ => rfl, h1, fun h4 => hne ?_⟩
  exact Units.ext (CharacterOnH2FromWeights.SecondHomologyWeight.wt_by_uniq p hs.2.2 h3 h4)

theorem subPadic_of_ringHom {K0 K : Type} [Field K0] [Field K] (j : K0 →+* K) (h : IsSubPadic p K) : IsSubPadic p K0 := by
  obtain ⟨F, i1, i2, h1, ⟨f⟩⟩ := h
  exact ⟨F, i1, i2, h1, ⟨f.comp j⟩⟩

theorem exists_countable_constants_descent_to_padic (F : InF) (H : ConstantDescentStatements) (hs : IsOddProPSurfaceGroup p a b) {K : Type} [Field K] [Algebra K k] [Algebra.IsAlgebraic K k] (hK : IsSubPadic p K)
    {T T' : BranchedGaloisCover k Q} {R : ℤ_[p]ˣ → MulAut Q → Prop} (h : T.SmallAutomorphismsLiftToTowers p T' K R) :
    ∃ (k0 : Type) (_ : Field k0) (_ : CharZero k0) (_ : IsAlgClosed k0) (ι : k0 →+* k) (ι0 : k0 →+* Qb p) (T0 T0' : BranchedGaloisCover k0 Q)
      (U U' : BranchedGaloisCover (Qb p) Q) (J : T0.KK →+* T.KK) (J' : T0'.KK →+* T'.KK) (I : T0.KK →+* U.KK) (I' : T0'.KK →+* U'.KK),
      T0.Ext ι T J ∧ T0'.Ext ι T' J' ∧ T0.Ext ι0 U I ∧ T0'.Ext ι0 U' I' ∧ U.SmallAutomorphismsLiftToTowers p U' ℚ_[p] R := by
  obtain ⟨K0, k0, _, _, _, _, _, _, hc, j, ι, T0, T0', J, J', e, e', h0⟩ := H.descent_to_countable_constants p k Q a b K hs T T' R h
  obtain ⟨ι0, hf⟩ := (H.emb p k0 K0 (subPadic_of_ringHom p j hK)).2 hc
  obtain ⟨U, I, f⟩ := F.bcx k0 (Qb p) Q ι0 T0
  obtain ⟨U', I', f'⟩ := F.bcx k0 (Qb p) Q ι0 T0'
  exact ⟨k0, _, _, _, ι, ι0, T0, T0', U, U', J, J', I, I', e, e', f, f',
    (H.bst p k0 Q a b K0 hs ι0 T0 T0' U U' I I' R hf f f').1 h0⟩

theorem all_subPadic_tower_solution_of_descent (F : InF) (Z : PadicConstantsStatements) (H : ConstantDescentStatements) : aTS := by
  intro p _ k _ _ _ Q _ _ _ _ _ _ g a b K _ _ _ hs hK T h
  obtain ⟨k0, _, _, _, ι, ι0, T0, -, U, U', J, -, I, -, e, -, f, -, hU⟩ := exists_countable_constants_descent_to_padic p a b F H hs hK h
  obtain ⟨K1, h1⟩ := Z.loc p Q a b hs U (tower_stable_self_of_stable p hU) (mvd_of_st_actsOnSecondHomology p a b (Z.ine p) hs hU)
  obtain ⟨K2, h2⟩ := F.dn k0 (Qb p) Q ι0 T0 U I g f
    ⟨K1, h1, fun K3 h3 => Z.unq p (Qb p) Q a b hs ⟨RingHom.id _⟩ U K3 K1 h3 h1⟩
  exact ⟨_, F.up k0 k Q ι T0 T J g K2 e h2⟩
end ProPGrothendieck
