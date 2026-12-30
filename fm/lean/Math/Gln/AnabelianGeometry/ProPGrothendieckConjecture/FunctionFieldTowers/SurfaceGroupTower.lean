import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.Genus
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Part01
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.Converse.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPIsomorphisms.Main

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
open AbsoluteGrothendieck.L0 (Qb)

theorem genus_fixedField_of_range_eq {k Q K M : Type} [Field k] [CharZero k] [IsAlgClosed k] [Group Q] [TopologicalSpace Q] [Field K] [Algebra k K]
    [Field M] [Algebra k M] {af : Q →* RingAut K} (h : ProfiniteSurfaceGroupLocal.Lin k af) (V : Subgroup Q) (j : M →ₐ[k] K)
    (hj : ∀ z : K, (∀ d ∈ V, af d z = z) ↔ ∃ m : M, j m = z) {n : ℕ} (hn : IsFunctionFieldOfGenus k M n) : IsFunctionFieldOfGenus k (fx k af V) n := by
  have hm : ∀ z, z ∈ fx k af V ↔ ∃ m : M, j m = z := fun z => (mem_fixedField_iff_of_linear_action k Q K af h V z).trans (hj z)
  let f1 : M →ₐ[k] fx k af V := j.codRestrict (fx k af V).toSubalgebra fun m => (hm _).2 ⟨m, rfl⟩
  let e : M ≃ₐ[k] fx k af V := AlgEquiv.ofBijective f1 ⟨f1.toRingHom.injective, fun z => by
    obtain ⟨m, hm⟩ := (hm z).1 z.2
    exact ⟨m, Subtype.ext hm⟩⟩
  exact ((genusBasicProperties_holds k M (fx k af V) n hn).1 (RingEquiv.refl k) e.toRingEquiv (fun c => e.commutes c) n).2 rfl

theorem mem_ex (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (g : ℕ) (hg : 2 ≤ g) : ∃ (Q : Type) (_ : Group Q) (_ : TopologicalSpace Q)
    (_ : IsTopologicalGroup Q) (_ : CompactSpace Q) (_ : T2Space Q) (_ : TotallyDisconnectedSpace Q)
    (a b : Fin g → (⊤ : Subgroup Q)) (T : BranchedGaloisCover (L0.Qb p) Q), IsOddProPSurfaceGroup p a b ∧ T.IsFreeOnPlacesWithGenus g := by
  obtain ⟨M, _, i1, i2, _, i3, rfl⟩ := FunctionFieldAdelesRiemannRoch.everyGenusOccurs_holds (Qb p) g
  obtain ⟨⟨ε, hε⟩, ⟨F, _, _, _, _, _, _, π, hπ⟩, -⟩ := CurveSurfaceGroup.curveGroupExists_holds p (Qb p) M (AlgebraicClosure M) ∅
  obtain ⟨hP, a, b, hS⟩ := ClosedSurfaceTowers.Cv.proP_and_exists_surfSys hp π hπ hg
  obtain ⟨⟨ac, ha⟩, hQ⟩ := ProPCurveIsomorphisms.place_stabilisers_holds p M F 0 Fin.elim0 Fin.elim0 ∅ π ε hπ hε
    ⟨fun c => c.elim0, fun V => by simp, fun c => c.elim0⟩
  obtain ⟨k1, k2, k3, -, -, k6⟩ := hQ ac ha
  have : IsScalarTower (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ π) := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply (Qb p) M (AlgebraicClosure M) c)
  have hl : ProfiniteSurfaceGroupLocal.Lin (Qb p) ac := by
    refine ⟨fun d c => (k3 _).2 ⟨_, (IsScalarTower.algebraMap_apply (Qb p) M _ c).symm⟩ d, fun z => ?_⟩
    obtain ⟨N, h1, -, h2⟩ := k2 z
    let W : Subgroup F := (MulAction.stabilizer (RingAut (ProPCurveIsomorphisms.KernelFixedField₃ π)) z).comap ac
    exact Subgroup.isOpen_mono (H₁ := N) (H₂ := W) (fun d hd => h2 d hd) h1
  have hG : IsFunctionFieldOfGenus (Qb p) (fx (Qb p) ac ⊤) (FunctionFieldAdelesRiemannRoch.gen (Qb p) M) :=
    genus_fixedField_of_range_eq hl ⊤ (IsScalarTower.toAlgHom (Qb p) M (ProPCurveIsomorphisms.KernelFixedField₃ π))
      (fun z => Iff.trans ⟨fun h d => h d trivial, fun h d _ => h d⟩ (k3 z)) ⟨i1, i2, i3, rfl⟩
  have hF : ∀ (O : Place (Qb p) (ProPCurveIsomorphisms.KernelFixedField₃ π)) (d : F), ProfiniteSurfaceGroupLocal.MapsPlaceTo ac d O O → d = 1 := fun O => by
    obtain ⟨V, -, h2, -⟩ := k6 O
    exact h2 (Finset.notMem_empty V)
  exact ⟨F, _, _, ‹_›, ‹_›, ‹_›, ‹_›, a, b,
    { KK := ProPCurveIsomorphisms.KernelFixedField₃ π, af := ac, lin := hl, inj := k1, curveCondition := ⟨_, hG⟩
      ram := ⟨∅, fun O d hd h => (hd (hF O d h)).elim⟩ }, ⟨hp, hP, hS⟩, hG, hF⟩

end ProPGrothendieck
