import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Purity.SliceTransfer.BundleForm
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Purity.Transfer.GaussianPurity
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.GaussianDefs
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Slice.PurityTransfer
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Purity₂.Tr
open SliceTheory SliceTheory.Can Filter Function
variable {p : ℕ} [Fact p.Prime] {C : Type} [NontriviallyNormedField C] [NormedAlgebra ℚ_[p] C] [IsUltrametricDist C] [CompleteSpace C] {D : Setting p}
  {X : R.Slice D.toR} [NormedAlgebra (PadicAlgCl p) C] [NormedAlgebra ℂ_[p] C] {V : Fam.Values D.B D.basic} {𝔏 : Multivectors.Locals p}
  [IsAlgClosed C] [IsScalarTower (PadicAlgCl p) ℂ_[p] C] [IsScalarTower ℚ_[p] (PadicAlgCl p) C] [NormedAlgebra (Ultra ℂ_[p]) C]
  [IsScalarTower ℂ_[p] (Ultra ℂ_[p]) C] {Q : Finset D.Probe} {𝒯 : Fam.Tower D X.Λ}

variable [Fam.IsIso D.B]

theorem lagrangianBundle_pure (hM : (Meas.of 𝒯 V).Laws) (am : (Meas.of 𝒯 V).Ample) (hV : V.Laws) (mv : Mod.HasMultivector₂ C V 𝔏)
    (prim : Fam.Prim D V (𝒯.forms (Z.reached_K _))) (mu : ∃ ζ : X.Λ, IsPrimitiveRoot ζ p) : LagrangianBundles.Pure 𝒯 V := by
  refine fun L sf => ⟨G.enough (G.rk D.toR D.K), fun Q sp en => ?_⟩
  have sL : (lay sf).Splits Q := ⟨sp.distinct, sp.split⟩
  obtain ⟨N, l, h⟩ := main hM am hV mv prim mu _ sL en
  filter_upwards [LagrangianBundles.eventually_arcs (h := sp), LagrangianBundles.eventually_arcs (h := splits_top sL)] with S w w' b b₀
  obtain ⟨T₀, sub, -⟩ := SliceTheory.exists_sliceModulus_unramOutside S (lay sf)
  have : Nonempty (SliceModulus D) := ⟨T₀⟩
  obtain ⟨T, h, le⟩ := (h.and (eventually_ge_atTop T₀)).exists
  obtain ⟨x, P, ne, g⟩ := (h b b₀).1
  have inj : Injective (Mod.toC C x.C) := (algebraMap (Ultra ℂ_[p]) C).injective.comp Subtype.val_injective
  refine ⟨x, C, inferInstance, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, _, ne, inj, ?_⟩
  rintro M (rfl | rfl)
  exacts [g.pureOver inj sf sp l (sub.trans le) w.2.1,
    g.pureOver inj R.Setting.Layer.safe_top (splits_top sL) (l.trans (le_top (a := L))) (sub.trans le) w'.2.1]

end ArtinSoluble.L.Purity₂.Tr
