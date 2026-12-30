import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.BallCover
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Extension.Lamination
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound Variety
namespace Embedding.Moduli
variable {E : Embedding 𝔖} (M : E.Moduli)

theorem pt_mem_zeros₂ {z : Path 𝔊.k 𝔖} : (M.germ z).pt ∈ M.X.zeros M.I₂ ↔ z.moving.card ≤ 2 := Extend.mem_zeros₂ M

theorem dim_le_two {x} (h : x ∈ M.X.zeros M.I₂) : x.dim ≤ 2 := Extend.dim_le M (Extend.zeros₂ M ▸ h)

theorem vanishing_Z : M.X.vanishing M.cover.Z = M.cover.I := (le_vanishing.2 le_rfl).antisymm' <|
  Variety.le_of_forms fun s h => M.cover_I.ge ((M.mem_I s).2 fun z => mem_vanishing.1 h _ (Extend.pt_mem_Z M z))

theorem weak_lefschetz_second_ideal (_all : ∀ s, s ∈ w) : M.X.WeakLefschetz₃ M.I₂ :=
  (Extend.paving M).weakLefschetz_of_nestedBallCover (Extend.nice_Z M) M.vanishing_Z ((le_vanishing.2 le_rfl).antisymm' fun _ h =>
    M.mem_I₂.2 fun _ m => mem_vanishing.1 h _ (M.pt_mem_zeros₂.2 m)) (M.cover_I ▸ M.I_le) (by convert M.weakLef; exact M.cover_I)

theorem isLamination (all : ∀ s, s ∈ w) (lef : M.cover₂.Lefschetz) [Formal.IsLocallyFinite 𝔊.k 𝔊.p] {Ω : Type} [MeasurableSpace Ω] [MulAction 𝔖.Γ Ω]
    [IsAdelic 𝔖.Γ Ω] (𝒞 : Colours Ω) [𝒞.Invariant 𝔖.Γ] (borel : ∀ B, MeasurableSet B → B ∈ 𝒞.sets) : M.cover.IsLamination 𝒞 := by
  have : M.cover₂.IsCarrier := ⟨M.projective, M.integral, fun x z => M.smooth x (M.I_le.trans z), M.weak_lefschetz_second_ideal all, inferInstance, lef⟩
  have : Countable 𝔖.Γ := have ⟨_, _, _, onto⟩ := Group.fg_iff_exists_freeGroup_hom_surjective_finite.1 ((Group.fg_iff_subgroup_fg _).2 𝔖.lattice.fg); onto.countable
  have H := M.cover₂.isLamination_of_adelic 𝔊.p 𝒞 borel
  exact ⟨M.projective, M.integral, by convert M.weakLef; exact M.cover_I, M.small, H.entropy, fun F _ => (H.large F).imp fun _ => And.imp_right fun h F l =>
    (h F l).elim ((Extend.paving M).lamination _ (Extend.nice_Z M) M.vanishing_Z)⟩

end Embedding.Moduli
end ArthurParameters.Carrier
