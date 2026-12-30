import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.TotalSpaceSymmetry

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Total.HasSquare

open GaussianFoundations GaussianFoundations.Galois Maass Grand FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True FormsAsCovers.Summit.Square
open GaussianFoundations.Laurent (Op graph_ofFEmb)
open GaussianFoundations.Laurent.OpHom (ofFEmb)
open FormsAsCovers.Cover.Model (Special)
open scoped Grand.Volume NumberField GaussianFoundations.Laurent

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}
  [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {T : Total 𝓖 𝓗 S} (h : T.HasSquare)

theorem symmetry_factor (g i s) : ofFEmb (h.symmetry g).emb (ofFEmb (h.fibres.emb i) s) = ofFEmb (h.fibres.emb i) (ofFEmb (Sht.act _ (resGL n (g i).toGL)) s) :=
  Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact (h.isLabel g).factor i _)

theorem hom_ext {φ ψ : Op h.counted.Ω →ₒ Op h.counted.Ω} (wide : ∀ a, h.fibres.wide (Op.graph a) → φ a = ψ a)
    (factor : ∀ i s, φ (ofFEmb (h.fibres.emb i) s) = ψ (ofFEmb (h.fibres.emb i) s)) (a) : φ a = ψ a :=
  field_le (isSub_eq φ.toRingHom ψ.toRingHom) (Set.union_subset wide (Set.iUnion_subset fun i => Set.range_subset_iff.2 (factor i))) ((Counted.field_wide h.fibres).ge trivial)

theorem symmetry_one : (h.symmetry 1).change.hom = .id _ := Laurent.Generates.ext h.counted.scalars.generates <| by
  rintro (a | ψ)
  · refine ((h.symmetry 1).change_emb a).trans (congrArg _ (h.hom_ext (ψ := .id _) (h.symmetry_wide 1) (fun i s => (h.symmetry_factor ..).trans (congrArg _ ?_)) a))
    exact Op.graph_inj.1 ((graph_ofFEmb ..).trans ((T.source.𝓚.emb (some true)).eq_iff.1 ((T.acts.left 1 _).symm.trans (T.acts.one_apply _))))
  refine ((h.symmetry 1).change_x ψ).trans (congrArg _ ((DFunLike.congr_fun (h.exists_symmetry 1).choose_spec.2 ψ).trans (funext ?_)))
  rintro ⟨_ | _ | _, c⟩; exacts [rfl, rfl, by change resGL n (1 : Special n).toGL • (show Exponent n from ψ ⟨some true, c⟩) = _; simp]

theorem symmetry_mul (g k) : (h.symmetry (g * k)).change.hom = (h.symmetry g).change.hom.comp (h.symmetry k).change.hom := Laurent.Generates.ext h.counted.scalars.generates <| by
  rintro (a | ψ)
  · refine ((h.symmetry _).change_emb a).trans (.trans (congrArg _ (h.hom_ext (ψ := (ofFEmb (h.symmetry g).emb).comp (ofFEmb (h.symmetry k).emb)) (fun a m => ?_) (fun i s => ?_) a))
      ((congrArg (h.symmetry g).change.hom ((h.symmetry k).change_emb a)).trans ((h.symmetry g).change_emb _)).symm)
    · simp only [Laurent.OpHom.comp_apply, h.symmetry_wide _ a m]
    rw [Laurent.OpHom.comp_apply, symmetry_factor, symmetry_factor, symmetry_factor]
    refine congrArg _ (Op.graph_inj.1 ?_)
    simp only [graph_ofFEmb]
    exact (T.source.𝓚.emb (some true)).eq_iff.1 ((T.acts.left (g i * k i) _).symm.trans ((T.acts.mul_apply ..).trans ((congrArg _ (T.acts.left (k i) _)).trans (T.acts.left (g i) _))))
  have e (g) : (h.symmetry g).exp = _ := (h.exists_symmetry g).choose_spec.2
  simp only [Sum.elim_inr, Laurent.OpHom.comp_apply, Source.Hom.change_x, e]
  refine congrArg _ (funext ?_)
  rintro ⟨_ | _ | _, c⟩; exacts [rfl, rfl, show resGL n (g _ * k _).toGL • (show Exponent n from ψ ⟨some true, c⟩) = _ by rw [map_mul, map_mul, mul_smul]; rfl]

end FormsAsCovers.Summit.Total.HasSquare
