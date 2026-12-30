import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ModelLabels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.ShtukaModels.ShtukaTotalSpace
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.Main

noncomputable section

namespace FormsAsCovers.Summit.Total

open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter FormsAsCovers.Powers FormsAsCovers.Summit.Diagonal.True FormsAsCovers.Summit.Square
open FormsAsCovers.Cover.Model (Special each maps_id maps_act Host)
open scoped Grand.Volume NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}
  [Subsingleton (NumberField.InfinitePlace (Fld n))]

namespace Core.IsFull

variable {T : Core 𝓖 𝓗 S} (full : T.IsFull) {N : ℕ} (e : N = 2 + (1 + 1) * (2 * frank n - 2))

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem hasGenerators (gen : HasGenerators S.F.consts) : ∀ j, HasGenerators (Period.Over.factors 𝓖 𝓗 S.factor j).k
  | none => CoverField.hasGenerators_sq gen | some true | some false => hasGenerators_shtuka _

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem range_le {Ω : Lin} [Tensor Ω] [Complete Ω] {σ : SitedFieldEmbedding full.source.Ω Ω} {G : SubField Ω} (h : ∀ j {ι : Type} [Finite ι] (X : Lin.Sub _ ι), G (σ (full.source.𝓚.emb j X))) :
    σ.range ≤ G := (SitedFieldEmbedding.range_le _).2 fun _ _ X => (full.generated.ge.trans (iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ => h j) : ⊤ ≤ G.preimage σ) (X := X) trivial

theorem upper : full.fibres.hom.emb.range ≤ ⨆ j, (T.source.𝓚.emb j).range :=
  full.range_le fun j _ _ X => le_iSup (fun j => (T.source.𝓚.emb j).range) (lower j) ⟨X, trivial, (full.link.same j X).symm⟩

theorem range_twins_le_iSup_range : (full.squareFibres e).hom.emb.range ≤ ⨆ j, ((small full e).𝓚.emb j).range :=
  full.range_le fun j _ _ X => le_iSup (fun j => ((small full e).𝓚.emb j).range) (.at' 0 (lower j)) ⟨X, trivial, (full.linkTwin.same j X).symm⟩

theorem isLabel (g : Special n) : full.fibres.IsLabel (fun _ => resGL n g.toGL) (T.symmetry g).emb :=
  ⟨fun X => full.range_le (σ := full.hom.emb) (G := .equalizer (T.act g) (.id _)) (fun j _ _ X => (full.link.same j X).symm.subst (motive := fun A => T.act g A = A)
    (match j with | none => T.acts.third g X | some _ => T.acts.right g X)) (SitedFieldEmbedding.range_self _ X), fun _ => T.acts.left g, fun _ => (T.preserves g).flow _⟩

theorem symmetry_exp (g : Special n) (ψ) : (T.symmetry g).exp (full.fibres.hom.exp ψ) = full.fibres.hom.exp ψ := funext fun
  | none | some false => rfl
  | some true => by
    have : full.hom.exp ψ (some true) = 0 := (Finset.sum_apply (some true) .univ fun b => Pi.single (M := fun j => (T.source.𝓕 j).E) (lower b) (ψ b)).trans
      (Finset.sum_eq_zero fun b _ => Pi.single_eq_of_ne (i := lower b) (by cases b <;> simp) _)
    exact ((congrArg (Cover.Model.moves 𝓖 𝓗 S.factor g (some true)) this).trans (map_zero _)).trans this.symm

theorem exists_symmetry (g : Fin 2 → Special n) : ∃ f : (small full e).Hom (small full e),
    ((full.squareFibres e).IsLabel (fun i => resGL n (g i).toGL) f.emb ∧ ∀ a, (full.squareFibres e).wide (Laurent.Op.graph a) → Laurent.OpHom.ofFEmb f.emb a = a) ∧
    f.exp = each fun j : Index 1 => Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1 := by
  obtain ⟨σ, fix, h⟩ := Counted.exists_isLabel (full.squareFibres e) (g := fun i => resGL n (g i).toGL) (fun i _ m => Blur.Dense.act_special m (by simp)) fun i t p X =>
    (T.source.𝓚.emb (some true)).eq_iff.1 <| (T.acts.left (g i) _).symm.trans <| (congrArg _ (T.source.𝓚.flow (some true) p X)).trans <|
      ((T.preserves (g i)).flow ..).trans ((congrArg _ (T.acts.left (g i) X)).trans (T.source.𝓚.flow (some true) p _).symm)
  have base (b : Option Unit) {ι : Type} [Finite ι] (X : Lin.Sub _ ι) := (full.linkTwin.same b X).subst (motive := fun A => σ A = A) (h.base _)
  have const {ι : Type} [Finite ι] {A : Lin.Sub _ ι} (m : (small full e).k A) : σ A = A := by
    obtain ⟨C, -, a⟩ := Square.exists_const full (.at' (0 : Fin 2) none) _ ((Host.consts_iff _).1 m)
    exact (Host.ext _ (((Square.has full 1).incl_emb _ C).trans a)).subst (motive := fun A => σ A = A) (base none C)
  have single (j : Index 1) (ψ) : each (𝓕 := kinds 𝓖 𝓗 S 1) (fun j => Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1) (Pi.single j ψ) = Pi.single j (Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1 ψ) :=
    funext (Pi.apply_single (fun j : Index 1 => Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1) (fun _ => map_zero _) j ψ)
  refine ⟨.ofMaps (σ := σ) ⟨fun m => (const m).symm ▸ m, fun p A => h.flow p A, fun j => ?_⟩
    (.piMap fun | ⟨some true, c⟩ => MulAction.injective (β := Exponent n) (resGL n (g _).toGL) | ⟨some false, _⟩ | ⟨none, _⟩ => fun _ _ => id) fun A m => ⟨A, m, const m⟩, ⟨h, fix⟩, rfl⟩
  obtain ⟨_ | _ | _, c⟩ := j
  · obtain rfl : c = fun _ => 0 := funext nofun
    exact ⟨.at' 0 none, _, _, maps_id _, base none, single (.at' 0 none)⟩
  · obtain rfl : c = fun _ => 0 := funext nofun
    exact ⟨.at' 0 (some false), _, _, maps_id _, base (some ()), single (.at' 0 (some false))⟩
  exact ⟨⟨some true, c⟩, _, _, maps_act 𝓖 𝓖 ⟨_, restrictScalarsGL_mem n (g (c rfl)).toGL⟩, fun X => (congrArg (σ ·) ((linkSmall full (c rfl)).same (some true) X).symm).trans
    ((h.factor _ X).trans ((linkSmall full (c rfl)).same (some true) _)), single ⟨some true, c⟩⟩

end Core.IsFull

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {T : Total 𝓖 𝓗 S}

def turn (g : Fin 2 → Special n) (x : Twin T.under) : Twin T.under := ⟨fun i => g i • x.π i, by simpa [under, T.moves.eq] using! x.base 0 1⟩

theorem bound_turn (g) : ∃ C > 0, ∀ x : Twin T.under, Limit.majorant (turn g x) ≤ C * Limit.majorant x ∧ (turn g x).weak ≤ C * x.weak := by
  choose C z l using fun i => T.moves.bound (g i)
  have le (i) := Finset.single_le_sum (fun i _ => (z i).le) (Finset.mem_univ i)
  exact ⟨∑ i, C i, (z 0).trans_le (le 0), fun x =>
    ⟨(Finset.sum_le_sum fun i _ => (l i (x.π i)).1.trans (mul_le_mul_of_nonneg_right (le i) (Limit.majorant_pos _).le)).trans (Finset.mul_sum ..).ge,
      (Finset.sum_le_sum fun i _ => (l i (x.π i)).2.trans (mul_le_mul_of_nonneg_right (le i) (Graph.weak_pos _).le)).trans (Finset.mul_sum ..).ge⟩⟩

namespace HasSquare

variable (h : T.HasSquare) (g : Fin 2 → Special n)

abbrev fibres : h.counted.Fibres 𝓖 (Fin 2) := h.full.squareFibres (by have := T.rank; omega)

theorem exists_symmetry : ∃ f : h.counted.Hom h.counted.toSource,
    (h.fibres.IsLabel (fun i => resGL n (g i).toGL) f.emb ∧ ∀ a, h.fibres.wide (Laurent.Op.graph a) → Laurent.OpHom.ofFEmb f.emb a = a) ∧
    f.exp = each fun j : Index 1 => Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1 := h.full.exists_symmetry (by have := T.rank; omega) g

def symmetry : h.counted.Hom h.counted.toSource := (h.exists_symmetry g).choose

theorem isLabel : h.fibres.IsLabel (fun i => resGL n (g i).toGL) (h.symmetry g).emb := (h.exists_symmetry g).choose_spec.1.1

theorem symmetry_wide : ∀ a, h.fibres.wide (Laurent.Op.graph a) → Laurent.OpHom.ofFEmb (h.symmetry g).emb a = a := (h.exists_symmetry g).choose_spec.1.2

theorem symmetry_single (i b ψ) : (h.symmetry g).exp (Pi.single (.at' i b) ψ) = Pi.single (M := fun j => (kinds 𝓖 𝓗 S 1 j).E) (.at' i b) (Cover.Model.moves 𝓖 𝓗 S.factor (g i) b ψ) :=
  (DFunLike.congr_fun (h.exists_symmetry g).choose_spec.2 _).trans <| (funext (Pi.apply_single (fun j : Index 1 => Cover.Model.moves 𝓖 𝓗 S.factor (g j.copy) j.1)
    (fun _ => map_zero _) (.at' i b) ψ)).trans (by obtain _ | _ | _ := b <;> rfl)

theorem symmetry_exp_expo (i ψ) : (h.symmetry g).exp (expo 𝓖 𝓗 S i ψ) = expo 𝓖 𝓗 S i ((T.symmetry (g i)).exp ψ) :=
  (map_sum (h.symmetry g).exp _ .univ).trans (Finset.sum_congr rfl fun b _ => h.symmetry_single g i b (ψ b))

theorem symmetry_exp (ψ : h.full.source.E) : (h.symmetry g).exp (h.fibres.hom.exp ψ) = h.fibres.hom.exp ψ :=
  letI v (b : Option Unit) := Pi.single (M := fun j => (kinds 𝓖 𝓗 S 1 j).E) (.at' 0 (Core.lower b)) (ψ b)
  show (h.symmetry g).exp (∑ b, v b) = ∑ b, v b from
    (map_sum (h.symmetry g).exp v .univ).trans (Finset.sum_congr (g := v) rfl fun b _ => (h.symmetry_single g 0 (Core.lower b) (ψ b)).trans (by cases b <;> rfl))

theorem val_symmetry (x ψ) : val T x ((h.symmetry g).exp ψ) = val T (turn g⁻¹ x) ψ := by
  rw [← Finset.univ_sum_single ψ]; simp only [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨i, b, rfl⟩ := j.exists_eq
  rw [← copyExponentMap_single, symmetry_exp_expo, val_expo_eq_val_proj, val_expo_eq_val_proj]
  exact .trans (congrArg (T.val · _) (smul_inv_smul (g i) _).symm) (T.val_symmetry (g i) _ _)

variable {h} in
abbrev Above.places {A : T.counted.Atlas} {B : h.counted.Atlas} (k : h.Above A B) : B.Places (Twin T.under) := { k.model with val := val T, unit := unit }

example {A : T.counted.Atlas} {B : h.counted.Atlas} (k : h.Above A B) : k.places.model = k.model := rfl

end HasSquare
end FormsAsCovers.Summit.Total
