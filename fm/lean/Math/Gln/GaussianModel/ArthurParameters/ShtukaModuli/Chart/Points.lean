import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.ConeCompletion
import Gln.GaussianModel.ArthurParameters.ShtukaModuli.Chart.Sheet
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.CoreEmbedding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Carrier
open Matrix Cartan Word Chevalley Ground
open scoped MatrixGroups LaurentSeries PowerSeries
variable {ι n R T : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] {C : Cartan ι} {G : Chevalley C n} {𝔊 : Ground}
  [CommRing R] [Algebra 𝔊.k R] [IsReduced R] [CommRing T] [Algebra 𝔊.k T] {w : List C.Node} {𝔖 : Setup G 𝔊 w}
open RamanujanBound

namespace Side
variable {S : Side G 𝔊 w} {A : Type} [AddCommGroup A]

theorem isUnit_θ (v : S.F.cone.Near T) : IsUnit (v.eval S.F.cone.θ.val) :=
  have ⟨_, φ, x, _, e⟩ := S.exists_cover v; e ▸ (S.F.isUnit_θ.2 x.exists_birkhoff).map (Hull.proj φ)

def power (t : A →+ ℤ) (v : S.F.cone.Near T) : AddChar A T := ⟨fun g => ((isUnit_θ v).unit ^ t g).1, by simp, by simp [_root_.zpow_add]⟩

theorem power_apply (t : A →+ ℤ) (v : S.F.cone.Near T) (g) : power t v g = ((isUnit_θ v).unit ^ t g).1 := rfl

variable (S) in
@[simps] def near [Algebra.FiniteType 𝔊.k T] (m : Gal T) (h : ∀ f ∈ S.F.cone.core, IsNilpotent (S.coords m f)) : S.F.cone.Near T where
  eval := S.coords m
  relevant := S.F.model.eq_top m fun _ h => Ideal.le_radical (Ideal.mem_map_of_mem (S.coords m) h)
  nilpotent := (S.F.cone.core.fg_of_isNoetherianRing.map _).isNilpotent_iff_le_nilradical.2 (Ideal.map_le_iff_le_comap.2 h)
  finiteType := ‹_›

end Side

namespace Embedding.Moduli
open Side
variable [𝔖.Wide] {E : Embedding 𝔖} (M : E.Moduli) (S : Side G 𝔊 w) (γ : G.points 𝔊.F.K) (t : M.X.G →+ ℤ)

def twisted : Cut.Natural M.X S.F.cone where
  deg := S.turn.comp M.weight + (zmultiplesHom (Fin S.word.length → ℤ) S.F.cone.θ.deg.1).comp t
  val v := Variety.scale (M.val γ v) (power t v)
  map f u v e := ext_forms fun s => by
    simp only [AlgHom.comp_apply, Variety.scale_apply _ _ s.mem, map_mul, power_apply]
    refine congrArg₂ _ ?_ congr($((M.natural S γ).map f u v e) _)
    rw [show (isUnit_θ v).unit = Units.map f.toMonoidHom (isUnit_θ u).unit from Units.ext congr($e _), ← map_zpow]; rfl
  scale u v χ e := ext_forms fun s => by
    simp only [show M.val γ v = _ from (M.natural S γ).scale u v χ e, Variety.scale_apply _ _ s.mem, power_apply]
    rw [show (isUnit_θ v).unit = (χ.val_isUnit S.F.cone.θ.deg.1).unit * (isUnit_θ u).unit from
      Units.ext (congr($e _).trans (Variety.scale_apply _ _ S.F.cone.unitForm.mem)), mul_zpow, Units.val_mul, unit_zpow, mul_mul_mul_comm, mul_comm (χ _)]
    exact congrArg (· * _) (χ.map_add_eq_mul ..).symm
  relevant v h := (M.natural S γ).relevant v fun a m => (Variety.Coords.mem_zeros ⟨_, (M.natural S γ).relevant v⟩).1 (fun a m =>
    (Variety.Point.homog _).out.mem_iff.2 fun g => (Variety.Coords.mem_pt _ (DirectSum.decompose M.X.deg a g).2).2
      (((power t v).val_isUnit g).mul_right_eq_zero.1 ((Variety.scale_apply _ _ (Subtype.prop _)).symm.trans (h (M.X.irr_homog g m))))) a m
  injective u v χ e := (M.natural S γ).injective u v ((power t v)⁻¹ * χ * power t u) <| ext_forms fun s => by
    have := congr(power t v (-s.deg) * $e s.val)
    simp only [Variety.scale_apply _ _ s.mem, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul] at this ⊢
    exact this
  immersion v h := (M.natural S γ).immersion v fun s e => by
    have := h s
    rw [Variety.scale_apply _ _ s.mem, ((power t v).val_isUnit _).mul_right_eq_zero] at this
    exact this (mul_eq_zero_of_right _ e)
  dim_eq := (M.natural S γ).dim_eq

def chart : Cut.Chart M.X S.F.cone := (M.twisted S γ t).chart

theorem chart_deg (g l) : (M.chart S γ t).deg g l = M.weight g (S.rotate.symm l) + t g * S.F.cone.θ.deg.1 l := by rw [chart, Cut.Natural.deg_chart]; rfl

variable {S γ} {m : Gal 𝔊.k} {z : Path 𝔊.k 𝔖} {x : M.X.Point}

theorem chart_path (x : S.Near 𝔊.k) : (M.chart S γ t).pt (S.F.model.coords x.m).pt = (M.germ (x.path 𝔖 γ)).pt := by
  obtain ⟨v, e⟩ : ∃ v : S.F.cone.Near 𝔊.k, v.eval = S.coords x.m :=
    ⟨S.near x.m fun _ f => ⟨1, (pow_one _).trans ((x.family 𝔖 γ).le_ker (.id _ _) (x.core f))⟩, rfl⟩
  refine ((M.twisted S γ t).pt_chart (S.F.model.coords x.m) v e).trans (Variety.Coords.pt_eq_iff.2 ⟨power t v, fun _ a m => ?_⟩)
  rw [← M.val_point γ e]; exact Variety.scale_apply (M.val γ v) (power t v) m

theorem chart_pt (h : S.Lies γ m z) : (M.chart S γ t).pt (S.F.model.coords m).pt = (M.germ z).pt := by
  obtain ⟨x, rfl⟩ : ∃ x : S.Near 𝔊.k, x.m = m := ⟨S.point h.core, rfl⟩
  rw [M.chart_path]; exact M.pt_eq.2 ⟨1, one_mem _, ((x.lies 𝔖 γ).moves_iff h (one_mem _)).2 ⟨rfl, by simp⟩⟩

theorem pt_mem_core (h : (𝔊.const _ γ)⁻¹ * z.ch S.front.length ∈ G.I (𝔊.disc 𝔊.k)) : (M.germ z).pt ∈ (M.chart S γ t).core :=
  have ⟨_, h⟩ := S.exists_lies h; ⟨_, S.F.mem_core.2 h.core, M.chart_pt t h⟩

variable {M t}

theorem exists_lies (h : x ∈ (M.chart S γ t).core) : ∃ m z, S.Lies γ m z ∧ x ≤ (M.germ z).pt := by
  obtain ⟨y, core, max, l⟩ := (M.chart S γ t).exists_isMax h
  obtain ⟨v, rfl⟩ := y.exists_coords max
  obtain ⟨m, rfl⟩ := S.F.model.coords_surjective v
  have : S.Lies γ m _ := (S.point (S.F.mem_core.1 core)).lies 𝔖 γ
  exact ⟨_, _, this, l.trans (M.chart_pt t this).le⟩

theorem core_subset : (M.chart S γ t).core ⊆ M.cover.Z := fun x h a m => by_contra fun no => by
  obtain ⟨y, l, max, no⟩ := x.exists_isMax_notMem no
  obtain ⟨_, z, -, l⟩ := exists_lies ((M.chart S γ t).isUpperSet_core l h)
  exact no (max l (M.pt_mem_Z z m))

theorem exists_touches (h : x ∈ M.cover.Z ∩ lowerClosure (M.chart S γ t).core) : ∃ δ, M.Touches w.length γ x δ :=
  have ⟨_, m, l⟩ := h.2
  have ⟨_, _, lies, l'⟩ := exists_lies m
  ⟨_, (touches_pt (by have := S.lengths; omega) lies.front).down h.1 (l.trans l')⟩

theorem exists_common {S' : Side G 𝔊 w} {γ' t'} (p : x ∈ (M.chart S γ t).core) (q : x ∈ (M.chart S' γ' t').core) : ∃ z : Path 𝔊.k 𝔖, ∃ δ ∈ 𝔖.Γ,
    (𝔊.const _ γ)⁻¹ * z.ch S.front.length ∈ G.I (𝔊.disc 𝔊.k) ∧ (𝔊.const _ (δ * γ'.1))⁻¹ * z.ch S'.front.length ∈ G.I (𝔊.disc 𝔊.k) := by
  obtain ⟨_, z, h, l⟩ := exists_lies p
  obtain ⟨_, z', h', l⟩ := exists_lies ((M.chart S' γ' t').isUpperSet_core l q)
  obtain ⟨δ, m, moves⟩ := M.pt_eq.1 (((M.germ z).coords.isMax_pt l).antisymm l)
  exact ⟨z, δ, m, h.front, by simpa [mul_assoc] using mul_mem h'.front (moves S'.front.length (by have := S'.lengths; omega))⟩

end Embedding.Moduli
end ArthurParameters.Carrier
