import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ModuleExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.WideRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Shifts.GroundField

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Tests.Filtration Robustness.Ranks
open GenericFibreTheory.Rational (Spaces)
open Grand.Limit (Divisors)
open Diagonal (secs termwise)

attribute [local instance] Abelian.hasFiniteBiproducts

section
variable {G B S ι R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [Ring R] [BigLength R]
  {U : Ultrafilter ι} (L : Power R U) {M : GrMod 𝒜 (Spaces R)}

theorem Power.defect_map₂ (𝔸 : Axes 𝒜 r) (c) : koszulHomologyLength₃ 𝔸 (M.map L.J) c = koszulHomologyLength₃ 𝔸 M c := by
  have key p q a b : deltaRank 𝔸 (M.map L.J) p q a b = deltaRank 𝔸 M p q a b :=
    (congrArg rank (map_matrix L.J _)).trans ((rank_epi_comp ..).trans ((rank_comp_mono ..).trans (L.rank_map _)))
  simp only [flaw_eq_sum_ranks, key, show ∀ a, RamanujanBound.len ((M.map L.J).obj a) = RamanujanBound.len (M.obj a) from fun _ => L.len_obj _]

theorem Power.corner_iso {N} (E : Corner M) (E' : Corner N) (i : M.map L.J ≅ N) (h : ∀ a, L.J.map (E.e a) ≫ i.hom.app a = i.hom.app a ≫ E'.e a) :
    Nonempty (E.mod.map L.J ≅ E'.mod) := by
  have iso a : IsIso (i.hom.app a) := ((GrMod.eval _ _ a).mapIso i).isIso_hom
  let φ := E'.lift ((GrMod.mapCoefficientsFunctor 𝒜 L.J).map E.incl ≫ i.hom) fun a => (Category.assoc ..).trans ((_ ≫= (h a).symm).trans
    ((L.J.map_comp_assoc ..).symm.trans (congrArg L.J.map (E.incl_e a) =≫ _)))
  have e a : φ.app a ≫ E'.incl.app a = L.J.map (E.incl.app a) ≫ i.hom.app a := E'.lift_incl ..
  have : IsIso φ := (GrMod.isIso_iff _).2 fun a =>
    have : IsSplitMono (L.J.map (E.incl.app a)) := .mk' (SplitMono.map ⟨_, E.incl_proj a⟩ L.J)
    have := @mono_of_mono_fac _ _ _ _ _ _ _ _ (mono_comp' (IsSplitMono.mono _) (inferInstanceAs (Mono (i.hom.app a)))) (e a)
    have := epi_of_epi_fac (show L.J.map (E.proj a) ≫ φ.app a = i.hom.app a ≫ E'.proj a by
      rw [← cancel_mono (E'.incl.app a), Category.assoc, e, ← L.J.map_comp_assoc, E.proj_incl, h, Category.assoc, E'.proj_incl])
    isIso_of_mono_of_epi _
  exact ⟨asIso φ⟩

end

variable {P P' ι R : Type} [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] [Ring R] [BigLength R] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'}
  {f : Product ι X X'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} (k : f.lines.Fits H H') (T : ℕ+) {a b : Deg H'}

variable (X) in
def cellOf (c : ι × Bool → ℝ) : X.self.Fn := X.self.embed (Grand.Variety.emb X.k X.F (exists_cell X T.pos c).choose)

variable (f H') in
def Product.low : X'.self.all.Alg H' →+* X.self.Fn := f.lower.comp (X'.self.fn.comp X'.self.all.value)

variable (f) in
theorem termwise_cell (c) : termwise X (cellOf X T c) = (f.shiftOf X.self).diag ((cell T c).indicator 1) := by
  rw [f.shiftOf_diag, (exists_cell X T.pos c).choose_spec, byTerms_self]; rfl

theorem termwise_low (x) : termwise X (f.low H' x) = (f.shiftOf X.self).ring (X'.self.all.value x) := by rw [f.shiftOf_ring, byTerms_self]; rfl

variable (f) in
include f in
theorem cellOf_mem (c : ι × Bool → ℝ) (a : Deg H) : cellOf X T c ∈ secs X ↑(a - a) := by rw [sub_self, Diagonal.mem_sections_iff_termwise, termwise_cell f]; exact Shift.diag_mem ..

theorem low_mem {x} (m : x ∈ X'.self.all.deg H' (b - a)) : f.low H' x ∈ secs X ↑(k.mid b - k.mid a) := f.lower_mem (value_mem m)

theorem cell_low {x} (m : x ∈ X'.self.all.deg H' (b - a)) : cellOf X T (f.lines.slope b) * (f.low H' x * cellOf X T (f.lines.slope a)) = f.low H' x * cellOf X T (f.lines.slope a) :=
  (termwise X).injective <| by
    have := (f.shiftOf X.self).keeps (f.lines.slope a) T.pos (value_mem m)
    rw [Submodule.coe_sub, LinearMap.map_sub, add_sub_cancel, mul_assoc] at this
    simpa only [map_mul (termwise X), termwise_cell f, termwise_low] using this

namespace SecMod
variable (M : SecMod R X H)

abbrev lowered : GrMod (X'.self.all.deg H') (Spaces R) := .mk' (M.obj <| k.mid ·) (fun _ _ x _ => M.act _ _ (f.low H' x))
  (fun _ _ _ _ p q => by rw [RingHom.map_add, M.add (low_mem k p) (low_mem k q)]) (fun _ _ => by rw [RingHom.map_one, M.one])
  fun _ _ _ _ _ p q _ => by rw [RingHom.map_mul, M.mul (low_mem k p) (low_mem k q)]

theorem lowered_act {x} (m : x ∈ X'.self.all.deg H' (b - a)) : (M.lowered k).act a b x = M.act (k.mid a) (k.mid b) (f.low H' x) := GrMod.mk'_act m

@[simps] def corner : Corner (M.lowered k) where
  e a := M.act (k.mid a) (k.mid a) (cellOf X T (f.lines.slope a))
  keeps {a b x} m := by
    have c (a : Deg H') := cellOf_mem f T (f.lines.slope a) (k.mid a)
    rw [M.lowered_act k m, ← Category.assoc, ← M.mul (c a) (low_mem k m), ← M.mul (by simpa using Diagonal.mul_mem_sections₂ (low_mem k m) (c a)) (c b), cell_low T m]

abbrev free := (M.corner k T).mod

theorem free_sharp {U : Ultrafilter (X.self.flat.Fn → X.self.Fn)} (h : IsRetraction X U) (L : Power R U) :
    Nonempty ((M.free k T).map L.J ≅ (f.shiftOf X.self).free k T (M.sharp h L)) := by
  refine L.corner_iso _ _ (Hom.isoMk' (fun _ => .refl _) fun a b x m => ?_) fun a => (Category.comp_id _).trans (Eq.symm ((Category.id_comp _).trans
    (M.sharp_act h L (Shift.only_mem ..) ((value_of (F := X.self.wide) (g := 0) (Shift.diag_mem ..)).trans (termwise_cell f T _).symm))))
  refine (Category.comp_id _).trans ((congrArg L.J.map (M.lowered_act k m)).trans (Eq.symm ((Category.id_comp _).trans ?_)))
  obtain ⟨s, n, rfl⟩ := exists_of m
  exact (((f.shiftOf X.self).toWide k).res_act _ n).trans (M.sharp_act h L (of_mem ..)
    ((value_of (F := X.self.wide) ((f.shiftOf X.self).mem n)).trans (by rw [termwise_low, value_of n])))

theorem defect_free_exact_le [Algebra ℚ R] {K : ℕ} (𝔸) [Same (X'.self.all.axes H') 𝔸] (am : IsAmple (X'.self.all.rich H') 𝔸.h) (𝔹 : Axes (X.self.all.deg H) d) (e : 𝔹.h = k.mid 𝔸.h)
    {δ m η : ℝ} {c} (le : 0 ≤ (𝔸.h - (k.up 𝔹.h + (8 * K : ℝ) • k.ends)).1) (δ0 : 0 ≤ δ) (br : ∀ i, 16 * K ≤ f.lines.breadth i 𝔸.h ∧ f.lines.breadth i 𝔸.h ≤ 16 * K + δ)
    (row : ∀ i, 2 * K ≤ f.lines.breadth i c ∧ f.lines.breadth i c + reach d d' (Fintype.card ι) * f.lines.breadth i 𝔸.h ≤ (T : ℕ))
    (reg : ∀ j : ℤ, |j| ≤ reach d d' (Fintype.card ι) → ∀ a, a = k.mid c + j • 𝔹.h → koszulHomologyLength₃ 𝔹 M.ground a ≤ η ∧ len (M.obj a) ≤ m) :
    koszulHomologyLength₃ 𝔸 (M.free k T) c ≤ freeCostModuleDefectConstant d d' (Fintype.card ι) * (δ / (T : ℕ) * m + η) := by
  obtain ⟨U, h⟩ := exists_retraction X
  obtain ⟨L⟩ : Nonempty (Power R U) := inferInstance
  have wide : IsAmple (X.self.wide.rich H) 𝔹.h := e ▸ k.ample am
  rw [← L.defect_map₂, koszulHomologyLength_eq_of_iso (M.free_sharp k T h L).some]
  exact Shift.defect_free_le _ k T _ 𝔸 am (wide.axesOf (fun i => (Diagonal.PartialClassEmbedding.termMap X H).alg (𝔹.x i)) (fun i => (Diagonal.PartialClassEmbedding.termMap X H).alg_mem _ _ (𝔹.mem i))
    fun i => term_commute (𝔹.mem i) (𝔹.central i)) e le δ0 br row fun j l a x => (reg j l a x).imp
      ((flaw_eq_flaw_restrict (𝔹 := 𝔹) _ (Diagonal.PartialClassEmbedding.termMap X H).alg_mem rfl fun _ => rfl).trans ((koszulHomologyLength_eq_of_iso (M.groundIso h L)).trans (L.defect_map₂ ..))).trans_le (L.len_obj _).trans_le

end SecMod
end FormsAsCovers.Summit.Far.Line
