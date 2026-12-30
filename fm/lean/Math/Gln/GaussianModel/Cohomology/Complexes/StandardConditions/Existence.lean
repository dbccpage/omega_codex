import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.ProjectiveSpace
import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.FreeAdjoint
import Gln.GaussianModel.Cohomology.Complexes.DerivedTensor
import Gln.GaussianModel.Ramanujan.Module.Main
import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.ClosedSubscheme

noncomputable section
namespace GaussianCohomology.Cut
open CategoryTheory Limits Function RamanujanBound RamanujanBound.Slicing Conditions

variable {k : Type} [Field k] {X : Variety k} [X.Projective] {r m : ℕ} {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] (S : Polar X r)

theorem Polar.exists_regular : ∃ m, S.Regular m :=
  Filter.eventually_atTop.1 ((S.polarises.eventually_good X.O 0).mono fun n h => zero_add (n • S.deg) ▸ h.higher)

namespace Conditions

theorem generated_tensor {Y : Variety k} [Y.Projective] {E : Cx Y R} (t : Tensor E) {D : Set Y.G} {V : Y.Mod} (h : Free.Reach D V) :
    Generated (fun F => ∃ n ∈ D, F = (Cx.twist Y R n).obj E) (t.T.obj V) := by
  have tri {K F V : Y.Mod} {f : K ⟶ F} {g : F ⟶ V} (s : Free.Short f g) : IsExt (t.T.obj K) (t.T.obj F) (t.T.obj V) :=
    (t.tri (Variety.Mod.shortExact s.inj s.exact s.surj)).isExt
  refine h (fun V => Generated _ (t.T.obj V)) ⟨fun i => Free.generated_retract (i.map _), fun s => .cone (tri s), fun s n => ?_, fun s n => ?_⟩ fun ι d m =>
    .sum _ (isColimitCofanMkObjOfIsColimit t.T _ _ (isColimitFree d).2) fun i => .iso (.of ⟨_, m i, rfl⟩) (t.twist _).symm
  · exact ((tri s).nonempty_iso₂₃ (t.null n)).elim fun e => ⟨(·.iso e), (·.iso e.symm)⟩
  · exact ((tri s).nonempty_iso₁₂ (t.null n)).elim fun e => ⟨(·.iso e), (·.iso e.symm)⟩

theorem exists_free (h : S.Regular m) {B : (Axes.space r).Large R} (fin : isFin _ B) :
    ∃ (A : Cx X R) (η : B ⟶ (S.toLarge R ⋙ S.axes.toSpace.push R).obj A), (∀ F, Bijective fun u : A ⟶ F => η ≫ (S.toLarge R ⋙ S.axes.toSpace.push R).map u) ∧
      Generated (fun F => ∃ n : ℤ, |n| ≤ (m + (r + 1 + 2) * (r + 1) : ℕ) ∧ F = ((Axes.space r).twist R n).obj B) ((S.toLarge R ⋙ S.axes.toSpace.push R).obj A) := by
  have p := pushSpace R S
  generalize S.toLarge R ⋙ S.axes.toSpace.push R = P at p
  obtain ⟨E, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (toSpace k r R) B
  have fin : isFin _ E := ((spacePolar k r).exists_esize_le.choose_spec R E).2.trans_lt
    (ENNReal.mul_lt_top (by simp) (((red k r).esize_push R _).symm.trans_lt (fin.of_iso e.symm)))
  obtain ⟨N, z⟩ := Cx.exists_degrees fin
  obtain ⟨t⟩ := nonempty_tensor (E := E) (n := N) fun j l => (z j (lt_of_lt_of_le l (le_abs_self j))).1
  obtain ⟨A, i, u⟩ := t.pull S.map
  generalize t.unit.inv ≫ t.T.map (structureSheafUnit S.map) ≫ i.hom = η at u
  let q F : (toSpace k r R).obj ((Cx.push R S.map).obj F) ≅ P.obj F := p.app F
  refine ⟨A, e.inv ≫ (toSpace k r R).map η ≫ (q A).hom, fun F => ?_, .iso ?_ ((toSpace k r R).mapIso i ≪≫ q A)⟩
  · convert (e.homCongr (q F)).bijective.comp (((Functor.FullyFaithful.ofFullyFaithful (toSpace k r R)).map_bijective ..).comp (u F)) using 2 with v
    have c : (toSpace k r R).map ((Cx.push R S.map).map v) ≫ (q F).hom = (q A).hom ≫ P.map v := p.hom.naturality v
    simp only [comp_apply, Iso.homCongr_apply, Functor.map_comp, Category.assoc, c]
  have reach := reach_uniform (S.map.push X.O) m fun n l i => (S.map.tight_of_le Variety.Map.Affine.out).same_push.H_eq_bot.1 <| by
    lift n to ℕ using by omega
    exact (congrArg _ (natCast_zsmul S.deg n)).trans (h n (by omega) i)
  rw [Nat.card_fin, Fintype.card_fin] at reach
  refine (generated_tensor t reach).map (toSpace k r R) ?_
  rintro _ ⟨n, l, rfl⟩
  exact .iso (.of ⟨n, l, rfl⟩) (((red k r).push R).mapIso (((spacePolar k r).toLargeTwist R n).app E) ≪≫ ((red k r).pushTwist R n n rfl).app _ ≪≫
    ((Axes.space r).twist R n).mapIso e).symm

instance : PreservesLimitsOfShape (Discrete ℕ) (S.axes.toSpace.push R) := ⟨fun {F} => by
  choose K h e using fun n => (F.obj ⟨n⟩).exists_saturated
  let W := (S.axes.toSpace.res R).mapHomologicalComplex (.up ℤ)
  have : PreservesLimitsOfShape (Discrete ℕ) (S.axes.toSpace.res R) :=
    ⟨⟨fun h => ⟨GrMod.isLimit fun a => isLimitOfPreserves (GrMod.eval X.deg _ (S.axes.toSpace.deg a)) h⟩⟩⟩
  have := S.axes.preservesLimit_Q R K h
  have := (Axes.space r).preservesLimit_Q R (fun n => W.obj (K n)) fun n a => S.axes.toSpace.saturated_res_iff.2 (h n _)
  have : PreservesLimit (Discrete.functor K ⋙ W) ((Axes.space r).Q R) :=
    preservesLimit_of_iso_diagram (K₁ := Discrete.functor fun n => W.obj (K n)) _ (Discrete.natIso fun _ => .refl _)
  have : PreservesLimit (Discrete.functor K) (S.axes.Q R ⋙ S.axes.toSpace.push R) :=
    preservesLimit_of_natIso (F := W ⋙ (Axes.space r).Q R) _ (S.axes.toSpace.localisationCompPushIso R).symm
  have := preservesLimit_of_preserves_limit_cone (F := S.axes.toSpace.push R) (isLimitOfPreserves (S.axes.Q R) (productIsProduct K))
    (isLimitOfPreserves (S.axes.Q R ⋙ S.axes.toSpace.push R) (productIsProduct K))
  exact preservesLimit_of_iso_diagram (K₁ := Discrete.functor K ⋙ S.axes.Q R) _ (Discrete.natIso fun n => (e n.as).some.symm)⟩

variable [NeZero r]

instance : PreservesLimitsOfShape (Discrete ℕ) (S.U R) :=
  inferInstanceAs (PreservesLimitsOfShape _ (S.toLarge R ⋙ S.axes.toSpace.push R ⋙ Axes.up r R))

open Axes in
variable (r) in
theorem exists_hasFree (m : ℕ) : ∃ v, ∀ {k : Type} [Field k] {X : Variety k} [X.Projective] (S : Polar X r), S.Regular m → ∀ s : Scale r, v ≤ s.v →
    ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R], HasFree (s.lines R) (S.U R) (s.ε / 16) := by
  obtain ⟨M', built⟩ := exists_built_up_push r
  refine ⟨m + (r + 1 + 2) * (r + 1) + M', fun S h s l R _ _ _ _ => ?_⟩
  have := s.pos; have := s.le
  refine hasFree_of_fin (by linarith) (by linarith) fun θ E b => ?_
  obtain ⟨A, η, u, gen⟩ := exists_free S h (KeepsFin.fin (F := (lines r).toSpace.push R) E.2)
  generalize m + (r + 1 + 2) * (r + 1) = M at l gen
  refine ⟨A, (upAdj r R).homEquiv _ _ η, fun F => ?_, ?_⟩
  · exact cast (congrArg Bijective (funext fun _ => (upAdj r R).homEquiv_naturality_right ..)) (((upAdj r R).homEquiv ..).bijective.comp (u F))
  obtain ⟨f, b⟩ : ∃ f, (s.lines R).below (θ + 0 + s.ε / 16 * (M' / (s.v + 1))) ⟨(up r R).obj (((lines r).toSpace.push R).obj E.obj), f⟩ := by
    have k := built R E.obj
    generalize (up r R).obj (((lines r).toSpace.push R).obj E.obj) = X at k
    induction k with
    | of k => obtain ⟨p, a, m, rfl⟩ := k; exact ⟨_, (s.turns_twist R m).below ((Lines.turns_perm s.point p).below b)⟩
    | zero z => exact ⟨.of_isZero z, .zero (FinPart.isZero_iff.2 z)⟩
    | ext t _ _ a c => exact ⟨t.fin₂ a.fst c.fst, IsExt.below₂ (FinPart.isExt_iff.2 t) a.snd c.snd⟩
    | shift _ a => exact ⟨isFin_shift.2 a.fst, (a.snd.shift 1).of_iso (ObjectProperty.isoMk _ (FinPart.shiftIso ..))⟩
    | retract i _ a =>
      exact ⟨isFin_of_retract i a.fst, (s.lines R).below_iff.2 fun _ u => FinPart.perp_iff.2 ((FinPart.perp_iff.1 (a.snd.perp u)).retract_left i)⟩
  refine gen.map (up r R) ?_
  rintro _ ⟨n, m, rfl⟩
  refine Generated.iso (((s.turns_twist R (a := fun _ => n) fun _ => m).below b).mono ?_).lower ((upTwist r R n).app _).symm
  have : (M' + M : ℝ) / (s.v + 1) ≤ 1 := div_le_one_of_le₀ (by norm_cast; omega) (by positivity)
  rw [add_div] at this; nlinarith

end Conditions

variable [NeZero r]

variable (r) in
theorem exists_standard (m : ℕ) : ∃ v, ∀ {k : Type} [Field k] {X : Variety k} [X.Projective] (S : Polar X r), S.Regular m → ∀ s : Scale r, v ≤ s.v →
    ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R], ∃ σ : Stability (FiniteComplexes X R), S.Standard s σ := by
  obtain ⟨v, free⟩ := exists_hasFree r m
  refine ⟨v, fun S h s l R _ _ _ _ => ?_⟩
  have := s.pos; have := s.le; have := s.one_le_C
  obtain ⟨σ, z, t, b, u, -⟩ := (free S h s l R).exists_stability (δ := s.ε / 8)
    ⟨Lines.stab_milnor _, ⟨s.C, by linarith, s.norm_le_mass_lines⟩, _, s.mass_lines_le⟩ (S.exists_keepsSize R).choose_spec (by linarith) (by linarith) (by ring)
  exact ⟨σ, z, t, b _ _, u _ _⟩

namespace Polar.Standard
variable {S} {s : Scale r} {σ : Stability (FiniteComplexes X R)} (h : S.Standard s σ)
include h

theorem milnor : σ.Milnor := (S.exists_keepsSize R).choose_spec.milnor (τ := s.lines R) (Lines.stab_milnor _) h.turns_U

theorem complete : σ.Complete σ.mass := by
  obtain ⟨C, l⟩ := S.exists_esize_le
  have := s.one_le_C
  refine h.milnor.complete.of_le (c := C * s.C) (c' := s.C * C) σ.isNorm (fun E => ?_) fun E => ?_
  · grw [mul_assoc, ← h.size_le]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (KeepsFin.fin (F := S.toLarge R) E.2).ne) (l R E.obj).2).trans (by simp [size])
  · grw [mul_assoc, h.mass_le]; gcongr
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) E.2.ne) (l R E.obj).1).trans (by simp [FinPart.norm_def])

end Polar.Standard
end GaussianCohomology.Cut
