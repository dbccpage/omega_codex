import Gln.GaussianModel.Cohomology.Complexes.StandardConditions.Defs
import Gln.GaussianModel.Ramanujan.Stability.RoughCuts.Main

noncomputable section
namespace GaussianCohomology.Cut.Polar
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Variety RamanujanBound.Slicing RamanujanBound.Lines
open scoped ENNReal

variable {k : Type} [Field k] {X Y : Variety k} [X.Projective] [Y.Projective] {r : ℕ} {S : Polar X r} {T : Polar Y r} {f : Map Y X} [f.Linear] [f.Affine]
  (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R]

abbrev Over.hom (o : T.Over f S) : Axes.Hom S.axes T.axes := ⟨f.deg, f.ring, fun _ _ => f.map_mem, o.deg, o.val⟩

def Over.toLargePush (o : T.Over f S) : Cx.push R f ⋙ S.toLarge R ≅ T.toLarge R ⋙ o.hom.push R :=
  have e : repPushforwardFunctor R f ⋙ parts X R ≅ parts Y R ⋙ o.hom.res R := NatIso.ofComponents
    (fun M => Axes.Hom.isoMk' (fun a => (M.pushPart f a).toModuleIso) fun a b x h => by
      refine .trans (ModuleCat.hom_ext <| LinearMap.ext fun m => Variety.Rep.Part.ext ?_) (_ ≫= ((toGr M).restrict_act f.deg f.ring o.hom.mem h).symm)
      exact (congrArg (f.fromPush _) (toGr_act h m)).trans ((map_smulₛₗ ..).trans (toGr_act (f.deg.map_sub .. ▸ f.map_mem h) (M.pushPart f a m)).symm))
    fun u => GrMod.hom_ext fun _ => ModuleCat.hom_ext <| LinearMap.ext fun m => Variety.Rep.Part.ext (f.fromPush_pushMap u.mod m.1)
  Derived.natIso <| Functor.isoWhiskerRight (Cx.pushLocalizationIso R f) (S.toLarge R) ≪≫ Functor.isoWhiskerLeft ((repPushforwardFunctor R f).mapHomologicalComplex _) (S.toLargeQ R) ≪≫
    Functor.isoWhiskerRight (NatIso.mapHomologicalComplex e _) (S.axes.Q R) ≪≫
    Functor.isoWhiskerLeft ((parts Y R).mapHomologicalComplex _) (o.hom.localisationCompPushIso R).symm ≪≫ Functor.isoWhiskerRight (T.toLargeQ R).symm (o.hom.push R)

variable [NeZero r]

def Over.pushU (o : T.Over f S) : Cx.push R f ⋙ S.U R ≅ T.U R :=
  Functor.isoWhiskerRight (o.toLargePush R) (S.axes.U R) ≪≫ Functor.isoWhiskerLeft (T.toLarge R) (o.hom.pushCompUnderlyingIso R)

instance (ι : Type) : PreservesColimitsOfShape (Discrete ι) (S.U R) :=
  inferInstanceAs (PreservesColimitsOfShape _ (S.toLarge R ⋙ S.axes.toSpace.push R ⋙ Axes.up r R))

variable (S) in
theorem exists_keepsSize : ∃ C, KeepsSize (S.U R) C := by
  obtain ⟨C, h⟩ := S.exists_esize_le
  let s : Scale r := ⟨_, by norm_num, le_rfl, 0, 0⟩
  refine ⟨(s.K * C + C : ℕ), by positivity, fun E => (Axes.esize_U_le_K s _).trans ?_, fun E => (h R E).2.trans (mul_le_mul' ?_ (Axes.le_esize_U _))⟩ <;>
    rw [ENNReal.ofReal_natCast]
  · grw [(h R E).1, ← mul_assoc]; gcongr; simp
  · simp

variable {R}

theorem cohomologyDim_le_U (E : Cx X R) (n j : ℤ) : E.hl (n • S.deg) j ≤ ((S.U R).obj E).hl (fun _ => n) j :=
  le_trans (by simp) (Axes.cohomologyLength_le_up ((S.axes.toSpace.push R).obj ((S.toLarge R).obj E)) n j)

theorem cohomologyLength_eq_zero_of_mem_box {E : Cx X R} {c j : ℤ} (z : ∀ n ≥ c, E.hl (n • S.deg) j = 0) {a} (m : a ∈ box r c) : ((S.U R).obj E).hl a j = 0 :=
  nonpos_iff_eq_zero.1 (((Axes.exists_cohomologyLength_up_le r).choose_spec R ((S.axes.toSpace.push R).obj ((S.toLarge R).obj E)) c j a m).trans (by simp [z]))

namespace Standard
variable {s : Scale r} {σ : Stability (FiniteComplexes X R)} {τ : Stability (FiniteComplexes Y R)} (h : S.Standard s σ) {E : FiniteComplexes X R} {F : Cx X R} {j : ℤ} {θ : ℝ}
include h

theorem Z_eq (E : FiniteComplexes X R) : σ.Z E = ∑ n : Fin (r + 1), s.coef n * ((S.toLarge R).obj E.obj).chi (n.1 • S.deg) :=
  (h.Z_U E).symm.trans (Axes.Z_lines_U s ((FinPart.map (S.toLarge R)).obj E))

theorem mass_le (E : FiniteComplexes X R) : σ.mass E ≤ s.C * S.size E.obj := by
  have l : ‖(FinPart.map (S.U R)).obj E‖ ≤ s.K * S.size E.obj := (ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (KeepsFin.fin (F := S.toLarge R) E.2).ne) (Axes.esize_U_le_K s _)).trans (by simp [size])
  have : 0 ≤ S.size E.obj := ENNReal.toReal_nonneg
  grw [Stability.mass_le_map h.turns_U (by linarith [s.le, two_le_pi]) (fun E => (h.Z_U E).symm) E, (s.mass_le_K _).1, l, ← mul_assoc,
    s.le_C (x := s.K * s.K) 1 2 0]

theorem size_le (E : FiniteComplexes X R) : S.size E.obj ≤ s.C * σ.mass E := by
  have := σ.mass_nonneg E
  refine (ENNReal.toReal_mono ((FinPart.map (S.U R)).obj E).2.ne (Axes.le_esize_U _)).trans ((s.mass_le_K _).2.trans ?_)
  grw [Stability.mass_map_le h.turns_U (by linarith [s.le]) (fun E => (h.Z_U E).symm) E, ← mul_assoc, s.le_C (x := s.K * 2) 2 1 0]

theorem turns_of_U (h' : T.Standard s τ) {Φ : FiniteComplexes X R → FiniteComplexes Y R} {Ψ} (t : (s.lines R).Turns (s.lines R).toSlicing Ψ (s.ε / 16))
    (e : ∀ E, (T.U R).obj (Φ E).obj ≅ (Ψ ((FinPart.map (S.U R)).obj E)).obj) : σ.Turns τ.toSlicing Φ s.ε := by
  have := s.pos
  exact ⟨fun _ E b => (h'.below_of_U ((t.below (h.turns_U.below b)).of_iso (ObjectProperty.isoMk _ (e E).symm))).mono,
    fun _ E a => upper_obj.1 (h'.upper_of_U ((t.above (h.turns_U.above a)).upper.of_iso (e E).symm)).mono⟩

theorem turns_twist {n : ℤ} (l : |n| ≤ s.v) : σ.Turns σ.toSlicing (FinPart.map (Cx.twist X R (n • S.deg))).obj s.ε :=
  h.turns_of_U h (s.turns_diagonal R l) fun E => (S.axes.U R).mapIso ((S.toLargeTwist R _).app E.obj) ≪≫ (S.axes.twistU R n).app _

theorem turns_push (h' : T.Standard s τ) (o : T.Over f S) : τ.Turns σ.toSlicing (FinPart.map (Cx.push R f)).obj s.ε :=
  h'.turns_of_U h ((Turns.refl _).mono (by linarith [s.pos])) fun E => (o.pushU R).app E.obj

theorem Z_push (h' : T.Standard s τ) (o : T.Over f S) (E) : σ.Z ((FinPart.map (Cx.push R f)).obj E) = τ.Z E :=
  (h.Z_U _).symm.trans (((s.lines R).additive.iso (ObjectProperty.isoMk _ ((o.pushU R).app E.obj))).trans (h'.Z_U E))

theorem below_of_push (h' : T.Standard s τ) (o : T.Over f S) {E} (b : σ.below θ ((FinPart.map (Cx.push R f)).obj E)) : τ.below (θ + s.ε) E :=
  (h'.below_of_U ((h.turns_U.below b).of_iso (ObjectProperty.isoMk _ ((o.pushU R).app E.obj)))).mono (by linarith [s.pos])

theorem above_of_push (h' : T.Standard s τ) (o : T.Over f S) {E} (b : σ.above θ ((FinPart.map (Cx.push R f)).obj E)) : τ.above (θ - s.ε) E :=
  upper_obj.1 ((h'.upper_of_U ((h.turns_U.above b).upper.of_iso ((o.pushU R).app E.obj))).mono (by linarith [s.pos]))

theorem below_of_cohomologyLength_eq_zero (z : ∀ n ≥ s.b₀, ∀ i > j, E.obj.hl (n • S.deg) i = 0) (l : j * π + s.ε ≤ θ := by angles) : σ.below θ E :=
  (h.below_of_U (s.below_of_box (j := j) (fun _ m i l => cohomologyLength_eq_zero_of_mem_box (z · · i l) m) le_rfl)).mono (by linarith [s.pos])

theorem upper_of_cohomologyLength_eq_zero (z : ∀ n ≥ s.b₀, ∀ i < j, F.hl (n • S.deg) i = 0) (l : θ ≤ j * π - s.ε := by angles) : σ.Upper θ F :=
  (h.upper_of_U (s.upper_of_box (j := j) (fun _ m i l => cohomologyLength_eq_zero_of_mem_box (fun n b => z n (s.le_far.trans b) i l) m) le_rfl)).mono (by linarith [s.pos])

theorem between_of_cohomologyLength_eq_zero (z : ∀ n ≥ s.b₀, ∀ i ≠ 0, E.obj.hl (n • S.deg) i = 0) : σ.Between (-s.ε) s.ε E :=
  ⟨upper_obj.1 (h.upper_of_cohomologyLength_eq_zero (j := 0) fun n b i l => z n b i l.ne), h.below_of_cohomologyLength_eq_zero (j := 0) fun n b i l => z n b i l.ne'⟩

theorem below_of_exactAt (z : ∀ i > j, E.obj.ExactAt i) (l : (j + r) * π + s.ε ≤ θ := by angles) : σ.below θ E :=
  h.below_of_cohomologyLength_eq_zero (j := j + r) fun _ _ _ _ => S.cohomologyLength_eq_zero_of_exactAt (fun i _ _ => z i (by omega)) _

theorem upper_of_exactAt (z : ∀ i < j, F.ExactAt i) (l : θ ≤ j * π - s.ε := by angles) : σ.Upper θ F :=
  h.upper_of_cohomologyLength_eq_zero (j := j) fun _ _ _ _ => S.cohomologyLength_eq_zero_of_exactAt (fun i _ _ => z i (by omega)) _

theorem cohomologyDim_eq_zero_of_below (b : σ.below θ E) (j : ℤ) (l : θ + s.ε ≤ (j - r) * π) (n : ℤ) : E.obj.hl (n • S.deg) j = 0 :=
  nonpos_iff_eq_zero.1 <| (cohomologyDim_le_U ..).trans_eq <| boxCohomologyVanishesAbove_of_below (c := n) (j := j - 1) (h.turns_U.below b)
    (by push_cast; nlinarith [s.pos, Complex.neg_pi_lt_arg (1 + n - s.point), r.cast_nonneg (α := ℝ)]) _ (by simp [mem_box]) j (by omega)

theorem cohomologyDim_eq_zero_of_above (a : σ.above θ E) (j : ℤ) (l : (j + r) * π + s.ε ≤ θ) (n : ℤ) : E.obj.hl (n • S.deg) j = 0 :=
  nonpos_iff_eq_zero.1 <| (cohomologyDim_le_U ..).trans_eq <| boxCohomologyVanishesBelow_of_above (c := n) (j := j + 1) (h.turns_U.above a)
    (by push_cast; nlinarith [s.pos, Complex.arg_le_pi (s.point - n), r.cast_nonneg (α := ℝ)]) _ (by simp [mem_box]) j (by omega)

theorem exactAt_of_below (b : σ.below θ E) (j : ℤ) (l : θ + s.ε ≤ (j - r) * π) : E.obj.ExactAt j :=
  Cx.exactAt_of_cohomologyLength_eq_zero (a := 0) S.polarises (.of_forall fun n => by simpa using h.cohomologyDim_eq_zero_of_below b j l n)

theorem exactAt_of_above (a : σ.above θ E) (j : ℤ) (l : (j + r) * π + s.ε ≤ θ) : E.obj.ExactAt j :=
  Cx.exactAt_of_cohomologyLength_eq_zero (a := 0) S.polarises (.of_forall fun n => by simpa using h.cohomologyDim_eq_zero_of_above a j l n)

theorem row_le (E : FiniteComplexes X R) (j : ℤ) : S.row E.obj j ≤ .ofReal (s.C * σ.mass (σ.slice ((j - (r + 1)) * π) ((j + (r + 1)) * π) E)) := by
  have := s.le; have := two_le_pi
  grw [← h.size_le, size, ENNReal.ofReal_toReal (KeepsFin.fin (F := S.toLarge R) (σ.slice _ _ E).2).ne, esize_toLarge, ← Axes.tsum_le_finiteSupportSum, ← ENNReal.le_tsum j]
  refine Finset.sum_le_sum fun n _ => ?_
  grw [← natCast_zsmul, Cx.cohomologyLength_middle_le_add (FinPart.isExt_iff.1 (σ.isExt ((j + (r + 1)) * π) E)), h.cohomologyDim_eq_zero_of_above (σ.above_hi ..) j (by angles), add_zero,
    Cx.cohomologyLength_middle_le_add (FinPart.isExt_iff.1 (σ.isExt ((j - (r + 1)) * π) (σ.lo _ E))), h.cohomologyDim_eq_zero_of_below (σ.below_lo ..) j (by angles), zero_add]

end Standard

theorem eventually_turns (S : Polar X r) (g : X.G) : ∃ v, ∀ s : Scale r, v ≤ s.v → ∀ (R : Type) [Ring R] [Norm R] [Neumann R] [Algebra k R]
    (σ : Stability (FiniteComplexes X R)), S.Standard s σ → σ.Turns σ.toSlicing (FinPart.map (Cx.twist X R g)).obj s.ε := by
  choose M ind using S.axes.exists_twist_induction
  refine ⟨M g + M (-g), fun s l R _ _ _ _ σ h => ?_⟩
  have := s.pos
  have low g (l : M g ≤ s.v) : σ.Lowers σ.toSlicing (FinPart.map (Cx.twist X R g)).obj s.ε := fun θ E a => by
    have u := ind g R ((S.toLarge R).obj E.obj) (-1) (fun X => (s.lines R).Upper (θ - s.ε / 8 - s.ε / 16) ((Axes.up r R).obj X))
      (fun _ _ _ t => (t.map (Axes.up r R)).upper₂) (fun _ _ i u => u.retract (i.map _))
      (fun _ u => (u.shift (-1)).of_iso (((Axes.up r R).commShiftIso (-1 : ℤ)).app _).symm) fun n b =>
        ((s.turns_diagonal R (n := n) (by omega)).above (h.turns_U.above a)).upper.of_iso
          (((S.axes.twistU R n).app _).symm ≪≫ (Axes.up r R).mapIso ((S.axes.toSpace.pushTwist R n _ rfl).app _))
    exact upper_obj.1 (h.upper_of_U (u.of_iso ((S.axes.U R).mapIso ((S.toLargeTwist R g).app E.obj).symm))).mono
  refine ⟨(raises_iff_lowers fun A B => ?_).2 (low (-g) (by omega)), low g (by omega)⟩
  have e := (Cx.twistAdd X R (-g) g 0 (by simp) ≪≫ Cx.twistZero X R).app B.obj
  rw [FinPart.perp_iff, FinPart.perp_iff, ← Perp.map_iff (Cx.twist X R g) (A := A.obj)]
  exact ⟨(·.of_iso (.refl _) e.symm), (·.of_iso (.refl _) e)⟩

end GaussianCohomology.Cut.Polar
