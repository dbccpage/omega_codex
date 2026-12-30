import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.WeightOneClasses.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.DiscBounds.BoundOffZeros

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open Filter ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open scoped Pointwise
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} {Q : Type} [Group Q] [TopologicalSpace Q] {A : Cu X Q} {B : Set (Qb p)} {h : A.B ⊆ B} {f : B.Finite} {G : X.Ω}
theorem valuation_goodForm_eq_one_of_enlargeMarkedValues (hp : p ≠ 2) (g : (A.enlargeMarkedValues B h f).Gd ⊤ G) (V : A.P) (b : X.ev V A.t ∈ B) : V.1.valuation G = 1 := by
  have pm : IsParameterWithDlog A.t B V _ _ := .inl ⟨⟨V.2.1, V.2.2.1, b⟩, rfl, rfl⟩
  obtain ⟨m, k⟩ := g.1.2.2 V _ _ pm
  have lt := k.resolve_left fun ⟨_, s, a, e, n⟩ => n (A.mp.ur V V.2 s a e)
  obtain ⟨-, u1, -, u3⟩ := (g.2.1 V _ _ pm).resolve_left (not_not.2 ((ev_eq_zero_iff_valuation_lt_one V.2.1 m).2 lt))
  have e := (valuation_le_valuation_local_parameter (A := A) (O := ⊤) hp V u1 lt).antisymm (u3 _ (fun s o => by
    have := mem_Fx_insert_Cs_iff.1 (re_le A.mp.rc A.mp.ft o.1)
    rw [map_sub, this.1, this.2]) (valuation_sub_placeValue_lt_one V.2.1 V.2.2.1))
  rwa [map_mul, mul_eq_left₀ ((map_ne_zero _).2 (sub_ne_zero.2 fun o => A.mp.rc.1 (isAlgebraic_Qb_iff_mem_Cs.2 ⟨_, o.symm⟩)))] at e
theorem goodForm_of_enlargeMarkedValues (hp : p ≠ 2) (g : (A.enlargeMarkedValues B h f).Gd ⊤ G) : A.Gd ⊤ G := by
  have pm : ∀ {V w w'}, IsParameterWithDlog A.t A.B V w w' → IsParameterWithDlog A.t B V w w' := fun k => k.imp_left fun k => ⟨PP_mono h k.1, k.2⟩
  refine ⟨⟨g.1.1, fun V => ?_, fun V w w' k => g.1.2.2 V w w' (pm k)⟩, fun V w w' k => g.2.1 V w w' (pm k), fun V z => ?_⟩
  · by_cases b : X.ev V A.t ∈ B
    · exact ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 (valuation_goodForm_eq_one_of_enlargeMarkedValues hp g V b)).1
    · exact g.1.2.1 ⟨V, V.2.1, V.2.2.1, b⟩
  · exact g.2.2 ⟨V, V.2.1, V.2.2.1, fun b => ((valuation_eq_one_iff_mem_and_ev_ne_zero V.2.1).1 (valuation_goodForm_eq_one_of_enlargeMarkedValues hp g V b)).2 z⟩ z
theorem z5t_holds : Z5T := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj P _ _ _ _ _ _ A₀ y u t0 fr₀ uq mt B h f l m V G G₀ a1 a2 a3 a4 a5 a6 a7 a8
  have gd := goodForm_of_enlargeMarkedValues hp a7
  obtain ⟨n, a, H, k⟩ := ((co_holds p X hp _ _ _ _ _ A₀.mp ⊤).2 1 _ (uq.1 l a4.1).1).2.2.1 rfl
  have := (zeros_lemma_holds p X hp _ _ A₀.mp.rc.1 A₀.mp.rc.2.1).1 (fun W => A₀.bz 1 (u l) W - X.ev W G₀) ⟨n + 1, Fin.cons (-1) a, Fin.cons G₀ H, fun W =>
    ⟨Fin.cases (gd.1.2.1 W) (k W).1, by simp [Fin.sum_univ_succ, (k W).2, neg_add_eq_sub]⟩⟩
    ((zeros_lemma_holds p X hp _ _ A₀.mp.rc.1 f).2.1.mono fun _ o => by
      obtain ⟨W, _, e⟩ := o
      exact ⟨⟨W, PP_mono (Set.compl_subset_compl.2 h) W.2⟩, sub_eq_zero.2 (a8 W), e⟩)
  obtain ⟨z, z0, q⟩ := mt l m V G G₀ a1 a2 a3 a4 a5 a6 gd fun W => sub_eq_zero.1 (congrFun this W)
  refine ⟨fun j => ⟨z j, (z j).2.1, (z j).2.2.1, fun b => ((valuation_eq_one_iff_mem_and_ev_ne_zero (z j).2.1).1 (valuation_goodForm_eq_one_of_enlargeMarkedValues hp a7 _ b)).2 (z0 j)⟩, z0, fun j k => ?_⟩
  obtain ⟨c, d, S, fS, e⟩ := q j k
  exact ⟨c, d, S, fS, fun s o g g' w => e s o g g' (Fin.forall_fin_two.2 ⟨w 0, w 1⟩)⟩
end ProPGrothendieck.HyperbolicCurves
