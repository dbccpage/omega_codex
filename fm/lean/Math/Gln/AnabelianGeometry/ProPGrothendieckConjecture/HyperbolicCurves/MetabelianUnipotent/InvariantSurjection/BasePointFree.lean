import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.Propositions.IsolatedRows
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.MetabelianUnipotent.InvariantSurjection.FourPointsIndependent
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Assembly.Open.Part01

noncomputable section
namespace ProPGrothendieck.HyperbolicCurves
open ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.SurfaceActionLimitTower
open scoped Pointwise
section
variable {p : ℕ} [Fact p.Prime] {X : ClosedCurveField p} (hp : p ≠ 2) {Q : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
  {A : Cu X Q} (tg : A.IsProPGroupOfCurve₂) (inj : ∀ l, NodalCurveWithGroup.IsCharacterCocyclePair ⊤ 1 l → A.bz 1 l = 0 → l = 0)
include hp tg inj
theorem z1_g0 {L : IntermediateField (Qb p) X.Ω} (eL : X.PointwiseFixingSubgroup L = co_sub A.mp ⊤) (tL : A.t ∈ L) {g : ℕ} (gn : IsFunctionFieldOfGenus (Qb p) L g) : g = 0 := by
  have h := co_rc0 A.mp ⊤
  have hJ : ∀ s, s ∈ X.PointwiseFixingSubgroup L ↔ s ∈ A.LayerAutomorphismSet (⊤ : OpenSubgroup Q).toSubgroup := fun s => eL ▸ Iff.rfl
  replace h : IsUnramifiedContinuousRep X A.t A.B (X.PointwiseFixingSubgroup L) (n := 0) 1 := eL ▸ h
  obtain ⟨b, li, hb⟩ := (fv_holds p X hp _ _ L g tL A.mp.ne gn h).2
  by_contra g0
  let i : Fin g := ⟨0, Nat.pos_of_ne_zero g0⟩
  obtain ⟨k, z⟩ := (hb (b i)).2 ⟨Pi.single i 1, fun s _ => by simp [Pi.single_apply]⟩
  obtain ⟨r, a, d, d1, d2⟩ := f3_of f1_holds f2_holds p X hp _ _ _ _ k (fun s m => A.mp.ft ((hJ s).1 m).1) A.mp.ne z
  obtain ⟨c, c1, c2⟩ := class_descends_of_unramified_off_cusps (O := ⊤) tg hJ k fun V v _ s m e => by simp [d2 s m, (d1 _).2.2 V v s m e]
  have := inj c c1 (funext fun V => (homomorphismSpace_cr_of_rc (corner_entry_of_base_of_fieldNaturality padicSimpson_w0 fieldNaturality_holds) hp h c2 V.2).trans (z V V.2))
  exact li.ne_zero i (funext fun s => by rw [← c2 s s.2, this]; rfl)
variable {r : ℕ} {x : Fin (r + 1) → Q} (r1 : 1 ≤ r) (fr : Fr p ⊤ x)
include r1 fr
theorem z1_cs : ∃ V, A.IsCuspPlace V := by
  by_contra nc
  have on := (galoisActionAndLayers_holds p X hp Q A tg).1
  have h := co_rc0 A.mp ⊤
  obtain ⟨-, L, ⟨T, eT⟩, eL, sL, -⟩ := (kummerCocyclesFixedFields_of_hypothesis padicSimpson_w0 p X hp).2.2 A.t (co_sub A.mp ⊤) h.1 (fun s m => mem_Fx_insert_iff.2 ⟨mem_Fx_singleton_iff.1 (A.mp.ft m.1), h.2.2.1 m⟩) (homomorphismSpace_gm_of_rc h)
  have tL : A.t ∈ L := sL.ge fun s m => mem_Fx_singleton_iff.1 (A.mp.ft m.1)
  obtain ⟨g, gn⟩ := exists_gn_of_fg_of_ne_bot ⟨T, eT⟩ fun e => h.1 (isAlgebraic_Qb_iff_mem_Cs.2 (IntermediateField.mem_bot.1 (e ▸ tL)))
  obtain rfl := z1_g0 hp tg inj eL tL gn
  have st : ∀ {W : X.ValuationRings} {s}, IsPlaceTrivialOnConstants ℚ_[p] W → s ∈ A.J → s • W = W → A.π s = 1 := fun v a b => by_contra fun c => nc ⟨_, v, _, a, b, c⟩
  obtain ⟨n, V, s, y, rp, cg, -, -, pg⟩ := inertia_presentation_of_base padicSimpson_w0 curveGroupComparison_holds p X hp A.t A.B L 0 tL A.mp.ne gn (eL ▸ h)
  obtain ⟨z, e, -⟩ := (exponentialLogarithm_ec_holds p Q ⊤ r x hp r1 fr).2.2.2.1 1 1 ⟨continuousOn_const, continuousOn_const, rfl, by simp⟩
  obtain ⟨a, a1, a2⟩ := on (x 0)
  have b := (pg (_ ∘ A.π) (eL ▸ affine_matrix_cocycle_comp_openSubgroup A.mp ⊤ z)).2.1 a (eL.ge ⟨a1, trivial⟩)
  rw [Subsingleton.elim (_ ∘ y) 0, show (_ ∘ A.π) ∘ s = 0 from funext fun i => by
    simpa [st (pl_of_pm_homomorphismSpace (rp.1 i).choose_spec.choose_spec) (eL.le (cg i).1).1 (cg i).2.1] using is_c1 z, Function.comp_apply, a2, show ec ⊤ x 1 1 (x 0) = 1 from congrFun e 0] at b
  norm_num at b
theorem z1_mc : ∃ (a b : Fin 0 → Q) (y : Fin (r + 1 + 1) → Q), A.IsCuspMarking ⊤ a b y := by
  have cs := z1_cs hp tg inj r1 fr
  have tg' := tg
  obtain ⟨M, C, k, G, hJ, hI⟩ := tg'
  obtain ⟨g, n, a, b, y, mc⟩ := exists_mc_of_normal_of_cusp (O := ⊤) hp G hJ hI fr.1 cs
  obtain ⟨L, -, -, -, hO, eL⟩ := mk_fld hJ hI G fr.1
  obtain ⟨L', e, gn⟩ := mc.2.1
  obtain rfl : L' = L := SetLike.coe_injective (e.trans eL.symm)
  obtain rfl := z1_g0 hp tg inj (Subgroup.ext fun s => (hO s).symm) (e.ge fun s m => mem_Fx_singleton_iff.1 (A.mp.ft m.1)) gn
  obtain rfl : n = r + 1 := by have := mk_rk mc.1.1 fr; omega
  exact ⟨a, b, y, mc⟩
end
theorem z1_four : A0' fun p _ X _ _ _ A _ _ => (∀ V, ∃ G, A.Lw ⊤ G ∧ A.IsRegularAtPlace ⊤ G V) ∧ (∀ V : A.P, ∃ G, A.Lw ⊤ G ∧ X.ev V G ≠ 0) ∧
    ∀ (V : Fin 4 → A.P) (a : Fin 4 → Qb p), (∀ i j, A.AreConjugatePlaces₂ ⊤ (V i) (V j) → a i = a j) → ∃ G, A.Lw ⊤ G ∧ ∀ i, X.ev (V i) G = a i := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj
  obtain ⟨a, b, y, mc⟩ := z1_mc hp tg inj r1 fr
  obtain ⟨h1, h2⟩ := z1_i4 hp A mc (by omega)
  exact ⟨h1, fun V => (h2 (fun _ => V) 1 fun _ _ _ => rfl).imp fun _ k => ⟨k.1, (k.2 0).trans_ne one_ne_zero⟩, h2⟩
theorem z1_holds : Z1 := by
  rintro p _ X hp Q _ _ _ _ _ _ A _ r x r1 fr rfl tg r5 inj
  obtain ⟨h1, h0, h2⟩ := z1_four p X hp Q A _ r x r1 fr rfl tg r5 inj
  refine formInjectivity_statement_holds p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg fun n G T S s e => ?_
  obtain ⟨a, m, V, k1, k2, k3, -⟩ := g0_of j_R p X hp Q A ⟨⊤, Subgroup.normal_top⟩ tg h1 h0 n G T S s e
  refine ⟨a, m, V, k1, k2, k3, fun j i n => ?_⟩
  obtain ⟨F, f1, f2⟩ := h2 (V ∘ Fin.cons j i) (fun k => if (Fin.cons j i : Fin 4 → Fin m) k = j then 1 else 0) fun u v c => by rw [k2.2.1 _ _ c]
  exact ⟨F, f1, (f2 0).trans_ne (by simp), fun k => (f2 k.succ).trans (if_neg fun e => n ⟨k, e⟩)⟩
end ProPGrothendieck.HyperbolicCurves
