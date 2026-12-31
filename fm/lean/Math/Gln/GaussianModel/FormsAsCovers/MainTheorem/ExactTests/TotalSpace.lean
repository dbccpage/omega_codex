import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.StripCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GraphContinuity.GluedTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FinerCover.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.TotalSpaceSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.BandIntersections

noncomputable section

namespace FormsAsCovers.Summit.Total

open Filter Topology NumberField FormsAsCovers.Infinity
open Grand (HasField Fld frank fdeg Arith resGL)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsGauss Pair)
open FormsAsCovers.Infinity.True (IsFamily IsSmoothCusp IsAllowed AreBandCutoffProfiles)
open FormsAsCovers.Tests.Cusp (weight)
open FormsAsCovers.Cover.Model (Special)
open FormsAsCovers.Summit.Exact (TubeFamily Suite Positions Pulls graphOf)

variable {n k : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)]
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {v : {w : InfinitePlace (Fld n) // w.IsComplex}} {i : 𝓞 (Fld n)}

variable (ι) in
structure Bases.Suits (B : Bases n) : Prop where
  bases : ∃ t l, FormsAsCovers.Near.Copy.IsBases B.i B.K t l
  same : True.Tubes.Matches B.K ι

theorem exists_suits (hi : i * i = -1) (two : fdeg n = 2) (e : ∀ g a b, (ι g a b).2 v = g a b) : ∃ B : Bases n, B.Suits ι :=
  let ⟨i, K, t, l, hi, bases, same⟩ := True.Tubes.exists_bases hi two e
  let ⟨K', rot⟩ := FormsAsCovers.Boundary.Leaf.exists_acting (n := Graph.base n) (k := 1) hi two
  ⟨⟨i, hi, two, K, K', bases.rot, rot⟩, ⟨t, l, bases⟩, same⟩

variable {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {X : Surface L n} (T : Total 𝓖 𝓗 X)

variable (k) in
abbrev moved : Positions T.P k → Pair n := Exact.moved k fun p => (T.place p).1

theorem eventually_moved : ∀ᶠ k in atTop, IsFamily (T.moved k) := Exact.eventually_family ⟨T.places.chains, T.places.dets, T.good⟩

theorem isPhased {N ε} {A : TubeFamily N (T.moved k) ε} (e : A.K = T.bases.K) : A.HasAlignedArguments T.bases.K' :=
  ⟨⟨_, T.bases.hi, T.bases.rot'⟩, T.ε, T.pos, T.δ₀, fun q => e ▸ Exact.scale_inPhasePairs T.bases.two (T.mem_pairs q.2) q.1⟩

variable (ι k) in
def HasTestFamilies (o : ℕ) : Prop := ∃ N₀ ≠ 0, ∀ N [NeZero N], N₀ ∣ N → ∀ {J : Type} [Fintype J] [Nonempty J] {μ : J → _} {φ : J → _},
  (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) → ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N (T.moved k) ε,
    ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V, A.IsBand o ψ V ∧ ∀ κ, ∃ S : Suite A V (fun a => weight N (φ a) (ρ ·)) o κ,
      ∀ a, (S.ζ a).HasGraphs (T.moved k) (fun q => (T.moved k q).chain.z) V (fun q => graphOf T.bases.K' (T.moved k q).det) S.H S.Z κ (frank n - 1)

theorem hasSuites (suits : T.bases.Suits ι) (family : IsFamily (T.moved k)) (o : ℕ) : T.HasTestFamilies k ι o := by
  obtain ⟨⟨t, l, bases⟩, same⟩ := suits
  obtain ⟨N₀, ne, h⟩ := Exact.exists_suite T.bases.hi T.bases.two T.rank (same.entry ⟨Classical.ofNonempty, same.complex.1 _⟩) family bases same o
  obtain ⟨M, h⟩ := eventually_atTop.1 h
  refine ⟨N₀ * (M + 1), by positivity, fun N _ dvd J _ _ μ φ form => ?_⟩
  filter_upwards [h N (M.le_succ.trans (Nat.le_of_dvd (NeZero.pos N) (dvd_of_mul_left_dvd dvd))) form] with ε ⟨A, eq, h⟩
  exact ⟨A, h.mono fun _ h _ _ pro => (h pro).imp fun _ => .imp_right fun h κ => (h κ).imp fun _ h a => h a (dvd_of_mul_right_dvd dvd) _ (T.isPhased eq.2.2)⟩

variable (ι k) in
def HasContinuousTestFamilies (o : ℕ) : Prop := ∃ N₀ ≠ 0, ∀ N [NeZero N], N₀ ∣ N → ∀ {J : Type} [Fintype J] [Nonempty J] {μ : J → _} {φ : J → _},
  (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) → ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N (T.moved k) ε,
    ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V, A.IsBand o ψ V ∧ ∀ κ, ∃ S : Suite A V (fun a => weight N (φ a) (ρ ·)) o κ,
      ∀ a, (S.ζ a).HasSmallDefect (T.moved k) V S.H S.Z κ ∧
        (S.ζ a).HasGraphs (T.moved k) (fun q => (T.moved k q).chain.z) V (fun q => graphOf T.bases.K' (T.moved k q).det) S.H S.Z κ (frank n - 1)

theorem hasCalmSuites (suits : T.bases.Suits ι) (family : IsFamily (T.moved k)) (o : ℕ) : T.HasContinuousTestFamilies k ι o := by
  obtain ⟨⟨t, l, bases⟩, same⟩ := suits
  obtain ⟨N₀, ne, h⟩ := Exact.exists_band_classes T.bases.hi T.bases.two T.rank (same.entry ⟨Classical.ofNonempty, same.complex.1 _⟩) family bases same o
  obtain ⟨M, h⟩ := eventually_atTop.1 h
  refine ⟨N₀ * (M + 1), by positivity, fun N _ dvd J _ _ μ φ form => ?_⟩
  filter_upwards [h N (M.le_succ.trans (Nat.le_of_dvd (NeZero.pos N) (dvd_of_mul_left_dvd dvd))) form] with ε ⟨A, eq, h⟩
  exact ⟨A, h.mono fun _ h _ _ pro => (h pro).imp fun _ => .imp_right fun h κ => (h κ).imp fun _ h a => 
    (h a (dvd_of_mul_right_dvd dvd)).imp_right (· _ (T.isPhased eq.2.2))⟩

theorem exists_hasSuites (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) (e : ∀ g a b, (ι g a b).2 v = g a b) {Z : GaussianFoundations.Flow}
    (C : GaussianFoundations.Integers.Cover (Grand.thetaCode L) Z) (lie : Z.Lie) : ∃ (𝓖 : Grand.Setting L n) (𝓗 : _) (X : _) (T : Total 𝓖 𝓗 X),
      C.field ≤ X.F.field ∧ Nonempty T.counted.Atlas ∧ ∀ᶠ k in atTop, IsFamily (T.moved k) ∧ ∀ o, T.HasTestFamilies k ι o :=
  let ⟨B, suits⟩ := exists_suits hi two e
  let ⟨𝓖, 𝓗, X, T, _, _, le, _, eq, atlas⟩ := nonvacuous n rank C lie Classical.ofNonempty B
  ⟨𝓖, 𝓗, X, T, le, atlas, T.eventually_moved.mono fun _ h => ⟨h, T.hasSuites (eq ▸ suits) h⟩⟩

open FormsAsCovers.Period FormsAsCovers.Close in
theorem exists_target_hasSuites (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n) (e : ∀ g a b, (ι g a b).2 v = g a b) {Z : GaussianFoundations.Flow}
    {W : GaussianFoundations.Integers.Cover (Grand.thetaCode L) Z} {Λ : _root_.LanglandsGroupTheory.Labels W (Fld n)} {Fr} (abs : _root_.LanglandsGroupTheory.IsAbsolute W) (true : Λ.IsTrue (Fast.ordinary L n))
    (frob : AreFrobenius Λ Fr) (𝓗 : Grand.Setting L (Graph.base n)) {m} (uses : ∀ s ∈ 𝓖.sights, s.UsesOnly m) (left : 𝓖.SeesLegs) (right : 𝓗.SeesLegs) {G : Ground L n}
    (full : G.IsFull) (C : ℕ → LieCover Λ) (finite : ∀ j, ((C j).q '' {w | (C 0).q w = 1}).Finite) : ∃ (X : _) (T : Total 𝓖 𝓗 X),
      T.ground = G ∧ T.IsTarget ∧ (∀ j bad, (C j).IsUnder Fr bad T) ∧ ∀ᶠ k in atTop, IsFamily (T.moved k) ∧ ∀ o, T.HasTestFamilies k ι o := by
  obtain ⟨⟨B, suits⟩, bad, onto⟩ := And.intro (exists_suits hi two e) (exists_surjective_nat (Finset (GaussianFoundations.Ideles.Place (Fld n))))
  obtain ⟨X, T, ground, rfl, target, under⟩ := LieCover.exists_target abs true frob 𝓗 rank B uses left right full (C ·.unpair.1) (bad ·.unpair.2) fun j => by
    rw [Nat.unpair_zero]; exact finite _
  refine ⟨X, T, ground, target, fun j => onto.forall.2 fun s => ?_, T.eventually_moved.mono fun _ h => ⟨h, T.hasSuites suits h⟩⟩
  exact (Nat.unpair_pair j s).subst (motive := fun x => (C x.1).IsUnder Fr (bad x.2) T) (under _)

variable (k) in
def translate (s : ℝ) (g : Special n) : T.P × ℝ → Positions T.P k × ℝ := Prod.map (Exact.place k s <| g • ·) id

@[simp] theorem translate_one (s) : T.translate k s 1 = Prod.map (Exact.place k s) id := by simp [translate]

theorem pulls_translate (s g) : Pulls (T.translate k s g) := ((Exact.pulls_place s).comp (σ := (g • · : T.P → T.P)) fun _ => T.moves.convex g).map

theorem moved_translate (s g x) : (T.moved k (T.translate k s g x).1).chain = resGL n g.toGL • (T.moved k (T.translate k s 1 x).1).chain ∧
    (T.moved k (T.translate k s g x).1).det = (T.moved k (T.translate k s 1 x).1).det :=
  Exact.scale_moved (p := (T.place ((1 : Special n) • x.1)).1) (q := (T.place (g • x.1)).1) s (by simp [T.moves.eq]) (by simp [T.moves.eq])

theorem eventually_steady {Q Ω θ H κ d} (h : Exact.IsSteady (T.moved k) Q Ω θ H κ d) (base : Q.FactorsThrough (T.moved k · |>.det)) {ε} (pos : 0 < ε) :
    ∀ᶠ g : Special n in 𝓝 1, ∀ (s) (Y : Type) [Divisors Y] (τ : Y → T.P × ℝ), Pulls τ → letI σ g := T.translate k s g ∘ τ
      ∀ C : Y → ℝ, IsConvex (-C) → (∀ y, 0 < C y → C y ≤ Q (σ 1 y).1 ∧ σ 1 y ∈ Ω ∧ σ g y ∈ Ω) → ∀ᶠ F in (FormsAsCovers.Near.Copy.whole Y).rich,
        Exact.Fit κ F → ∀ R ≥ (1 : ℝ), R • F.H - H ∘ σ 1 ∈ F.Nef → R • F.H - H ∘ σ g ∈ F.Nef →
          ∀ᶠ j in atTop, Exact.NormNear F (fun y => Q (σ 1 y).1) C ((θ j).rename (· ∘ σ 1) - (θ j).rename (· ∘ σ g)) (ε * R ^ d) := by
  have lim : Tendsto (fun g : Special n => resGL n g.toGL) (𝓝 1) (𝓝 1) :=
    (Continuous.comp (g := resGL n) (by apply Grand.continuous_restrictScalarsGL) Matrix.SpecialLinearGroup.continuous_toGL).tendsto' _ _ (by simp)
  filter_upwards [lim.eventually (h ε pos)] with g h s Y _ τ pulls
  exact h (Grand.restrictScalarsGL_mem ..) Y _ _ ((T.pulls_translate s 1).comp pulls) ((T.pulls_translate s g).comp pulls) fun y =>
    have e := T.moved_translate (k := k) s g (τ y); ⟨e.1, e.2, rfl, base e.2⟩

end FormsAsCovers.Summit.Total

namespace FormsAsCovers.Graph.Covered.Seen

open Filter Topology Grand Grand.Limit NumberField FormsAsCovers.Summit

variable {n N k o : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [CoverPlaces n P]

theorem frequently_pole {D : P → ℝ} (div : IsDivisor D) (h : ∃ᶠ p in horizontal P, 0 < D p) : ∃ᶠ p in almost P, 0 < pole p ∧ 0 < D p := fun null => h <| by
  have dz := (convex_pole (P := P)).isDivisor; have pz (p : P) : 0 ≤ pole p := Chain.z_nonneg _
  have dD := div.max .zero; have dE := dz.min dD
  have apart := cl_mul_cl (dz.sub dE) (dD.sub dE) fun p => by grind
  have zero := deg_eq_zero dE (fun p => le_min (pz p) (le_max_right ..)) (null.mono fun p _ => by have := pz p; grind)
  rw [cl_sub, cl_sub] at apart
  refine (@almost_nonpos _ P (fibreMeets P) D fun H _ ε pos => ⟨_, dD, fun _ => le_max_right .., fun _ => le_max_left .., ?_⟩).mono fun _ => not_lt.2
  refine le_of_eq_of_le (.trans (congrArg (deg (P := P)) ?_) (zero ((cl pole + (cl fun p => max (D p) 0) - cl fun p => min (pole p) (max (D p) 0)) * ∏ i, cl (H i)))) pos.le
  change cl pole * ((cl fun p => max (D p) 0) * ∏ i, cl (H i)) = _
  linear_combination (∏ i, cl (H i)) * apart

variable [NeZero n] [NeZero N] [IsGauss (Fld n)] {ε : ℝ} {ψ : ℝ → ℝ}

theorem frequently_deep {Y : Shtukas n} (numbers : HasNumbers P Y.numbers) (h : Infinity.True.IsFamily (pair : P → _))
    {A : Exact.TubeFamily N (Exact.moved k (pair : P → _)) ε} {V} (band : A.IsBand o ψ V) (cont : Continuous ψ) (nonneg : 0 ≤ ψ) (pos : 0 < ψ 0) (s l : ℝ) :
    ∃ᶠ p in almost P, 0 < pole p ∧ 0 < V (Exact.place k s p) - l * pole p := by
  have near : ∀ᶠ g in 𝓝 (Exact.shrink n (-s)).1, 0 < ψ (Tube.position g - s) :=
    (cont.tendsto _ |>.comp (((𝔸.continuous_absDet.tendsto _).log (𝔸.absDet_pos _).ne').neg.sub_const s)).eventually_const_lt
      (show 0 < ψ (Tube.position (Exact.shrink n (-s)).1 - s) by simpa [Exact.shrink_position])
  refine frequently_pole (IsDivisor.sub ((IsConvex.isDivisor (Exact.pulls_place s band.concave)).neg.congr fun _ => neg_neg _) (convex_pole.isDivisor.const_mul l))
    ((frequently_tube (N := 1) _ numbers (Exact.shrink n (-s)).2 (Tests.Flat.eventually_frame (Subtype.prop _) near)).mp ?_)
  filter_upwards [horizontal_pole (P := P), eventually_countable_forall.2 (eventually_horizontal_chainWeight_eq_zero (P := P))] with p z zp ⟨_, frame, stays, _⟩
  obtain ⟨g, (on : 0 < ψ _), lin, eq⟩ := frame _ (pair p).fixed stays
  rw [← eq] at stays
  obtain ⟨⟨a, le⟩, -⟩ := h.tropical p g lin stays
  have := NeZero.mk A.ne
  have zero m [NeZero m] : (Exact.scale s (pair p)).det.zp m = 0 := by rw [Infinity.True.Base.zp_det_eq_zp_chain, Exact.scale_chain_coordinate, zp]
  have finite : IsFinite (Exact.scale s (pair p)).det :=
    ((pair p).isFinite_det.2 (isFinite_of_stays (h := ⟨g, lin⟩) stays)).imp (Chain.smul_z ..).trans fun e => by rw [Summit.Near.scale_mirror, e, mul_zero]
  have sum : graph (Exact.scale s (pair p)).det _ * ψ _ ≤ 4 * (2 * V (Exact.place k s p)) + ((Exact.scale s (pair p)).det.zp N + (Exact.scale s (pair p)).det.zp A.d) :=
    le_hasSum (band.strict.hasSum (q := Exact.place k s p) finite) (Tube.position g - s)
      fun _ _ => mul_nonneg (graph_nonneg ..) (nonneg _)
  rw [Exact.scale_graph, sub_add_cancel, zero, zero] at sum
  have : 0 < graph (pair p).det (Tube.position g) := by
    unfold Tube.term at le
    linarith [stays.duration_pos, show 0 ≤ Tube.left _ a from stays.age_nonneg _, show 0 ≤ Tube.right _ a from stays.mirror.age_nonneg _]
  rw [z]; linarith [mul_pos this on]

end FormsAsCovers.Graph.Covered.Seen

namespace FormsAsCovers.Summit.Total

open Filter Topology NumberField
open Grand (HasField Fld Arith)
open FormsAsCovers.Summit.Exact (TubeFamily graphOf)

variable {n N k o : ℕ} [HasField n] [NeZero n] [NeZero N] [IsPrincipalIdealRing (𝓞 (Fld n))] [Graph.IsGauss (Fld n)] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {X : Surface L n} (T : Total 𝓖 𝓗 X) {ε : ℝ} {ψ : ℝ → ℝ}

theorem exists_graph (family : Infinity.True.IsFamily (T.moved k)) {A : TubeFamily N (T.moved k) ε} {V} (band : A.IsBand o ψ V) (cont : Continuous ψ) (mem : ψ ∈ Set.Icc 0 1)
    (pos : 0 < ψ 0) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (s : ℝ) : ∃ β : ℂ, ‖β‖ ∈ Set.Icc 4⁻¹ 4 ∧ ∀ w > 0, ∀ l ≥ 1, ∃ Q,
      Exact.IsStrip (fun q => (T.moved k q).chain.z) V (fun q => graphOf T.bases.K' (T.moved k q).det) β w l Q ∧ Q.FactorsThrough (T.moved k · |>.det) ∧
        ∃ᶠ p in Graph.almost T.P, 0 < Q (Exact.place k s p) := by
  let z p := (T.moved k (Exact.place k s p)).chain.z
  let graph p := graphOf T.bases.K' (T.moved k (Exact.place k s p)).det
  let F (l : ℕ) := Graph.almost T.P ⊓ 𝓟 {p | 0 < z p ∧ l * z p < V (Exact.place k s p)}
  have : (⨅ l, F l).NeBot := iInf_neBot_of_directed' (Antitone.directed_ge fun a b le => inf_le_inf_left _ <| principal_mono.2 fun p h =>
    ⟨h.1, (mul_le_mul_of_nonneg_right (Nat.cast_le.2 le) h.1.le).trans_lt h.2⟩) fun l => frequently_iff_neBot.1 <| by
      let _ := T.coverPlaces
      simp only [z, Exact.scale_z]
      exact (Graph.Covered.Seen.frequently_deep (n := n) (P := T.P) (Near.Volume.hasNumbers T) ⟨T.places.chains, T.places.dets, T.good⟩ band cont mem.1 pos s l).mono
        fun _ => .imp_right sub_pos.1
  have deep (l : ℕ) : ∀ᶠ p in ⨅ l, F l, 0 < z p ∧ l * z p < V (Exact.place k s p) := mem_iInf_of_mem l (mem_inf_of_right (mem_principal_self _))
  have compact : IsCompact {β : ℂ | ‖β‖ ∈ Set.Icc 4⁻¹ 4} :=
    (isCompact_closedBall 0 4).of_isClosed_subset (isClosed_Icc.preimage continuous_norm) fun _ h => mem_closedBall_zero_iff.2 h.2
  obtain ⟨β, ring, cluster⟩ := compact.exists_mapClusterPt (f := ⨅ l, F l) (u := graph) <| tendsto_principal.2 <| (deep 1).mono fun p h =>
    (band.graph_mem T.bases.hi T.bases.two T.bases.rot' near mem.2 h.1 (by simpa only [Nat.cast_one, one_mul] using h.2)).2.2
  refine ⟨β, ring, fun w pw l one => ?_⟩
  obtain ⟨Q, strip, basic, cover⟩ := band.exists_strip T.bases.hi T.bases.two T.bases.rot' near mem.2 family β pw one
  refine ⟨Q, strip, fun _ _ e => neg_injective (Exact.factors_of_basic basic e), .filter_mono (f := ⨅ l, F l) ?_ (iInf_le_of_le 0 inf_le_left)⟩
  exact ((cluster.frequently (Metric.closedBall_mem_nhds β (ε := w / 8) (by positivity))).and_eventually (deep l)).mono fun p ⟨close, a, b⟩ =>
    (lt_max_iff.1 ((lt_min a (sub_pos.2 b)).trans_le (cover _ (mem_closedBall_iff_norm.1 close)))).resolve_right (lt_irrefl 0)

end FormsAsCovers.Summit.Total
