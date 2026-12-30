import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThickThinComparison
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.ThinStrictTransform
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.PatchHeights
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.CauchyConvergence.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.AllComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.BandAtInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.GroupContinuity.SlopeBound
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Purity.Torsion

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology NumberField FormsAsCovers.Infinity FormsAsCovers.Near.Copy FormsAsCovers.Tests.Space
open Grand (HasField Fld frank fdeg)
open Grand.Limit (Divisors IsConvex majorant majorant_pos)
open FormsAsCovers.Graph (IsGauss Pair)
open FormsAsCovers.Infinity.True (IsFamily IsSmoothCusp IsAllowed AreBandCutoffProfiles wider)
open FormsAsCovers.Tests.Cusp (weight)
open scoped Classical
variable {n N o k : ℕ} {κ : TheoryConstantsCost} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] {P J : Type} [Divisors P] {pr : P → Pair n} {ε : ℝ} {V : P → ℝ} {ψ : ℝ → ℝ}

structure Suite [NeZero N] (A : TubeFamily N pr ε) (V : P → ℝ) (F : J → Tests.Global.Lattices n N → ℝ) (o : ℕ) (κ : TheoryConstantsCost) where
  parts : J → Parts n A.δ
  ζ : J → Class P
  (H Z : P × ℝ → ℝ)
  B : ℝ
  splits (a) : A.Splits (parts a) (F a)
  valid (a) : (ζ a).IsValid (frank n - 1)
  finite (a) : (ζ a).Extends (fun p => (pr p).chain.z) (patch (A.patches (parts a)))
  convex : IsConvex H
  own : IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd Z
  nonneg : 0 ≤ Z
  dominates : ∀ u ∈ ({fun x => (pr x.1).chain.z, A.W ∘ Prod.fst ⊔ 0, point (V ∘ Prod.fst) Prod.snd} : Set _), (whole _).Dominates Z u
  pos : 0 < B
  exact (a) : (ζ a).IsExact V H Z κ (frank n - 1) B
  thin (a) : (ζ a).IsThin V H Z κ
  deep (a) : (ζ a).IsDeep (fun p => (pr p).chain.z) V (patch (A.patches (parts a))) H Z κ (frank n - 1)
  lean (a) : (ζ a).IsLean (fun p => (pr p).chain.z) V H Z κ (frank n - 1)
  slow (a) : (ζ a).IsSlow pr (fun p => (pr p).chain.z) (fun p => (pr p).chain.zp A.d₀) V H Z κ
  cauchy (a) : (ζ a).IsCauchy V H Z κ (frank n - 1)
  height : A.HasHeight
  purity (a) : A.HasHeight → ∃ p : (ζ a).Purity (fun p => (pr p).chain.z) V H Z κ (frank n - 1), IsConvex (Z - p.Z₀) ∧ Theta.IsTied (pr ∘ Prod.fst) Prod.snd p.Z₀ ∧
    letI Own := IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd; Own p.Z₀ ∧ Own (Z - p.Z₀)

theorem Suite.base [NeZero N] {A : TubeFamily N pr ε} {F : J → _} (S : Suite A V F o κ) : IsBase o (fun x : P × ℝ => (pr x.1).det) Prod.snd S.Z := S.own.1

def TubeFamily.HasAlignedArguments (A : TubeFamily N pr ε) (K' : Patch.Complexify (Graph.base n) 1) : Prop :=
  (∃ i : 𝓞 (Fld n), i * i = -1 ∧ K'.rot = Graph.GraphBandOrders.acting (Graph.base n) i) ∧ ∃ y > 0, ∃ δ : Circle, ∀ p, pr p ∈ Phase.inPhasePairs A.K K' y δ

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) (rank : 2 ≤ frank n)
  {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)

include two in
set_option maxHeartbeats 800000 in
theorem TubeFamily.IsBand.HasAnalysisAtInfinity.exists_class {A : TubeFamily N pr ε} {band : A.IsBand o ψ V} {f full τ Z} (scene : band.HasAnalysisAtInfinity f full τ Z) (drift : A.Drift) (roomy : 0 < ε ∧ A.IsWide) (h : IsFamily pr)
    (dom : ∀ u ∈ ({fun x => (pr (down x)).chain.z, A.W ∘ down ⊔ 0, point (V ∘ down) coord} : Set _), (whole _).Dominates Z.1 u) (κ : TheoryConstantsCost) [NeZero (frank n)] [NeZero N]
    (R : True.Tubes.Planar A.K (pr ∘ down)) (rounds : ∀ᶠ H in Polar.large _, Steady.Rounds R.labels (band.patches f) H) :
    ∃ c > (0 : ℝ), ∃ (ζ : Class P) (H B : _), letI Z := (Z.1 + c • Z.1) ∘ Inert.of; letI z p := (pr p).chain.z
      ζ.IsValid (frank n - 1) ∧ ζ.Extends z (patch (A.patches f)) ∧ IsConvex H ∧ ζ.IsExact V H Z κ (frank n - 1) B ∧ ζ.IsThin V H Z κ ∧ ζ.IsLean z V H Z κ (frank n - 1) ∧
      ζ.IsSlow pr z (fun p => (pr p).chain.zp A.d₀) V H Z κ ∧ ζ.IsCauchy V H Z κ (frank n - 1) ∧ (full → ζ.HasSmallDefect pr V H Z κ) ∧
      (∃ H' Z₀, IsConvex H' ∧ Theta.IsTied (pr ∘ Prod.fst) Prod.snd Z₀ ∧
        IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd Z₀ ∧ 0 ≤ Z₀ ∧ (A.HasHeight → ∃ p : ζ.Purity z V (H + H') Z κ (frank n - 1), p.Z₀ = Z₀)) ∧
      ζ.IsDeep z V (patch (A.patches f)) H Z κ (frank n - 1) ∧ (full → ∀ K', A.HasAlignedArguments K' → ζ.HasGraphs pr z V (fun p => graphOf K' (pr p).det) H Z κ (frank n - 1)) := by
  have U : Tests.Flat.IsUnits fun x => ((pr ∘ down) x).chain := ⟨(family_up h).chains.2, (family_up h).chains.3⟩
  have real : True.Tubes.IsTrue A.K band.tubes _ := pulls_down.isTrue A.real ..
  have patches i : (patch (band.patches f) i).IsValid (frank n - 1) := band.patch_eq f i ▸ (A.patch_valid f i).pull pulls_down
  have fine := (eventually_isFine real f U (pulls_down A.concave) κ.C κ.K fun i => (patches i).pieces_div (pulls_down.div (div_of_concave A.concave)) (fun _ => (f.gentle i).abs_le _)
    (point_div (pulls_down.div (div_of_concave band.concave)) unit_coord) le_sup_right (have k := isHalf_crest band.concave band.le; k.1.trans_le (sup_le_sup_right k.3 0))).and
      (True.Wall.eventually_tame isWhole (s := {coord ⊔ 0}) (Set.singleton_subset_iff.2 (Tests.Space.mem_div ((IsConvex.of_unit unit_coord).max .zero))) (by simp))
  obtain ⟨H, cH, large⟩ := ((scene κ.C κ.K).and (rounds.and fine)).and ((eventually_isEdge real f U (pulls_down A.concave) κ.C κ.K).and
    ((True.Wall.eventually_isWallAt band.tubes f isWhole U (pulls_down A.concave) (isWhole.div.1 (Subtype.prop _)) (isWhole.div.1 (Subtype.prop _)) real.close.choose_spec real.thom 0 κ.C
      (one_pos.trans_le κ.one_le) (isHalf_crest band.concave band.le)).and (True.eventually_setup (family_up h).chains κ.C)))
  have pulls := pulls_origin.comp (pulls_down (P := P))
  obtain ⟨⟨scene, rounds, fine, line⟩, edge, walls, F, ez, eH, dim⟩ := large (H + H ∘ origin ∘ down) ((pulls cH).congr (by simp))
  obtain ⟨q, m, _, eq, ⟨wide, wider'⟩, square, sound, ⟨g, _, eg, base⟩, leaf, labels, Z₀, ⟨own, tied⟩, plain, bowl, larger, narrow⟩ := scene F ez eH dim
  have pt := leaf.pointwise
  have retract : Retracts (wider F) (origin ∘ down) := ⟨pulls, rfl, fun _ => by rw [show (wider F).z = _ from ez]; rfl,
    (cH.const_mul zero_le_two).congr fun x => by
      rw [show (wider F).H = _ from eH]; show _ = 2 * (H x + H (origin (down x))) - (H (origin (down x)) + H (origin (down x))); ring⟩
  obtain ⟨c, pc, B, θ, built, ⟨steps, -, frozen⟩, computes, near⟩ := sound.exists_built pt (leaf.greens _ fun a => retract.enough (leaf.same a))
  obtain ⟨_, pB, each⟩ := id built
  choose l late ξ mem same trimmed null step _ using each
  obtain ⟨ζ, formula, linear, valid, ext⟩ := band.exists_class f (F := wider F) late eq ez trimmed
  obtain rfl := (funext same).trans formula.symm
  have more := (whole _).Convex.smul_mem pc.le Z.2
  have frames {u} (a : u ∈ (whole _).Convex) (b : Z.1 + c • Z.1 - u ∈ (whole _).Convex) : Frames κ F u τ (fun p => (pr p).chain.z) V A.W (Z.1 + c • Z.1) :=
    ⟨dim, ez, sound.div.1, sound.depth.2, band.concave, band.le,
      Set.forall_mem_insert.2 ⟨⟨add_mem (add_mem Z.2 more) a, b⟩, ez ▸ fun u m => (dom u m).mono (H' := Z.1 + c • Z.1) (by simpa)⟩⟩
  obtain ⟨one, other⟩ := And.intro (frames Z.2 (by simpa)) (frames more (by simp))
  have exact := isExact_of_near near dim valid (div_of_concave band.concave) sound.div.1 other.dom
  have good i : IsPatch (one.data sound) (band.patches f) (frank n - 1) i := ⟨patches i, fun _ => (f.gentle i).abs_le _,
    fun _ ne => min_le_min_left _ (sub_le_iff_le_add'.2 (band.tubes.data.band _ (f.support i _ ne)).2), edge _ ez eH dim rfl rfl sound pt i⟩
  have terms := A.patch_valid f
  refine ⟨c, pc, ζ, _, B, valid, ext, Pulls.of F.dom.convex, exact, ?_, ?_⟩
  · have rest I D j : ((ζ + (-1 : ℝ) • ⟨fun _ => (Multiset.range I).map (patch (A.patches f))⟩).pull down).poly D j = (ζ.pull down).poly D j - (band.patches f).upto D I := by
      rw [Class.pull_add, Class.pull_smul, Class.add_poly, Class.smul_poly, neg_one_smul, ← sub_eq_add_neg]
      simp only [Class.poly, Class.pull, Multiset.map_map, Function.comp_def, ← band.patch_eq, patch_poly]; rfl
    exact isThin_of (u := Z.1) dim sound.band sound.div.1 valid band.concave band.le (z := fun p => (pr p).chain.z) ez one.dom exact linear late (π := band.patches f) good
      (fun I => ⟨valid.add (.smul (fun _ _ m => by obtain ⟨i, -, rfl⟩ := (Multiset.mem_map (f := patch (A.patches f)) (s := .range I)).1 m; exact A.patch_valid f i) _), rest I⟩)
      fun ε pε => (eventually_tail sound pt pB (fun j => ⟨late j, mem j, null j, step j⟩) pε).exists.imp fun I k => by simpa only [rest, formula] using k
  rw [show frank n - 1 = m + 1 by omega] at valid patches good terms ⊢
  have steady k (L : Polar.Labels k _) (e : frank n = k) (same : HEq L R.labels) : (Steady.Moves L N fun x => (pr (down x)).chain) ∧ Steady.Rounds L (band.patches f) F.H ∧ F.z = L.z := by
    subst e same; exact ⟨Steady.moves R, eH ▸ rounds, ez.trans (funext R.z_eq).symm⟩
  have stock : Stock κ m q _ V A.W ζ _ l F Z τ _ _ _ := ⟨one, sound, ⟨_, pt⟩, ⟨_, built⟩, near.mem, valid, fun i => ⟨terms i, band.patch_eq f i⟩, good, fine _ ez eH dim rfl rfl, late, linear,
    fun ε pε => (eventually_tail sound pt pB (fun j => ⟨late j, mem j, null j, step j⟩) pε).mono fun I k => by simpa only [formula] using k⟩
  have : NeZero A.d₀ := ⟨A.ne₀⟩
  have equal p q (e : (pr p).det = (pr q).det) : (pr p).chain.z = (pr q).chain.z ∧ V p = V q ∧ A.W p = A.W q :=
    ⟨by rw [← (Pole.legs_det _).1, e, (Pole.legs_det _).1], mul_left_cancel₀ two_ne_zero (band.strict.base e), A.base e⟩
  replace drift := band.patches_isPlaceComparison drift f
  rw [← show F.z = fun x => (pr (down x)).chain.z from ez] at drift
  have sloped := stock.isSloped leaf (steady _ _ eq (labels R)) wide frozen equal (fun p _ => by linarith [band.deep p]) drift
  have purity : ∃ H', IsConvex H' ∧ (A.HasHeight → ∃ p : ζ.Purity (fun p => (pr p).chain.z) V (F.H ∘ Inert.of + H') ((Z.1 + c • Z.1) ∘ Inert.of) κ (m + 1), p.Z₀ = Z₀.1 ∘ Inert.of) := by
    refine by_cases (fun height => ?_) fun no : ¬A.HasHeight => ⟨_, .zero, (absurd · no)⟩
    have ν := band.series h roomy.1 roomy.2 height f
    rw [← show F.z = fun x => (pr (down x)).chain.z from ez, show frank n - 2 = m by omega] at ν
    exact ⟨_, Pulls.of ν.some.convex, fun _ => stock.purity ν.some plain (stock.isPureLow leaf narrow bowl larger retract wide computes)⟩
  exact ⟨⟨stock.fat, stock.thin, stock.long (line F eH rfl) (square.mono (by simpa)), stock.cauchy ext⟩,
    stock.isSlow (Tests.Flat.IsUnits.isConvex_zp₂ ⟨h.chains.2, h.chains.3⟩ _) (fun _ => le_max_right ..) (fun _ _ e => by simp only [← True.Base.zp_det_eq_zp_chain, e]) equal drift fun _ =>
      Steady.exists_torsion one leaf (steady _ _ eq (labels R)) sound built computes near.mem wide equal,
    stock.isCauchy leaf computes wider' frozen,
    fun all => stock.isCalm equal band.deep drift (fun _ => Steady.exists_shallow one leaf all (steady _ _ eq (labels R)) sound built computes near.mem wider' equal) sloped
      ((show frank n - 1 = m + 1 by omega) ▸ exact), purity.imp fun _ k => ⟨Z₀.1 ∘ Inert.of, k.1, tied.comp Inert.of, own.pull .of, plain.nonneg, k.2⟩,
    one.isDeep leaf sound wide valid steps computes near.mem pc other (band.patch_eq f) patches built (walls F ez eH dim sound pt steps near pc κ.one_le κ.pos),
    fun all K' ⟨⟨_, hi, rot⟩, y, py, δ, inPhasePairs⟩ => one.hasGraphs leaf sound wide valid computes near.mem built (steady _ _ eq (labels R))
      (fun p q e => ⟨by rw [← (Pole.legs_det _).1, e, (Pole.legs_det _).1], mul_left_cancel₀ two_ne_zero (band.strict.base e), A.base e⟩) all eg base py δ <| by
      rintro x _ _ ⟨ne, -, v, ⟨_, has⟩, rfl, rfl⟩; exact ⟨ez ▸ (True.Base.legs_pos has).1, sect_eq hi two rot (inPhasePairs _) has ne⟩⟩

include hi two rank e in
theorem exists_band_classes (h : IsFamily pr) {K t l} (bases : IsBases i K t l) (same : True.Tubes.Matches K ι) (o : ℕ) :
    ∃ N₀ ≠ 0, ∀ᶠ N in atTop, ∀ [NeZero N] {J : Type} [Fintype J] [Nonempty J] {μ : J → _} {φ : J → _},
      (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) → ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N pr ε, (A.t = t ∧ A.l = l ∧ A.K = K) ∧
        ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V, A.IsBand o ψ V ∧ ∀ κ, ∃ S : Suite A V (fun a => weight N (φ a) (ρ ·)) o κ,
          ∀ a, N₀ ∣ N → (S.ζ a).HasSmallDefect pr V S.H S.Z κ ∧ ∀ K', A.HasAlignedArguments K' →
            (S.ζ a).HasGraphs pr (fun p => (pr p).chain.z) V (fun p => graphOf K' (pr p).det) S.H S.Z κ (frank n - 1) := by
  have : NeZero (frank n) := ⟨by omega⟩
  have U : Tests.Flat.IsUnits fun x => ((pr ∘ down) x).chain := ⟨(family_up h).chains.2, (family_up h).chains.3⟩
  have R : True.Tubes.Planar K (pr ∘ down) := let ⟨_, py, good⟩ := h.good
    ⟨⟨i, hi, bases.rot⟩, U, fun _ => ((Pole.exists_isGood hi two py).choose_spec.2 _ (good _)).planar⟩
  refine (eventually_scene h hi two rank bases same e o).imp fun _ => .imp_right fun k => (k.and ((Steady.eventually_rounds R).and ((eventually_drift h hi two bases).and
    (Height.eventually_hasHeight hi two bases h rank)))).mono
    fun N ⟨k, rounds, drift, height⟩ _ J _ _ μ φ form =>
    ((k form).and (rounds.and ((drift.and height).and ((eventually_wide h hi two).and self_mem_nhdsWithin)))).mono fun ε ⟨⟨A, eq, k⟩, rounds, ⟨drift, height⟩, wide, pε⟩ =>
      ⟨A, eq, k.mono fun η k ψ ρ pro => (k pro).imp fun V ⟨band, k⟩ => ⟨band, fun κ => ?_⟩⟩
  choose f τ Z splits base pos dom scene using k
  obtain ⟨-, -, rfl⟩ := eq
  choose c pc ζ H B valid ext cH exact thin lean slow cauchy calm purity deep graphs using fun a =>
    (scene a).exists_class two (drift A rfl) ⟨pε, wide A⟩ h (dom a) κ R (rounds (T := band.tubes) (pulls_down.isTrue A.real ..) _)
  replace base a : IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd _ := ((base a).add ((base a).smul (pc a).le)).pull .of
  have above {u : J → P × ℝ → ℝ} (c : ∀ a, IsConvex (u a)) a : ∑ b, u b - u a ∈ (whole _).Convex := Finset.sum_erase_eq_sub (f := u) (Finset.mem_univ a) ▸ sum_mem fun b _ => c b
  choose H' Z₀ cH' tied own nonneg purity using purity
  have both a : IsConvex (H a + H' a) := (cH a).add (cH' a)
  have higher a : ∑ b, (H b + H' b) - H a ∈ (whole _).Convex := by convert add_mem (above both a) (show H' a ∈ (whole _).Convex from cH' a) using 1; abel
  have c₀ a := (own a).basic.convex h.line.dets True.unit_snd; have c₁ a := (base a).basic.convex h.line.dets True.unit_snd
  have rest {u : J → P × ℝ → ℝ} (k : ∀ b, IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd (u b)) a : IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd (∑ b, (u b + Z₀ b) - Z₀ a) := by
    classical
    rw [← Fintype.sum_ite_eq' a Z₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_induction_nonempty _ (IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd ·) (fun _ _ => IsOwn.add) Finset.univ_nonempty fun b _ => ?_
    split_ifs; exacts [(add_sub_cancel_right (u b) _).symm ▸ k b, (sub_zero (u b + Z₀ b)).symm ▸ (k b).add (own b)]
  replace rest := rest base
  replace base a := (base a).add (own a)
  have cZ a := (base a).basic.convex h.line.dets True.unit_snd
  have left {u v w : P × ℝ → ℝ} (a : u - (v + w) ∈ (whole _).Convex) (b : w ∈ (whole _).Convex) : u - v ∈ (whole _).Convex := by convert add_mem a b using 1; abel
  have deeper a := left (above cZ a) (c₀ a)
  refine ⟨⟨f, ζ, ∑ a, (H a + H' a), _, ∑ a, |B a| + 1, splits, valid, ext, (whole _).Convex.sum_mem fun a _ => both a,
    Finset.sum_induction_nonempty _ (IsOwn o (fun x : P × ℝ => (pr x.1).det) Prod.snd ·) (fun _ _ => IsOwn.add) Finset.univ_nonempty fun a _ => base a, Finset.sum_nonneg fun a _ _ =>
      add_nonneg (add_nonneg (pos a) (smul_nonneg (pc a).le (pos a)) _) (nonneg a _),
    ?_, by positivity, fun a => (exact a).mono (higher a) (deeper a) (by linarith [le_abs_self (B a), Finset.single_le_sum (fun b _ => abs_nonneg (B b)) (Finset.mem_univ a)]),
    fun a => (thin a).mono (higher a) (deeper a), fun a => (deep a).mono (higher a) (deeper a),
    fun a => (lean a).mono (higher a) (deeper a), fun a => (slow a).mono (higher a) (deeper a), fun a => (cauchy a).mono (higher a) (deeper a),
    height A rfl, fun a x => let ⟨p, e⟩ := purity a x; ⟨p.mono (above both a) (deeper a), left (v := p.Z₀) (by rw [e, add_comm (Z₀ a)]; exact above cZ a) (c₁ a),
      show Theta.IsTied _ _ p.Z₀ from e ▸ tied a, show IsOwn _ _ _ p.Z₀ from e ▸ own a, show IsOwn _ _ _ (_ - p.Z₀) by rw [e]; exact rest a⟩⟩,
    fun a x => ⟨(calm a x).mono (higher a) (deeper a), fun K' y => (graphs a x K' y).mono (higher a) (deeper a)⟩⟩
  obtain ⟨a⟩ := ‹Nonempty J›
  replace dom u m := (Pulls.of.dominates ((dom a u m).mono (H' := (Z a).1 + c a • (Z a).1) (by simpa using (whole _).Convex.smul_mem (pc a).le (Z a).2))).mono (deeper a)
  rintro _ (rfl | rfl | rfl)
  exacts [dom _ (.inl rfl), dom _ (.inr (.inl rfl)), dom _ (.inr (.inr rfl))]

include hi two rank e in
theorem eventually_suite (h : IsFamily pr) (o : ℕ) : ∀ᶠ N in atTop, ∀ [NeZero N] {J : Type} [Fintype J] [Nonempty J] {μ : J → _} {φ : J → _},
    (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) → ∃ t l, ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N pr ε, (A.t = t ∧ A.l = l) ∧
      ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V, A.IsBand o ψ V ∧ ∀ κ, Nonempty (Suite A V (fun a => weight N (φ a) (ρ ·)) o κ) :=
  let ⟨_, _, t, l, hi, bases, same⟩ := True.Tubes.exists_bases hi two e
  (exists_band_classes hi two rank e h bases same o).choose_spec.2.mono fun _ k _ _ _ _ _ _ form => ⟨t, l, (k form).mono fun _ => .imp fun _ => .imp (.imp_right And.left) fun k =>
    k.mono fun _ k _ _ pro => (k pro).imp fun _ => .imp_right fun k κ => (k κ).nonempty⟩

variable (pr k) in
abbrev moved (q : Positions P k) : Pair n := scale q.1 (pr q.2)

variable (k) in
def place (L : ℝ) (p : P) : Positions P k := (L, p)

theorem pulls_place (L : ℝ) : Pulls (place k (P := P) L) := fun _ c => c.2 L

namespace Suite
variable [NeZero N] {A : TubeFamily N (moved k pr) ε} {V : Positions P k → ℝ} {F : J → _} (S : Suite A V F o κ) (L : ℝ)

omit [IsGauss (Fld n)]

theorem exact_at (a) : ((S.ζ a).pull (place k L)).IsExact (V ∘ place k L) (S.H ∘ Prod.map (place k L) id) (S.Z ∘ Prod.map (place k L) id) κ (frank n - 1) S.B :=
  (S.exact a).pull (pulls_place L)

theorem exists_size : ∃ M, ∀ L p υ, |S.H (place k L p, υ)| ≤ M * (Real.exp |L| ^ k * majorant p + |υ|) := (Divisors.exists_le S.convex).imp fun _ h _ _ _ => h _

end Suite
include hi two rank e in
theorem exists_suite (h : IsFamily pr) {K t l} (bases : IsBases i K t l) (same : True.Tubes.Matches K ι) (o : ℕ) :
    ∃ N₀ ≠ 0, ∀ᶠ N in atTop, ∀ [NeZero N] {J : Type} [Fintype J] [Nonempty J] {μ : J → _} {φ : J → _},
      (∀ a, IsSmoothCusp ι N (μ a) (φ a) ∧ IsAllowed ι (μ a) (φ a)) → ∀ᶠ ε in 𝓝[>] 0, ∃ A : TubeFamily N pr ε, (A.t = t ∧ A.l = l ∧ A.K = K) ∧
        ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → ∃ V, A.IsBand o ψ V ∧ ∀ κ, ∃ S : Suite A V (fun a => weight N (φ a) (ρ ·)) o κ,
          ∀ a, N₀ ∣ N → ∀ K', A.HasAlignedArguments K' →
            (S.ζ a).HasGraphs pr (fun p => (pr p).chain.z) V (fun p => graphOf K' (pr p).det) S.H S.Z κ (frank n - 1) :=
  (exists_band_classes hi two rank e h bases same o).imp fun _ => .imp_right fun k => k.mono fun _ k _ _ _ _ _ _ form => (k form).mono fun _ => .imp fun _ => .imp_right fun k =>
    k.mono fun _ k _ _ pro => (k pro).imp fun _ => .imp_right fun k κ => (k κ).imp fun _ k a x => (k a x).2

end FormsAsCovers.Summit.Exact
