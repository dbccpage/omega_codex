import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Line.Nonvanishing
import Gln.GaussianModel.Ramanujan.Automorphic.Main

namespace FormsAsCovers.Infinity.True

open Filter Topology NumberField Near.Arch IsDedekindDomain
open FormsAsCovers.Graph (IsDivisor IsGauss Meets PairPlaces pair Realises Joined leg pole step)
open GaussianFoundations.Laurent (OpField)
open Grand (HasField Fld frank fdeg PolyFun)
open Grand.GradedComplexes (hilbert)
open Grand.Cusp (IsForm)
open Grand.Limit (Divisors IsConvex units)
open Near.Copy (whole isWhole)
open Near.Line (pt stages)
open RamanujanBound (BigLength)
open Tests (Stage Tower)
open Tests.Cox (IsomorphismClass outIso)
open Tests.Space (under)
open Tests.Cusp (weight)
open scoped Classical

section

variable {X P : Type} [Divisors X] {d : ℕ}

theorem AtScales.nonzero [NeZero d] {γ Z U : X → ℝ} {Q} (h : AtScales d γ Z Q) (pγ : 0 ≤ γ) (cZ : IsConvex Z) (pZ : 0 ≤ Z) (cU : IsConvex U) (K : Type) [OpField K]
    [Algebra ℚ K] : ∀ᶠ T in towers K X d, 0 < T.vol U → ∀ N ≥ (1 : ℝ), ∃ (H : _) (m : _) (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R),
      Q N (thick T H ⟨γ, m⟩ R) ∧ ∃ M, 0 < (thick T H ⟨γ, m⟩ R).mass M := by
  obtain ⟨H₁, c₁, h⟩ := h
  obtain ⟨⟨M, l⟩, M', l'⟩ := And.intro (Divisors.exists_le c₁) (Divisors.exists_le cU)
  filter_upwards [h K, eventually_tower c₁, eventually_tower cZ, eventually_tower cU, eventually_tower (Divisors.smul_mem (abs_nonneg (M + M')) Divisors.majorant_mem)]
    with T h m₁ mZ ⟨_, a⟩ mM big N one
  let H : T.space.Convex := ⟨_, add_mem (add_mem m₁ (T.space.Convex.smul_mem (zero_le_one.trans one) mZ)) mM⟩
  have le p : |U p| ≤ H.1 p := by
    have := mul_nonneg (zero_le_one.trans one) (pZ p); have := mul_le_mul_of_nonneg_right (le_abs_self (M + M')) (Grand.Limit.majorant_pos p).le
    dsimp [H]; linarith [neg_le_of_abs_le (l p), l' p]
  obtain ⟨m, h⟩ := h N one H (by rwa [add_sub_cancel_left])
  obtain ⟨_, b⟩ := H.2
  replace big := big.trans_le ((le_of_tendsto_of_tendsto' (T.tendsto a) (T.tendsto (T.sup a b)) fun n => Near.Line.vol_mono _ le_sup_left).trans_eq
    (congrArg _ (sup_eq_right.2 fun p => le_of_abs_le (le p))))
  obtain ⟨R, _, _, _, O, t, c, pos, e⟩ := exists_structure T H (fun p => (abs_nonneg _).trans (le p)) big ⟨γ, m⟩ pγ
  refine ⟨H, m, R, _, _, _, h R, Near.thickObject _ t, ((Tests.Sheaves.mass_nonneg ..).lt_of_ne' fun z => (mul_pos pos big).ne' ?_)⟩
  have chi := (T.whole.cox H).isTest_chi (R := R) (T.whole.regular H) fun _ => True
  obtain ⟨_, k⟩ := Tests.Sheaves.thick_top.exists_act chi (Tests.Sheaves.shift _ H)
  replace z : (T.whole.sheaves H R).mass (Near.thickObject (T.whole.regular H) t).1 = 0 := z
  have := (Tests.Sheaves.act_shift (Tests.Sheaves.mem_div (T.whole.sheaves H R).nef)).symm.trans (k.additive.zero trivial z)
  exact (e (Tests.Space.polar H) H.2).symm.trans (((Tests.Cox.chi_twist_isoClass O _).trans (congrArg O.obj.chi ((T.whole.cox H).deg_ord (Tests.Space.polar H)))).symm.trans this)

variable [Meets d P]

theorem IsVisible.true {G ζ} (h : IsVisible (P := P) G ζ) : ∃ H₀ : P → ℝ, IsConvex H₀ ∧ ∀ (K : Type) [OpField K] [Algebra ℚ K], ∀ᶠ S in stages K P,
    ∀ big (H : (Stage.tower S big).space.Convex) (γ : under H), H.1 - H₀ ∈ (Stage.tower S big).space.Convex → 0 ≤ H.1 → 0 < Tests.volume H.1 → 0 ≤ γ.1 →
      ∃ (R : Type) (_ : Ring R) (_ : Algebra ℚ R) (_ : BigLength R), letI T := thick (Stage.tower S big) H γ R
        ∃ b χ M x, x ≠ 0 ∧ T.LiesOn G M ∧ T.IsTest (fun _ => True) b χ ∧ Tendsto (fun j => T.op (ζ j) χ M) atTop (𝓝 x) := by
  obtain ⟨s, sub, count, h⟩ := Tests.Space.exists_countable_of_eventually_rich h
  obtain ⟨H₀, c₀, acts⟩ := exists_under (d + 1) count fun u m => IsConvex.isDivisor (sub m)
  refine ⟨H₀, c₀, fun K _ _ => (eventually_stage ((acts K).and ((eventually_countable_ball count).2 fun u m => eventually_tower (sub m)))).mono fun S k big H γ le p pos pγ => ?_⟩
  specialize k big
  have vol : (Stage.tower S big).vol = Tests.volume := rfl
  generalize Stage.tower S big = T at *
  obtain ⟨R, _, _, _, O, t, c, pc, e⟩ := exists_structure T H p (vol ▸ pos) γ pγ
  have chi := (T.whole.cox H).isTest_chi (R := R) (T.whole.regular H) fun _ => True
  have test : (thick T H γ R).IsTest (fun _ => True) 1 fun M => (IsomorphismClass.out M.1).obj.chi 0 := ⟨fun _ _ _ e => chi.additive e, zero_le_one, fun {M} => chi.le (M := M.1)⟩
  refine ⟨R, _, _, _, h (thick T H γ R) (fun u m => (T.whole.mem_nef H).2 ⟨k.2 u m, k.1 H le m⟩) rfl _ _ (Near.thickObject _ t) (test.smul c⁻¹) fun u m => ?_⟩
  obtain ⟨g, rfl⟩ := ((T.whole.cox H).mem_div (R := R) (C := 0)).1 m
  obtain ⟨j, large⟩ := eventually_atTop.1 (eventually_ray g.2)
  exact (inv_mul_eq_iff_eq_mul₀ pc.ne').2 (((Tests.Cox.chi_twist_isoClass O _).trans (congrArg O.obj.chi ((T.whole.cox H).deg_ord g))).trans
    (Near.Line.eq_of_ray (hilbert O) (c • volumes P) (h := Tests.Space.polar H) (g' := g.1) (h' := H.1) (k := j) fun i l => (e _ (large i l)).trans (by rw [vol]; rfl)))

theorem convex_graph {u : X → ℝ} (unit : u ∈ units X) {v : X × ℝ → ℝ} (h : Near.Line.Gen v) : IsConvex fun p => v (p, u p) := by
  induction h with
  | old c => exact c
  | unit c => exact .of_unit (Submodule.smul_mem _ c unit)
  | add _ _ a b => exact a.add b
  | smul p _ a => exact Divisors.smul_mem p a
  | sup _ _ a b => exact a.max b
  | limit v _ l a =>
    obtain ⟨M, le⟩ := Divisors.exists_le (Divisors.unit_mem unit)
    refine Divisors.limit_mem fun ε pos => ?_
    obtain ⟨δ, pδ, lt⟩ := exists_pos_mul_lt pos (M + 1)
    exact ⟨_, a δ pδ, fun p => (l δ pδ _).trans (by have := Grand.Limit.majorant_pos p; grw [le, ← lt]; apply le_of_eq; ring)⟩

end

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem exists_hypotheses (rank : 2 ≤ frank n) {S α} {f : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} (form : IsForm S α f) (ne : f ≠ 0) :
    (∃ (ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))) (w : _), (∀ g a b, (ι g a b).2 w = g a b) ∧
      ∃ N ≠ 0, ∃ μ φ, φ ≠ 0 ∧ IsForm S α φ ∧ IsSmoothCusp ι N μ φ) ∧
    ∃ (L : GaussianFoundations.Lin) (_ : GaussianFoundations.World L) (_ : Grand.Arith L) (J : Joined L n) (Z : _) (P : Type) (_ : PairPlaces n P), Realises P J.numbers Z ∧ IsFamily (pair : P → _) ∧
      (stages (GaussianFoundations.Laurent.Op J.k.lin) P).NeBot ∧ ∃ U : P → ℝ, IsConvex U ∧ 0 < Tests.volume (U ⊔ 0) := by
  constructor
  · have sq : (i : Fld n) * i = -1 := by simpa using congrArg (algebraMap _ (Fld n)) hi
    have cx : IsTotallyComplex (Fld n) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
      have := congrArg (InfinitePlace.embedding_of_isReal r) sq
      rw [map_mul, map_neg, map_one] at this; nlinarith⟩
    obtain ⟨w⟩ : Nonempty {w : InfinitePlace (Fld n) // w.IsComplex} := ⟨Classical.arbitrary _, cx.1 _⟩
    obtain ⟨ι, e⟩ := Capelli.exists_equiv (n := frank n) two w
    obtain ⟨N, z, μ, φ, ne, ⟨form, level, decays⟩, orbits, all⟩ := Capelli.exists_hasCharacter ι form ne
    exact ⟨ι, w, e, N, z, μ, φ, DFunLike.coe_injective.ne ne, form, form.1, ⟨N, dvd_rfl, fun x m => DFunLike.congr_fun (level x m)⟩, decays, orbits,
      fun D m => let ⟨ψ, k⟩ := all D m; ⟨ψ, k.1, k.2.2.2⟩⟩
  obtain ⟨L, _, ⟨_⟩⟩ := Grand.exists_arith
  obtain ⟨𝓖, uses, -⟩ := Grand.Setting.exists_usesOnly (L := L) rank (Classical.arbitrary _) (S := ∅) (by simp) Set.countable_empty
  obtain ⟨J, rfl, -⟩ := FormsAsCovers.Graph.exists_joined 𝓖 (Classical.arbitrary _)
  obtain ⟨y, pos, -, P, _, real⟩ := Pole.exists_places hi two J rank uses
  exact ⟨L, _, _, J, _, P, _, real, ⟨PairPlaces.chains P, PairPlaces.dets P, y, pos, real.mem⟩, (exist_of_realises real rank).imp_left Near.Line.stages_neBot⟩

variable {ι : GL (Fin (frank n)) ℂ ≃ₜ* GL (Fin (frank n)) (mixedEmbedding.mixedSpace (Fld n))} {w : {w : InfinitePlace (Fld n) // w.IsComplex}} (e : ∀ g a b, (ι g a b).2 w = g a b)
  {P : Type} [PairPlaces n P] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Grand.Arith L] {J : Joined L n}
include e

set_option maxHeartbeats 800000 in
theorem exists_nonzero {Z} (real : Realises P J.numbers Z) (h : IsFamily (pair : P → _)) (three : 3 ≤ frank n) : ∀ᶠ N in atTop, ∀ [NeZero N] {μ φ S α}, IsSmoothCusp ι N μ φ →
    IsAllowed ι μ φ → IsForm S α φ → φ ≠ 0 → ∀ K : FiniteCharts N fun x : P × ℝ => pair x.1, ∀ᶠ η in 𝓝[>] 0, ∀ {ψ ρ}, AreBandCutoffProfiles η ψ ρ → 0 ≤ ψ → 0 ≤ ρ → ψ =ᶠ[𝓝 0] 1 →
      ∃ c ∈ ({1, Complex.I} : Set ℂ), ∃ m ≠ 0, ∃ V ζ, IsTransform (fun x : P × ℝ => pair x.1) ψ N m V ∧
        TendsToDivisorClass (2 * frank n - 1 + 1 + 1) Prod.snd K (weight N (c • φ) (ρ ·)) (pt ⊓ (V ⊔ 0)) ζ ∧
        ∃ u ∈ units P, IsVisible (fun p => V (p, u p)) fun j => MvPolynomial.rename (fun v p => v (p, u p)) (ζ j) := by
  filter_upwards [exists_class hi two e (by omega) h.line unit_snd h] with N main _ μ φ S α smooth free form ne K
  obtain ⟨K'⟩ := h.nonempty_charts (N := N) (by omega)
  choose m nz W M dW quarter main using fun c => main (smooth.smul c) (free.smul c) K K'
  obtain ⟨L, test⟩ := (eventually_bandTest (2 * frank n - 1 + 1 + 1) h.line K).exists
  have := RamanujanBound.Cusp.infinite_places (Fld n)
  have fin := Set.toFinite {1, Complex.I}
  have prime {k : ℕ} (z : k ≠ 0) : ∀ᶠ v : HeightOneSpectrum (𝓞 (Fld n)) in cofinite, (k : 𝓞 (Fld n)) ∉ v.asIdeal := by
    simpa using Ideal.finite_factors (I := .span {(k : 𝓞 (Fld n))}) (by simpa)
  obtain ⟨v, out, good, away⟩ := (S.eventually_cofinite_notMem.and ((prime (NeZero.ne N)).and (fin.eventually_all.2 fun c _ => prime (nz c)))).exists
  filter_upwards [fin.eventually_all.2 fun c _ => main c, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 10 by norm_num)] with η main small ψ ρ pro pψ pρ one
  choose! V le band same main using fun c m => main c m pro
  choose! B τ Z ζ cls ext ext' _ using fun c m => main c m _ (.inr (.inl rfl)) (Tests.Cox.const (2 * frank n - 1 + 1 + 1) 0) L
  replace cls (c m) := (cls c m).1
  obtain ⟨u, unit, eu⟩ : ∃ u ∈ units P, ∀ p, (pair p).chain.z = 0 → u p = 4⁻¹ * leg v p :=
    ⟨_, Submodule.smul_mem _ 4⁻¹ (FormsAsCovers.Graph.unit_leg (v := v)), fun p z => by simp [pole, z]⟩
  let σ : P ↪ P × ℝ := ⟨fun p => (p, u p), fun _ _ => congrArg Prod.fst⟩
  have pulls (v : P × ℝ → ℝ) (c : IsConvex v) : IsConvex (v ∘ σ) := convex_graph unit c
  have order c (i : c ∈ ({1, Complex.I} : Set ℂ)) (p : {p : P | (pair p).chain.z = 0}) (q : 0 < leg v p.1)
      (pos : 0 < Tests.Global.strict N _ (fun p => (pair p).chain) (fun p => (pair p).det) ψ p) :
      Tests.Global.strict N _ (fun p => (pair p).chain) (fun p => (pair p).det) ψ p = 4 * V c (σ p) := by
    have : NeZero (m c) := ⟨nz c⟩
    obtain ⟨_, -, a⟩ := (Near.Cross.atPrime (S := {p : P | (pair p).chain.z = 0}) (fun _ => id) (fun p _ => h.tropical p) good).isGood
    obtain ⟨_, -, b⟩ := (Near.Cross.atPrime (S := {p : P | (pair p).chain.z = 0}) (fun _ => id) (fun p _ => h.tropical p) (away c i)).isGood
    obtain ⟨_, _, k⟩ := (band c i).order
    have z := Tests.Global.finite_of_strict h.dets pos
    obtain k | k := k (σ p)
    · have e : FormsAsCovers.Graph.band (pair p.1).det ψ = _ := (k.finite z).tsum_eq
      simp only [show (σ p).1 = p from rfl, z.1, z.2, Base.zp_det_eq_zp_chain, a.level p q, b.level p q] at e
      simp only [Tests.Global.strict, a.level p q, e] at pos ⊢
      clear * - pos; grind
    obtain ⟨x, -, val⟩ := a.val
    exact absurd ((val p).symm.trans (((pair p.1).first x).symm.trans (by simp [Grand.Chain.fieldAnomaly, show ∀ f, (pair p.1).det.G f = 0 from k.2]))) q.ne'
  obtain ⟨g, ne'⟩ := Function.ne_iff.1 ne
  have rank : (frank n * Module.finrank ℚ (Fld n) : ℝ) ≠ 0 := by have := Module.finrank_pos (R := ℚ) (M := Fld n); positivity
  obtain ⟨c, i, visible⟩ := exists_visible h.tropical K' real three (smooth.tame e) (Grand.Cusp.isCuspForm_iff.2 ⟨ne, form.1⟩) good (form.satake v out)
    (norm_ne_zero_iff.1 ((form.norm_scale (RamanujanBound.Change.detPos g / (frank n * Module.finrank ℚ (Fld n))) g).trans_ne (norm_ne_zero_iff.2 ne')))
    (by simp [mul_div_cancel₀ _ rank]) (ψ := ψ) (ρ := ρ) ⟨pro.band, fun t n => by rw [sub_zero]; linarith [pro.narrow t n, small.2]⟩ (fun t => ⟨pψ t, pro.le t⟩)
    (fun t n => (pro.narrow t n).trans small.2.le) one ⟨pro.cutoff, fun t n => by rw [sub_zero]; linarith [pro.wide t n, small.2]⟩ pρ (pro.one 0 (by simpa using small.1.le))
    pulls (z := fun x => (pair x.1).chain.z) (fun c i => (cls c i).supported) (a := 4⁻¹) (b := 0) (by simp) fun c i => ⟨W c, pt ⊓ (V c ⊔ 0),
      ((IsDivisor.of_unit unit_snd).max .zero).min ((neg_neg (V c) ▸ (band c i).concave.isDivisor.neg : IsDivisor (V c)).max .zero), le_inf le_sup_right le_sup_right,
      admits K' (fun _ => id) h.dets (fun p _ => h.tropical p) (W := W c ∘ σ) (let ⟨H, a, b⟩ := dW c; ⟨H ∘ σ, pulls _ a, pulls _ b⟩) (quarter c <| σ ·),
      weight_smul (N := N) c φ _ ▸ ext' c i σ pulls rfl, fun p pos q => by
        have e := order c i p q pos
        rw [e] at pos ⊢
        refine ⟨by linarith [le c i (σ p)], show min (max (u p) 0) (max (V c (σ p)) 0) = _ from ?_⟩
        rw [eu p p.2]; clear * - pos q; grind⟩
  exact ⟨c, i, _, nz c, _, _, band c i, test (cls c i) (dW c) (quarter c) (inf_le_right.trans (sup_le_sup_right (le c i) _)) (ext c i), u, unit,
    visible _ fun p q pos => (order c i p q pos).le⟩

end FormsAsCovers.Infinity.True
