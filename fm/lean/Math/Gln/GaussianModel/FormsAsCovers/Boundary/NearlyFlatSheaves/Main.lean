import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.DivisorEquations
import Gln.GaussianModel.FormsAsCovers.Boundary.FormalLimit.HorocycleFamily
import Gln.GaussianModel.FormsAsCovers.Boundary.GoodPrimes.CellDecomposition

noncomputable section
namespace FormsAsCovers.Boundary.Flat
open CategoryTheory RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods FormsAsCovers.Boundary.Tower Filter Topology
open Grand (Chain HasField)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (IsDivisor)
variable {n : ℕ} {P : Type} {c : P → Chain n} {τ β κ u W : P → ℝ} {w : ℝ}

variable (c) in
def fibres (m : ℕ) : P → ℝ := fun p => legs (c p) m.factorial

theorem fibres_mono : Monotone (fibres c) := fun _ _ l _ => legs_mono _ (Nat.factorial_dvd_factorial l) (Nat.factorial_ne_zero _)

theorem legs_le {N} (z : N ≠ 0) : (fun p => legs (c p) N) ≤ fibres c N := fun _ => legs_mono _ (Nat.dvd_factorial (by omega) le_rfl) (Nat.factorial_ne_zero _)

theorem le_fibres : Small c W → ∀ᶠ m in atTop, W ≤ m • fibres c m := fun ⟨N, z, C, _, b⟩ => by
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop ⌈C⌉₊] with m l k p
  simpa using (le_of_abs_le (b p)).trans (mul_le_mul (Nat.ceil_le.1 k) ((legs_le z).trans (fibres_mono l) p) (legs_nonneg ..) m.cast_nonneg)

variable [Divisors P] [HasField n]

variable (c τ β κ) in
structure Places : Prop where
  units : HasUnits c
  fixed (p) : (c p).IsFixed
  dwells : Dwells c τ
  band : 0 ≤ τ ∧ IsConvex τ ∧ IsConvex (-τ)
  strict : IsDivisor β ∧ 0 ≤ β ∧ β ≤ τ
  edge : IsConvex κ ∧ 0 ≤ κ ∧ τ ≤ 2 • β + κ
  level : ∃ Z, Small c Z ∧ τ - β ≤ κ + Z
  legs (N) : N ≠ 0 → IsConvex (fun p => legs (c p) N) ∧ IsConvex (-fun p => legs (c p) N)

theorem Places.exists_cells (h : Places c τ β κ) (hw : 0 < w) {x} (z : x ≠ 0) : ∃ (ψ : ℕ → _) (b : ℕ → P → ℝ) (H : P → ℝ), IsConvex H ∧ Tendsto ψ atTop (bumps x) ∧
    ∀ m, IsConvex (H - b m) ∧ 0 ≤ b m ∧ Small c (b m - halves c w (ψ m)) ∧ ∀ᶠ φ in bumps x, halves c w φ ≤ b m := by
  let S : Support P n := ⟨c, τ, h.band.1, {0}, ⟨_, rfl⟩, directedOn_singleton _⟩
  obtain ⟨K, near, out, compact⟩ := local_compact_nhds (compl_singleton_mem_nhds z)
  obtain ⟨G, dom⟩ := (Leg.first (S := S) h.units h.fixed hw).exists_dom_compact compact (out · rfl)
  obtain ⟨H, cv, sH⟩ := (dom 0 (by simp) (by simp)).convex
  obtain ⟨_, -, ψ, unit, ex⟩ := Good.exists_countable_bumps n
  obtain ⟨O, basis⟩ := (𝓝 x).exists_antitone_basis
  choose i one sub using fun m => ex x _ (inter_mem (basis.mem m) near)
  suffices ∀ m, ∃ b, IsConvex (H - b) ∧ halves c w (ψ (i m)) ≤ b ∧ Small c (b - halves c w (ψ (i m))) by
    choose b a le s using this
    have zero (m) : ψ (i m) 0 = 0 := by_contra fun e => out (sub m e).2 rfl
    refine ⟨(ψ <| i ·), b, H, cv, tendsto_inf.2 ⟨tendsto_comap_iff.2 (basis.tendsto_smallSets.smallSets_mono (.of_forall fun m _ e => (sub m e).1)),
      tendsto_principal.2 (.of_forall fun _ => unit _)⟩, fun m => ⟨a m, le_trans (fun p => half_nonneg _ (unit _ · |>.1) (zero m)) (le m), s m,
        eventually_bumps.2 ⟨_, one m, fun φ on mem => le_trans (fun p => ?_) (le m)⟩⟩⟩
    have l (y) : φ y ≤ ψ (i m) y := by by_cases e : φ y = 0; exacts [e ▸ (unit ..).1, (mem y).2.trans (Eq.ge (on e))]
    simpa using half_nonneg (w := w) (c p) (φ := ψ (i m) - φ) (by simpa using l) (by simpa [zero] using ((l 0).trans_eq (zero m)).antisymm (mem 0).1)
  intro m
  obtain ⟨v, cv, s⟩ := (dom (ψ (i m)) (fun _ e => (sub m e).2) fun y => (abs_of_nonneg (unit ..).1).trans_le (unit ..).2).2
  obtain ⟨j, le⟩ := (le_fibres (sH.sub s)).exists
  refine ⟨H - v + j • fibres c j, (cv.add ((h.legs _ j.factorial_ne_zero).2.const_mul j.cast_nonneg)).congr fun _ => by simp [fibres]; ring,
    fun p => by have := le p; simp at this ⊢; linarith, ((s.sub sH).add (Small.smul (u := fibres c j) ⟨_, j.factorial_ne_zero, 1, zero_le_one,
      fun _ => by simp [S, fibres, abs_of_nonneg (legs_nonneg ..)]⟩ j)).congr fun _ => by simp; ring⟩

variable (c τ) in
def OnFormal (B : P → ℝ) (t : AdelicVector n) (test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ) : Prop := ∀ ⦃ι : Type 2⦄ ⦃F : Filter ι⦄ [CountableInterFilter F] ⦃S : Support P n⦄
  (A : Family S F), S.chain = c → S.band = τ → (∀ᶠ w in 𝓝[>] 0, Bars.OnHorocycle S w t) →
  ∀ᶠ i in F, (A.T i).act ((A.T i).todd B) (test _ (A.χ i)) ((A.sheaf i).obj {B}) = 0

variable {t : AdelicVector n} {test : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

variable (c τ) in
structure Sample (v : P → ℝ) (b : ℕ → P → ℝ) (C k : ℕ) (T : Sheaves P) where
  X : Cones T τ
  χ : T.Ob → ℝ
  const : T.C = C
  test : T.IsTest (fun _ => True) 1 χ
  mass : T.mass (X.obj {τ}) ≤ 1
  cells (m) : X.Dies (k • b m) 0
  age (m : ℕ) (D l) : T.Eff D → X.Dies (D + (m • τ + v)⁺) l → X.Dies D l
  legs (N) : N ≠ 0 → ∀ D l, T.Eff D → X.Dies (D + fun p => legs (c p) N) l → X.Dies D l

theorem OnFormal.eventually {B v} {ψ : ℕ → _} {b : ℕ → P → ℝ} (van : OnFormal c τ B t test) (h : Places c τ β κ) (hw : 0 < w) (age : IsAge c w (Grand.adelicCoordinates n t) v)
    (near : Tendsto ψ atTop (bumps (Grand.adelicCoordinates n t))) (cell : ∀ m, IsDivisor (b m) ∧ Small c (b m - halves c w (ψ m))) (C k : ℕ) :
    ∀ᶠ T in (allPlaces P).rich, ∀ s : Sample c τ v b C k T, T.act (T.todd B) (test T s.χ) (s.X.obj {B}) = 0 := by
  let ι := Σ T, Sample c τ v b C k T
  let F : Filter ι := (allPlaces P).rich.comap Sigma.fst
  have rich : Tendsto (fun i : ι => i.1) F (allPlaces P).rich := tendsto_comap
  have cells (m) : IsCell c F (·.2.X) (halves c w (ψ m)) := ⟨k • b m, (k : ℝ) • _, k, isDivisor_nsmul (cell m).1 k, (cell m).2.smul k, by
    rw [Nat.cast_smul_eq_nsmul, ← smul_add]
    exact nsmul_le_nsmul_right (sub_le_iff_le_add.1 ((sub_sub_cancel ..).trans_le (le_posPart _))) k, .of_forall (·.2.cells m)⟩
  have generic {N} (z : N ≠ 0) : Cancels F (·.2.X) fun p => legs (c p) N := ⟨(h.legs _ z).1.isDivisor, .of_forall (·.2.legs _ z)⟩
  have := van (family rich h.band.1 ⟨_, cells 0⟩ generic (·.2.χ) ⟨C, .of_forall (·.2.const)⟩ h.band.2.1.isDivisor (·.2.test) (·.2.mass)) rfl rfl
    (onHorocycle rich _ _ generic h.units h.fixed hw h.dwells age (near.frequently (.of_forall cells))
      fun m => ⟨_, le_rfl, ((isDivisor_nsmul h.band.2.1.isDivisor m).add age.convex.isDivisor).max .zero, .of_forall (·.2.age m)⟩)
  exact (eventually_comap.1 this).mono fun T e s => e ⟨T, s⟩ rfl

theorem OnFormal.nearly (van : OnFormal c τ β t test) (h : Places c τ β κ) (nz : t ≠ 0) (hw : 0 < w) (steady : IsSteady (allPlaces P) β test)
    (r n₀ k : ℕ) [NeZero r] {H' : P → ℝ} (cH' : IsConvex H') {norm : ℝ → ℝ} (bound : ∀ᶠ T in (allPlaces P).rich, T.C = Cox.const r n₀ → ∀ ρ χ, 1 ≤ ρ →
      ρ • T.H - H' ∈ T.Nef → T.IsTest (T.LiesOn β) 1 χ → T.IsTest (T.LiesOn β) (norm ρ) (test T χ)) :
    ∃ s ∈ (allPlaces P).rich, ∀ {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
      {𝔸 : Axes 𝒜 r} [Module ℝ G] (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n₀), (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], K.sheaves reg R ∈ s) →
      ∀ ε > 0, ∃ m u, Acts K u ∧ (∀ᶠ φ in bumps (Grand.adelicCoordinates n t), k • halves c w φ ≤ u) ∧
        Nearly (eqn K τ) (K.toTest reg β test).t (eqn K (fibres c m)) ε fun X => Kills (eqn K u) (𝟙 X) ∧ Avoids (eqn K κ) X := by
  have z : Grand.adelicCoordinates n t ≠ 0 := EmbeddingLike.map_ne_zero_iff.2 nz
  obtain ⟨v, age⟩ := exists_isAge (Leg.first (S := ⟨c, τ, h.band.1, {0}, ⟨_, rfl⟩, directedOn_singleton _⟩) h.units h.fixed hw) z
  obtain ⟨ψ, b, H, cH, near, all⟩ := h.exists_cells hw z
  choose cb pb sb lb using all
  have db (m) : IsDivisor (b m) := (cH.isDivisor.sub (cb m).isDivisor).congr (by simp)
  have cv (m : ℕ) : IsConvex (m • τ + v) := ((h.band.2.1.const_mul m.cast_nonneg).add age.convex).congr (by simp)
  obtain ⟨d, dd, pd, ld, ud⟩ : ∃ d : ℕ → P → ℝ, (∀ m, IsDivisor (d m)) ∧ (∀ m, 0 ≤ d m) ∧ (∀ m, ∀ j ≤ m, d m ≤ b j) ∧ ∀ m, ∀ᶠ φ in bumps (Grand.adelicCoordinates n t), halves c w φ ≤ d m :=
    ⟨Nat.rec (b 0) fun m d => d ⊓ b (m + 1), Nat.rec (db 0) fun _ d => d.min (db _), Nat.rec (pb 0) fun _ d => le_inf d (pb _),
      Nat.rec (by simp) fun m d j l => l.lt_or_eq.elim (fun l => inf_le_of_left_le (d j (by omega))) (by rintro rfl; exact inf_le_right),
      Nat.rec (lb 0) fun m d => (d.and (lb (m + 1))).mono fun _ => le_inf_iff.2⟩
  obtain ⟨s, ms, steady⟩ := steady
  have nef {u} (h : IsConvex u) := Space.eventually_nef (Y := allPlaces P) h
  refine ⟨_, (van.eventually h hw age near (fun m => ⟨db m, sb m⟩) (Cox.const r n₀) (2 * (8 * (r + 3) * k))).and <| bound.and <| Eventually.and ms <|
    (Space.eventually_absorbs (Y := allPlaces P) cH').and <| ((nef h.band.2.1).and (nef h.band.2.2)).and <|
    (nef h.edge.1).and <| (eventually_div h.strict.1).and <|
    ((eventually_countable_ball (Set.to_countable {N | N ≠ 0})).2 fun N z => (nef (h.legs N z).1).and (nef (h.legs N z).2)).and <|
    eventually_countable_forall.2 fun m => (nef (cb m)).and <| (eventually_div (db m)).and <| (nef (u := (m • τ + v)⁺) ((cv m).max .zero)).and
      (eventually_div (u := d m ⊓ (m • τ + v)⁻) ((dd m).min ((cv m).isDivisor.neg.max .zero))), @fun G B S _ _ _ _ _ 𝒜 _ 𝔸 _ K reg rich ε pε => ?_⟩
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := exists_values
  obtain ⟨-, -, -, ⟨ρ, one, big⟩, nτ, nk, dB, nl, rest⟩ := rich R₀
  have acts {u} (d : u ∈ (K.sheaves reg R₀).Div) (p : 0 ≤ u) : Acts K u := K.of_eff ⟨d, p⟩
  have level {u} (h : u ∈ (K.sheaves reg R₀).Nef ∧ -u ∈ (K.sheaves reg R₀).Nef) : Level K (eqn K u) := ⟨K.deg_mem h.1, map_neg K.deg u ▸ K.deg_mem h.2⟩
  have aτ := acts (Sheaves.mem_div nτ.1) h.band.1
  have ak := acts (Sheaves.mem_div nk) h.edge.2.1
  have aB := acts dB h.strict.2.1
  have al (N z) := acts (Sheaves.mem_div (nl N z).1) fun _ => legs_nonneg ..
  have az (m) : Acts K (fibres c m) := al _ m.factorial_ne_zero
  have fz (m) : Level K (eqn K (fibres c m)) := level (nl _ m.factorial_ne_zero)
  have ab (m) := acts (rest m).2.1 (pb m)
  have av (m) := acts (Sheaves.mem_div (rest m).2.2.1) (posPart_nonneg _)
  have ad (m) := acts (rest m).2.2.2 (le_inf (pd m) (negPart_nonneg _))
  have stable {u} (a : Acts K u) (m : u ∈ (K.sheaves reg R₀).Nef) : Stable 𝔸 (eqn K u) := stable_form K (K.deg_mem m) (by obtain ⟨g, p, rfl⟩ := a; simpa)
  have isTest (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := (rich R).2.1 rfl ρ _ one big (K.isTest_chi reg _)
  have ⟨gB, pB, eB⟩ := aB
  have good : IsGood (eqn K τ) (K.form gB) (eqn K κ) (K.toTest reg β test).t (norm ρ) := by
    have e {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {M : 𝔸.Mod R} (h) : (K.sheaves reg R).LiesOn β (Cox.ob M) := eB ▸ (K.liesOn_ord pB).2 h
    refine ⟨fun R _ _ _ _ _ _ x a b => (isTest R).1 (Cox.ext_ob_iff_isExt.2 x) (e a) (e (.ext (FinPart.isExt_iff.1 x) a b)) (e b), (isTest R₀).nonneg,
      fun {R _ _ _ X} a => ((isTest R).le (e a)).trans_eq (congrArg _ (Cox.mass_isoClass (M := X))), ?_, ?_⟩
    · intro I R _ _ _; exact steady K reg (fun R _ _ _ => (rich R).2.2.1) gB eB
    rw [← eqn_ord, eB, ← aB.eqn_nsmul, ← (aB.nsmul 2).eqn_add ak]
    exact aτ.dvd ((aB.nsmul 2).add ak) h.edge.2.2
  have ignored : Ignored (eqn K τ) (K.toTest reg β test).t (fun m => eqn K ((8 * (r + 3) * k) • b m)) (fun m => eqn K (κ + (m • τ + v)⁺))
      fun m => eqn K (fibres c m) := by
    obtain ⟨g, pg, rfl⟩ := aτ
    have flat := eqn_ord (K := K) g ▸ level nτ
    rw [eqn_ord]
    refine ⟨((2 * 1) ^ Cox.const r n₀)⁻¹, by positivity, fun R _ _ _ T f small kill avoid leg => ?_⟩
    have cancel {u} (a : Acts K u) (x : Avoids (eqn K u) T) (D l) (e : (K.sheaves reg R).Eff D) : Big.IsKilledBy K T reg (D + u) l → Big.IsKilledBy K T reg D l := by
      obtain ⟨g, p, rfl⟩ := a; exact Big.IsKilledBy.cancel p (eqn_ord (K := K) g ▸ x) e
    have le : K.ord gB ≤ K.ord g := eB ▸ h.strict.2.2
    obtain ⟨Z, sZ, gap⟩ := h.level
    obtain ⟨j, up⟩ := (le_fibres sZ).exists
    refine (res_eq_layer reg pg f (eB ▸ isTest R) flat pB le (avoids_of_dvd ((avoids_of_dvd (avoid 0) ⟨_, ak.eqn_add (av 0)⟩).mul ((leg j).pow j)) ?_)).symm.trans
      ((eB ▸ (rich R).1) ⟨Big.cones K T reg pg f, _, rfl, K.isTest_chi reg _, ?_, fun m => ?_,
      fun m => cancel (av m) (avoids_of_dvd (avoid m) (Dvd.intro_left _ (ak.eqn_add (av m)).symm)),
      fun N z => cancel (al N z) (avoids_of_dvd (leg N) ((al N z).dvd (az N) (legs_le z)))⟩)
    · rw [← eqn_ord, ← (az j).eqn_nsmul, ← ak.eqn_add ((az j).nsmul j)]
      exact Acts.dvd ⟨_, by simpa, rfl⟩ (ak.add ((az j).nsmul j)) (by rw [map_sub, eB]; exact gap.trans (add_le_add_right up _))
    · rw [obj_single reg pg f (N := ⟨_, f⟩) (.refl _)]
      refine ((K.sheaves reg R).mass_twist le_rfl (by rw [one_smul]; exact add_mem (K.sheaves reg R).nef nτ.2)
        (by rw [one_smul, sub_neg_eq_add]; exact add_mem (K.sheaves reg R).nef nτ.1) rfl).trans ?_
      exact (le_inv_mul_iff₀ (by unfold Objects.cost; positivity)).1 (Cox.mass_isoClass.trans_le (small.trans (mul_one _).ge))
    · obtain ⟨x, p, e⟩ := (ab m).nsmul (2 * (8 * (r + 3) * k))
      exact e ▸ Big.isKilledBy_of_kills p (by rw [← eqn_ord, e, mul_smul, ((ab m).nsmul _).eqn_nsmul, sq]; exact kill m)
  obtain ⟨L, pL, strict⟩ := exists_nearly_mul reg good (level nτ) (stable ak nk) (K.deg (k • H))
  have narrow (j : ℕ) (m) : K.deg (j • H) - (eqn K (j • b m)).g ∈ K.nef := by
    simpa only [smul_sub, map_sub] using! K.deg_mem (nsmul_mem (rest m).1 j)
  obtain ⟨m, main⟩ := ignored.nearly reg good (level nτ) fz (narrow _) (fun m => ⟨stable (ak.add (av m)) (add_mem nk (rest m).2.2.1), _, ak.eqn_add (av m)⟩)
    (fun j m l => ⟨(ak.add (av j)).dvd (ak.add (av m)) (add_le_add_right (posPart_mono (add_le_add_left (nsmul_le_nsmul_left h.band.1 l) _)) _),
      (az j).dvd (az m) (fibres_mono l)⟩) (div_pos pε pL)
  obtain ⟨W, sW, old⟩ := age.le
  obtain ⟨i, old, under⟩ := (near.eventually (old.and (ud m))).exists
  obtain ⟨j, large, up⟩ := ((eventually_ge_atTop m).and (le_fibres (sW.abs.add (sb i)))).exists
  refine ⟨j, _, (ab i).nsmul k, (lb i).mono fun _ l => nsmul_le_nsmul_right l k, ?_⟩
  rw [← mul_div_cancel₀ ε pL.ne']
  refine strict (j := k * j) (b := eqn K (k • (d m ⊓ (m • τ + v)⁻))) (fz j) (by positivity) (narrow k i) ?_
    ((main.dvd reg (fz m) (fz j) ((az m).dvd (az j) (fibres_mono large))).mono fun ⟨kill, avoid⟩ => ⟨fun j l => kill.of_dvd ?_, ?_⟩)
  · rw [← aτ.eqn_add (az j), ← (aτ.add (az j)).eqn_nsmul, ← ((aτ.add (az j)).nsmul _).eqn_add ((ad m).nsmul k)]
    refine ((ab i).nsmul k).dvd (((aτ.add (az j)).nsmul _).add ((ad m).nsmul k)) ?_
    rw [mul_smul, ← smul_add, smul_add j]
    refine nsmul_le_nsmul_right (fun p => ?_) k
    have all := And.intro (old p) <| And.intro (under p) <| And.intro (up p) <| And.intro (nsmul_le_nsmul_left h.band.1 large p) (nsmul_nonneg h.band.1 m p)
    simp only [posPart, negPart, Pi.add_apply, Pi.sup_apply, Pi.inf_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply, Pi.abs_apply] at all ⊢
    clear * - all; grind
  · rw [← ((ad m).nsmul k).eqn_nsmul, ← mul_smul]
    exact ((ad m).nsmul _).dvd ((ab j).nsmul _) (nsmul_le_nsmul_right (inf_le_of_left_le (ld m j l)) _)
  · rw [(ad m).eqn_nsmul, ← pow_mul] at kill
    exact ak.eqn_add (av m) ▸ avoid.mul (avoids_of_nil ((av m).noZero (ad m) (by rw [inf_left_comm, posPart_inf_negPart_eq_zero, inf_of_le_right (pd m)]))
      (nil_of_pow (nil_of_kills kill)))

end FormsAsCovers.Boundary.Flat
