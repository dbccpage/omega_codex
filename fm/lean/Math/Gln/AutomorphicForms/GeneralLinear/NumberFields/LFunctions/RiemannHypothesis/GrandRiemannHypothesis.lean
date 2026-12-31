import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.Completions
import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Conjunction.ConditionalTheorem

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.G
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
variable {K : Type} [Field K] [NumberField K]

theorem ur (ev : Main.Everywhere K) : Main.Unramified K := fun g => (ev.1 g).2.2.2.1

theorem t1 (ev : Main.Everywhere K) : WhittakerExponentBound.T1F K := by
  intro _
  exact s_TemperedEverywhere_St_t1u K fun v f δ c hn hb _ hc => by
    have q1 := numberFieldPlaces_residueCard_holds K
    have := q1.2.1
    obtain ⟨u, a, ha, h⟩ := hb.exists
    obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.1 (ha.1 ▸ f.pos : 0 < a.card)
    have h1 : (1 : ℝ) ≤ q u ^ δ := ur ev f u a ha z hz ▸ h z hz
    have h2 : 0 ≤ δ := not_lt.1 fun e => (Real.rpow_lt_one_of_one_lt_of_neg (by linarith [q1.1 u]) e).not_ge h1
    have h3 := (ev.1 f).2.2.2.2.1 v 1 c one_pos hn hc
    rw [one_mul] at h3
    exact h3.trans (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith [q1.1 v]) h2))

theorem tI (ev : Main.Everywhere K) : HalfIntegralAtInfinity K := fun f hf τ => by
  obtain ⟨g, -, -, h2, h3⟩ := s_ExactTransfers_St_rep K f
  obtain ⟨l, hl⟩ := (h3 τ).1
  exact ⟨g, l, hf.mono fun v ⟨a, ha, _⟩ => ⟨a, ha, h2 v a ha⟩, hl, (ev.1 g).2.2.2.2.2 τ l hl⟩

variable (F : Frame)
include F

theorem crQ (f : Form ℚ) (S : Finset (Pl ℚ)) (a : Sys ℚ) (h : Par f S a) : Critical S a := by
  obtain ⟨E, hE⟩ := eigenformOfFormStatement_holds f S a h
  obtain ⟨ρ, hρ, -⟩ := F.cover f.n f.pos E
  exact ofEqn (s_off completionEulerProductEquation_holds s_move S a (halfShifts_holds s_uni F a ⟨_, ρ, (S.eventually_cofinite_notMem.and hρ).mono fun v ⟨hv, _, h2⟩ u hu => (h2 u hu).trans (hE v hv)⟩)
    fun v hv => ur (rationalFieldConclusion_holds F).2.1 f v _ (h v hv))

variable (ev : Main.Everywhere K) (c1 : C1 ℚ K)
include ev c1

theorem isobaric_grand_riemann_hypothesis {Y : RealIsobaricSum K} (yU : Y.Unitary) {S₀ : Finset (Pl ℚ)} {S : Finset (Pl K)} (o : Over S₀ S) {b : Sys K} (h : ∀ w ∉ S, w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Y.HasIsobaricSatakeParameters w (b w)) :
    Critical S b ∧ ∃ T L, IsEuler S (fun v => eulerFactorPolynomial (b v)) L ∧ Completes (Module.finrank ℚ K * Y.rank) S₀ T L := by
  have u : ∀ w ∉ S, (b w).card ≤ Y.rank ∧ ∀ z ∈ b w, ‖z‖ = 1 := fun w hw => by
    obtain ⟨c, hc, e⟩ := (SelbergMembership_prod.sat_iff_exists_sum_of_unitary Y yU w _).1 (h w hw).2
    rw [e]
    refine ⟨((Multiset.card_sum _ _).trans (Finset.sum_congr rfl fun i _ => (hc i).1)).le, fun z hz => ?_⟩
    obtain ⟨i, -, hz⟩ := Multiset.mem_sum.1 hz
    exact ur ev _ w _ (hc i) z hz
  have u' : ∀ w ∉ S, (b w).card ≤ Y.rank ∧ ∀ z ∈ b w, ‖z‖ ≤ 1 := fun w hw => ⟨(u w hw).1, fun z hz => ((u w hw).2 z hz).le⟩
  obtain ⟨ι, _, g, gR, -, gS⟩ := SelbergMembership_all.fam numberFieldPlaces_aux_holds s_GodementJacquet_St_fib places_over_level_properties c1 Y yU
    (SelbergMembership_prod.mem_t Y yU (S.eventually_cofinite_notMem.mono fun w hw => ⟨_, (h w hw).2, (u w hw).2⟩))
  choose! c hc e using fun v (hv : v ∉ S₀) => gS v b fun w hw => h w fun x => hv (hw ▸ (o w).1 x)
  have p : ∀ i, Par (g i) S₀ fun v => c v i := fun i v hv => hc v hv i
  have eQ := (rationalFieldConclusion_holds F).2.1
  choose T L hL hC using fun i => single (t1 eQ) (tI eQ) (ur eQ) (crQ F) (p i)
  refine ⟨Critical.ind o u' (Critical.congr (Critical.sum Finset.univ _ fun i => crQ F _ _ _ (p i)) e), _, _, fun s hs => ?_, by rw [mul_comm, ← gR]; exact Completes.sum _ _ T L hC⟩
  have x := (conv u' (s := s) (by linarith)).hasProd
  rwa [(up o x).unique (a₂ := ∏ i, L i s) ?_] at x
  convert hasProd_prod (s := Finset.univ) fun i _ => hL i s hs using 2 with v
  rw [show WhittakerExponentBound.ind K b v.1 = _ from (e _ v.2).symm, Finset.prod_inv_distrib]
  congr 1
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [eulerFactorPolynomial]
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, eul_add, ih]

theorem isob' {Y : RealIsobaricSum K} (yU : Y.Unitary) {S : Finset (Pl K)} {b : Sys K} (u : ∀ w ∉ S, ∀ z ∈ b w, ‖z‖ = 1) (h : ∀ᶠ w in cofinite, Y.HasIsobaricSatakeParameters w (b w)) :
    Critical S b ∧ AllCompletions S b ∧ ∃ (S₀ : Finset (Pl ℚ)) (S' : Finset (Pl K)) (T : Multiset ℝ) (L : ℂ → ℂ), S ⊆ S' ∧ Over S₀ S' ∧
      IsEuler S' (fun v => eulerFactorPolynomial (b v)) L ∧ Completes (Module.finrank ℚ K * Y.rank) S₀ T L := by
  have x := SelbergMembership_all.abv (k := ℚ) _ (S.eventually_cofinite_notMem.and ((SelbergMembership_all.unr (k := ℚ) places_over_level_properties).and h))
  obtain ⟨S', o⟩ := (numberFieldPlaces_aux_holds ℚ K).1 (eventually_cofinite.1 x).toFinset
  have y := fun w (hw : w ∉ S') => not_not.1 (fun z => hw ((o w).2 ((Set.Finite.mem_toFinset _).2 z))) w rfl
  have ss : S ⊆ S' := fun w hw => by_contra fun z => (y w z).1 hw
  obtain ⟨c, T, L, h1, h2⟩ := isobaric_grand_riemann_hypothesis F ev c1 yU o fun w hw => (y w hw).2
  have := Critical.less ss (fun w hw z hz => (u w hw z hz).le) c
  exact ⟨this, Critical.all this, _, S', T, L, ss, o, h1, h2⟩

theorem grand (l : Lifts K) : Grand K := fun s f m r S u hu => by
  obtain ⟨Y, rfl, yU, h, -⟩ := (l s f fun i => S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hu v hv i⟩).2 m r
  exact isob' F ev c1 yU (fun _ _ => s_uni _ _) ((S.eventually_cofinite_notMem.and h).mono fun v ⟨hv, h⟩ => h _ (hu v hv))

theorem standard : Standard K := by
  have y : ∀ f : Form K, ∃ Y : RealIsobaricSum K, Y.rank = f.n ∧ Y.Unitary ∧ ∀ v a, Sat v f.φ a → Y.HasIsobaricSatakeParameters v a := fun f =>
    ⟨⟨1, fun _ => f, 0⟩, by simp [RealIsobaricSum.rank], fun _ => rfl, fun v a h => ⟨fun _ => a, fun _ => h, by simp⟩⟩
  have cr : ∀ (f : Form K) S a, Par f S a → Critical S a := fun f S a h => by
    obtain ⟨Y, -, yU, hY⟩ := y f
    exact (isob' F ev c1 yU (fun v hv => ur ev f v _ (h v hv)) (S.eventually_cofinite_notMem.mono fun v hv => hY v _ (h v hv))).1
  intro f S a h
  refine ⟨cr f S a h, Critical.all (cr f S a h), fun g b hg => ?_, ?_⟩
  · obtain ⟨Y, -, yU, hY, -⟩ := ev.2.2.1 f g
    refine (isob' F ev c1 yU (fun v hv z hz => ?_) (S.eventually_cofinite_notMem.mono fun v hv => hY v _ _ (h v hv) (hg v hv))).imp_right And.left
    obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 hz
    rw [norm_mul, ur ev f v _ (h v hv) x hx, ur ev g v _ (hg v hv) w hw, one_mul]
  obtain ⟨H, u, m, dH, pf, eu, hm, -⟩ := std h
  have fix : ∀ (k : Type) [Field k] [NumberField k] d (S₀ : Finset (Pl k)), (∃ T L, IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ Completes d S₀ T L) →
      Completes d S₀ (Multiset.replicate m u) fun s => H s / pol (Multiset.replicate m u) s := fun k _ _ d S₀ ⟨T, L, h1, h2⟩ => by
    have e := fun s hs => (h1 s hs).unique (eu s hs)
    have := Completes.poles h2 dH (fun s hs => pf.2.2 s hs.ge) e
    subst this
    exact Completes.congr h2 e
  refine ⟨_, _, eu, hm.imp (fun x => by simp [x]) fun x => ⟨u, by simp [x.1], x.2⟩, fun _ => fix K _ _ (single (t1 ev) (tI ev) (ur ev) cr h), fun S₀ o e => ?_⟩
  obtain ⟨Y, r, yU, hY⟩ := y f
  exact fix ℚ _ _ (r ▸ (isobaric_grand_riemann_hypothesis F ev c1 yU o fun w hw => ⟨e w hw, hY w _ (h w hw)⟩).2)

theorem grandOver (l : Lifts K) : LiftsAndGrandRiemann K := ⟨l, grand F ev c1 l, standard F ev c1⟩

end G

open LanglandsGroupStatements GeneralLinearForms.Main.Top in
theorem grandRiemannOfPremises_of (H : FormsAsCovers.Summit.Tempered.KnownAtInfinity → FormsAsCovers.Statement.Gaussian ∧ FormsAsCovers.Statement.Rational) : GrandRiemannOfPremises := fun hI Q F hK hC hB hR => by
  obtain ⟨X⟩ := nonempty_frame hK hR ((H hI).2 Q F hK hC hB)
  obtain ⟨t1, t2, t3⟩ := joinTower_of H hI Q F hK hC hB hR
  obtain ⟨l0, l1, l2, l3⟩ := joinLift_of H hI Q F hK hC hB hR
  refine ⟨G.grandOver X (rationalFieldConclusion_holds X).2.1 (s_ExactTransfers_St_c16 ℚ ℚ (Proofs₂.ExactTransfers_ends.wi satake_uniqueness (s_SphericalVectors_St_hI1 ℚ ℚ (Module.finrank_self ℚ)))).1 l0,
    G.grandOver X t1.1 t1.2.2.1 l1, fun K _ _ _ i b => G.grandOver X (t2 K i b).1 (t2 K i b).2.2.1 (l2 K i b), fun p K _ _ => ⟨fun t => G.standard X (t3 p K t).1.1 (t3 p K t).1.2.2.1, fun s => ?_⟩⟩
  have t := (t3 p K fun _ h0 h => h ℚ K s h0).1
  exact G.grandOver X t.1 t.2.2.1 (l3 p K s)

end GeneralLinearForms.Link
