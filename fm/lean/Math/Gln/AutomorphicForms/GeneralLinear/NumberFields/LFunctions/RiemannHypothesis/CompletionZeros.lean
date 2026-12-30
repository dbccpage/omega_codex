import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.CompletionZerosStatement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RiemannHypothesis.GrandRiemannHypothesis
import Gln.AutomorphicForms.GeneralLinear.AllFields.Main

open NumberField Filter Complex RamanujanSelberg Topology
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Link.H
open GeneralLinearForms.SatakeSystemBackground LanglandsGroupStatements GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂
open G hiding isobaric_grand_riemann_hypothesis isob' grand standard
variable {k : Type} [Field k] [NumberField k] {S : Finset (Pl k)} {a : Sys k}

def Right (S : Finset (Pl k)) (a : Sys k) : Prop := ∃ (T : Multiset ℝ) (H : ℂ → ℂ), Meromorphic H ∧ DifferentiableOn ℂ H {s | 0 < s.re} ∧ (∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) ∧
  ∀ s : ℂ, 1 < s.re → HasProd (fun v : {v // v ∉ S} => (eulerFactorPolynomial (a v) (qs v.1 s))⁻¹) (H s / pol T s)

theorem nz {H : ℂ → ℂ} {u : ℝ} {m : ℕ} (dH : Differentiable ℂ H) (pf : PairGroupings.IsZeroFreePairContinuation S a one H u m)
    (eu : IsEuler S (fun v => eulerFactorPolynomial (a v)) fun s => H s / pol (Multiset.replicate m u) s) : Right S a → ∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0 := fun ⟨T, G, _, h2, h3, h4⟩ s hs z => by
  have := idt (dH.mul (pol_diff T)).differentiableOn (h2.mul (pol_diff (Multiset.replicate m u)).differentiableOn) (fun s hs =>
    (div_eq_div_iff (pol_ne _ (by linarith)) (pol_ne _ (by linarith))).1 ((eu s hs).unique (h4 s (by linarith)))) (s := s) (by linarith)
  simp only [Pi.mul_apply, z, zero_mul] at this
  exact h3 s hs ((mul_eq_zero.1 this.symm).resolve_right (pol_ne _ fun x => pf.2.2 s x.ge z))

theorem single' [IsTotallyReal k] (t1 : WhittakerExponentBound.T1F k) (tI : HalfIntegralAtInfinity k) (ur : Main.Unramified k) (cr : ∀ (f : Form k) S a, Par f S a → Right S a)
    {f : Form k} (hf : Par f S a) : ∃ T L, IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ Completes f.n S T L := by
  have := s_Ra_adelesLocallyCompact k
  have key : ∀ (f : Form k) S a H u m, Par f S a → Differentiable ℂ H → PairGroupings.IsZeroFreePairContinuation S a one H u m → m = 0 ∨ u = 0 ∧ S = ∅ → (∀ s : ℂ, 1 / 2 < s.re → H s ≠ 0) →
      Completes f.n S (Multiset.replicate m 0) fun s => H s / (s - 1) ^ m := fun f S a H u m hf dH pf hm nz => by
    have t : f.IsTemperedAtAlmostAllPlaces := S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hf v hv, ur f v _ (hf v hv)⟩
    obtain ⟨β, G, h1, h2, h3, h4⟩ := core f S a hf (fun v z hz => t1 v _ 0 z (t.mono fun v ⟨a, ha, h⟩ => ⟨a, ha, fun z hz => by rw [h z hz, Real.rpow_zero]⟩) hz) (tI _ t) H u m dH pf hm
    exact lam h1 h2 h3 h4 nz
  obtain ⟨H, u, m, dH, pf, eu, rfl | ⟨rfl, hn, ha⟩, -⟩ := std hf
  · exact ⟨_, _, eu, Completes.congr (key f S a H u 0 hf dH pf (.inl rfl) (nz dH pf eu (cr f S a hf))) fun s _ => by simp [pol]⟩
  obtain ⟨o, ho, hs, -⟩ := s_GammaMultiplicativity_St_triv k
  have hP : Par o ∅ one := fun v _ => hs v
  obtain ⟨H', u', m', dH', pf', eu', -, -⟩ := std hP
  obtain ⟨rfl, rfl⟩ := pf'.2.1.2 fun v _ => by simp [one]
  have z := key o ∅ one H' 0 1 hP dH' pf' (.inr ⟨rfl, rfl⟩) (nz dH' pf' eu' (cr _ _ _ hP))
  rw [ho] at z
  refine ⟨_, _, eu, hn ▸ Completes.congr (shift u z) fun s hs => ?_⟩
  have e : ∀ v : Pl k, eulerFactorPolynomial (one v) (qs v (s - u * I)) = eulerFactorPolynomial {qs v (-(u * I))} (qs v s) := fun v => by simp [one, eulerFactorPolynomial, sub_eq_add_neg s, residueCardPow_add₃, mul_comm]
  have p := eu' (s - u * I) (by simpa using hs)
  have p' := less (g := fun v => (eulerFactorPolynomial {qs v (-(u * I))} (qs v s))⁻¹) (Finset.empty_subset S) (L := H s / pol (Multiset.replicate 1 u) s) (by
    convert eu s hs using 4 with v; exact (ha _ v.2).symm)
  simp only [e] at p
  have n : ∏ v ∈ S, eulerFactorPolynomial {qs v (-(u * I))} (qs v s) ≠ 0 := by
    simp only [← e]
    exact prod_eulerFactor_ne_zero (by simp [one]) (by simp; linarith)
  have := p.unique p'
  rw [Finset.sdiff_empty, Finset.prod_inv_distrib, eq_mul_inv_iff_mul_eq₀ n] at this
  rw [← this]
  simp [pol]

theorem crit {d : ℕ} : Right S a → (∃ T L, IsEuler S (fun v => eulerFactorPolynomial (a v)) L ∧ Completes d S T L) → Critical S a := by
  rintro ⟨T, H, h1, h2, h3, h4⟩ ⟨T', L, hL, β, μ, N, ε, Λ, g1, -, g3, g4, -, g6, -, g8, g9⟩
  refine ⟨T, H, h1, h2, fun s hs z => g8 s ?_, h4⟩
  have := idt ((g6.mul (loc_diff S β μ)).mul (pol_diff T)).differentiableOn (((pow_diff g4).mul ((differentiable_imaginaryAxisPolynomial T').mul (pol_diff T'))).differentiableOn.mul h2) (fun s hs => by
    simp only [Pi.mul_apply]
    rw [g9 s hs, (hL s hs).unique (h4 s (by linarith)), mul_assoc, div_mul_cancel₀ _ (pol_ne T (by linarith)), Multiset.prod_map_mul]) hs
  simp only [Pi.mul_apply, z, mul_zero] at this
  exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (pol_ne T fun x => h3 s (by linarith) z))).resolve_right
    (mul_ne_zero (prod_eulerFactor_ne_zero (fun v hv => (g1 v hv).2) hs) (SelbergMembership_one.invGammaProd_ne_zero_of_re_pos μ g3 s hs))

theorem right (rh : FormsOfAllRanks.Statement.RiemannHypothesis) (r1 : FormsOfAllRanks.Statement.RankOne) (ur : Main.Unramified ℚ) (f : Form ℚ) (S : Finset (Pl ℚ)) (a : Sys ℚ) (h : Par f S a) : Right S a := by
  have key : ∀ n, 0 < n → ∀ E : FormsOfAllRanks.Statement.Eigenform n ℚ, ∃ (T : Multiset ℝ) (L : ℂ → ℂ), Differentiable ℂ L ∧ (∀ s : ℂ, 1 < s.re → HasProd (E.factor s) (L s / pol T s)) ∧
      ∀ s : ℂ, 1 / 2 < s.re → L s ≠ 0 := fun n hn E => by
    obtain rfl | h2 := (Nat.succ_le_of_lt hn).eq_or_lt
    · obtain ⟨L, j, τ, -, h1, h2, h3⟩ := r1 ℚ E
      exact ⟨.replicate j τ, L, h1, fun s hs => by simpa [pol, sub_right_comm] using h2 s hs, h3⟩
    · obtain ⟨L, h1, h2, h3⟩ := rh ℚ n h2 E
      exact ⟨0, L, h1, fun s hs => by simpa [pol] using h2 s hs, h3⟩
  obtain ⟨E, hE⟩ := eigenformOfFormStatement_holds f S a h
  obtain ⟨T, L, h1, h2, h3⟩ := key _ f.pos (toRelease ⟨E.φ, S ∪ E.S, E.α, E.cusp, fun v hv => E.sat v fun x => hv (Finset.mem_union_right _ x)⟩)
  have n : ∀ s : ℂ, 0 < s.re → ∏ v ∈ (S ∪ E.S) \ S, eulerFactorPolynomial (a v) (qs v s) ≠ 0 := fun s => prod_eulerFactor_ne_zero fun v hv z hz => (ur f v _ (h v (Finset.mem_sdiff.1 hv).2) z hz).le
  refine ⟨T, fun s => L s / ∏ v ∈ (S ∪ E.S) \ S, eulerFactorPolynomial (a v) (qs v s), (mero h1).div (mero (differentiable_prod_eulerFactor _ a)), h1.differentiableOn.div (differentiable_prod_eulerFactor _ a).differentiableOn n,
    fun s hs => div_ne_zero (h3 s hs) (n s (by linarith)), fun s hs => ?_⟩
  convert less (g := fun v => (eulerFactorPolynomial (a v) (qs v s))⁻¹) Finset.subset_union_left (S' := S ∪ E.S) (L := L s / pol T s) ?_ using 1
  · rw [Finset.prod_inv_distrib]; ring
  refine Eq.mpr (congrArg (HasProd · _) (funext fun v => ?_)) (h2 s hs)
  show _ = ∏ i, (1 - E.α v i / (Ideal.absNorm v.1.asIdeal : ℂ) ^ s)⁻¹
  rw [← hE _ fun x => v.2 (Finset.mem_union_left _ x), Finset.prod_inv_distrib, eulerFactorPolynomial, Eigenform.params, Multiset.map_map, qs, cpow_neg, q, ofReal_natCast]
  rfl

variable {K : Type} [Field K] [NumberField K] (eQ : Main.Everywhere ℚ) (cQ : ∀ (f : Form ℚ) S a, Par f S a → Critical S a)
include eQ cQ

variable (ev : Main.Everywhere K) (c1 : C1 ℚ K)
include ev c1

theorem isobaric_critical_and_completes {Y : RealIsobaricSum K} (yU : Y.Unitary) {S₀ : Finset (Pl ℚ)} {S : Finset (Pl K)} (o : Over S₀ S) {b : Sys K} (h : ∀ w ∉ S, w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 ∧ Y.HasIsobaricSatakeParameters w (b w)) :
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
  choose T L hL hC using fun i => single (t1 eQ) (tI eQ) (ur eQ) cQ (p i)
  refine ⟨Critical.ind o u' (Critical.congr (Critical.sum Finset.univ _ fun i => cQ _ _ _ (p i)) e), _, _, fun s hs => ?_, by rw [mul_comm, ← gR]; exact Completes.sum _ _ T L hC⟩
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
  obtain ⟨c, T, L, h1, h2⟩ := isobaric_critical_and_completes eQ cQ ev c1 yU o fun w hw => (y w hw).2
  have := Critical.less ss (fun w hw z hz => (u w hw z hz).le) c
  exact ⟨this, Critical.all this, _, S', T, L, ss, o, h1, h2⟩

theorem grand (l : Lifts K) : Grand K := fun s f m r S u hu => by
  obtain ⟨Y, rfl, yU, h, -⟩ := (l s f fun i => S.eventually_cofinite_notMem.mono fun v hv => ⟨_, hu v hv i⟩).2 m r
  exact isob' eQ cQ ev c1 yU (fun _ _ => s_uni _ _) ((S.eventually_cofinite_notMem.and h).mono fun v ⟨hv, h⟩ => h _ (hu v hv))

theorem standard : Standard K := by
  have y : ∀ f : Form K, ∃ Y : RealIsobaricSum K, Y.rank = f.n ∧ Y.Unitary ∧ ∀ v a, Sat v f.φ a → Y.HasIsobaricSatakeParameters v a := fun f =>
    ⟨⟨1, fun _ => f, 0⟩, by simp [RealIsobaricSum.rank], fun _ => rfl, fun v a h => ⟨fun _ => a, fun _ => h, by simp⟩⟩
  have cr : ∀ (f : Form K) S a, Par f S a → Critical S a := fun f S a h => by
    obtain ⟨Y, -, yU, hY⟩ := y f
    exact (isob' eQ cQ ev c1 yU (fun v hv => ur ev f v _ (h v hv)) (S.eventually_cofinite_notMem.mono fun v hv => hY v _ (h v hv))).1
  intro f S a h
  refine ⟨cr f S a h, Critical.all (cr f S a h), fun g b hg => ?_, ?_⟩
  · obtain ⟨Y, -, yU, hY, -⟩ := ev.2.2.1 f g
    refine (isob' eQ cQ ev c1 yU (fun v hv z hz => ?_) (S.eventually_cofinite_notMem.mono fun v hv => hY v _ _ (h v hv) (hg v hv))).imp_right And.left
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
  exact fix ℚ _ _ (r ▸ (isobaric_critical_and_completes eQ cQ ev c1 yU o fun w hw => ⟨e w hw, hY w _ (h w hw)⟩).2)

end H

theorem joinLine : JoinLine := fun rh r1 eQ _ _ _ ev c1 =>
  have r := H.right rh r1 (G.ur eQ)
  have cQ := fun f S a h => H.crit (r f S a h) (H.single' (G.t1 eQ) (G.tI eQ) (G.ur eQ) r h)
  ⟨H.standard eQ cQ ev c1, H.grand eQ cQ ev c1⟩

theorem joinLineAll : JoinLineAll := fun rh r1 c w K _ _ =>
  have h := (allFields c w).2
  (joinLine rh r1 (h ℚ).1 K (h K).1 ((h ℚ).2.2.2 K).1).1

end GeneralLinearForms.Link
