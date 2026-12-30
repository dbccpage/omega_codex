import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Laurent
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Evaluation.Taylor
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.EisensteinKronecker.Poles

noncomputable section
namespace ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
open Filter Topology Z.K Matrix
open MvPowerSeries (rescale)

section
variable {A R K : Type} [CommRing A] [CommRing R] [Field K] [CharZero K] (f : A →+* R) (T : A →+* K)

def quots : Subring R where
  carrier := {F | ∃ a b, T b ≠ 0 ∧ f a = f b * F}
  zero_mem' := ⟨0, 1, by simp⟩
  one_mem' := ⟨1, 1, by simp⟩
  neg_mem' := fun ⟨a, b, n, e⟩ => ⟨-a, b, n, by simpa⟩
  add_mem' := fun ⟨a, b, n, e⟩ ⟨a', b', n', e'⟩ => ⟨a * b' + b * a', b * b', by simp [n, n'], by simp [e, e']; ring⟩
  mul_mem' := fun ⟨a, b, n, e⟩ ⟨a', b', n', e'⟩ => ⟨a * a', b * b', by simp [n, n'], by simp [e, e']; ring⟩

theorem exists_quot (h : ∀ a, f a = 0 → T a = 0) : ∃ l : R →+ K, (∀ F a b, T b ≠ 0 → f a = f b * F → l F = T a / T b) ∧
    ∀ F ∈ quots f T, ∀ G ∈ quots f T, l (F * G) = l F * l G := by
  obtain ⟨l, H⟩ := exists_hom (fun F z => ∃ a b, T b ≠ 0 ∧ f a = f b * F ∧ z = T a / T b)
    (fun z => ⟨fun ⟨a, b, _, e, q⟩ => by rw [q, h a (by simpa using e), zero_div], fun e => ⟨0, 1, by simpa⟩⟩)
    fun ⟨a, b, n, e, q⟩ ⟨a', b', n', e', q'⟩ => ⟨a * b' - b * a', b * b', by simp [n, n'], by simp [e, e']; ring, by
      simp [q, q', div_sub_div _ _ n n']⟩
  have H (F a b n e) := H F _ ⟨a, b, n, e, rfl⟩
  refine ⟨l, H, fun F ⟨a, b, n, e⟩ G ⟨a', b', n', e'⟩ => ?_⟩
  rw [H _ _ _ n e, H _ _ _ n' e', H _ (a * a') (b * b') (by simp [n, n']) (by simp [e, e']; ring)]
  simp [div_mul_div_comm]
end

variable {p : ℕ} [Fact p.Prime] {d : ℕ} {J : Type} [Fintype J] [DecidableEq J] (v : Module.Basis (Fin d) ℂ (J → ℂ)) (ι : ℂ →+* ℂ_[p])
  {a b : (J → ℂ) → ℂ} {F G : Fn J}

def nr : Fn J →+* Germ (𝓝 0 ⊓ residual (J → ℂ)) ℂ := CechFormalProperties.cmp (tendsto_id'.2 inf_le_right)

def nrA : AnalyticAtZeroSubring (J → ℂ) →+* Germ (𝓝 0 ⊓ residual (J → ℂ)) ℂ := (Germ.coeRingHom _).comp (AnalyticAtZeroSubring _).subtype

theorem nr_zero (a : AnalyticAtZeroSubring (J → ℂ)) (h : nrA a = 0) : up.comp (taylorRingHom₂ v ι) a = 0 := by
  obtain ⟨s, hs, t, ht, z⟩ := eventually_inf.1 (Germ.coe_eq.1 h)
  refine (congrArg up (tay_congr ?_)).trans (up.comp (taylorRingHom₂ v ι)).map_zero
  filter_upwards [eventually_mem_nhds_iff.2 hs, AnalyticAt.eventually_analyticAt a.2] with x m k
  exact tendsto_nhds_unique_of_frequently_eq k.continuousAt tendsto_const_nhds
    (((mem_closure_iff_frequently.1 (dense_of_mem_residual ht x)).and_eventually m).mono fun y h => z y h.symm)

def MeromorphicGerms : Subring (Fn J) := (quots nrA (up.comp (taylorRingHom₂ v ι))).comap nr

def laurentExpansion₂ : Fn J →+ SeriesFractionField p d := (exists_quot _ _ (nr_zero v ι)).choose.comp (nr (J := J)).toAddMonoidHom

variable {v ι}

theorem laurentExpansion_eq_div (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0) (n : up (tay v ι b) ≠ 0) (e : nr (Germ.ofFun a) = nr (Germ.ofFun b) * nr F) :
    F ∈ MeromorphicGerms v ι ∧ laurentExpansion₂ v ι F = up (tay v ι a) / up (tay v ι b) :=
  ⟨⟨⟨a, ha⟩, ⟨b, hb⟩, n, e⟩, (exists_quot _ _ (nr_zero v ι)).choose_spec.1 _ ⟨a, ha⟩ ⟨b, hb⟩ n e⟩

theorem laurentExpansion_mul (h : F ∈ MeromorphicGerms v ι) (k : G ∈ MeromorphicGerms v ι) : laurentExpansion₂ v ι (F * G) = laurentExpansion₂ v ι F * laurentExpansion₂ v ι G :=
  (congrArg (exists_quot _ _ (nr_zero v ι)).choose (nr.map_mul F G)).trans ((exists_quot _ _ (nr_zero v ι)).choose_spec.2 _ h _ k)

theorem lau_congr_of_eqNear (h : EqNear 0 F G) : laurentExpansion₂ v ι F = laurentExpansion₂ v ι G :=
  congrArg (exists_quot _ _ (nr_zero v ι)).choose ((RingHom.sub_mem_ker_iff nr).1 (CechFormalProperties.eqNear_iff.1 h))

theorem laurent_germ_of_analyticAt (h : AnalyticAt ℂ a 0) : Germ.ofFun a ∈ MeromorphicGerms v ι ∧ laurentExpansion₂ v ι (Germ.ofFun a) = up (tay v ι a) := by
  simpa [tay_const] using laurentExpansion_eq_div (v := v) (ι := ι) (F := .ofFun a) h (analyticAt_const (v := 1)) (by simp [tay_const]) (one_mul _).symm

theorem laurentExpansion_smul (h : F ∈ MeromorphicGerms v ι) (c : ℂ) : c • F ∈ MeromorphicGerms v ι ∧ laurentExpansion₂ v ι (c • F) = cst (ι c) * laurentExpansion₂ v ι F := by
  obtain ⟨m, e⟩ := laurent_germ_of_analyticAt (v := v) (ι := ι) (analyticAt_const (v := c))
  rw [tay_const] at e
  rw [CechFormalProperties.smul_eq]; exact ⟨mul_mem m h, (laurentExpansion_mul m h).trans (congrArg (· * _) e)⟩

theorem taylor_denominator_ne_zero (h : CechFormalProperties.Ok b) : up (tay v ι b) ≠ 0 := (map_ne_zero_iff _ up_inj).2 fun e =>
  (mem_closure_iff_frequently.1 (dense_of_mem_residual h.ne 0)) ((tay_inj (h.an 0) e).mono fun _ => not_not_intro)

theorem taylor_pow_mul_laurent_div_pow (ha : AnalyticAt ℂ a 0) (h : CechFormalProperties.Ok b) (m : ℕ) :
    Germ.ofFun (a / b ^ m) ∈ MeromorphicGerms v ι ∧ up (tay v ι b) ^ m * laurentExpansion₂ v ι (Germ.ofFun (a / b ^ m)) = up (tay v ι a) := by
  have e : up (tay v ι (b ^ m)) = up (tay v ι b) ^ m := (up.comp (taylorRingHom₂ v ι)).map_pow ⟨b, h.an 0⟩ m
  have n := e.trans_ne (pow_ne_zero _ (taylor_denominator_ne_zero h))
  refine (laurentExpansion_eq_div ha ((h.an 0).pow m) n ?_).imp_right fun q => by rw [q, ← e, mul_div_cancel₀ _ n]
  exact Germ.coe_eq.2 ((h.ne.filter_mono inf_le_right).mono fun z k => (mul_div_cancel₀ (a z) (pow_ne_zero m k)).symm)

section
variable {g : GL J ℂ} {x : Fin d → ℂ} (e : ∀ σ, g.val *ᵥ v σ = x σ • v σ)
include e

theorem tay_pull (h : AnalyticAt ℂ a 0) : (tay v ι fun z => a (g.val *ᵥ z)) = rescale (fun σ => ι (x σ)) (tay v ι a) :=
  tay_comp h (LinearMap.toContinuousLinearMap g.val.mulVecLin) e

theorem laurent_pull_eq_prod_mul {τ} (hτ : IsSc τ fun σ => ι (x σ)) (h : F ∈ MeromorphicGerms v ι) : laurentExpansion₂ v ι (Fn.pull g F) = cst (∏ σ, ι (x σ)) * τ (laurentExpansion₂ v ι F) := by
  have det : g.val.det = ∏ σ, x σ := by
    rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix v, ← det_diagonal]
    congr 1; ext i j; by_cases q : i = j <;> simp [LinearMap.toMatrix_apply, e, q]
  obtain ⟨⟨a, ha : AnalyticAt ..⟩, ⟨b, hb : AnalyticAt ..⟩, n, q⟩ := h
  obtain ⟨m, k⟩ := laurentExpansion_eq_div (v := v) (ι := ι) (F := CechFormalProperties.pb g F) (CechFormalProperties.analytic_pull (g := g) (f := a) (by simpa))
    (CechFormalProperties.analytic_pull (g := g) (f := b) (by simpa)) (by rw [tay_pull e hb, ← hτ]; exact (map_ne_zero τ).2 n) (by
      induction F using Germ.inductionOn
      exact Germ.coe_eq.2 (((Continuous.tendsto' (by fun_prop) 0 0 (mulVec_zero g.val)).inf (tendsto_mulVec g)).eventually (Germ.coe_eq.1 q)))
  refine (laurentExpansion_smul m _).2.trans ?_
  rw [k, (laurentExpansion_eq_div ha hb n q).2, det, map_prod ι, map_div₀, hτ, hτ, tay_pull e ha, tay_pull e hb]
end

theorem jet_eq (h : AnalyticAt ℂ a 0) (m : ℕ) : ι (jet v m a) = tc (m • ones) (tay v ι a) := by
  induction m generalizing a with
  | zero => simp [jet, taylorCoeff_zero₂]
  | succ m ih =>
    have (l : List (Fin d)) : AnalyticAt ℂ ((l.map v).foldr dd a) 0 ∧
        ∀ k, tc k (tay v ι ((l.map v).foldr dd a)) = tc (k + (l.map (Finsupp.single · 1)).sum) (tay v ι a) := by
      induction l with
      | nil => simpa
      | cons σ l ih => exact ⟨analyticAt_directionalDeriv ih.1 _, fun k => by rw [List.map_cons, List.foldr_cons, ← partialDeriv_taylor ih.1, ← tc_add_single_eq_tc_partialDeriv, ih.2, add_assoc]; rfl⟩
    obtain ⟨an, e⟩ := this (.ofFn id)
    simp only [List.map_ofFn, List.sum_ofFn] at an e
    rw [succ_nsmul]; exact (ih an).trans (e _)

theorem lam_coe (h : AnalyticAt ℂ a 0) : lam (laurentExpansion₂ v ι (.ofFun a)) = fun m => tc m (tay v ι a) := by
  ext m; rw [(laurent_germ_of_analyticAt h).2, ← frac_zero, lam_frac, add_zero]; rfl

theorem prim_eq (h : AnalyticAt ℂ a 0) {P} (l : Lim (lam (laurentExpansion₂ v ι (.ofFun a))) P) : prim v ι (.ofFun a) = P := by
  have e {a} (h : AnalyticAt ℂ a 0) (j : ℕ) : lam (laurentExpansion₂ v ι (.ofFun a)) (wt 0 j) = ι (jet v (j.factorial - 1) a) := by
    rw [lam_coe h, jet_eq h, show wt 0 j = (j.factorial - 1) • ones (d := d) by ext; simp [wt]]
  obtain ⟨ε, H⟩ := exists_hom (fun (F : (Fin d →₀ ℕ) → ℂ_[p]) z => Tendsto (fun j => F (wt 0 j)) atTop (𝓝 z))
    (by simp [eq_comm]) Tendsto.sub
  exact Classical.epsilon_spec (p := fun ε : Fn J →+ ℂ_[p] => ∀ G z, AnalyticAt ℂ G 0 →
    Tendsto (fun j : ℕ => ι (jet v (j.factorial - 1) G)) atTop (𝓝 z) → ε G = z)
    ⟨ε.comp (lam.comp (laurentExpansion₂ v ι)), fun G z h t => H _ _ ((tendsto_congr (e h)).2 t)⟩ a P h ((l 0).congr (e h))

theorem tay_den {U : ChartCandidate J} {s} (h : ∀ V ∈ U :: s, CechFormalProperties.Ok V.2) : tay v ι (den (U :: s)) = tay v ι U.2 * tay v ι (den s) := by
  rw [List.forall_mem_cons] at h
  rw [CechFormalProperties.den_cons, tay_mul (h.1.an 0) ((CechFormalProperties.ok_den_of_forall h.2).an 0)]

theorem tay_nil : tay v ι (den []) = 1 := (taylorRingHom₂ v ι).map_one

theorem pole_of {o : Fin d ≃ J} {S c r} (h : PoleAt o S c 0 r) {U : Fin d → ChartCandidate J} (hS : ∀ j, U j ∈ S) (ok : ∀ j, CechFormalProperties.Ok (U j).2)
    {f : Fin d → PS p d} (dv : ∀ j, tay v ι (U j).2 ∣ f j) :
    ∃ A, ι (basisDeterminant o v) * A.det = 1 ∧ Pole f (fun s => laurentExpansion₂ v ι (c (s.map U))) (ι r) A := by
  obtain ⟨A, hA⟩ : ∃ A, A * ι.mapMatrix (of fun σ j => v σ (o j))ᵀ = 1 := by
    refine ⟨ι.mapMatrix (v.toMatrix ((Pi.basisFun ℂ J).reindex o.symm)), ?_⟩
    rw [← _root_.map_mul, ← ι.mapMatrix.map_one, ← v.toMatrix_mul_toMatrix_flip ((Pi.basisFun ℂ J).reindex o.symm)]
    congr 2
  have oks (s : List (Fin d)) : ∀ V ∈ s.map U, CechFormalProperties.Ok V.2 := List.forall_mem_map.2 fun _ _ => ok _
  have mer (s : List (Fin d)) {F} (h : IsMeromorphicWithPolesAlong 0 (s.map U) F) : F ∈ MeromorphicGerms v ι ∧ ∀ᶠ n in atTop, Pol .univ f s (laurentExpansion₂ v ι F) n := by
    obtain ⟨m, G, an, rfl⟩ := h
    have : tay v ι (den (s.map U)) ∣ (s.map f).prod := by
      induction s with
      | nil => simp [tay_nil]
      | cons j s ih => exact (tay_den (oks (j :: s))).dvd.trans (mul_dvd_mul (dv j) ih)
    refine (taylor_pow_mul_laurent_div_pow an (CechFormalProperties.ok_den_of_forall (oks s)) m).imp_right fun e => (eventually_ge_atTop m).mono fun n l => ?_
    obtain ⟨w, q⟩ := pow_dvd_pow_of_dvd_of_le this l
    exact ⟨tay v ι G * w, trivial, by rw [← map_pow, q, _root_.map_mul, _root_.map_mul, map_pow, ← e]; ring⟩
  obtain ⟨t, b, ht, hb, one, e⟩ := h
  have mt (i j) := mer [i] (ht (U i) j)
  let z (j) : (J → ℂ) →L[ℂ] ℂ := .proj (o j)
  refine ⟨A, ?_, fun i j => laurentExpansion₂ v ι (t (U i) j), fun s => laurentExpansion₂ v ι (b (s.map U)), fun j => up (tay v ι (z j)), fun i j => (mt i j).2,
    fun s => (mer s (hb _)).2, fun n i => ?_, fun σ => ?_, fun s l => ?_⟩
  · rw [mul_comm, basisDeterminant, ← det_transpose (of _), RingHom.map_det, ← det_mul, hA, det_one]
  · have := lau_congr_of_eqNear (v := v) (ι := ι) (one (by simpa using n) _ (hS i))
    simp only [map_sum, sub_zero] at this
    refine (Finset.sum_congr rfl fun j _ => ?_).trans (this.trans ((laurent_germ_of_analyticAt analyticAt_const).2.trans (by simp [tay_const])))
    exact ((laurentExpansion_mul (mt i j).1 (laurent_germ_of_analyticAt ((z j).analyticAt 0)).1).trans (congrArg _ (laurent_germ_of_analyticAt ((z j).analyticAt 0)).2)).symm
  · have (τ : Fin d) : ∑ j, A σ j * ι (z j (v τ)) = if σ = τ then 1 else 0 := congrFun₂ hA σ τ
    simp only [← up_smul, ← map_sum, tay_lin, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]; simp [← Finset.sum_smul, this]
  · obtain ⟨w, rfl⟩ := exists_ofFn l
    let L : MeromorphicGerms v ι →+* SeriesFractionField p d := .mk' ⟨⟨fun F => laurentExpansion₂ v ι F, (laurent_germ_of_analyticAt analyticAt_const).2.trans (by simp [tay_const])⟩,
      fun F G => laurentExpansion_mul F.2 G.2⟩ fun F G => (laurentExpansion₂ v ι).map_add F G
    let t' (i j) : MeromorphicGerms v ι := ⟨_, (mt i j).1⟩
    have q : (of fun i => t ((U ∘ w) i)).det = (cf t' (.ofFn w)).1 := ((map_cauchyFantappie (MeromorphicGerms v ι).subtype t' _).trans (cauchyFantappie_ofFn_eq_det _ w)).symm
    beta_reduce
    rw [← map_cob, ← cob_map, List.map_ofFn, lau_congr_of_eqNear (e (U ∘ w) fun _ => hS _), map_add, q, (laurentExpansion_smul (Subtype.prop _) r).2]
    exact congrArg (_ * · + _) (map_cauchyFantappie L t' _)

end ArtinSoluble.C.Zeta.EisensteinKronecker.Evaluation₆
