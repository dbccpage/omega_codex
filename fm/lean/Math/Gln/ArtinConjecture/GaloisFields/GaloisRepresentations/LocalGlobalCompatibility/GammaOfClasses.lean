import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalGlobalCompatibility.UnramifiedTwistClasses
set_option autoImplicit false
open NumberField Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.WeilDeligneLocalComparison
open LocalCorrespondence (WD)
open Matrix

section gam
variable {x : LocalCorrespondence.LF}

def dualOf {n : ℕ} (V : WD x n) : WD x n := Classical.choose (dual_ex V)
theorem dualOf_spec {n : ℕ} (V : WD x n) : V.IsDual (dualOf V) := Classical.choose_spec (dual_ex V)

variable (ε : LocalCorrespondence.EpsilonFactorFunction) (D : LocalCorrespondence.Ms x) (Φ : x.W)

def EpsilonMulLInverse {n : ℕ} (V : WD x n) (s : ℂ) : ℂ := V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s
def DualLInverse {n : ℕ} (V : WD x n) (s : ℂ) : ℂ := (dualOf V).WeilDeligneLFactorInv Φ (1 - s)
def WeilDeligneGammaFactor {n : ℕ} (V : WD x n) (s : ℂ) : ℂ := EpsilonMulLInverse ε D Φ V s / DualLInverse Φ V s
def GammaFactorOfTrace (c : x.W → ℂ) (s : ℂ) : ℂ := if h : c ∈ IrreducibleTraces x then WeilDeligneGammaFactor ε D Φ (rep h) s else 1
def Gam (f : VirtualWeilClass x) (s : ℂ) : ℂ := f.prod fun c a => GammaFactorOfTrace ε D Φ c s ^ a

def EpsilonIsMonomial : Prop := ∀ (n : ℕ) (V : WD x n), ∃ (b : ℂ) (f : ℤ), b ≠ 0 ∧ ∀ s, V.eps ε Φ D.ψ s = b * (x.q : ℂ) ^ (-(f * s))

variable {ε D Φ}

theorem eventually_cocountable_of_countable {p : ℂ → Prop} (h : {s | ¬ p s}.Countable) : ∀ᶠ s in cocountable, p s :=
  Filter.mem_cocountable.2 (by simpa [Set.compl_setOf] using h)

theorem eps_cont (hM : EpsilonIsMonomial ε D Φ) {n : ℕ} (V : WD x n) : Continuous fun s => V.eps ε Φ D.ψ s := by
  obtain ⟨b, f, -, hb⟩ := hM n V
  simp only [hb]
  have hq : (x.q : ℂ) ≠ 0 := by exact_mod_cast q_ne x
  exact continuous_const.mul (Continuous.const_cpow (f := fun s : ℂ => -((f : ℂ) * s)) (by fun_prop) (Or.inl hq))

theorem eps_ne (hM : EpsilonIsMonomial ε D Φ) {n : ℕ} (V : WD x n) (s : ℂ) : V.eps ε Φ D.ψ s ≠ 0 := by
  obtain ⟨b, f, hb0, hb⟩ := hM n V
  rw [hb]; exact mul_ne_zero hb0 (q_cpow_ne x _)

theorem eventually_epsilonMulLInverse_ne_zero (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (V : WD x n) :
    ∀ᶠ s in cocountable, EpsilonMulLInverse ε D Φ V s ≠ 0 := by
  refine eventually_cocountable_of_countable ((hZ x n V Φ hΦ).2.mono fun s hs => ?_)
  simp only [Set.mem_setOf_eq, not_not, EpsilonMulLInverse] at hs ⊢
  rcases mul_eq_zero.1 hs with h | h
  · exact absurd h (eps_ne hM V s)
  · exact h

theorem ev_DF (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (V : WD x n) :
    ∀ᶠ s in cocountable, DualLInverse Φ V s ≠ 0 := by
  apply eventually_cocountable_of_countable
  have h := (hZ x n (dualOf V) Φ hΦ).2
  have : {s : ℂ | ¬ DualLInverse Φ V s ≠ 0} = (fun s => 1 - s) ⁻¹' {s | (dualOf V).WeilDeligneLFactorInv Φ s = 0} := by
    ext s; simp [DualLInverse]
  rw [this]
  exact h.preimage (fun a b hab => by simpa using hab)

theorem ev_Gc (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (c : x.W → ℂ) :
    ∀ᶠ s in cocountable, GammaFactorOfTrace ε D Φ c s ≠ 0 := by
  unfold GammaFactorOfTrace
  split_ifs with h
  · filter_upwards [eventually_epsilonMulLInverse_ne_zero hM hZ hΦ (rep h), ev_DF hZ hΦ (rep h)] with s h1 h2
    exact div_ne_zero h1 h2
  · exact Eventually.of_forall fun _ => one_ne_zero

theorem ev_Gc_fin (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (S : Finset (x.W → ℂ)) :
    ∀ᶠ s in cocountable, ∀ c ∈ S, GammaFactorOfTrace ε D Φ c s ≠ 0 :=
  (Filter.eventually_all_finset S).2 fun c _ => ev_Gc hM hZ hΦ c

theorem Gam_add (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (f g : VirtualWeilClass x) :
    ∀ᶠ s in cocountable, Gam ε D Φ (f + g) s = Gam ε D Φ f s * Gam ε D Φ g s := by
  filter_upwards [ev_Gc_fin hM hZ hΦ (f.support ∪ g.support)] with s hs
  unfold Gam
  rw [Finsupp.prod_add_index]
  · intro c _; simp
  · intro c hc b1 b2; exact zpow_add₀ (hs c hc) _ _

theorem Gam_zero (s : ℂ) : Gam ε D Φ (0 : VirtualWeilClass x) s = 1 := by simp [Gam]

theorem Gam_single (c : x.W → ℂ) (a : ℤ) (s : ℂ) : Gam ε D Φ (Finsupp.single c a) s = GammaFactorOfTrace ε D Φ c s ^ a := by
  unfold Gam; rw [Finsupp.prod_single_index]; simp

theorem Gam_neg (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) (f : VirtualWeilClass x) :
    ∀ᶠ s in cocountable, Gam ε D Φ (-f) s = (Gam ε D Φ f s)⁻¹ := by
  filter_upwards [Gam_add hM hZ hΦ f (-f)] with s hs
  rw [add_neg_cancel, Gam_zero] at hs
  exact eq_inv_of_mul_eq_one_right hs.symm

theorem Gam_sum (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {k : ℕ} (f : Fin k → VirtualWeilClass x) :
    ∀ᶠ s in cocountable, Gam ε D Φ (∑ i, f i) s = ∏ i, Gam ε D Φ (f i) s := by
  induction k with
  | zero => exact Eventually.of_forall fun s => by simp [Gam_zero]
  | succ k ih =>
    filter_upwards [ih (fun i => f i.succ), Gam_add hM hZ hΦ (f 0) (∑ i : Fin k, f i.succ)] with s h1 h2
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, h2, h1]

theorem eps_tr_prod {a : LocalCorrespondence.ArtinMapFamily} (hE : LocalCorrespondence.IsEps a ε) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {k : ℕ} {d : Fin k → ℕ}
    (W : ∀ i, WD x (d i)) {n : ℕ} (V : WD x n) (h : V.tr = ∑ i, (W i).tr) (s : ℂ) :
    ε x D.ψ (V.tr * LocalCorrespondence.LF.nrm s) = ∏ i, ε x D.ψ ((W i).tr * LocalCorrespondence.LF.nrm s) := by
  have htw : ∀ {m : ℕ} (U : WD x m), U.tr * LocalCorrespondence.LF.nrm s = (weilDeligneNormTwist U s).tr := fun U => by
    rw [norm_twist_trace]; funext w; simp [mul_comm]
  induction k generalizing n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at h
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h0 : (weilDeligneNormTwist V s).tr = 0 := by rw [norm_twist_trace, h]; funext w; simp
    have := hE.add x D n n n (weilDeligneNormTwist V s) (weilDeligneNormTwist V s) (weilDeligneNormTwist V s) (by rw [h0]; simp)
    rw [htw V]
    have hne := hE.ne x D n (weilDeligneNormTwist V s)
    have : ε x D.ψ (weilDeligneNormTwist V s).tr * (ε x D.ψ (weilDeligneNormTwist V s).tr - 1) = 0 := by rw [mul_sub, ← this]; ring
    rcases mul_eq_zero.1 this with h1 | h1
    · exact absurd h1 hne
    · exact sub_eq_zero.1 h1
  | succ k ih =>
    obtain ⟨S, hS⟩ := WeilDeligneDictionary.exSum x (Fin k) (fun i => d i.succ) (fun i => W i.succ) 0
    have htS := (hR.2.2.1 x k _ _ _ 0 S hS).2
    have htS' : S.tr = ∑ i : Fin k, (W i.succ).tr := by rw [htS]; funext w; simp [Finset.sum_apply, nrm_zero]
    have hadd := hE.add x D _ _ _ (weilDeligneNormTwist (W 0) s) (weilDeligneNormTwist S s) (weilDeligneNormTwist V s) (by
      rw [norm_twist_trace, norm_twist_trace, norm_twist_trace, h, Fin.sum_univ_succ, htS']; funext w; simp [mul_add])
    rw [htw V, hadd, ← htw, ← htw, ih (fun i => W i.succ) S htS', Fin.prod_univ_succ]

theorem eps_sum {a : LocalCorrespondence.ArtinMapFamily} (hE : LocalCorrespondence.IsEps a ε) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {k : ℕ} {d : Fin k → ℕ}
    (W : ∀ i, WD x (d i)) (hW : ∀ i, (W i).N = 0) {n : ℕ} (V : WD x n) (hN : V.N = 0) (h : V.tr = ∑ i, (W i).tr)
    (s : ℂ) : V.eps ε Φ D.ψ s = ∏ i, (W i).eps ε Φ D.ψ s := by
  rw [eps_N0 ε V hN, eps_tr_prod hE hR W V h s]
  exact Finset.prod_congr rfl fun i _ => (eps_N0 ε (W i) (hW i) Φ D.ψ s).symm

theorem inverse_lFactor_eq_of_trace_eq_of_monodromy_zero (ha : ArtinGalois.EL.WDa) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n m : ℕ} (V : WD x n) (U : WD x m) (h : V.tr = U.tr)
    (hV : V.N = 0) (hU : U.N = 0) (s : ℂ) : V.WeilDeligneLFactorInv Φ s = U.WeilDeligneLFactorInv Φ s := by
  obtain ⟨e, hj⟩ := exists_isTwist_one_of_trace_eq ha V U h
  subst e
  exact (invLFactor_congr_iso (iso_of_isTwist_one hj hU hV) Φ hΦ s).symm

theorem dual_tr (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) {n : ℕ} (V : WD x n) (w : x.W) : (dualOf V).tr w = V.tr w⁻¹ :=
  hR.2.2.2.2.1 x n V (dualOf V) (dualOf_spec V) w

theorem eventually_GF_eq_gamma_class {a : LocalCorrespondence.ArtinMapFamily} (ha : ArtinGalois.EL.WDa) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hL : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) (hE : LocalCorrespondence.IsEps a ε)
    (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (V : WD x n) (hN : V.N = 0) :
    ∀ᶠ s in cocountable, WeilDeligneGammaFactor ε D Φ V s = Gam ε D Φ (cls ha V) s := by
  obtain ⟨k, d, W, hW, hV⟩ := (ha x).2.1 n V
  have hmem : ∀ i, (W i).tr ∈ IrreducibleTraces x := fun i => ⟨_, W i, (hW i).1, (hW i).2, rfl⟩
  have hiso : ∀ i, (W i).tr = (rep (hmem i)).tr := fun i => (rep_spec (hmem i)).2.2.symm
  obtain ⟨S, hS⟩ := WeilDeligneDictionary.exSum x (Fin k) d W 0
  have htS : S.tr = ∑ i, (W i).tr := by
    rw [(hR.2.2.1 x k _ d W 0 S hS).2]; funext w; simp [Finset.sum_apply, nrm_zero]
  have hSN : S.N = 0 := N_isSum hS fun i => (hW i).2
  have hEF : ∀ s, EpsilonMulLInverse ε D Φ V s = ∏ i, EpsilonMulLInverse ε D Φ (rep (hmem i)) s := by
    intro s
    simp only [EpsilonMulLInverse]
    rw [Finset.prod_mul_distrib, eps_sum hE hR W (fun i => (hW i).2) V hN hV s, inverse_lFactor_eq_of_trace_eq_of_monodromy_zero ha hΦ V S (htS.trans hV.symm).symm hN hSN s,
      (hL x k _ d W S hS).2 Φ s hΦ]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [eps_N0 ε _ (hW i).2, eps_N0 ε _ (rep_spec (hmem i)).2.1]
      exact congrArg (fun t => ε x D.ψ (t * LocalCorrespondence.LF.nrm s)) (hiso i)
    · refine Finset.prod_congr rfl fun i _ => ?_
      exact inverse_lFactor_eq_of_trace_eq_of_monodromy_zero ha hΦ (W i) (rep (hmem i)) (hiso i) (hW i).2 (rep_spec (hmem i)).2.1 s
  obtain ⟨Sd, hSd⟩ := WeilDeligneDictionary.exSum x (Fin k) d (fun i => dualOf (W i)) 0
  have hdN : ∀ i, (dualOf (W i)).N = 0 := fun i => N_isDual (dualOf_spec _) (hW i).2
  have hSdN : Sd.N = 0 := N_isSum hSd hdN
  have htSd : Sd.tr = ∑ i, (dualOf (W i)).tr := by
    rw [(hR.2.2.1 x k _ d _ 0 Sd hSd).2]; funext w; simp [Finset.sum_apply, nrm_zero]
  have hVd : (dualOf V).tr = Sd.tr := by
    funext w; rw [htSd, dual_tr hR V w, hV]; simp [Finset.sum_apply, dual_tr hR]
  have hDF : ∀ s, DualLInverse Φ V s = ∏ i, DualLInverse Φ (rep (hmem i)) s := by
    intro s
    simp only [DualLInverse]
    rw [inverse_lFactor_eq_of_trace_eq_of_monodromy_zero ha hΦ _ Sd hVd (N_isDual (dualOf_spec V) hN) hSdN, (hL x k _ d _ Sd hSd).2 Φ _ hΦ]
    refine Finset.prod_congr rfl fun i _ => ?_
    refine inverse_lFactor_eq_of_trace_eq_of_monodromy_zero ha hΦ (dualOf (W i)) (dualOf (rep (hmem i))) ?_ (hdN i)
      (N_isDual (dualOf_spec (rep (hmem i))) (rep_spec (hmem i)).2.1) _
    funext w; rw [dual_tr hR, dual_tr hR]; exact congrFun (hiso i) w⁻¹
  rw [cls_eq_sum ha V W hW hV]
  filter_upwards [Gam_sum hM hZ hΦ (fun i => Finsupp.single (W i).tr 1)] with s hs
  rw [hs, WeilDeligneGammaFactor, hEF, hDF, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Gam_single, zpow_one, GammaFactorOfTrace, dif_pos (hmem i)]; rfl

theorem DF_dual (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (U U' : WD x n) (h : U.IsDual U') (s : ℂ) :
    DualLInverse Φ U s = U'.WeilDeligneLFactorInv Φ (1 - s) := invLFactor_congr_iso (dual_iso (dualOf_spec U) h) Φ hΦ _

theorem Gam_of_gamma {a : LocalCorrespondence.ArtinMapFamily} (ha : ArtinGalois.EL.WDa) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hL : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) (hE : LocalCorrespondence.IsEps a ε)
    (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n m : ℕ} (U U' : WD x n) (V V' : WD x m)
    (hU : U.N = 0) (hV : V.N = 0) (hU' : U.IsDual U') (hV' : V.IsDual V')
    (h : ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s)) :
    ∀ᶠ s in cocountable, Gam ε D Φ (cls ha U) s = Gam ε D Φ (cls ha V) s := by
  filter_upwards [eventually_GF_eq_gamma_class ha hR hL hE hM hZ hΦ U hU, eventually_GF_eq_gamma_class ha hR hL hE hM hZ hΦ V hV, ev_DF hZ hΦ U, ev_DF hZ hΦ V]
    with s h1 h2 h3 h4
  rw [← h1, ← h2, WeilDeligneGammaFactor, WeilDeligneGammaFactor, div_eq_div_iff h3 h4]
  have := h s
  rw [← DF_dual hΦ U U' hU', ← DF_dual hΦ V V' hV'] at this
  simpa [EpsilonMulLInverse] using this

theorem continuous_EF (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (V : WD x n) :
    Continuous (EpsilonMulLInverse ε D Φ V) :=
  (eps_cont hM V).mul (hZ x n V Φ hΦ).1.continuous

theorem DF_cont (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n : ℕ} (V : WD x n) : Continuous (DualLInverse Φ V) :=
  (hZ x n (dualOf V) Φ hΦ).1.continuous.comp (continuous_const.sub continuous_id)

theorem gamma_of_Gam {a : LocalCorrespondence.ArtinMapFamily} (ha : ArtinGalois.EL.WDa) (hR : ArtinGalois.FamilyRanksAndTraces.Ranks) (hL : ArtinGalois.WeilDeligneLocalFacts.DirectSumDetLFactor) (hE : LocalCorrespondence.IsEps a ε)
    (hM : EpsilonIsMonomial ε D Φ) (hZ : ArtinGalois.WeilDeligneLocalFacts.InverseLFactorZerosCountable) (hΦ : LocalCorrespondence.LF.deg Φ = -1) {n m : ℕ} (U U' : WD x n) (V V' : WD x m)
    (hU : U.N = 0) (hV : V.N = 0) (hU' : U.IsDual U') (hV' : V.IsDual V')
    (h : ∀ᶠ s in cocountable, Gam ε D Φ (cls ha U) s = Gam ε D Φ (cls ha V) s) :
    ∀ s, U.eps ε Φ D.ψ s * U.WeilDeligneLFactorInv Φ s * V'.WeilDeligneLFactorInv Φ (1 - s) = V.eps ε Φ D.ψ s * V.WeilDeligneLFactorInv Φ s * U'.WeilDeligneLFactorInv Φ (1 - s) := by
  have hev : ∀ᶠ s in cocountable, EpsilonMulLInverse ε D Φ U s * DualLInverse Φ V s = EpsilonMulLInverse ε D Φ V s * DualLInverse Φ U s := by
    filter_upwards [eventually_GF_eq_gamma_class ha hR hL hE hM hZ hΦ U hU, eventually_GF_eq_gamma_class ha hR hL hE hM hZ hΦ V hV, ev_DF hZ hΦ U,
      ev_DF hZ hΦ V, h] with s h1 h2 h3 h4 h5
    rw [← div_eq_div_iff h3 h4]
    show WeilDeligneGammaFactor ε D Φ U s = WeilDeligneGammaFactor ε D Φ V s
    rw [h1, h2, h5]
  have hd : Dense {s : ℂ | EpsilonMulLInverse ε D Φ U s * DualLInverse Φ V s = EpsilonMulLInverse ε D Φ V s * DualLInverse Φ U s} := by
    have hc : ({s : ℂ | EpsilonMulLInverse ε D Φ U s * DualLInverse Φ V s = EpsilonMulLInverse ε D Φ V s * DualLInverse Φ U s}ᶜ).Countable :=
      Filter.mem_cocountable.1 hev
    simpa using hc.dense_compl ℂ
  have hfun := Continuous.ext_on hd (((continuous_EF hM hZ hΦ U).mul (DF_cont hZ hΦ V)))
    (((continuous_EF hM hZ hΦ V).mul (DF_cont hZ hΦ U))) fun s hs => hs
  intro s
  have := congrFun hfun s
  simp only [Pi.mul_apply] at this
  rw [DF_dual hΦ V V' hV', DF_dual hΦ U U' hU'] at this
  simpa [EpsilonMulLInverse] using this

end gam
end ArtinGaloisProofs.WeilDeligneLocalComparison
