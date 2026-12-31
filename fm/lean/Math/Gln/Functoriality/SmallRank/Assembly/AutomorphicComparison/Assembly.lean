import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.LocalNonvanishing
import Gln.Functoriality.SmallRank.Assembly.AutomorphicComparison.ExponentBound
import Gln.Functoriality.SmallRank.Assembly.SymplecticTransfer.ReducedHypotheses
section
open Finset Filter
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
def RamifiedFactorStatement : Prop := ∀ {W : AutomorphicData} (_ : LocalFacts W) (_ : LocalFactorShape W) {K : TotallyRealSubfield} (v₀ : TotallyRealFieldFinitePlace K) (θ : W.Fam K) (b : ℝ)
  (_ : ∀ v, ∀ a ∈ θ v, |a.2| < b + 1), ∃ (LR LRd : LocalFactorsTheory.LocalLFactorData) (eR : ℂ → ℂ),
  (LR.Reg (b + 1) ∧ LRd.Reg (b + 1) ∧ LR.a = LRd.a) ∧
  (∃ (c : ℂ) (A : ℝ), c ≠ 0 ∧ 0 < A ∧ ∀ s, eR s = c * (A : ℂ) ^ s) ∧ ∀ s,
    LR.inv s = ParameterLFactorInv (θ (.inl v₀)) s * ∏ w, ParameterLFactorInv (θ (.inr w)) s ∧
    LRd.inv s = ParameterLFactorInv (dualFamily₂ θ (.inl v₀)) s * ∏ w, ParameterLFactorInv (dualFamily₂ θ (.inr w)) s ∧
    eR s = parameterEpsilon (θ (.inl v₀)) s * ∏ w, parameterEpsilon (θ (.inr w)) s
def StInd : Prop := ∀ {K : TotallyRealSubfield} {v : TotallyRealFieldFinitePlace K} {n : ℕ} (β : SymplecticTransfer.Blocks n) (π : ∀ i, Rp (GLv (β.B i) v)) z f,
  f ∈ ParabolicInducedSpace β π z → f ∈ SymplecticTransfer.Ind β (fun x => ‖x‖) (fun l => PiTensorProduct.map fun i => (π i).π (l i)) z

theorem stReal_of (rf : RamifiedFactorStatement) : StReal := by
  intro W R K n lam v₀ G b φ lf af l11 sh hp hv hs hφ
  choose fam z h1 h2 using fun v : SymplecticTransfer.Pf K.K {v₀} => exists_fam R (lf.laws K _) (φ (.inl v.1)) (hφ.1 _)
  obtain ⟨θ, hθ, hτ⟩ : ∃ θ : W.Fam K, (∀ v, ∀ a ∈ θ v, |a.2| < b + 1) ∧ ∀ τ ∈ W.T K n lam v₀,
      θ (.inl v₀) = tensorFamily₂ (W.par τ) φ (.inl v₀) ∧ ∀ w, θ (.inr w) = tensorFamily₂ (W.par τ) φ (.inr w) := by
    rcases (W.T K n lam v₀).eq_empty_or_nonempty with h | ⟨τ₀, h₀⟩
    · exact ⟨0, fun v a ha => absurd ha (Multiset.notMem_zero a), by simp [h]⟩
    refine ⟨tensorFamily₂ (W.par τ₀) φ, fun v a ha => ?_, fun τ hτ => ⟨?_, fun w => ?_⟩⟩
    · obtain ⟨c, hc, d, hd, -, e⟩ := mem_tensorParameter.1 ha
      have := (af.exp τ₀ v).1 c hc
      have := hφ.2.2 v d hd
      have := abs_add_le c.2 d.2
      rw [e]; linarith
    · obtain ⟨σ, a, rfl⟩ := (G.T_eq _).1 hτ
      obtain ⟨σ', a', rfl⟩ := (G.T_eq _).1 h₀
      simp only [tensorFamily₂, G.tau0 _ _ a a']
    · have := GlobalParameters₂.eq_of_realParameter_eq (((l11 K n lam v₀ hp hv hs τ₀ h₀).2.2.2.2 w).trans
        ((l11 K n lam v₀ hp hv hs τ hτ).2.2.2.2 w).symm)
      simp only [tensorFamily₂, this]
  obtain ⟨LR, LRd, eR, r1, r2, r3⟩ := rf lf sh v₀ θ b hθ
  refine ⟨⟨fam, z, h2, fun v i => ?_, ?_, LR, LRd, r1, eR, r2⟩, h1, fun τ hτ' s => ?_⟩
  · obtain ⟨a, ha, e⟩ := (h1 v).re_mem i
    exact e ▸ hφ.2.2 _ a ha
  · exact ((Subtype.val_injective.tendsto_cofinite).eventually hφ.2.1).mono fun v u =>
      ((h1 v).unrSat (lf.laws K _) (lf.q_eq K _) u).1
  · obtain ⟨e1, e2⟩ := hτ τ hτ'
    simpa only [dualFamily₂, e1, e2] using r3 s

variable {W : AutomorphicData} {R : LLC W} {K : TotallyRealSubfield} {n : ℕ} {lam : TotallyRealFieldInfinitePlace K → Fin n → ℕ} {v₀ : TotallyRealFieldFinitePlace K}
noncomputable def Lof (n : ℕ) (κ : ℝ) : ℕ := ⌈max κ 0 * (n * (n + 1))⌉₊ + 1
theorem lt_Lof (hn : 1 ≤ n) (κ : ℝ) : max κ 0 < 2 * (Lof n κ) / (n * (n + 1)) := by
  have h : (0 : ℝ) < n * (n + 1) := by positivity
  rw [lt_div_iff₀ h, Lof]
  have := Nat.le_ceil (max κ 0 * (n * (n + 1)))
  have h2 : (0 : ℝ) ≤ ⌈max κ 0 * (n * (n + 1))⌉₊ := Nat.cast_nonneg _
  push_cast; linarith
noncomputable def Glob.up (G : Glob R K n lam v₀) (I : G.Inputs) (hn : 1 ≤ n) (κ : ℝ)
    (hs : ∀ w, Spread (Lof n κ) (lam w)) : SymplecticTransfer.Sigma0 K.K {v₀} n (max κ 0) where
  re := G.σ0.re
  decay w := lem13b n _ _ _ _ hn I.ab.kostant I.ab.xi I.xi (hs w) (G.lead w) (le_max_right _ _) (lt_Lof hn κ)
  fin := G.σ0.fin
  sc := G.σ0.sc
theorem Glob.up_eis (G : Glob R K n lam v₀) (I : G.Inputs) (hn κ hs) :
    SymplecticTransfer.InputsEis G.ψ G.m (G.up I hn κ hs) G.ℒ G.M G.C G.l G.ε :=
  let e := I.eis
  ⟨e.eps, e.loc, e.gam, e.spec, e.four, e.flath, e.bdd, e.pw, e.whR, e.eis, e.rs, e.god, e.prod, e.qU⟩
theorem dimP_finset_sum {l : Loc} {α} (S : Finset α) (f : α → l.Par) : parameterDim (∑ a ∈ S, f a) = ∑ a ∈ S, parameterDim (f a) := by
  classical induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [sum_insert ha, sum_insert ha, parameterDim_add, ih]
theorem one_le_of (hp : (2 * n + 1).Prime) : 1 ≤ n := by have := hp.two_le; omega
theorem nonempty_B (β : SymplecticTransfer.Blocks n) (i) : Nonempty (β.B i) := let ⟨a, h⟩ := β.surj i; ⟨⟨a, h⟩⟩
theorem sum_card (β : SymplecticTransfer.Blocks n) : ∑ i, Fintype.card (β.B i) = n := by
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv β.blk), Fintype.card_fin]
noncomputable def isobaricSumOfBlocks (C : CuspFormDictionary₃ R K {v₀}) (β : SymplecticTransfer.Blocks n) (ρ : ∀ i, SymplecticTransfer.CuspFin K.K {v₀} (β.B i))
    (z : Fin β.r → ℂ) : W.IsobaricSumRealShifts K := univ.val.map fun i => (C.cusp (ρ i) (z i).im, (z i).re)
theorem good_loc {ι : Type} [Fintype ι] [DecidableEq ι] [LinearOrder ι] {ρ : SymplecticTransfer.CuspFin K.K {v₀} ι} {v}
    (c : SymplecticTransfer.LocComp ρ v) : (localComponentRep c).Good := ⟨c.smooth, c.irr⟩
theorem parI_isob_eq_sum_rec (C : CuspFormDictionary₃ R K {v₀}) (β : SymplecticTransfer.Blocks n) (ρ z) (v) (c : ∀ i, SymplecticTransfer.LocComp (ρ i) v) :
    isobaricParameter (isobaricSumOfBlocks C β ρ z) (.inl v.1) = ∑ i, R.rec' ((localComponentRep (c i)).tw (z i)) := by
  rw [isobaricParameter, isobaricSumOfBlocks, Multiset.bind_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [C.par _ _ v (c i) (nonempty_B β i), ← R.tw _ _ _ (good_loc _), Complex.re_add_im]

theorem automorphicComparison_of_local_and_analytic (sr : StReal) (sn : StNice) (s2 : StSecond) (D : AutomorphicDictionary W) (I : D.Inputs)
    (lf : LocalFacts W) (af : AutFacts W) (l11 : TwistFamilyLocalParameters W) : UniformTransferTheorem W := by
  intro n d b hp
  have hn := one_le_of hp
  obtain ⟨κ, h⟩ := FunFinal.theoremA4 n d 1 (max b 0) hn (le_max_right _ _)
  refine ⟨Lof n κ, fun K hd v₀ lam φ hv hs hφ hN => ?_⟩
  have hs1 := fun w => spread_mono (hs w) (Nat.le_add_left 1 _)
  have hφ' : Datum n (max b 0) φ := ⟨hφ.1, hφ.2.1, fun v a ha => (hφ.2.2 v a ha).trans (le_max_left _ _)⟩
  let G := D.glob K n lam v₀ hp hv hs1
  have J : G.Inputs := I K n lam v₀ hp hv hs1
  obtain ⟨Φ, hΦ⟩ := sr W D.R K n lam v₀ G _ φ lf af l11 D.shape hp hv hs1 hφ'
  obtain ⟨β, ρ, z, -, hc⟩ := h _ (le_max_left _ _) K.K {v₀} hd (card_singleton _) G.ψ G.m
    (G.up J hn κ hs) G.ℒ G.M Φ G.C G.l G.ε J.ab J.ext J.loc J.lb (G.up_eis J hn κ hs) G.gen
    (sn W D.R K n lam v₀ G _ φ Φ lf af l11 D.shape hp hv hs1 hφ' hΦ hN)
  refine ⟨isobaricSumOfBlocks (D.cusp K v₀) β ρ z, ?_, fun v hv' => ?_⟩
  · rw [isobaricRank, isobaricSumOfBlocks, Multiset.map_map]
    refine Eq.trans ?_ (sum_card β)
    exact Finset.sum_congr rfl fun i _ => (D.cusp K v₀).rank _ _ (nonempty_B β i)
  let v' : SymplecticTransfer.Pf K.K {v₀} := ⟨v, by simpa using hv'⟩
  obtain ⟨c, T, hT, hu, -⟩ := hc v'
  have := s2 W D.R K v n (G.ψ.loc v') _ _ _ β (fun i => localComponentRep (c i)) z T (lf.laws K _) (hΦ.1 v')
    (Φ.lang v') ((J.loc.2.2.2.2.2 v').2.2 _).1 (fun i => good_loc _)
    ⟨fun ξ hξ => Submodule.subset_span (hT.1 ξ hξ), hT.2⟩
  rw [parI_isob_eq_sum_rec _ β ρ z v' c]
  exact ⟨this.1, fun u => this.2.1 u fun u' => (hu u').2, this.2.2⟩

theorem automorphicFamilyNonempty_of_dictionary (D : AutomorphicDictionary W) (I : D.Inputs) : AutomorphicFamilyNonempty W := by
  intro n d hp
  have hn := one_le_of hp
  obtain ⟨κ, h⟩ := TemperedForms.lemma57_4 n d 1 hn
  refine ⟨Lof n κ, fun K hd v₀ lam hv hs => ?_⟩
  have hs1 := fun w => spread_mono (hs w) (Nat.le_add_left 1 _)
  let G := D.glob K n lam v₀ hp hv hs1
  have J : G.Inputs := I K n lam v₀ hp hv hs1
  obtain ⟨σ, hσ⟩ := h _ (le_max_left _ _) K.K {v₀} hd (card_singleton _) G.ψ G.m
    (G.up J hn κ hs) G.ℒ G.M J.ab J.ext J.loc J.lb G.gen
  exact ⟨_, (G.T_eq _).2 ⟨σ, hσ, rfl⟩⟩

theorem lem58_of (sr : StReal) (sn : StNice) (sv : StNonVan) (sc : StConv) (si : StInd) (D : AutomorphicDictionary W)
    (I : D.Inputs) (lf : LocalFacts W) (af : AutFacts W) (gf : GalFacts W) (l11 : TwistFamilyLocalParameters W) : PartialRankinSelbergProperty W := by
  intro K n hp
  have hn := one_le_of hp
  obtain ⟨κ, h⟩ := TemperedForms.lemma58_4 n (Module.finrank ℚ K.K) 1 hn
  refine ⟨Lof n κ, fun v₀ lam S s₀ hv hs hU hr hT hN s1 s2 s3 => ?_⟩
  have hs1 := fun w => spread_mono (hs w) (Nat.le_add_left 1 _)
  let G := D.glob K n lam v₀ hp hv hs1
  have J : G.Inputs := I K n lam v₀ hp hv hs1
  obtain ⟨β, a, eS, hc, -⟩ := exists_blocks S (fun p => W.rank p.1) (fun _ => 0)
    (fun p _ => af.rank_pos _) hr
  choose ρ t hρ using fun i => (D.cusp K v₀).surj (ι := β.B i) (a i).1 (hc i)
  have a0 : ∀ i, (a i).2 = 0 := fun i => hU _ (eS ▸ mem_sum_sing.2 ⟨i, rfl⟩)
  have eS' : S = isobaricSumOfBlocks (D.cusp K v₀) β ρ fun i => t i * Complex.I := by
    rw [eS, sum_sing, isobaricSumOfBlocks]
    exact Multiset.map_congr rfl fun i _ => Prod.ext (by simp [hρ]) (by simp [a0])
  have eP : ∀ v, isobaricParameter S v = ∑ i, W.par (a i).1 v := fun v => by
    rw [eS, sum_sing, isobaricParameter, Multiset.bind_map]
    exact Finset.sum_congr rfl fun i _ => by rw [a0, shift_zero]
  have hφ : Datum n (1 / 2) (isobaricParameter S) := by
    refine ⟨fun v => ?_, ?_, fun v x hx => ?_⟩
    · refine Eq.trans ?_ (sum_card β)
      rw [eP, dimP_finset_sum]
      exact Finset.sum_congr rfl fun i _ => (af.par_dim _ v).trans (hc i).symm
    · filter_upwards [eventually_all.2 fun i => af.par_unr (a i).1] with v u x hx
      rw [eP] at hx
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
      exact u i x hi
    · rw [eP] at hx
      obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hx
      exact ((af.exp _ v).1 x hi).le
  obtain ⟨Φ, hΦ⟩ := sr W D.R K n lam v₀ G _ _ lf af l11 D.shape hp hv hs1 hφ
  have ne : ∀ v : SymplecticTransfer.Pf K.K {v₀}, v.1 ≠ v₀ := fun v => by simpa using v.2
  have hD : TemperedForms.IsTemperedDatum Φ := fun v i => by
    obtain ⟨x, hx, e⟩ := (hΦ.1 v).re_mem i
    exact e.trans (hT v.1 (ne v) x hx)
  refine sv W D.R K n lam v₀ G _ _ Φ s₀ lf af D.shape hφ hΦ
    (h _ (le_max_left _ _) K.K {v₀} rfl (card_singleton _) G.ψ G.m (G.up J hn κ hs) G.ℒ G.M Φ G.C G.l G.ε
      β ρ (fun i => t i * Complex.I) s₀ J.ab J.ext J.loc J.lb (G.up_eis J hn κ hs) (J.sym Φ hD) G.gen
      (fun σ 𝒲 h1 h2 v => ?_) (fun i => by simp) (fun v => ?_) hD
      (sn W D.R K n lam v₀ G _ _ Φ lf af l11 D.shape hp hv hs1 hφ hΦ hN) s1 s2 fun h0 => ?_)
  · obtain ⟨θ, a1, rfl | ⟨x, hx, rfl⟩⟩ := G.ck σ 𝒲 h1 h2 v
    · exact a1
    · rwa [tau_tempered_at_finite_place gf l11 hp hv hs1 ((G.T_eq _).2 ⟨σ, h1, rfl⟩) v.1 x hx] at a1
  · obtain ⟨c, -⟩ := J.ext.2.2.2.1 β ρ v
    obtain ⟨T, t1, t2, t3, t4, t5, t6⟩ := sc W D.R K v.1 n (G.ψ.loc v) _ _ _ β (fun i => localComponentRep (c i))
      (fun i => t i * Complex.I) (lf.laws K _) (hΦ.1 v) ((J.loc.2.2.2.2.2 v).2.2 _).1
      (fun i => good_loc _) (hT v.1 (ne v)) (by rw [← parI_isob_eq_sum_rec (D.cusp K v₀) β ρ _ v c, ← eS'])
    obtain ⟨W₀, w1, w2⟩ := (Submodule.ne_bot_iff _).1 t5
    refine ⟨c, T, ⟨fun ξ hξ => si _ _ _ _ (t1 ξ hξ), t2, W₀, w1, fun e => w2 (t3 _ w1 e)⟩,
      fun u => ⟨?_, t6 u⟩, fun _ x hx => t4 x (Submodule.subset_span hx)⟩
    obtain ⟨W₁, b1, b2, b3, -⟩ := (J.ext.2.2.2.2.2 v.1 _ (Φ.fam v) (Φ.z v) (G.ψ.loc_cont v) (G.ψ.ne v)).2
      u (Φ.lang v)
    exact ⟨W₁, b1, b3, fun e => b2 (t3 _ b1 e)⟩
  · have f1 : ∃ᶠ v : SymplecticTransfer.Pf K.K {v₀} in cofinite, NoPair (sat (isobaricParameter S (.inl v.1))) := by
      have := frequently_cofinite_iff_infinite.1 (s3 h0)
      refine frequently_cofinite_iff_infinite.2 (Set.Infinite.of_image Subtype.val
        ((this.sdiff (Set.finite_singleton v₀)).mono fun v hv => ⟨⟨v, by simpa using hv.2⟩, hv.1, rfl⟩))
    refine frequently_cofinite_iff_infinite.1 ((f1.and_eventually ((SymplecticTransfer.LF.ae_odd G.ψ).and
      ((Subtype.val_injective.tendsto_cofinite).eventually hφ.2.1))).mono fun v ⟨b1, b2, b3⟩ => ?_)
    obtain ⟨u, χ, c1, c2⟩ := (hΦ.1 v).unrSat (lf.laws K _) (lf.q_eq K _) b3
    exact ⟨⟨b2, u⟩, χ, c1, noPair (c2 ▸ b1)⟩

theorem automorphicComparisonImplication_of (rf : RamifiedFactorStatement) (sn : StNice) (sv : StNonVan) (s2 : StSecond) (sc : StConv) (si : StInd) :
    AutomorphicComparisonImplication := fun _ D I lf af gf l11 =>
  have A := automorphicComparison_of_local_and_analytic (stReal_of rf) sn s2 D I lf af l11
  ⟨A, fun K n b hp => let ⟨L, h⟩ := A n _ b hp; ⟨L, h K rfl⟩, automorphicFamilyNonempty_of_dictionary D I,
    lem58_of (stReal_of rf) sn sv sc si D I lf af gf l11⟩
end AutomorphicComparison
end
section
namespace AutomorphicComparison
theorem stReal : StReal := stReal_of exists_ramified_local_factors
theorem linkA : AutomorphicComparisonImplication :=
  automorphicComparisonImplication_of exists_ramified_local_factors stNice stNonVan stSecond stConv fun _ _ _ _ h => mem_parabolicInducedSpace.1 h
end AutomorphicComparison
end
section
namespace AutomorphicComparison
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc SymmetricPowerDeduction.AutomorphicData
def SquareIntegrableParameterBounded {W : AutomorphicData} (R : LLC W) : Prop := ∀ (K : TotallyRealSubfield) (v : TotallyRealFieldFinitePlace K) (ι : Type) [Fintype ι] [DecidableEq ι]
  (δ : SymplecticTransfer.SqInt v ι) (t : ℝ), Nonempty ι → ∃ a, R.rec' ((squareIntegrableRep δ).tw (t * Complex.I)) = {(a, 0)}
def RamanujanBoundLowRank : Prop := ∀ (K : TotallyRealSubfield) (v₀ : TotallyRealFieldFinitePlace K) (n : ℕ) (ρ : SymplecticTransfer.CuspFin K.K {v₀} (Fin n))
  (v : SymplecticTransfer.Pf K.K {v₀}) (c : SymplecticTransfer.LocComp ρ v) (𝔣 : SymplecticTransfer.Fam n v.1) (z : Fin 𝔣.β.r → ℂ), n ≤ 5 →
  (Antitone fun i => (z i).re) → Quo (𝔣.InducedFamilySpace z) (localComponentRep c) → ∀ i, (z i).re = 0
theorem ramConc {W : AutomorphicData} (D : AutomorphicDictionary W) (h : SquareIntegrableParameterBounded D.R) (c3 : RamanujanRankLeFive₂ W) : RamanujanBoundLowRank := by
  intro K v₀ n ρ v c 𝔣 z hn hz hq i
  have ne : Nonempty (Fin n) := let ⟨a, _⟩ := 𝔣.β.surj i; ⟨a⟩
  have t := c3 K ((D.cusp K v₀).cusp ρ 0) (by rw [(D.cusp K v₀).rank _ _ ne]; simpa) (.inl v.1)
  rw [IsTemperedAt, (D.cusp K v₀).par _ _ v c ne, Complex.ofReal_zero, zero_mul, tw_zero,
    D.R.lang 𝔣 z _ hz (good_loc c) hq] at t
  obtain ⟨a, ha⟩ := h K v.1 _ (𝔣.δ i) (z i).im (nonempty_B _ i)
  refine t (a, (z i).re) (Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, ?_⟩)
  rw [← Complex.re_add_im (z i), D.R.tw _ _ _ (good_sq _), ha]
  simp [shift]
end AutomorphicComparison
end
