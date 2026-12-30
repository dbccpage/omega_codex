import Gln.Functoriality.Statements.Statements.LanglandsQuotients.FinitePlaces
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.InducedExponents
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.ComplexStandardModules
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.SeparatingWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.IsobaricSums
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.PrincipalSeriesImageFinGen
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (SubquotientReceivesModule)
section loc
variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
theorem lie_eq {P V : Submodule ℂ (GLFunction n 𝕜 )} {A : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜} (hA : IsGKModuleMap (.id _) P V A) {f} (hf : f ∈ P) (X) :
    A (lieDerivativeAlong (.id _) X f) = lieDerivativeAlong (.id _) X (A f) :=
  funext fun g => ((hA f hf).2.2 X g).deriv.symm
theorem finitelyGenerated_image {P P' : Submodule ℂ (GLFunction n 𝕜)} {A : GLFunction n 𝕜 →ₗ[ℂ] GLFunction n 𝕜} (hP : IsGK P) (hA : IsGKModuleMap (.id _) P P' A)
    (hs : ∀ f ∈ P', ∃ f' ∈ P, A f' = f) (hF : IsFinitelyGeneratedGK P) : IsFinitelyGeneratedGK P' := by
  obtain ⟨U, hU, fd, hK, hg⟩ := hF
  refine ⟨U.map A, ?_, inferInstance, ?_, fun Q hQ gk hUQ => le_antisymm hQ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact (hA f (hU hf)).1
  · rintro k hk _ ⟨f, hf, rfl⟩
    exact ⟨rt k f, hK k hk f hf, (hA f (hU hf)).2.1 k hk⟩
  · have e := hg (P ⊓ Q.comap A) inf_le_left (fun f hf => ?_) (fun f hf => ⟨hU hf, hUQ ⟨f, hf, rfl⟩⟩)
    · intro f hf
      obtain ⟨f', h', rfl⟩ := hs f hf
      rw [← e] at h'
      exact h'.2
    · obtain ⟨h1, h2⟩ := hf
      obtain ⟨a, b, c, d⟩ := hP f h1
      obtain ⟨a', b', c', d'⟩ := gk (A f) h2
      refine ⟨a, b, fun k hk => ⟨c k hk, ?_⟩, fun X => ⟨d X, ?_⟩⟩
      · show A (rt k f) ∈ Q
        rw [(hA f h1).2.1 k hk]
        exact c' k hk
      · show A _ ∈ Q
        rw [lie_eq hA h1]
        exact d' X
theorem recv_of {K : Type} [Field K] [NumberField K] {j : GLn n 𝕜 →* RamanujanSelberg.GK K n} {P : Submodule ℂ (GLFunction n 𝕜)}
    {V₀ V : Submodule ℂ (AutomorphicRepComparison.Fa K n)} (h : V₀ < V) (hs : IsSpannedByArchimedeanImages j P V) : SubquotientReceivesModule V₀ V j P := by
  obtain ⟨φ, hφ, hn⟩ := SetLike.exists_of_lt h
  have : ∃ ψ ∈ {φ | ∃ T, IsArchimedeanModuleMap j P V T ∧ φ ∈ P.map T}, ψ ∉ V₀ := by
    by_contra c
    push Not at c
    exact hn (Submodule.span_le.2 c (hs hφ))
  obtain ⟨_, ⟨T, hT, f, hf, rfl⟩, hn'⟩ := this
  refine ⟨T, ⟨f, hf, hn'⟩, fun f hf => ⟨(hT f hf).1, fun k hk => ?_, fun X => ?_⟩⟩
  · rw [(hT f hf).2.1 k hk, sub_self]; exact V₀.zero_mem
  · rw [(hT f hf).2.2 X, sub_self]; exact V₀.zero_mem
end loc
theorem isGK_PR₂ {𝕜 : Type} [RCLike 𝕜] {n : ℕ} {χ : Fin n → 𝕜 → ℂ} : IsGK (PrincipalSeriesSubmodule₂ χ) := by
  rw [← AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite]
  exact AutomorphicRepresentationsGL.Loc.isGK_span_prin
theorem norm_realCharacter₂ (e : ℕ) (u : ℂ) {x : ℝ} (h : x ≠ 0) : ‖chR e u x‖ = ‖x‖ ^ (LocalHarmonicAnalysis.Lr.dk ℝ * u.re) := by
  have hs : ‖((SignType.sign x : ℝ) : ℂ)‖ = 1 := by
    rcases lt_or_gt_of_ne h with l | l <;> simp [l]
  rw [chR, norm_mul, norm_pow, hs, one_pow, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (abs_pos.2 h)]
  simp [LocalHarmonicAnalysis.Lr.dk]
theorem finitelyGenerated_standardModule (hF : Flat) (hG : PrincipalSeriesFinitelyGenerated) {n : ℕ} (β : SymplecticTransfer.Blocks n) (a ε) (h : Card β a) : IsFinitelyGeneratedGK (realStandardModule β a ε) := by
  obtain ⟨e, u, A, -, hA, hs⟩ := hF n β a ε h
  exact finitelyGenerated_image isGK_PR₂ hA hs (hG ℝ n _ (fun i => (u i).re) (fun i => LocalHarmonicAnalysis.Lr.P.qcR _ _)
    fun i x hx => norm_realCharacter₂ _ _ hx)
theorem finitelyGenerated_complex_principalSeries (hG : PrincipalSeriesFinitelyGenerated) {n : ℕ} (a : Fin n → ℤ × ℂ) : IsFinitelyGeneratedGK (PrincipalSeriesSubmodule₂ fun i => chC (a i).1 (a i).2) :=
  hG ℂ n _ (fun i => (a i).2.re) (fun i => LocalHarmonicAnalysis.Lr.G.qcC _ _) fun i x hx => by
    rw [LocalHarmonicAnalysis.Lr.G.norm_complexCharacter _ _ hx]
    simp [LocalHarmonicAnalysis.Lr.dk]
theorem map_sigma {T ι X : Type} [Fintype T] [Fintype ι] {κ : ι → Type} [∀ i, Fintype (κ i)] (s : T ≃ Σ i, κ i)
    (f : ∀ i, κ i → X) :
    Finset.univ.val.map (fun t => f (s t).1 (s t).2) = ∑ i, Finset.univ.val.map (f i) := by
  have e : Finset.univ.val.map (fun t => f (s t).1 (s t).2) =
      (Finset.univ.val.map s).map fun p : (Σ i, κ i) => f p.1 p.2 := by rw [Multiset.map_map]; rfl
  rw [e, Multiset.map_univ_val_equiv, ← Finset.univ_sigma_univ]
  show Multiset.map _ (Multiset.sigma Finset.univ.val fun i => Finset.univ.val) = _
  rw [Multiset.sigma, Multiset.map_bind, Multiset.bind, Finset.sum_eq_multiset_sum]
  simp only [Multiset.map_map, Function.comp_def]
  rfl
end InducedModule.PrincipalSeriesImageFinGen
end
end
section
open NumberField Matrix
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace InducedModule.PrincipalSeriesImageFinGen
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentationsGL.BadulescuRenardClassification (PrincipalSeriesSubmodule₂)
open AutomorphicRepComparison (SubquotientReceivesModule HasDeterminantExponent)
open LocalHarmonicAnalysis.Lr.P (InducedFromLeviSubmodule tn)
variable {K : Type} [Field K] [NumberField K]
theorem parR_tw {n : ℕ} (π : Cusp K (Fin n)) (t : ℝ) (w : RP K) :
    (π.twAbs t).parR w = (π.parR w).map fun a => (a.1, a.2 + t) := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.heckeAbs K).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalHarmonicAnalysis.locAll.2.1 K n π).1 w).2.2.2.1 χ false 0 t fun y => ?_, TotallyRealFunctoriality.tensorParameter_absChar]
  rw [hχ, show abI (adelicDet (jR w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = |(y : ℝ)| by
    simp [ideleNorm_eq_prod, adelicDet, jR, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
  simp [chR]
theorem complexParameter_twist_abs₂ {n : ℕ} (π : Cusp K (Fin n)) (t : ℝ) (w : CP K) :
    (π.twAbs t).parC w = (π.parC w).map fun a => (a.1, a.2 + (t : ℂ)) := by
  obtain ⟨χ, hχ⟩ := (AutomorphicRepresentationsGL.heckeAbs K).1 (t : ℂ)
  rw [show π.twAbs t = π.tw χ by simp only [Cusp.twAbs, Cusp.tw, hχ],
    ((LocalHarmonicAnalysis.locAll.2.1 K n π).2 w).2.2.1 χ 0 t fun y => ?_]
  · simp
  rw [hχ, show abI (adelicDet (jC w (Matrix.GeneralLinearGroup.scalar (Fin 1) y))) = ‖(y : ℂ)‖ ^ 2 by
    simp [ideleNorm_eq_prod, adelicDet, jC, finiteIdelicNorm_one, Pi.mulSingle_apply, apply_ite, apply_ite Units.val]]
  rw [chC, zpow_zero, one_mul, Complex.ofReal_pow, ← Complex.cpow_natCast,
    ← Complex.cpow_mul _ (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos])
      (by simp [Complex.log_im, Complex.arg_ofReal_of_nonneg, Real.pi_pos.le])]
  rfl
theorem abs_real_exponent_sub_lt_half {n : ℕ} (hn : 0 < n) (π : Cusp K (Fin n)) {x : ℝ} (hu : HasDeterminantExponent π x) (w) {a} (ha : a ∈ π.parR w) : |a.2 - x| < 1 / 2 := by
  have h := (RankinSelbergTheory.Main.ms K n (π.twAbs (-x : ℝ)) hn hu).1 w _ ((LocalHarmonicAnalysis.parR_iff _ w _).2 rfl)
  rw [parR_tw] at h
  simpa [sub_eq_add_neg] using h _ (Multiset.mem_map_of_mem _ ha)
theorem abs_re_complex_param_sub_lt_half {n : ℕ} (hn : 0 < n) (π : Cusp K (Fin n)) {x : ℝ} (hu : HasDeterminantExponent π x) (w) {a} (ha : a ∈ π.parC w) : |a.2.re - x| < 1 / 2 := by
  have h := (RankinSelbergTheory.Main.ms K n (π.twAbs (-x : ℝ)) hn hu).2 w _ ((LocalHarmonicAnalysis.parC_jC_iff_eq _ w _).2 rfl)
  rw [complexParameter_twist_abs₂] at h
  simpa [sub_eq_add_neg] using h _ (Multiset.mem_map_of_mem _ ha)
variable {r : ℕ} {m : Fin r → ℕ}
theorem exists_ordered_standardModule_span_real (hI : InductionInStages₂) (hS : InfinitePlaceSpanning) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (w : RP K) :
    ∃ (β : SymplecticTransfer.Blocks (∑ i, m i)) (a : Fin β.r → SymmetricPowerDeduction.RI × ℝ) (ε : Fin β.r → ℕ) (bl : Fin β.r → Fin r),
      Card β a ∧ Finset.univ.val.map a = ∑ i, (π i).parR w ∧ (∀ t, a t ∈ (π (bl t)).parR w) ∧
      (∀ t t', t < t' → bl t < bl t' ∨ (a t').2 ≤ (a t).2) ∧ IsSpannedByArchimedeanImages (jR w) (realStandardModule β a ε) (globalInducedModule π) := by
  choose γ a ε hC hA hφ hM using fun i => (LocalHarmonicAnalysis.parR_iff (π i) w _).2 rfl
  obtain ⟨γ', s, hC', ho, hid⟩ := hI.2 _ (blks h) m (blockOrderIso h) γ a ε hC
  have hsp := (hS K r m h π).1 w (fun i => realStandardModule (γ i) (a i) (ε i))
    fun i => ⟨AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span _ _ _ ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard, hM i⟩
  rw [hid] at hsp
  refine ⟨γ', fun t => a (s t).1 (s t).2, fun t => ε (s t).1 (s t).2, fun t => (s t).1, hC', ?_, fun t => ?_, fun t t' l => ?_, hsp⟩
  · rw [map_sigma s a]
    exact Finset.sum_congr rfl fun i _ => (hφ i).symm
  · rw [hφ]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  · rcases ho t t' l with l' | ⟨e, l'⟩
    · exact .inl l'
    · have q : ∀ p q : (Σ i, Fin (γ i).r), p.1 = q.1 → p.2.val < q.2.val → (a q.1 q.2).2 ≤ (a p.1 p.2).2 := by
        rintro ⟨i, b⟩ ⟨j, c⟩ e l
        obtain rfl : i = j := e
        exact hA i (le_of_lt l)
      exact .inr (q _ _ e l')
theorem exists_ordered_principalSeries_span_complex (hI : InductionInStages₂) (hS : InfinitePlaceSpanning) (h : ∀ i, 0 < m i) (π : ∀ i, Cusp K (Fin (m i))) (w : CP K) :
    ∃ (a : Fin (∑ i, m i) → ℤ × ℂ) (bl : Fin (∑ i, m i) → Fin r),
      Finset.univ.val.map a = ∑ i, (π i).parC w ∧ (∀ t, a t ∈ (π (bl t)).parC w) ∧
      (∀ t t', t < t' → bl t < bl t' ∨ (a t').2.re ≤ (a t).2.re) ∧
      IsSpannedByArchimedeanImages (jC w) (PrincipalSeriesSubmodule₂ fun t => chC (a t).1 (a t).2) (globalInducedModule π) := by
  choose a hA hφ hM using fun i => (LocalHarmonicAnalysis.parC_jC_iff_eq (π i) w _).2 rfl
  let s : Fin (∑ i, m i) ≃ Σ i, Fin (m i) := finSigmaFinEquiv.symm
  let a' : Fin (∑ i, m i) → ℤ × ℂ := fun t => a (s t).1 (s t).2
  have key : ∀ p, a' (finSigmaFinEquiv p) = a p.1 p.2 := fun p => by
    show a (s _).1 (s _).2 = _
    rw [show s (finSigmaFinEquiv p) = p from Equiv.symm_apply_apply _ _]
  have hid := hI.1 ℂ _ (blks h) m (blockOrderIso h) (fun t => chC (a' t).1 (a' t).2) fun t => by simp [chC]
  have e : ∀ i, (PrincipalSeriesSubmodule₂ fun b => chC (a' (blockOrderIso h i b).1).1 (a' (blockOrderIso h i b).1).2) = PrincipalSeriesSubmodule₂ fun b => chC (a i b).1 (a i b).2 := fun i => by
    congr 1
    funext b
    rw [ords_val_eq_finSigmaFinEquiv, key]
  simp only [e] at hid
  have hsp := (hS K r m h π).2 w (fun i => PrincipalSeriesSubmodule₂ fun b => chC (a i b).1 (a i b).2)
    fun i => ⟨isGK_PR₂, by rw [← AutomorphicRepresentationsGL.BadulescuRenardClassification.span_principalSeriesKFinite]; exact hM i⟩
  rw [hid] at hsp
  refine ⟨a', fun t => (s t).1, ?_, fun t => ?_, fun t t' l => ?_, hsp⟩
  · rw [map_sigma s a]
    exact Finset.sum_congr rfl fun i _ => (hφ i).symm
  · rw [hφ]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  · obtain ⟨⟨i, b⟩, rfl⟩ := finSigmaFinEquiv.surjective t
    obtain ⟨⟨j, c⟩, rfl⟩ := finSigmaFinEquiv.surjective t'
    have b1 : ∀ p, (s (finSigmaFinEquiv p)).1 = p.1 := fun p => congrArg Sigma.fst (Equiv.symm_apply_apply _ _)
    simp only [key, b1]
    rcases lt_trichotomy i j with q | rfl | q
    · exact .inl q
    · refine .inr (hA i (le_of_lt ?_))
      rw [Fin.lt_def, finSigmaFinEquiv_val, finSigmaFinEquiv_val] at l
      exact Nat.lt_of_add_lt_add_left l
    · exact absurd (finSigmaFinEquiv_lt_of_lt q c b) (not_lt.2 l.le)
theorem inv_lt {x : Fin r → ℝ} (hx : Antitone x) {i j : Fin r} {p q : ℝ} (o : i < j ∨ q ≤ p) (hp : |p - x i| < 1 / 2)
    (hq : |q - x j| < 1 / 2) : q < p + 1 := by
  rcases o with o | o
  · have := hx o.le
    rw [abs_lt] at hp hq
    linarith [hp.1, hq.2]
  · linarith
end InducedModule.PrincipalSeriesImageFinGen
open InducedModule.PrincipalSeriesImageFinGen in
theorem InducedModule.infinitePlaceImplication_holds : InducedModule.InfinitePlaceImplication := by
  intro hF hG hI hS K _ _ r m h π
  refine ⟨⟨fun w => ?_, fun w => ?_⟩, fun x hE hx V₀ hV => ⟨fun w => ?_, fun w => ?_⟩⟩
  · obtain ⟨β, a, ε, bl, hc, -, -, -, hs⟩ := exists_ordered_standardModule_span_real hI hS h π w
    exact ⟨_, AutomorphicRepresentationsGL.Loc.realStandardModule_eq_span _ _ _ ▸ AutomorphicRepresentationsGL.Loc.isLieKModule_span_standard, finitelyGenerated_standardModule hF hG β a ε hc, hs⟩
  · obtain ⟨a, bl, -, -, -, hs⟩ := exists_ordered_principalSeries_span_complex hI hS h π w
    exact ⟨_, isGK_PR₂, finitelyGenerated_complex_principalSeries hG a, hs⟩
  · obtain ⟨β, a, ε, bl, hc, hm, hb, ho, hs⟩ := exists_ordered_standardModule_span_real hI hS h π w
    have B := fun t => abs_real_exponent_sub_lt_half (h _) (π (bl t)) (hE _) w (hb t)
    exact ⟨β, a, ε, hc, hm, fun s t l => inv_lt hx (ho s t l) (B s) (B t), fun t => ⟨_, B t⟩, recv_of hV hs⟩
  · obtain ⟨a, bl, hm, hb, ho, hs⟩ := exists_ordered_principalSeries_span_complex hI hS h π w
    have B := fun t => abs_re_complex_param_sub_lt_half (h _) (π (bl t)) (hE _) w (hb t)
    exact ⟨a, hm, fun s t l => inv_lt hx (ho s t l) (B s) (B t), recv_of hV hs⟩
end
end
