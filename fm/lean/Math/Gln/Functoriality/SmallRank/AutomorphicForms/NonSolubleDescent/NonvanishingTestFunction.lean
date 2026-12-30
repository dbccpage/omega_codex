import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.TraceOnCuspForm
import Gln.Functoriality.SmallRank.TraceFormula.SpectralComparison.ProductTestFunctions
import Gln.Functoriality.SmallRank.AutomorphicForms.FlathNumberField.Main
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.Traces
import Gln.Functoriality.SmallRank.PadicGroups.Characters.TraceFactorisation
import Gln.Functoriality.SmallRank.TraceFormula.SpectralSeparation.TraceCalculus
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.IsotypicModules
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.Defs
import Gln.Functoriality.SmallRank.GaloisRepresentations.Automorphy.QuadraticDescent
section
open scoped NumberField Topology ENNReal ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter Matrix NumberField
open AutomorphicComparison (Rp GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA finitePlaceEmbeddingGL Cusp Fixes)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent.ProductTestFunction
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison SimpleTraceFormula.SpectralComparison.UpperFieldFiniteness SimpleTraceFormula.Side LocalHarmonicAnalysis SymplecticTransfer SimpleTraceFormulaKernel TensorTestFunction Soft
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {c : ℝ}
theorem ex_ext {X Y : Type} {w : X → Y} (hw : Function.Injective w) {P : Y → Type} (U : ∀ i, P (w i)) (d : ∀ u, P u) :
    ∃ V : ∀ u, P u, ∀ i, V (w i) = U i := by
  refine ⟨fun u => if h : ∃ i, w i = u then h.choose_spec ▸ U h.choose else d u, fun i => ?_⟩
  have h : ∃ j, w j = w i := ⟨i, rfl⟩
  have key : ∀ j (hj : w j = w i), j = i → (hj ▸ U j : P (w i)) = U i := by
    rintro j hj rfl; rfl
  show (if h : ∃ j, w j = w i then h.choose_spec ▸ U h.choose else d (w i)) = U i
  rw [dif_pos h]
  exact key _ _ (hw h.choose_spec)
theorem core2 (sf : Soft K n) (b : CuspidalModelComparison) (hn : 0 < n) (hc : 0 < c) (s : L2Setting K n c) {A : ArchimedeanGL₄ K n → ℂ}
    (iA : Integrable A (mI K n)) {lam : ℂ} {τ : Cusp K (Fin n)} (t : Triv c τ)
    (hx : ∃ x ∈ s.Z τ, x ≠ 0 ∧ Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A x = lam • x)
    (S : Finset (Pl K)) (U : ∀ u : Pl K, Subgroup (GLv (Fin n) u))
    (hy : ∀ u ∈ S, ∃ y : (τ.loc u).Y, y ≠ 0 ∧ ∀ a ∈ U u, (τ.loc u).π a y = y)
    (sph : ∀ w, w ∉ S → (τ.loc w).Sph) (w₀ : Pl K) (h₀ : w₀ ∈ S) {f : GLv (Fin n) w₀ → ℂ} (lf : IsLocallyConstantCompactSupport₂ f) {e : ℂ}
    (y₀ : (τ.loc w₀).Y) (y0 : y₀ ≠ 0) (fx : ∀ a ∈ U w₀, (τ.loc w₀).π a y₀ = y₀)
    (he : opR (mv n w₀) (τ.loc w₀) f y₀ = e • y₀) :
    ∃ y ∈ s.Z τ, y ≠ 0 ∧ Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A y = lam • y ∧ s.Ov w₀ f y = e • y ∧
      ∀ g : GF K n, (∀ u ∈ S, cp u g ∈ U u) → (∀ w, w ∉ S → cp w g ∈ IntegralGLSubgroup w (Fin n)) →
        s.π.ρ ((1, g) : GA K (Fin n)) y = y := by
  have bb := b K n c s.μ s.D s.hD hn hc
  have hZ : s.π.IrrSub (s.Z τ) := (bb.2.2.1 _).2 ⟨τ, t, rfl⟩
  have emb : ∀ u, ∃ φ : (τ.loc u).Y →ₗ[ℂ] s.π.E, (∀ y, φ y ∈ s.Z τ) ∧ (∀ g y, φ ((τ.loc u).π g y) = s.π.ρ (finitePlaceEmbeddingGL u g) (φ y)) ∧
      SymplecticTransfer.Smooth (τ.loc u).π ∧ ∀ y, y ≠ 0 → φ y ≠ 0 := fun u => by
    obtain ⟨il, φ, φ0, iφ, it⟩ := bb.2.2.2.2.2.2.1 τ t u
    refine ⟨φ, iφ, it, il.1.1, fun y y0 e => ?_⟩
    have := il.1.2.2 (LinearMap.ker φ) fun g z hz => by
      rw [LinearMap.mem_ker] at hz ⊢
      rw [it, hz, map_zero]
    rcases this with h | h
    · exact y0 ((Submodule.eq_bot_iff _).1 h y e)
    · exact φ0 (LinearMap.ker_eq_top.1 h)
  obtain ⟨x, xZ, x0, hx⟩ := hx
  let B : Unit ⊕ Option S → Set ((s.π.E →L[ℂ] s.π.E) × ℂ) := fun i => match i with
    | .inl _ => {(Op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) (mI K n) A, lam)}
    | .inr none => {p | ∃ x ∈ FiniteAdelesTrivialAt S, (∀ w, cp w x.2 ∈ IntegralGLSubgroup w (Fin n)) ∧ p = (s.π.L x, 1)}
    | .inr (some u) => {p | (∃ a ∈ U u.1, p = (s.π.L (finitePlaceEmbeddingGL u.1 a), 1)) ∨ (u.1 = w₀ ∧ p = (s.Ov w₀ f, e))}
  obtain ⟨y, yZ, y0', hs⟩ := meet_all (π := s.π) hZ (FactorSubgroups (fun _ : Unit => archimedeanInclusion.range) S)
    (CC_cc (by rintro _ _ ⟨a, rfl⟩; rfl) (fun i j h => (h rfl).elim)) (fun i g => by
      rcases i with i | _ | u
      · exact ⟨(1, g.2), (g.1, 1), by
          rintro _ ⟨a, rfl⟩
          exact cc_qs' _ _, ⟨g.1, rfl⟩, Prod.ext (by simp) (by simp)⟩
      · exact exists_factorization_finiteAdelesTrivialAt sf S g
      · exact exists_commuting_factorization_at_place u.1 g) B (fun i p hp D hD => by
      rcases i with i | _ | u
      · rw [Set.mem_singleton_iff.1 hp]
        exact comm_op (s.π.comp archimedeanInclusion continuous_archimedeanInclusion₂) D (fun g => hD _ ⟨g, rfl⟩) iA
      · obtain ⟨x, hx, -, rfl⟩ := hp; exact hD x hx
      · rcases hp with ⟨a, -, rfl⟩ | ⟨q, rfl⟩
        · exact hD _ ⟨a, rfl⟩
        · obtain ⟨u, hu⟩ := u
          have q : u = w₀ := q
          subst q
          exact comm_op (s.π.comp (finitePlaceEmbeddingGL u) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding u)) D (fun g => hD _ ⟨g, rfl⟩) (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int lf)) (fun i => by
      rcases i with i | _ | u
      · exact ⟨x, xZ, x0, fun p hp => by rw [Set.mem_singleton_iff.1 hp]; exact hx⟩
      · obtain ⟨x, xZ, x0, hx⟩ := (bb.2.2.2.2.2.2.2.1 τ t S).1 sph
        refine ⟨x, xZ, x0, ?_⟩
        rintro _ ⟨g, hg, hk, rfl⟩
        have e := hx ⟨g.2, by
          simp only [FiniteAdelicGLAwayFrom₂, Subgroup.mem_iInf]; exact fun v hv => hg.2 v hv⟩ (if_pos hk)
        show s.π.ρ g x = (1 : ℂ) • x
        rw [one_smul, show g = (1, g.2) from Prod.ext hg.1 rfl]
        exact e
      · obtain ⟨u, hu⟩ := u
        obtain ⟨φ, iφ, it, sm, inj⟩ := emb u
        by_cases q : u = w₀
        · subst q
          refine ⟨φ y₀, iφ _, inj _ y0, ?_⟩
          rintro p (⟨a, ha, rfl⟩ | ⟨-, rfl⟩)
          · show s.π.ρ (finitePlaceEmbeddingGL u a) (φ y₀) = (1 : ℂ) • φ y₀
            rw [← it, fx a ha, one_smul]
          · show s.Ov u f (φ y₀) = e • φ y₀
            rw [← SmoothConvolutionOperator.intertwiner_convolutionOperator sm lf (s.π.comp (finitePlaceEmbeddingGL u) (LocalHarmonicAnalysis.NumberFieldFlath.continuous_finitePlaceEmbedding u)) φ it y₀, he, map_smul]
        · obtain ⟨y, y0, hy'⟩ := hy u hu
          refine ⟨φ y, iφ _, inj _ y0, ?_⟩
          rintro p (⟨a, ha, rfl⟩ | ⟨q', -⟩)
          · show s.π.ρ (finitePlaceEmbeddingGL u a) (φ y) = (1 : ℂ) • φ y
            rw [← it, hy' a ha, one_smul]
          · exact (q q').elim) Finset.univ
  refine ⟨y, yZ, y0', ?_, ?_, fun g h1 h2 => ?_⟩
  · exact hs (.inl ()) (Finset.mem_univ _) _ rfl
  · exact hs (.inr (some ⟨w₀, h₀⟩)) (Finset.mem_univ _) (s.Ov w₀ f, e) (.inr ⟨rfl, rfl⟩)
  · have := dec s.π (U := U) (χ := fun _ _ => 1) (fun x hx hk => by
      have := hs (.inr none) (Finset.mem_univ _) (s.π.L x, 1) ⟨x, hx, hk, rfl⟩
      simp only [one_smul] at this; exact this) (fun u hu a ha =>
        hs (.inr (some ⟨u, hu⟩)) (Finset.mem_univ _) (s.π.L (finitePlaceEmbeddingGL u a), 1) (.inl ⟨a, ha, rfl⟩))
      S (Finset.Subset.refl _) g h1 (fun u hu hn => (hn hu).elim) h2
    simpa using this
end NonSolubleDescent.ProductTestFunction
end
end
section
open scoped Topology ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.Th
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer
section alg
variable {R A : Type} [Ring R] [Algebra ℂ R] {m : ℕ} {σ : R → ℂ} {p : A → Prop} {O : Fin (m + 1) → A → R}
theorem mv (cyc : ∀ k h T, p h → σ (T * O k h) = σ (O (k + 1) h * T)) {h} (hh : p h) (X : R) (k : Fin (m + 1)) :
    (∀ i, i ≠ 0 → i ≤ k → Commute X (O i h)) → σ (X * O k h) = σ (X * O 0 h) := by
  induction k using Fin.induction with
  | zero => exact fun _ => rfl
  | succ k ih =>
    intro H
    rw [← ih fun i h0 hi => H i h0 (hi.trans Fin.castSucc_lt_succ.le), cyc k.castSucc h X hh, Fin.coeSucc_eq_succ,
      (H _ (Fin.succ_ne_zero k) le_rfl).eq]
theorem van (cyc : ∀ k h T, p h → σ (T * O k h) = σ (O (k + 1) h * T)) (u : Fin (m + 1) → R) {e} (he : p e)
    (hO : ∀ k k', k ≠ k' → ∀ h h', p h → p h' → Commute (O k h) (O k' h'))
    (hu : ∀ k k', k ≠ k' → ∀ h, p h → Commute (u k) (O k' h))
    (hE : ∀ k X, σ (X * O k e) = 0 → σ X = 0) (hs : ∀ k, ∃ h, p h ∧ O k e * u k * O k e = O k h)
    (hm : ∀ h h', p h → p h' → ∃ h'', p h'' ∧ O 0 h * O 0 h' = O 0 h'') (h0 : ∀ h, p h → σ (O 0 h) = 0) :
    σ (List.ofFn u).prod = 0 := by
  have hE' : ∀ k X, σ (O k e * X * O k e) = 0 → σ X = 0 := fun k X H => hE (k - 1) X (by
    rw [cyc _ _ _ he, sub_add_cancel]; exact hE k _ H)
  have cm : ∀ (l : List (Fin (m + 1))) k h, p h → (∀ i ∈ l, k < i) → Commute (l.map u).prod (O k h) :=
    fun l k h hh H => Commute.list_prod_left _ _ fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      exact hu _ _ (H i hi).ne' h hh
  have key : ∀ l : List (Fin (m + 1)), l.Pairwise (· < ·) → (∀ i ∈ l, 0 < i) → ∀ h, p h →
      σ (O 0 h * (l.map u).prod) = 0 := by
    intro l
    induction l with
    | nil => exact fun _ _ h hh => by simpa using h0 h hh
    | cons k l ih =>
      intro hp hl h hh
      obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
      have k0 := hl k List.mem_cons_self
      obtain ⟨h', hh', e'⟩ := hs k
      obtain ⟨h'', hh'', e''⟩ := hm h h' hh hh'
      refine hE' k _ ?_
      rw [List.map_cons, List.prod_cons, ← mul_assoc, ← (hO 0 k k0.ne h e hh he).eq, mul_assoc, mul_assoc (u k),
        (cm l k e he h1).eq, mul_assoc, ← mul_assoc (u k), ← mul_assoc (O k e), ← mul_assoc (O k e), e',
        ← (cm l k h' hh' h1).eq, ← mul_assoc, mv cyc hh' _ k fun i i0 ik => (hO 0 i i0.symm h h' hh hh').mul_left
          (cm l i h' hh' fun a ha => ik.trans_lt (h1 a ha)), mul_assoc,
        (cm l 0 h' hh' fun a ha => k0.trans (h1 a ha)).eq, ← mul_assoc, e'']
      exact ih h2 (fun a ha => k0.trans (h1 a ha)) _ hh''
  have hp := List.pairwise_lt_finRange (m + 1)
  rw [List.ofFn_eq_map]
  rw [List.finRange_succ] at hp ⊢
  obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hp
  obtain ⟨h', hh', e'⟩ := hs 0
  refine hE' 0 _ ?_
  rw [List.map_cons, List.prod_cons, mul_assoc, mul_assoc (u 0), (cm _ 0 e he h1).eq, ← mul_assoc (u 0),
    ← mul_assoc, ← mul_assoc, e']
  exact key _ h2 h1 _ hh'
theorem eig {X x : R} {v : ℂ} (h : X * x = v • x) : ∀ l : List R, x ∈ l → (∀ y ∈ l, Commute X y) →
    X * l.prod = v • l.prod
  | [], H, _ => by simp at H
  | y :: l, H, H' => by
    rw [List.prod_cons, ← mul_assoc]
    rcases List.mem_cons.1 H with rfl | H
    · rw [h, smul_mul_assoc]
    · rw [(H' y List.mem_cons_self).eq, mul_assoc, eig h l H fun z hz => H' z (List.mem_cons_of_mem _ hz),
        mul_smul_comm]
end alg
section tr
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {T S : E →L[ℂ] E} {t : ℂ}
def tr (T : E →L[ℂ] E) : ℂ := Classical.epsilon (HasTr T)
theorem tr_spec (h : HasTr T t) : HasTr T (tr T) := Classical.epsilon_spec ⟨t, h⟩
theorem tr_eq (h : HasTr T t) : tr T = t := (traceCalculus_holds E).1 _ _ _ (tr_spec h) h
theorem tr_l (h : HasTr S t) (Q) : HasTr (Q * S) (tr (Q * S)) :=
  let ⟨_, a, _⟩ := (traceCalculus_holds E).2.2.1 S Q t h; tr_spec a
theorem tr_cyc (h : HasTr S t) (Q) : tr (S * Q) = tr (Q * S) :=
  let ⟨_, a, b⟩ := (traceCalculus_holds E).2.2.1 S Q t h; (tr_eq b).trans (tr_eq a).symm
theorem tr_smul (h : HasTr S t) (a : ℂ) : tr (a • S) = a * t := by
  have := tr_eq ((traceCalculus_holds E).2.1 _ _ _ _ (a - 1) h h)
  rw [sub_smul, one_smul, sub_add_cancel] at this
  rw [this]; ring
end tr
section proj
variable {H : Type} [Group H] [TopologicalSpace H] {π : UnitaryContinuousRep H} {Z : Submodule ℂ π.E} {pZ : π.E →L[ℂ] π.E}
theorem L_mul (π : UnitaryContinuousRep H) (x y : H) : π.L (x * y) = π.L x * π.L y := by ext v; exact π.mul x y v
theorem L_prod (π : UnitaryContinuousRep H) : ∀ l : List H, π.L l.prod = (l.map π.L).prod
  | [] => by ext v; exact π.one v
  | a :: l => by rw [List.prod_cons, L_mul, L_prod π l, List.map_cons, List.prod_cons]
theorem L_comm (π : UnitaryContinuousRep H) {x y : H} (h : Commute x y) : Commute (π.L x) (π.L y) := by
  rw [Commute, SemiconjBy, ← L_mul, ← L_mul, h.eq]
theorem p_eq (hZ : π.IsClosedInvariant Z) (hp : ∀ x, pZ x ∈ Z ∧ x - pZ x ∈ Zᗮ) :
    (∀ g, Commute pZ (π.L g)) ∧ (∀ z ∈ Z, pZ z = z) ∧ ∀ z ∈ Zᗮ, pZ z = 0 := by
  have := hZ.hop
  have e : ∀ x, pZ x = Z.starProjection x := fun x =>
    (Submodule.eq_starProjection_of_mem_orthogonal (hp x).1 (hp x).2).symm
  refine ⟨fun g => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · ext v; simp only [ContinuousLinearMap.mul_apply, e]; exact hZ.proj g v
  · rw [e]; exact Submodule.starProjection_eq_self_iff.2 hz
  · rw [e]; exact Submodule.eq_starProjection_of_mem_orthogonal Z.zero_mem (by simpa using hz)
end proj
section op
variable {H G : Type} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  {ν : Measure G} [IsTwoSidedHaarMeasure ν] {U : Subgroup G} {c : G →* ℂ} {h h' : G → ℂ}
theorem semi (π : UnitaryContinuousRep H) {j j' : G →* H} (hj : Continuous j) (hj' : Continuous j') {X : π.E →L[ℂ] π.E}
    (hf : Integrable h ν) (hf' : Integrable h' ν) (H : ∀ a, h a • (X * π.L (j a)) = h' a • (π.L (j' a) * X)) :
    X * Op (π.comp j hj) ν h = Op (π.comp j' hj') ν h' * X := by
  ext v
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, SimpleTraceFormulaKernel.Op_eq _ hf, SimpleTraceFormulaKernel.Op_eq _ hf',
    ← X.integral_comp_comm ((π.comp j hj).op_int hf v)]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [map_smul]
  exact DFunLike.congr_fun (H a) v
theorem integrable_character_mul (hU : IsCompactOpenSubgroup₄ U) (hc : ∀ u ∈ U, c u = 1) (hh : IsLocallyConstantCompactSupport₂ h) : Integrable (fun a => c a * h a) ν :=
  SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int ⟨(SmoothConvolutionOperator.lc_of_right hU.1 fun k hk x => by rw [map_mul, hc k hk, mul_one]).mul hh.1, hh.2.mul_left⟩
theorem char_mul_convolution : (fun a => c a * cv ν h h' a) = cv ν (fun a => c a * h a) fun a => c a * h' a := funext fun g => by
  simp only [cv, ← integral_const_mul]
  congr 1; ext y
  rw [show c g = c y * c (y⁻¹ * g) by rw [← map_mul, mul_inv_cancel_left]]; ring
theorem convolution_biInvariant_of_left_right (H : ∀ k ∈ U, ∀ x, h (k * x) = h x) (H' : ∀ k ∈ U, ∀ x, h' (x * k) = h' x) : BiInv U (cv ν h h') :=
  fun k hk x => ⟨by
    rw [cv, ← integral_mul_left_eq_self _ k]
    simp only [H k hk, mul_inv_rev, mul_assoc, inv_mul_cancel_left]; rfl,
    by simp only [cv, ← mul_assoc, H' k hk]⟩
theorem cv_dcf_one_eq_measure_smul (hU : IsCompactOpenSubgroup₄ U) (H : BiInv U h) : cv ν (doubleCosetIndicator₄ U 1) h = (ν.real U : ℂ) • h + 0 ∧
    cv ν h (doubleCosetIndicator₄ U 1) = (ν.real U : ℂ) • h + 0 := by
  refine ⟨funext fun g => ?_, funext fun g => ?_⟩
  all_goals rw [add_zero, Pi.smul_apply, smul_eq_mul, ← Complex.real_smul,
    ← integral_indicator_const _ hU.1.measurableSet, cv]
  · congr 1; ext y
    by_cases hy : y ∈ U
    · simp [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, hy, (H _ (U.inv_mem hy) g).1]
    · simp [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, hy]
  · rw [← integral_mul_left_eq_self _ g]
    congr 1; ext y
    by_cases hy : y ∈ U
    · simp [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, hy, (H _ hy g).2]
    · simp [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, hy, Set.indicator_apply]
variable (π : UnitaryContinuousRep G) (hU : IsCompactOpenSubgroup₄ U) (hc : ∀ u ∈ U, c u = 1) (hh : IsLocallyConstantCompactSupport₂ h) (hh' : IsLocallyConstantCompactSupport₂ h')
include hU hc hh hh'
theorem O_mul : Op π ν (fun a => c a * cv ν h h' a) = Op π ν (fun a => c a * h a) * Op π ν fun a => c a * h' a := by
  rw [char_mul_convolution, SimpleTraceFormulaKernel.integratedOperator_convolution π (integrable_character_mul hU hc hh) (integrable_character_mul hU hc hh')]
theorem O_lin (s : ℂ) : Op π ν (fun a => c a * (s • h + h') a) =
    s • Op π ν (fun a => c a * h a) + Op π ν fun a => c a * h' a := by
  rw [← SimpleTraceFormulaKernel.Op_lin π (integrable_character_mul hU hc hh) (integrable_character_mul hU hc hh')]
  congr 1; ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
omit hh' in
theorem O_e (H : BiInv U h) :
    Op π ν (fun a => c a * doubleCosetIndicator₄ U 1 a) * Op π ν (fun a => c a * h a) = (ν.real U : ℂ) • Op π ν (fun a => c a * h a) ∧
    Op π ν (fun a => c a * h a) * Op π ν (fun a => c a * doubleCosetIndicator₄ U 1 a) = (ν.real U : ℂ) • Op π ν fun a => c a * h a := by
  have he := SmoothConvolutionOperator.doubleCoset_locConstCompact hU.1 hU.2
  have z : Op π ν (fun a => c a * (0 : G → ℂ) a) = 0 := by
    ext v; rw [SimpleTraceFormulaKernel.Op_eq π (integrable_character_mul hU hc SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero)]; simp
  rw [← O_mul π hU hc he hh, ← O_mul π hU hc hh he, (cv_dcf_one_eq_measure_smul hU H).1, (cv_dcf_one_eq_measure_smul hU H).2, O_lin π hU hc hh SmoothConvolutionOperator.isLocallyConstantCompactSupport_zero, z,
    add_zero]
  exact ⟨rfl, rfl⟩
omit hh hh' in
theorem O_u (lg : HasCompactOpenSubgroupBasis G) (g : G) : ∃ h, (IsLocallyConstantCompactSupport₂ h ∧ BiInv U h) ∧ Op π ν (fun a => c a * doubleCosetIndicator₄ U 1 a) * π.L g *
    Op π ν (fun a => c a * doubleCosetIndicator₄ U 1 a) = Op π ν fun a => c a * h a := by
  have he := SmoothConvolutionOperator.doubleCoset_locConstCompact hU.1 hU.2
  have h1 : IsLocallyConstantCompactSupport₂ fun x => c g⁻¹ * doubleCosetIndicator₄ U 1 (g⁻¹ * x) :=
    ⟨(IsLocallyConstant.const _).mul (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left he g).1, (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.left he g).2.mul_left⟩
  refine ⟨cv ν (doubleCosetIndicator₄ U 1) _, ⟨SmoothConvolutionOperator.IsLocallyConstantCompactSupport.cv lg he h1, convolution_biInvariant_of_left_right (fun k hk x => (SmoothConvolutionOperator.subgroupIndicator_biInvariant k hk x).1) fun k hk x => by
    rw [← mul_assoc, (SmoothConvolutionOperator.subgroupIndicator_biInvariant k hk _).2]⟩, ?_⟩
  rw [O_mul π hU hc he h1, mul_assoc, ← SimpleTraceFormulaKernel.Op_left π (integrable_character_mul hU hc he)]
  congr 2; ext a; rw [map_mul]; ring
end op
end NonSolubleDescent.Th
end
end
section
open scoped Topology ComplexConjugate Classical InnerProductSpace
open MeasureTheory Filter
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer Th
theorem sPX (hz : TranslateTracesDetermineOperator) (hb : HeckeTraceFactorsBurnside) : TwistedTraceAtSplitPlace := by
  intro H G _ _ _ _ _ _ _ _ ν _ lg π Z pZ J B m j hj H₁ c ρ φ U hZ hp hjj hH hgen c0 hc hJ hJp hBp hB hρ ha φ0 φZ hφ hU
    O W ⟨t, hS⟩ f lf bf tf hf
  obtain ⟨pL, pz, po⟩ := p_eq hZ.1 hp
  have v0 := SmoothConvolutionOperator.vol_ne (μ := ν) hU.1 hU.2
  let p : (G → ℂ) → Prop := fun h => IsLocallyConstantCompactSupport₂ h ∧ BiInv U h
  have he : p (doubleCosetIndicator₄ U 1) := ⟨SmoothConvolutionOperator.doubleCoset_locConstCompact hU.1 hU.2, SmoothConvolutionOperator.subgroupIndicator_biInvariant⟩
  have ci : ∀ k h, IsLocallyConstantCompactSupport₂ h → Integrable (fun a => c k a * h a) ν := fun k h hh => integrable_character_mul hU (hc k) hh
  have cO : ∀ k (X : π.E →L[ℂ] π.E), (∀ a, Commute X (π.L (j k a))) → ∀ h, p h → Commute X (O k h) :=
    fun k X hX h hh => semi π (hj k) (hj k) (ci k h hh.1) (ci k h hh.1) fun a => by rw [(hX a).eq]
  have hu : ∀ k k', k ≠ k' → ∀ a h, p h → Commute (π.L (j k a)) (O k' h) := fun k k' hk a =>
    cO k' _ fun b => L_comm π (hjj k k' hk a b)
  have hO : ∀ k k', k ≠ k' → ∀ h h', p h → p h' → Commute (O k h) (O k' h') := fun k k' hk h h' hh =>
    cO k' _ (fun b => (hu k' k hk.symm b h hh).symm) h'
  have oe : ∀ k h, p h → O k (doubleCosetIndicator₄ U 1) * O k h = (ν.real U : ℂ) • O k h ∧
      O k h * O k (doubleCosetIndicator₄ U 1) = (ν.real U : ℂ) • O k h := fun k h hh => O_e _ hU (hc k) hh.1 hh.2
  have ce : ∀ k h, p h → ∀ y ∈ List.ofFn fun k => O k (doubleCosetIndicator₄ U 1), Commute (O k h) y := fun k h hh y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    by_cases e : k = i
    · subst e; exact (oe k h hh).2.trans (oe k h hh).1.symm
    · exact hO k i e h _ hh he
  have JO : ∀ k h, p h → J * O (k + 1) h = O k h * J := fun k h hh =>
    semi π (hj _) (hj k) (ci _ h hh.1) (ci k h hh.1) fun a => by
      rw [mul_comm (c _ a), mul_comm (c k a), mul_smul, mul_smul, hJ]
  obtain ⟨S, eS⟩ : ∃ S, S = W (doubleCosetIndicator₄ U 1) := ⟨_, rfl⟩
  have eS' : S = B * (List.ofFn fun k => O k (doubleCosetIndicator₄ U 1)).prod * J := by rw [List.ofFn_succ, List.prod_cons]; exact eS
  rw [← eS] at hS ⊢
  have OS : ∀ k h, p h → O k h * S = S * O (k + 1) h := fun k h hh => by
    rw [eS', mul_assoc _ J, JO k h hh, ← mul_assoc (O k h),
      ((cO k B (hB k) h hh).symm.mul_right (Commute.list_prod_right _ _ (ce k h hh))).eq, mul_assoc]
  have ES : ∀ k, O k (doubleCosetIndicator₄ U 1) * S = (ν.real U : ℂ) • S := fun k => by
    rw [eS', ← mul_assoc, ← mul_assoc, ← (cO k B (hB k) _ he).eq, mul_assoc B,
      eig (oe k _ he).1 _ (List.mem_ofFn.2 ⟨k, rfl⟩) (ce k _ he), mul_smul_comm, smul_mul_assoc]
  have fS : O 0 f * S = (ν.real U : ℂ) • W f := by
    rw [eS]; show O 0 f * (B * (_ * _) * J) = _ • (B * (_ * _) * J)
    rw [← mul_assoc, ← mul_assoc, ← (cO 0 B (hB 0) _ ⟨lf, bf⟩).eq, mul_assoc B, ← mul_assoc (O 0 f),
      (oe 0 _ ⟨lf, bf⟩).2, smul_mul_assoc, mul_smul_comm, smul_mul_assoc]
  have pS : Commute pZ S := by
    rw [eS']
    refine (hBp.symm.mul_right (Commute.list_prod_right _ _ fun y hy => ?_)).mul_right hJp.symm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact cO i _ (fun _ => pL _) _ he
  let C := Subgroup.centralizer (Set.range (j 0))
  have g2 : Gen2 C.subtype (j 0) := ⟨continuous_subtype_val, hj 0, fun a b => (a.2 _ ⟨b, rfl⟩).symm, fun x => by
    obtain ⟨x₁, h₁, a, rfl⟩ := hgen x
    have : (List.ofFn fun k : Fin m => j k.succ (a k.succ)).prod ∈ C := C.list_prod_mem fun y hy => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      rintro _ ⟨b, rfl⟩
      exact (hjj _ _ (Fin.succ_ne_zero i).symm _ _).eq
    refine ⟨⟨_, C.mul_mem (x := x₁) ?_ this⟩, a 0, ?_⟩
    · rintro _ ⟨b, rfl⟩; exact (hH 0 b x₁ h₁).eq.symm
    · rw [List.ofFn_succ, List.prod_cons, this _ ⟨_, rfl⟩, ← mul_assoc]; rfl⟩
  have fc := (fac traceCalculus_holds H C G ν _ _ g2 lg π Z hZ ρ φ hρ ha φ0 φZ hφ).2.1
  have key : pZ * S = 0 := hz H π Z _ hZ (fun x => (hp _).1) (fun x hx => by
    rw [pS.eq]; show S (pZ x) = 0; rw [po x hx, map_zero]) fun y => by
    obtain ⟨x, hx, a, rfl⟩ := hgen y
    let σ := fun X => tr (pZ * π.L x * X * S)
    have cD : ∀ k h, p h → Commute (pZ * π.L x) (O k h) := fun k =>
      cO k _ fun b => (pL _).mul_left (L_comm π (hH k b x hx))
    have cyc : ∀ k h T, p h → σ (T * O k h) = σ (O (k + 1) h * T) := fun k h T hh => by
      show tr _ = tr _
      rw [← mul_assoc, mul_assoc _ (O k h), OS k h hh, ← mul_assoc, tr_cyc (tr_l hS _), ← mul_assoc, ← mul_assoc,
        ← (cD _ h hh).eq, mul_assoc (pZ * π.L x)]
    have om : ∀ h h', p h → p h' → O 0 (cv ν h h') = O 0 h * O 0 h' := fun h h' hh hh' =>
      O_mul _ hU (hc 0) hh.1 hh'.1
    obtain ⟨s, hs⟩ := hb G ν lg ρ U (fun h => σ (O 0 h)) hρ ha hU (fun h h' s l1 b1 l2 b2 => ⟨by
      have : O 0 (s • h + h') = s • O 0 h + O 0 h' := O_lin _ hU (hc 0) l1 l2 s
      show tr _ = s * tr _ + tr _
      rw [this, mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      exact tr_eq ((traceCalculus_holds _).2.1 _ _ _ _ s (tr_l hS _) (tr_l hS _)), by
      show σ _ = σ _
      rw [om h h' ⟨l1, b1⟩ ⟨l2, b2⟩, om h' h ⟨l2, b2⟩ ⟨l1, b1⟩, ← Th.mv cyc ⟨l2, b2⟩ _ (Fin.last m) fun i i0 _ =>
        hO 0 i i0.symm h h' ⟨l1, b1⟩ ⟨l2, b2⟩, cyc _ _ _ ⟨l2, b2⟩, Fin.last_add_one]⟩) fun h l1 b1 h0 => by
      have : pZ * π.L x * O 0 h = 0 := by
        rw [(pL x).eq, mul_assoc, (cO 0 _ (fun _ => pL _) h ⟨l1, b1⟩).eq]
        ext w
        have := (fc h l1).1 h0 _ (hp w).1
        simp only [O, c0, MonoidHom.one_apply, one_mul]
        exact (congrArg (π.L x) this).trans (map_zero _)
      show tr _ = 0
      rw [this, ← zero_smul ℂ (0 : π.E →L[ℂ] π.E), smul_mul_assoc, tr_smul (tr_l hS _), zero_mul]
    have s0 : s = 0 := by
      refine (mul_eq_zero.1 ((hs f lf bf).symm.trans ?_)).resolve_right tf
      show tr _ = 0
      rw [mul_assoc, fS, mul_smul_comm, mul_assoc, tr_smul (hf x hx), mul_zero]
    have z := van cyc (fun k => π.L (j k (a k))) he hO (fun k k' hk => hu k k' hk _) (fun k X hX => by
      refine (mul_eq_zero.1 (Eq.trans ?_ hX)).resolve_left v0
      show _ * tr _ = tr _
      rw [← tr_smul (tr_l hS _), ← mul_assoc, mul_assoc _ (O k _), ES, mul_smul_comm])
      (fun k => O_u (π.comp (j k) (hj k)) hU (hc k) lg (a k))
      (fun h h' hh hh' => ⟨cv ν h h', ⟨SmoothConvolutionOperator.IsLocallyConstantCompactSupport.cv lg hh.1 hh'.1, convolution_biInvariant_of_left_right (fun k hk x => (hh.2 k hk x).1)
        fun k hk x => (hh'.2 k hk x).2⟩, (om h h' hh hh').symm⟩)
      fun h hh => by rw [hs h hh.1 hh.2, s0, zero_mul]
    have := tr_l hS (pZ * π.L x * (List.ofFn fun k => π.L (j k (a k))).prod)
    rw [show tr _ = 0 from z] at this
    rw [← mul_assoc, ← (pL _).eq, Th.L_mul, L_prod, List.map_ofFn, ← mul_assoc]
    exact this
  intro z hz'
  have := DFunLike.congr_fun (pS.eq.symm.trans key) z
  rw [← pz z hz']
  exact this
end NonSolubleDescent
end
end
section
open scoped Topology Classical
open MeasureTheory Filter
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.TwistedOperatorSubspace
open SimpleTraceFormula SimpleTraceFormula.SpectralComparison LocalHarmonicAnalysis SymplecticTransfer
theorem prod_smul {R : Type} [Ring R] [Algebra ℂ R] : ∀ (m : ℕ) (r : Fin m → ℂ) (X : Fin m → R),
    (List.ofFn fun k => r k • X k).prod = (∏ k, r k) • (List.ofFn X).prod
  | 0, r, X => by simp
  | m + 1, r, X => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, prod_smul m, Fin.prod_univ_succ, smul_mul_smul_comm]
theorem prod_single {R : Type} [Monoid R] {m : ℕ} (X : Fin m → R) (k : Fin m) (h : ∀ i, i ≠ k → X i = 1) :
    (List.ofFn X).prod = X k := by
  rw [List.ofFn_eq_map, List.prod_map_eq_pow_single k X fun i hi _ => h i hi,
    List.count_eq_one_of_mem (List.nodup_finRange m) (List.mem_finRange k), pow_one]
theorem ex_c {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {m : ℕ} (θ : H → H) (M : H →* ℂ)
    (j : Fin (m + 1) → G →* H) (cM : Continuous M) (cj : ∀ k, Continuous (j k)) (h : ∀ k a, θ (j k a) = j (k + 1) a)
    (hp : ∀ x, ∏ i ∈ Finset.range (m + 1), M (θ^[i] x) = 1) :
    ∃ c : Fin (m + 1) → G →* ℂ, c 0 = 1 ∧ (∀ k, Continuous (c k)) ∧ ∀ k a, c (k + 1) a = c k a * M (j k a) := by
  have it : ∀ (i : ℕ) a, θ^[i] (j 0 a) = j (Fin.ofNat (m + 1) i) a := fun i a => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', ih, h]
      congr 2
      ext; simp [Fin.val_add]
  let c : ℕ → G →* ℂ := fun k => ∏ i ∈ Finset.range k, M.comp (j (Fin.ofNat (m + 1) i))
  have ca : ∀ k a, c k a = ∏ i ∈ Finset.range k, M (j (Fin.ofNat (m + 1) i) a) := fun k a => by
    simp only [c, MonoidHom.finset_prod_apply, MonoidHom.comp_apply]
  have cs : ∀ (k : Fin (m + 1)) a, c (k.val + 1) a = c k a * M (j k a) := fun k a => by
    rw [ca, ca, Finset.prod_range_succ]
    congr 3
    ext; simp [Nat.mod_eq_of_lt k.2]
  refine ⟨fun k => c k, rfl, fun k => ?_, fun k a => ?_⟩
  · rw [show (c k : G → ℂ) = _ from funext (ca k)]
    exact continuous_finset_prod _ fun i _ => cM.comp (cj _)
  · rw [← cs]
    rcases Fin.eq_castSucc_or_eq_last k with ⟨i, rfl⟩ | rfl
    · simp
    · rw [Fin.last_add_one, Fin.val_last, ca (m + 1), ← Finset.prod_congr rfl fun i _ => congrArg M (it i a), hp]
      rfl
theorem tr_swap {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (J : E ≃ₗᵢ[ℂ] E)
    {T : E →L[ℂ] E} {t : ℂ} (h : HasTr (cl J * T) t) : HasTr (T * cl J) t := by
  have e : cl J.symm * cl J = 1 := by ext v; exact J.symm_apply_apply v
  obtain ⟨t', h1, -⟩ := (traceCalculus_holds E).2.2.1 _ (cl J.symm) _ h
  rw [← mul_assoc, e, one_mul] at h1
  obtain ⟨t'', h2, h3⟩ := (traceCalculus_holds E).2.2.1 _ (cl J) _ h1
  rwa [(traceCalculus_holds E).1 _ _ _ h h2]
section
variable {G G' : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [LG G]
  [Group G'] [TopologicalSpace G'] [MeasurableSpace G'] [LG G']
theorem locallyConstantCompact_comp_equiv (e : G ≃ₜ* G') {f : G → ℂ} (h : IsLocallyConstantCompactSupport₂ f) : IsLocallyConstantCompactSupport₂ fun g => f (e.symm g) :=
  ⟨h.1.comp_continuous e.symm.continuous, h.2.comp_homeomorph e.symm.toHomeomorph⟩
theorem locallyConstantCompact_character_mul {U : Subgroup G} {c : G →* ℂ} {h : G → ℂ} (hU : IsCompactOpenSubgroup₄ U) (hc : ∀ u ∈ U, c u = 1) (hh : IsLocallyConstantCompactSupport₂ h) :
    IsLocallyConstantCompactSupport₂ fun a => c a * h a :=
  ⟨(SmoothConvolutionOperator.lc_of_right hU.1 fun k hk x => by rw [map_mul, hc k hk, mul_one]).mul hh.1, hh.2.mul_left⟩
theorem doubleCosetIndicator_one_eq_ite (U : Subgroup G) (x : G) : doubleCosetIndicator₄ U 1 x = if x ∈ U then 1 else 0 := by
  rw [SmoothConvolutionOperator.doubleCosetFun_one_eq_indicator, Set.indicator_apply]; rfl
theorem co_map (e : G ≃ₜ* G') {U : Subgroup G} (h : IsCompactOpenSubgroup₄ U) : IsCompactOpenSubgroup₄ (U.map (e : G →* G')) :=
  ⟨e.toHomeomorph.isOpenMap _ h.1, h.2.image e.continuous⟩
theorem char_mul_doubleCosetIndicator_map (e : G ≃ₜ* G') {U : Subgroup G} {c : G →* ℂ} (hc : ∀ u ∈ U, c u = 1) :
    (fun g => c (e.symm g) * doubleCosetIndicator₄ U 1 (e.symm g)) = doubleCosetIndicator₄ (U.map (e : G →* G')) 1 := funext fun g => by
  rw [doubleCosetIndicator_one_eq_ite, doubleCosetIndicator_one_eq_ite]
  by_cases h : e.symm g ∈ U
  · rw [if_pos h, if_pos ⟨_, h, e.apply_symm_apply g⟩, hc _ h, mul_one]
  · rw [if_neg h, if_neg, mul_zero]
    rintro ⟨a, ha, rfl⟩
    exact h ((e.symm_apply_apply a).symm ▸ ha)
theorem op_e (e : G ≃ₜ* G') (ν : Measure G) [IsTwoSidedHaarMeasure ν] (ν' : Measure G') [IsTwoSidedHaarMeasure ν'] {H : Type} [Group H] [TopologicalSpace H]
    (π : UnitaryContinuousRep H) (j : G' →* H) (hj : Continuous j) : ∃ r : ℂ, ∀ f, IsLocallyConstantCompactSupport₂ f →
    Op (π.comp j hj) ν' (fun g => f (e.symm g)) = r • Op (π.comp (j.comp (e : G →* G')) (hj.comp e.continuous)) ν f := by
  have : (ν'.map e.symm).IsHaarMeasure := e.symm.isHaarMeasure_map ν'
  have q := Measure.isMulLeftInvariant_eq_smul (ν'.map e.symm) ν
  refine ⟨(Measure.haarScalarFactor (ν'.map e.symm) ν : ℝ), fun f hf => ?_⟩
  ext v
  rw [ContinuousLinearMap.smul_apply, SimpleTraceFormulaKernel.Op_eq _ (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int hf), SimpleTraceFormulaKernel.Op_eq _ (SmoothConvolutionOperator.IsLocallyConstantCompactSupport.int (locallyConstantCompact_comp_equiv e hf))]
  have a := integral_map_equiv (μ := ν') e.symm.toHomeomorph.toMeasurableEquiv fun a => f a • π.ρ (j (e a)) v
  have b : ∫ a, f a • π.ρ (j (e a)) v ∂ν'.map e.symm = ∫ g, f (e.symm g) • π.ρ (j (e (e.symm g))) v ∂ν' := a
  simp only [ContinuousMulEquiv.apply_symm_apply] at b
  refine b.symm.trans ?_
  conv_lhs => rw [q]
  rw [integral_smul_nnreal_measure, Complex.coe_smul]
  rfl
end
theorem c_one {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K} {n : ℕ} (c : AutomorphicComparison.GLv (Fin n) v →* ℂ) (hc : Continuous c) :
    ∀ᶠ g in 𝓝 1, c g = 1 :=
  AutomorphicRepresentationsGL.Loc.char_open c.toHomUnits (Units.continuous_iff.2 ⟨hc, hc.comp continuous_inv⟩)
end NonSolubleDescent.TwistedOperatorSubspace
end
end
section
open scoped ENNReal Pointwise NNReal
open MeasureTheory Filter Function Set
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent.GeometricSideOrbits
open SimpleTraceFormula
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} [Countable Γ] {μ : Measure H} [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {D : Set H}
theorem act (θ : H ≃ₜ* H) (δ b x : H) : (θ (b * x))⁻¹ * δ * (b * x) = (θ x)⁻¹ * ((θ b)⁻¹ * δ * b) * x := by
  simp [mul_assoc]
def stab (Γ : Subgroup H) (θ : H ≃ₜ* H) (δ : H) : Subgroup H where
  carrier := {b | b ∈ Γ ∧ (θ b)⁻¹ * δ * b = δ}
  one_mem' := ⟨Γ.one_mem, by simp⟩
  mul_mem' := fun {a b} ha hb => ⟨Γ.mul_mem ha.1 hb.1, by rw [act, ha.2, hb.2]⟩
  inv_mem' := fun {a} ha => ⟨Γ.inv_mem ha.1, by
    simp only [map_inv, inv_inv]
    calc θ a * δ * a⁻¹ = θ a * ((θ a)⁻¹ * δ * a) * a⁻¹ := by rw [ha.2]
      _ = δ := by group⟩
theorem bound {θ : H ≃ₜ* H} {φ : H → ℂ} (hfin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite)
    (hθ : ∀ γ ∈ Γ, θ γ ∈ Γ) (cφ : Continuous φ) (sφ : HasCompactSupport φ)
    (hC : ∃ C, IsCompact C ∧ ∀ x, ∀ δ ∈ Γ, φ ((θ x)⁻¹ * δ * x) ≠ 0 → ∃ γ ∈ Γ, γ * x ∈ C) :
    ∃ B : ℝ≥0, ∀ x, ∑' δ : Γ, ‖φ ((θ x)⁻¹ * δ * x)‖ₑ ≤ B := by
  obtain ⟨C, cC, hC⟩ := hC
  obtain ⟨M, hM⟩ := sφ.exists_bound_of_continuous cφ
  have cQ : IsCompact ((θ '' C) * tsupport φ * C⁻¹) := ((cC.image (map_continuous θ)).mul sφ).mul cC.inv
  have W := hfin _ cQ
  refine ⟨(W.toFinset.card : ℝ≥0) * M.toNNReal, fun x => ?_⟩
  by_cases h0 : ∀ δ : Γ, φ ((θ x)⁻¹ * δ * x) = 0
  · simp [h0]
  push Not at h0
  obtain ⟨δ₁, h1⟩ := h0
  obtain ⟨γ, hγ, hx⟩ := hC x δ₁ δ₁.2 h1
  let e : Γ → H := fun δ => θ γ * δ * γ⁻¹
  have ei : Injective e := fun a b h => Subtype.ext (by simpa [e] using h)
  have eW : ∀ δ : Γ, φ ((θ x)⁻¹ * δ * x) ≠ 0 → e δ ∈ W.toFinset := fun δ h => by
    rw [Set.Finite.mem_toFinset]
    refine ⟨?_, Γ.mul_mem (Γ.mul_mem (hθ _ hγ) δ.2) (Γ.inv_mem hγ)⟩
    have key : e δ = θ (γ * x) * ((θ x)⁻¹ * δ * x) * (γ * x)⁻¹ := by simp [e, mul_assoc]
    rw [key]
    exact Set.mul_mem_mul (Set.mul_mem_mul ⟨_, hx, rfl⟩ (subset_tsupport _ h)) (Set.inv_mem_inv.2 hx)
  have sf : {δ : Γ | φ ((θ x)⁻¹ * δ * x) ≠ 0}.Finite :=
    Set.Finite.of_injOn (f := e) (t := (W.toFinset : Set H)) (fun δ h => eW δ h) ei.injOn W.toFinset.finite_toSet
  rw [tsum_eq_sum (s := sf.toFinset) (fun b hb => by simpa using hb)]
  calc ∑ δ ∈ sf.toFinset, ‖φ ((θ x)⁻¹ * δ * x)‖ₑ ≤ ∑ δ ∈ sf.toFinset, (M.toNNReal : ℝ≥0∞) :=
        Finset.sum_le_sum fun δ _ => by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hM _)
    _ = sf.toFinset.card * M.toNNReal := by simp
    _ ≤ W.toFinset.card * M.toNNReal := by
        gcongr
        exact Finset.card_le_card_of_injOn e (fun δ h => eW δ (by simpa using h)) ei.injOn
    _ = _ := by push_cast; rfl
theorem orbit_zero {θ : H ≃ₜ* H} {m : H →* ℂ} {φ : H → ℂ} (hD : IsFundamentalDomain Γ D μ)
    (cm : Continuous m) (lm : ∀ γ ∈ Γ, m γ = 1) (cφ : Continuous φ) {δ t : H}
    (ht : (θ t)⁻¹ * δ * t = δ) (hmt : m t ≠ 1) (hc : ∀ b ∈ Γ, (θ b)⁻¹ * δ * b = δ → Commute t b)
    (A : Set Γ) (hA : ∀ γ : A, ∃ b ∈ Γ, (γ.1 : H) = (θ b)⁻¹ * δ * b)
    (hA' : ∀ b ∈ Γ, ∃ γ : A, (γ.1 : H) = (θ b)⁻¹ * δ * b)
    (hf : ∑' γ : A, ∫⁻ x in D, ‖m x * φ ((θ x)⁻¹ * γ.1 * x)‖ₑ ∂μ ≠ ⊤) :
    ∑' γ : A, ∫ x in D, m x * φ ((θ x)⁻¹ * γ.1 * x) ∂μ = 0 := by
  choose r hr er using hA
  let R : A → Γ := fun γ => ⟨r γ, hr γ⟩
  let f : H → ℂ := fun x => m x * φ ((θ x)⁻¹ * δ * x)
  have cf : Continuous f :=
    cm.mul (cφ.comp (((map_continuous θ).inv.mul continuous_const).mul continuous_id))
  let S := stab Γ θ δ
  have : Countable S := (Subgroup.inclusion_injective (fun b hb => hb.1 : S ≤ Γ)).countable
  have ef : ∀ (γ : A) x, m x * φ ((θ x)⁻¹ * γ.1 * x) = f (R γ • x) := fun γ x => by
    show _ = m (r γ * x) * φ ((θ (r γ * x))⁻¹ * δ * (r γ * x))
    rw [act, ← er, map_mul, lm _ (hr γ), one_mul]
  have up : ∀ s ∈ S, ∀ x, f (s * x) = f x := fun s hs x => by
    show m (s * x) * φ ((θ (s * x))⁻¹ * δ * (s * x)) = _
    rw [act, hs.2, map_mul, lm _ hs.1, one_mul]
  have tf : ∀ x, f (t * x) = m t * f x := fun x => by
    show m (t * x) * φ ((θ (t * x))⁻¹ * δ * (t * x)) = m t * (m x * φ ((θ x)⁻¹ * δ * x))
    rw [act, ht, map_mul, mul_assoc]
  have dec : ∀ g : Γ, ∃ γ : A, (g : H) * (r γ)⁻¹ ∈ S := fun g => by
    obtain ⟨γ, e⟩ := hA' g g.2
    refine ⟨γ, Γ.mul_mem g.2 (Γ.inv_mem (hr γ)), ?_⟩
    rw [act, ← e, er γ]
    simp only [map_inv]; group
  have uniq : ∀ γ γ' : A, ∀ s ∈ S, s * r γ = r γ' → γ = γ' := fun γ γ' s hs h => by
    have : (γ.1 : H) = γ'.1 := by rw [er γ, er γ', ← h, act, hs.2]
    exact Subtype.ext (Subtype.ext this)
  let T : A → Set H := fun γ => R γ • D
  have nT : ∀ γ, NullMeasurableSet (T γ) μ := fun γ => hD.nullMeasurableSet_smul _
  have dT : Pairwise (AEDisjoint μ on T) := fun γ γ' h =>
    hD.aedisjoint (show R γ ≠ R γ' from fun e => h (uniq γ γ' 1 S.one_mem (by
      simpa [R] using congrArg Subtype.val e)))
  have eS : ∀ u : S, u • (⋃ γ, T γ) = ⋃ γ, ((⟨u.1, u.2.1⟩ * R γ : Γ) • D) := fun u => by
    rw [Set.smul_set_iUnion]
    refine iUnion_congr fun γ => ?_
    rw [mul_smul]; rfl
  have FD : IsFundamentalDomain S (⋃ γ, T γ) μ :=
    { nullMeasurableSet := NullMeasurableSet.iUnion nT
      ae_covers := by
        filter_upwards [hD.ae_covers] with x hx
        obtain ⟨g, hg⟩ := hx
        obtain ⟨γ, hγ⟩ := dec g⁻¹
        refine ⟨(⟨_, hγ⟩ : S)⁻¹, mem_iUnion.2 ⟨γ, ?_⟩⟩
        rw [Set.mem_smul_set_iff_inv_smul_mem]
        convert hg using 1
        show (r γ)⁻¹ * ((((g⁻¹ : Γ) : H) * (r γ)⁻¹)⁻¹ * x) = (g : H) * x
        simp [mul_assoc]
      aedisjoint := fun s s' h => by
        show AEDisjoint μ (s • ⋃ γ, T γ) (s' • ⋃ γ, T γ)
        rw [eS, eS]
        refine AEDisjoint.iUnion_left_iff.2 fun γ => AEDisjoint.iUnion_right_iff.2 fun γ' => hD.aedisjoint
          (show (⟨s.1, s.2.1⟩ * R γ : Γ) ≠ ⟨s'.1, s'.2.1⟩ * R γ' from fun e => h ?_)
        have e' : s.1 * r γ = s'.1 * r γ' := congrArg Subtype.val e
        obtain rfl : γ = γ' := uniq γ γ' (s'.1⁻¹ * s.1) (S.mul_mem (S.inv_mem s'.2) s.2) (by
          rw [mul_assoc, e', inv_mul_cancel_left])
        exact Subtype.ext (mul_right_cancel e') }
  have iT : ∀ γ, ∫ x in T γ, f x ∂μ = ∫ x in D, f (R γ • x) ∂μ := fun γ =>
    (measurePreserving_smul (R γ) μ).setIntegral_image_emb (measurableEmbedding_const_smul _) f D
  have lT : ∀ γ, ∫⁻ x in T γ, ‖f x‖ₑ ∂μ = ∫⁻ x in D, ‖f (R γ • x)‖ₑ ∂μ := fun γ =>
    ((measurePreserving_smul (R γ) μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _)
      (fun y => ‖f y‖ₑ) D).symm
  have Int : IntegrableOn f (⋃ γ, T γ) μ := ⟨cf.aestronglyMeasurable, by
    refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
    simp only [lT, ← ef]
    exact hf.lt_top⟩
  have hs := hasSum_integral_iUnion_ae nT dT Int
  simp only [iT, ← ef] at hs
  rw [hs.tsum_eq]
  let e : H ≃ H := ⟨(t * ·), (t⁻¹ * ·), fun x => by simp, fun x => by simp⟩
  have FD' : IsFundamentalDomain S (e '' ⋃ γ, T γ) μ :=
    FD.image_of_equiv e (measurePreserving_mul_left μ t⁻¹).quasiMeasurePreserving (Equiv.refl S)
      fun s x => by
        show t * (s.1 * x) = s.1 * (t * x)
        rw [← mul_assoc, (hc _ s.2.1 s.2.2).eq, mul_assoc]
  have h1 := FD.setIntegral_eq FD' (f := f) fun s x => up s s.2 x
  have i2 : ∫ x in e '' ⋃ γ, T γ, f x ∂μ = ∫ x in ⋃ γ, T γ, f (t * x) ∂μ :=
    (measurePreserving_mul_left μ t).setIntegral_image_emb
      (show MeasurableEmbedding (fun x => t * x) from (MeasurableEquiv.mulLeft t).measurableEmbedding) f _
  simp only [tf] at i2
  rw [integral_const_mul] at i2
  rw [i2] at h1
  have h2 : (1 - m t) * ∫ x in ⋃ γ, T γ, f x ∂μ = 0 := by rw [sub_mul, one_mul, ← h1, sub_self]
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hmt.symm)
theorem integral_multiplier_mul_kernel_eq_zero {θ : H ≃ₜ* H} {m : H →* ℂ} {φ : H → ℂ} (hD : IsFundamentalDomain Γ D μ) (hv : μ D < ⊤)
    (hfin : ∀ Q : Set H, IsCompact Q → (Q ∩ Γ).Finite) (hθ : ∀ γ ∈ Γ, θ γ ∈ Γ) (hm : IsAutomorphicMultiplier Γ ∅ m)
    (cφ : Continuous φ) (sφ : HasCompactSupport φ)
    (hC : ∃ C, IsCompact C ∧ ∀ x, ∀ δ ∈ Γ, φ ((θ x)⁻¹ * δ * x) ≠ 0 → ∃ γ ∈ Γ, γ * x ∈ C)
    (hT : ∀ δ ∈ Γ, (∃ x, φ ((θ x)⁻¹ * δ * x) ≠ 0) → ∃ t, (θ t)⁻¹ * δ * t = δ ∧ m t ≠ 1 ∧
      ∀ b ∈ Γ, (θ b)⁻¹ * δ * b = δ → Commute t b) :
    ∫ x in D, m x * AutomorphicKernel Γ φ (θ x) x ∂μ = 0 := by
  obtain ⟨B, hB⟩ := bound hfin hθ cφ sφ hC
  let F : Γ → H → ℂ := fun δ x => m x * φ ((θ x)⁻¹ * δ * x)
  have mF : ∀ δ, Measurable (F δ) := fun δ => (hm.cont.mul
    (cφ.comp (((map_continuous θ).inv.mul continuous_const).mul continuous_id))).measurable
  have nF : ∀ δ x, ‖F δ x‖ₑ = ‖φ ((θ x)⁻¹ * δ * x)‖ₑ := fun δ x => by
    rw [enorm_mul, ← ofReal_norm (m x), hm.nm, ENNReal.ofReal_one, one_mul]
  have fin : ∑' δ, ∫⁻ x in D, ‖F δ x‖ₑ ∂μ ≠ ⊤ := by
    rw [← lintegral_tsum (fun δ => (mF δ).enorm.aemeasurable)]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hv.ne)
      (b := (B : ℝ≥0∞) * μ D) ?_
    calc _ ≤ ∫⁻ x in D, (B : ℝ≥0∞) ∂μ := lintegral_mono fun x => by simp only [nF]; exact hB x
      _ = _ := by simp
  have hs := BruhatQuotientIntegral.hasSum_int (μ := μ.restrict D) (F := F) mF fin
  have e : ∫ x in D, m x * AutomorphicKernel Γ φ (θ x) x ∂μ = ∫ y in D, ∑' δ, F δ y ∂μ := by
    simp only [AutomorphicKernel, F, tsum_mul_left]
  rw [e]
  let g : Γ → Set Γ := fun δ => {γ | ∃ b ∈ Γ, (γ : H) = (θ b)⁻¹ * δ * b}
  have z : ∀ c, ∑' b : g ⁻¹' {c}, ∫ y in D, F b y ∂μ = 0 := fun c => by
    by_cases hne : ∃ δ : g ⁻¹' {c}, ∃ x, φ ((θ x)⁻¹ * δ.1 * x) ≠ 0
    · obtain ⟨δ, x, hx⟩ := hne
      obtain ⟨t, ht, hmt, hcom⟩ := hT δ.1 δ.1.2 ⟨x, hx⟩
      refine orbit_zero hD hm.cont hm.lat cφ ht hmt hcom (g ⁻¹' {c}) (fun γ => ?_) (fun b hb => ?_)
        (ne_top_of_le_ne_top fin (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective
          fun b : Γ => ∫⁻ x in D, ‖F b x‖ₑ ∂μ))
      · have h : γ.1 ∈ g δ.1 := by
          rw [(show g δ.1 = c from δ.2).trans (show g γ.1 = c from γ.2).symm]
          exact ⟨1, Γ.one_mem, by simp⟩
        exact h
      · let γ₀ : Γ := ⟨(θ b)⁻¹ * δ.1 * b, Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (hθ _ hb)) δ.1.2) hb⟩
        refine ⟨⟨γ₀, ?_⟩, rfl⟩
        show g γ₀ = c
        rw [← show g δ.1 = c from δ.2]
        ext a
        constructor
        · rintro ⟨u, hu, e⟩
          exact ⟨b * u, Γ.mul_mem hb hu, by rw [e, act]⟩
        · rintro ⟨u, hu, e⟩
          refine ⟨b⁻¹ * u, Γ.mul_mem (Γ.inv_mem hb) hu, ?_⟩
          rw [e]
          show _ = (θ (b⁻¹ * u))⁻¹ * ((θ b)⁻¹ * δ.1 * b) * (b⁻¹ * u)
          simp only [map_mul, map_inv]; group
    · push Not at hne
      have : ∀ b : g ⁻¹' {c}, ∫ y in D, F b y ∂μ = 0 := fun b => by simp [F, hne b]
      simp only [this, tsum_zero]
  have h := hs.tsum_fiberwise g
  simp only [z] at h
  exact h.unique hasSum_zero
end NonSolubleDescent.GeometricSideOrbits
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace EmbeddingConjugation₂
open AutomorphicRepresentationsGL
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
def complexEmbeddingIdeleHom (φ : L →+* ℂ) : ℂˣ →* IdeleGroup₃ L := MonoidHom.mk' (iE φ) fun a b => idele_ext_embeddingComponent (fun τ => by
  rw [embeddingComponent_mul, embeddingComponent_iE, embeddingComponent_iE, embeddingComponent_iE]; split_ifs <;> simp [mul_mul_mul_comm]) (by simp [iE_snd_eq_one])
theorem continuous_embeddingIdele (φ : L →+* ℂ) : Continuous (iE φ) := continuous_idele_of_embeddingComponent (fun τ => by
  have : Continuous uC := Continuous.units_map _ Complex.continuous_conj
  simp only [embeddingComponent_iE]
  split_ifs <;> fun_prop) (by simp only [iE_snd_eq_one]; exact continuous_const)
theorem embeddingIdele_conj (φ : L →+* ℂ) (z) : iE (conjugation₂ φ) z = iE φ (uC z) := idele_ext_embeddingComponent (fun τ => by
  rw [embeddingComponent_iE, embeddingComponent_iE, embeddingConj_embeddingConj, uC_involutive, mul_comm]) (by simp [iE_snd_eq_one])
theorem conjIdele_embeddingIdele (σ : L ≃+* L) (φ : L →+* ℂ) (z) : cjI σ (iE φ z) = iE (φ.comp σ.symm.toRingHom) z := by
  have a : ∀ τ ψ : L →+* ℂ, τ.comp σ.toRingHom = ψ ↔ τ = ψ.comp σ.symm.toRingHom := fun τ ψ =>
    ⟨fun h => by rw [← h]; ext; simp, fun h => by rw [h]; ext; simp⟩
  refine idele_ext_embeddingComponent (fun τ => ?_) ?_
  · rw [LocalCoefficients.BaseChangeRankOne.ecp_cjI_eq_ecp_comp, embeddingComponent_iE, embeddingComponent_iE]; simp only [a]; rfl
  · show Units.map _ (iE φ z).2 = _
    rw [iE_snd_eq_one, iE_snd_eq_one, map_one]
theorem embeddingComponent_prod {I : Type} (s : Finset I) (f : I → IdeleGroup₃ L) (τ) : embeddingComponent (∏ i ∈ s, f i) τ = ∏ i ∈ s, embeddingComponent (f i) τ :=
  map_prod (MonoidHom.mk' (fun x : IdeleGroup₃ L => embeddingComponent x τ) fun x y => embeddingComponent_mul x y τ) f s
theorem prod_embeddingIdele_embeddingComponent (x : IdeleGroup₃ L) : ∏ φ, iE φ (embeddingComponent x φ) = (x.1, 1) * (x.1, 1) := by
  refine idele_ext_embeddingComponent (fun τ => ?_) (by simp [Prod.snd_prod, iE_snd_eq_one])
  have a : ∀ φ : L →+* ℂ, τ = conjugation₂ φ ↔ conjugation₂ τ = φ := fun φ =>
    ⟨fun h => by rw [h, embeddingConj_embeddingConj], fun h => by rw [← h, embeddingConj_embeddingConj]⟩
  rw [embeddingComponent_prod, embeddingComponent_mul, ← LocalCoefficients.BaseChangeRankOne.ecp_eq_ecp_fst_one]
  simp only [embeddingComponent_iE, Finset.prod_mul_distrib, a, Finset.prod_ite_eq, Finset.mem_univ, if_true, embeddingComponent_conj, uC_involutive]
def sq : ℝˣ →* ℂˣ := MonoidHom.mk' (fun y => Units.mk0 ((√|(y : ℝ)| : ℝ) : ℂ) (by simp [Real.sqrt_eq_zero'])) fun a b =>
  Units.ext (by simp [abs_mul])
theorem sq_cont : Continuous sq := Units.isEmbedding_val₀.continuous_iff.2
  (show Continuous fun y : ℝˣ => ((√|(y : ℝ)| : ℝ) : ℂ) by fun_prop)
theorem map_sqrt_normSq_eq_of_invariant (g : ℂˣ →* ℂˣ) (h : ∀ z, g (uC z) = g z) (z : ℂˣ) : g (sq (Units.map Complex.normSq.toMonoidHom z)) = g z := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (z : ℂ)
  let t : ℂˣ := Units.mk0 s fun e => z.ne_zero (by simp [hs, e])
  have e : z = t * t := Units.ext hs
  have : sq (Units.map Complex.normSq.toMonoidHom z) = t * uC t := Units.ext (by
    show ((√|Complex.normSq z| : ℝ) : ℂ) = s * starRingEnd ℂ s
    rw [Complex.mul_conj, hs, map_mul, abs_mul_self, Real.sqrt_mul_self (Complex.normSq_nonneg _)])
  rw [this, e, map_mul, map_mul, h]
def cc (g : (K →+* ℂ) → ℂˣ →* ℂˣ) : IdeleGroup₃ K →* ℂˣ := MonoidHom.mk'
  (fun x => (∏ w : RP K, g w.1.embedding (sq (x.1.1 w))) * ∏ w : CP K, g w.1.embedding (x.1.2 w)) fun x y => by
    simp [Finset.prod_mul_distrib, mul_mul_mul_comm]
theorem cc_val (g : (K →+* ℂ) → ℂˣ →* ℂˣ) (x) : cc g x =
    (∏ w : RP K, g w.1.embedding (sq (x.1.1 w))) * ∏ w : CP K, g w.1.embedding (x.1.2 w) := rfl
theorem archimedeanChar_realPlace (g : (K →+* ℂ) → ℂˣ →* ℂˣ) (w y) : cc g (iR w y) = g w.1.embedding (sq y) := by
  rw [cc_val, Finset.prod_eq_single w (fun v _ e => by simp [iR, e]) (by simp)]; simp [iR]
theorem archimedeanChar_complexPlace (g : (K →+* ℂ) → ℂˣ →* ℂˣ) (w y) : cc g (iC w y) = g w.1.embedding y := by
  rw [cc_val, Finset.prod_eq_single w (fun v _ e => by simp [iC, e]) (by simp)]; simp [iC]
theorem archimedeanChar_embeddingIdele (g : (K →+* ℂ) → ℂˣ →* ℂˣ) (h : ∀ τ z, g (conjugation₂ τ) z = g τ (uC z)) (τ z) : cc g (iE τ z) = g τ z := by
  rcases emb_tri τ with ⟨w, rfl⟩ | ⟨w, rfl⟩ | ⟨w, rfl⟩
  · rw [iE, embeddingCases_real, archimedeanChar_realPlace, map_sqrt_normSq_eq_of_invariant _ fun z => by rw [← h, embeddingConj_real]]
  · rw [iE, embeddingCases_complex, archimedeanChar_complexPlace]
  · rw [iE, embeddingCases_conj, archimedeanChar_complexPlace, h]
theorem exists_heckeChar_pow_eq_one_on_integral_units (ω : Hecke L) : ∃ m : ℕ, 0 < m ∧ ∀ y ∈ IntegralFiniteAdeleUnits L, ω.χ (1, y) ^ m = 1 := by
  have c : Continuous fun y : IntegralFiniteAdeleUnits L => (ω.χ (1, y.1) : ℂ) := Units.continuous_val.comp (ω.cont.comp (by fun_prop))
  have : CompactSpace (IntegralFiniteAdeleUnits L) := isCompact_iff_compactSpace.1 isCompact_UO
  have td : TotallyDisconnectedSpace (FiniteAdeles₄ L) := ⟨fun s _ hs a ha b hb => ext_ev fun v =>
    (hs.image _ (ev_cont v).continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩⟩
  have : TotallyDisconnectedSpace (FiniteAdeles₄ L)ˣ := ⟨fun s _ hs a ha b hb => Units.ext
    ((hs.image _ Units.continuous_val.continuousOn).subsingleton ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)⟩
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := IntegralFiniteAdeleUnits L) (U := {y | ‖(ω.χ (1, y.1) : ℂ) - 1‖ < 1})
    (isOpen_lt (c.sub continuous_const).norm continuous_const) (by simp [show ((1, 1) : IdeleGroup₃ L) = 1 from rfl])
  have p : ∀ (y : IntegralFiniteAdeleUnits L) k, ω.χ (1, (y ^ k).1) = ω.χ (1, y.1) ^ k := fun y k => by
    rw [SubmonoidClass.coe_pow, show ((1, y.1 ^ k) : IdeleGroup₃ L) = (1, y.1) ^ k by simp, map_pow]
  have k1 : ∀ y ∈ U, ω.χ (1, y.1) = 1 := fun y hy => Units.ext (AdelicSymplecticBasics.no_small (ω.unit (by
      simp [abI, mem_integralFiniteAdeleUnits_iff.1 y.2])) fun k => by
    have := hU (pow_mem hy k)
    rwa [Set.mem_ofPred_eq, p, Units.val_pow_eq_pow_val] at this)
  have := U.toSubgroup.quotient_finite_of_isOpen U.isOpen
  exact ⟨U.toSubgroup.index, Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite, fun y hy =>
    (p ⟨y, hy⟩ _).symm.trans (k1 _ (U.toSubgroup.pow_index_mem _))⟩
theorem principal_unit_mem_integral_units (u : (𝓞 L)ˣ) : (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles L u).2 ∈ IntegralFiniteAdeleUnits L :=
  ⟨fun v => (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).2 (v.valuation_le_one u.val), fun v => (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).2 (v.valuation_le_one (u⁻¹).val)⟩
variable [Algebra K L]
theorem ideleNorm_fst (x : IdeleGroup₃ L) : (nmI K x).1 = (nmI K ((x.1, 1) : IdeleGroup₃ L)).1 := by
  have : ((nmI K x).1, (1 : (FiniteAdeles₄ K)ˣ)) = ((nmI K ((x.1, 1) : IdeleGroup₃ L)).1, (1 : (FiniteAdeles₄ K)ˣ)) := idele_ext_embeddingComponent (fun τ => by
    rw [← LocalCoefficients.BaseChangeRankOne.ecp_eq_ecp_fst_one, ← LocalCoefficients.BaseChangeRankOne.ecp_eq_ecp_fst_one, embeddingComponent_nmI, embeddingComponent_nmI]
    simp only [← LocalCoefficients.BaseChangeRankOne.ecp_eq_ecp_fst_one]) rfl
  exact (Prod.mk.inj this).1
theorem main [IsGalois K L] (χ : Hecke L) (hu : ∀ x, ‖(χ.χ x : ℂ)‖ = 1)
    (hi : ∀ (σ : L ≃ₐ[K] L) x, χ.χ (cjI σ.toRingEquiv x) = χ.χ x) :
    ∃ z : Hecke K, (∀ x, ‖(z.χ x : ℂ)‖ = 1) ∧ IsOfFinOrder (χ.χ * (z.nm L).χ) := by
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  let g : (K →+* ℂ) → ℂˣ →* ℂˣ := fun τ => χ.χ.comp (complexEmbeddingIdeleHom (ComplexEmbedding.lift L τ))
  have hg : ∀ (φ : L →+* ℂ) z, g (φ.comp (algebraMap K L)) z = χ.χ (iE φ z) := fun φ z => by
    obtain ⟨σ, e⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := K) _ φ
      (ComplexEmbedding.lift_comp_algebraMap L (φ.comp (algebraMap K L)))
    refine (hi σ _).symm.trans (congrArg χ.χ ((conjIdele_embeddingIdele _ _ z).trans ?_))
    exact congrArg (iE · z) e
  have gc : ∀ τ z, g (conjugation₂ τ) z = g τ (uC z) := fun τ z => by
    rw [← ComplexEmbedding.lift_comp_algebraMap L τ, hg, ← embeddingIdele_conj, ← hg]; rfl
  have g1 : ∀ τ, Continuous (g τ) := fun τ => χ.cont.comp (continuous_embeddingIdele _)
  have c1 : Continuous (cc g) := (continuous_finsetProd _ fun w _ => (g1 _).comp (sq_cont.comp (by fun_prop))).mul
    (continuous_finsetProd _ fun w _ => (g1 _).comp (by fun_prop))
  have g2 : ∀ τ z, ‖(g τ z : ℂ)‖ = 1 := fun τ z => hu _
  have c2 : ∀ x, ‖(cc g x : ℂ)‖ = 1 := fun x => by simp [cc_val, g2]
  have c3 : ∀ x : IdeleGroup₃ L, cc g (nmI K x) ^ 2 = χ.χ (x.1, 1) ^ 2 := fun x => by
    have e : cc g (nmI K x) = cc g (nmI K ((x.1, 1) : IdeleGroup₃ L)) := by rw [cc_val, cc_val, ideleNorm_fst]
    rw [e, pow_two, pow_two, ← map_mul, ← map_mul, ← map_mul, ← prod_embeddingIdele_embeddingComponent, map_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl fun φ _ => by rw [relativeIdeleNorm_embeddingInclusion, archimedeanChar_embeddingIdele g gc, hg]
  obtain ⟨m, m0, hm⟩ := exists_heckeChar_pow_eq_one_on_integral_units χ
  obtain ⟨z, z1, z2⟩ := ArchimedeanWhittakerTheory.HeckeCharacterDensity.hecke_of (cc g)⁻¹ c1.inv (fun x => by simp [c2])
    (n := Module.finrank K L * 2 * m) (Nat.mul_pos (Nat.mul_pos Module.finrank_pos two_pos) m0) fun u => by
      let u' : (𝓞 L)ˣ := Units.map (algebraMap (𝓞 K) (𝓞 L)).toMonoidHom u
      have e : nmI K (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles L u') = RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles K u ^ Module.finrank K L := by
        rw [← map_pow]
        exact (relativeIdeleNorm_principal _).trans (congrArg (principalIdele₂ K) (Units.ext ((Algebra.norm_algebraMap (u.val : K)).trans (by simp))))
      have t : χ.χ ((RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles L u').1, 1) * χ.χ (1, (RankinSelbergTheory.HeckeCharacterWeights₂.integerUnitsToIdeles L u').2) = 1 := by
        rw [← map_mul, Prod.mk_mul_mk, mul_one, one_mul]; exact χ.triv _
      rw [MonoidHom.inv_apply, inv_pow, inv_eq_one, pow_mul, pow_mul, ← map_pow (cc g) _ (Module.finrank K L), ← e, c3,
        eq_inv_of_mul_eq_one_left t, ← pow_mul, mul_comm, pow_mul, inv_pow, hm _ (principal_unit_mem_integral_units _)]
      simp
  refine ⟨z, z1, ?_⟩
  obtain ⟨n, n0, hn⟩ := fin_order ((χ.hmul (z.nm L)).hmul (χ.hmul (z.nm L))) fun a => by
    have e : nmI K ((a, 1) : IdeleGroup₃ L) = ((nmI K ((a, 1) : IdeleGroup₃ L)).1, 1) := Prod.ext rfl (by rw [relativeIdeleNorm_finite]; exact map_one _)
    have f : z.χ (nmI K ((a, 1) : IdeleGroup₃ L)) = (cc g (nmI K ((a, 1) : IdeleGroup₃ L)))⁻¹ := by rw [e, z2]; rfl
    show χ.χ (a, 1) * z.χ (nmI K ((a, 1) : IdeleGroup₃ L)) * (χ.χ (a, 1) * z.χ (nmI K ((a, 1) : IdeleGroup₃ L))) = 1
    rw [← pow_two, mul_pow, f, inv_pow, c3, mul_inv_cancel]
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨2 * n, by omega, MonoidHom.ext fun x => by
    rw [MonoidHom.pow_apply, pow_mul, pow_two]; exact hn x⟩
end EmbeddingConjugation₂
open AutomorphicRepresentationsGL in
theorem invariantCharNormTimesFiniteOrder_holds : InvariantCharNormTimesFiniteOrder := fun F F' _ _ h χ hG hu hi => by
  let _ := (AutomorphicRepresentationsGL.incl h).toAlgebra
  obtain ⟨ga, r, rs, rv, -⟩ := ClassFieldsTheory.I.gal_res hG
  have : IsGalois F F' := ga
  refine EmbeddingConjugation₂.main χ hu fun σ x => ?_
  obtain ⟨s, rfl⟩ := rs σ
  rw [ideleConj_eq_det]
  exact hi s _ s.2 (rv s) x
end NonSolubleDescent
end
end
