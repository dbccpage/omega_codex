import Gln.ForMathlib.Polynomial.Divisibility.Resultant
import Gln.GaussianModel.AbcAndZeta.WittVanishing.JetElimination.Eliminant
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open MvPolynomial Valuation Real
open scoped NNReal

namespace WittJet

section Descent

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {dep : ι → ℕ}
  {F Q : JetRing K dep} {S : Set (WittIndex dep)} {y : WittIndex dep}

variable (dep) in
abbrev firstCoords : Set (WittIndex dep) := {v | (v.2 : ℕ) = 0}

theorem isLowerSet_firstCoords : IsLowerSet (firstCoords dep) := by
  rintro _ _ ⟨l, i, j, hij⟩ (hj : (j : ℕ) = 0)
  show (i : ℕ) = 0
  omega

section Killed

variable {c d : ℝ} (hF : F ∈ (weightValuation p K dep).ball K c)
  (killed : ∀ I ≠ 0, monomialWeight p I < d → hasseDeriv p K I F = 0) (y : ι → WittVector p K)
include hF killed

theorem translate_sub_mem_ball_weightValuation :
    translate dep y F - F ∈ (weightValuation p K dep).ball K (c - d) := by
  classical
  let v := weightValuation p K dep
  let E := taylor p K dep F - C F
  have coeff_mem (I) : E.coeff I ∈ v.ball K (c - d) := by
    obtain rfl | ne := eq_or_ne 0 I
    · simp [E, ← hasseDeriv_eq_coeff_taylor]
    have coeff_eq : E.coeff I = hasseDeriv p K I F := by
      simp [E, ← hasseDeriv_eq_coeff_taylor, coeff_C, ne]
    rw [coeff_eq]
    obtain low | high := lt_or_ge (monomialWeight p I : ℝ) d
    · simp [killed I ne.symm low]
    · exact ball_mono (by linarith) (hasseDeriv_mem_ball_weightValuation hF I)
  have const (l) : v.WittSizeLE K (dep l) (-0) ((y l).map C) := by simpa using .const (y l)
  have value : eval _ dep (fun l ↦ (y l).map C) E ∈ v.ball K (c - d) :=
    eval_mem_ball_of_mem_ball_polydiscNorm (v := v) (fun _ ↦ le_rfl) const
      (mem_ball_polydiscNorm_const.2 (by simpa using coeff_mem))
  simp only [E, taylor, _root_.map_sub, eval_translate_eq_eval_add] at value
  simpa [translate_eq_eval, Pi.add_def, add_comm] using value

theorem translate_nsmul_eq_self_of_lt [CharP K p] (lt : c < p * d) :
    translate dep (p • y) F = F := by
  let τ : Module.End K (JetRing K dep) := (translate dep y).toLinearMap
  have lowers (k : ℕ) : ((τ - 1) ^ k) F ∈ (weightValuation p K dep).ball K (c - k * d) := by
    clear lt
    induction k generalizing F c with
    | zero => simpa using hF
    | succ k ih =>
      have killed' (I) (hI : I ≠ 0) (light : monomialWeight p I < d) :
          hasseDeriv p K I ((τ - 1) F) = 0 := by
        simp [τ, ← translate_hasseDeriv, killed I hI light]
      exact ball_mono (le_of_eq (by push_cast; ring))
        (ih (translate_sub_mem_ball_weightValuation hF killed y) killed')
  have zero : ((τ - 1) ^ p) F = 0 :=
    by_contra fun ne ↦ by linarith [nonneg_of_mem_ball_weightValuation ne (lowers p)]
  have pow_eq (k : ℕ) : (τ ^ k) F = translate dep (k • y) F := by
    induction k with
    | zero => simp
    | succ k ih => simp [τ, pow_succ', ih, translate_translate, add_comm, add_mul]
  have := charP_of_injective_algebraMap (algebraMap K (Module.End K (JetRing K dep))).injective p
  rw [sub_pow_char_of_commute _ (Commute.one_right τ), one_pow] at zero
  exact pow_eq p ▸ eq_of_sub_eq_zero zero

end Killed

variable [CharP K p] [PerfectField K] [Infinite K]

theorem mem_supported_of_translate_nsmul_eq
    (invariant : ∀ y : ι → WittVector p K, translate dep (p • y) F = F) :
    F ∈ supported K (firstCoords dep) := by
  have eq : aeval (fun v ↦ if (v.2 : ℕ) = 0 then X v else 0) F = F := by
    refine eval_injective (p := p) (funext fun x ↦ ?_)
    have dvd (l) : (p : WittVector p K) ∣ x l - WittVector.teichmuller p ((x l).coeff 0) := by
      rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        ← WittVector.constantCoeff_apply, _root_.map_sub]
      simp
    choose y hy using dvd
    calc eval K dep x (aeval _ F) = eval K dep (fun l ↦ .teichmuller p ((x l).coeff 0)) F := by
          rw [comp_aeval_apply]
          refine congrArg (aeval · F) (funext fun ⟨l, j, hj⟩ ↦ ?_)
          cases j <;> simp [WittVector.teichmuller_coeff_pos]
      _ = eval K dep x F := by
          rw [← invariant y, eval_translate_eq_eval_add, invariant]
          simp [Pi.add_def, ← hy]
  rw [← eq]
  exact eval₂_mem (fun _ _ ↦ algebraMap_mem _ _) fun v ↦ by split_ifs <;> simp [*]

omit [CharP K p] [PerfectField K] [Infinite K] in
theorem hasseDeriv_eq_zero_of_dvd {I} (hI : I ≠ 0) (dvd : F ∣ hasseDeriv p K I F) :
    hasseDeriv p K I F = 0 := by
  obtain ⟨H, eq⟩ := dvd
  by_contra ne
  obtain ⟨hF, hH⟩ := mul_ne_zero_iff.1 (eq.symm.trans_ne ne)
  let v := weightValuation p K dep
  have lighter : F * H ∈ v.ball K (log (v F) - monomialWeight p I) :=
    eq ▸ hasseDeriv_mem_ball_weightValuation (mem_ball_log F) I
  have light : H ∈ v.ball K (-monomialWeight p I) := by
    simpa [v] using mem_ball_sub_log_of_mul_mem (weightValuation_ne_zero hF) lighter
  exact (nonneg_of_mem_ball_weightValuation hH light).not_gt (by simp [monomialWeight_pos hI])

theorem exists_not_dvd_hasseDeriv {w η : ℝ} (notMem : F ∉ supported K (firstCoords dep))
    (weight_le : F ∈ (weightValuation p K dep).ball K w) (lt : w < p * η) :
    ∃ I, monomialWeight p I < η ∧ ¬F ∣ hasseDeriv p K I F := by
  by_contra! dvd
  have killed (I) (hI : I ≠ 0) (light : monomialWeight p I < η) : hasseDeriv p K I F = 0 :=
    hasseDeriv_eq_zero_of_dvd hI (dvd I light)
  exact notMem (mem_supported_of_translate_nsmul_eq fun y ↦
    translate_nsmul_eq_self_of_lt weight_le killed y lt)

section Order

variable {A : Type} [CommRing A] [IsDomain A] [Algebra K A] [DecidablePred fun a : A ↦ a = 0]
  {x : ι → WittVector p A} {w η : ℝ}

omit [CharP K p] [PerfectField K] [Infinite K] in
theorem mem_ball_wittDiscNorm_one : F ∈ (wittDiscNorm 1 x 1).ball K (-η) ↔
    ∀ I, monomialWeight p I < η → eval K dep x (hasseDeriv p K I F) = 0 := by
  refine (mem_ball_wittDiscNorm_const_iff_hasseDeriv (ρ := 1)).trans (forall_congr' fun I ↦ ?_)
  rw [mem_ball_one, not_imp_comm]
  simp

omit [CharP K p] [PerfectField K] [Infinite K] in
theorem wittDiscNorm_one_ne_zero (hF : F ≠ 0) : wittDiscNorm 1 x 1 F ≠ 0 := fun zero ↦ by
  obtain ⟨I, mem, heaviest⟩ := F.support.exists_max_image (monomialWeight p) (support_nonempty.2 hF)
  have vanishes : eval K dep x (hasseDeriv p K I F) = 0 :=
    mem_ball_wittDiscNorm_one.1 (mem_ball_of_map_eq_zero zero) I (lt_add_one _)
  rw [hasseDeriv_eq_C_of_le_monomialWeight (mem_weightLE.2 heaviest) le_rfl] at vanishes
  exact mem_support_iff.1 mem (by simpa using vanishes)

theorem mul_order_le_weight (misses : ∀ G ∈ supported K S, eval K dep x G = 0 → G = 0)
    (first : firstCoords dep ⊆ S) (hS : IsLowerSet (insert y S)) (hF : F ≠ 0)
    (hFS : F ∈ supported K (insert y S)) (weight_le : F ∈ (weightValuation p K dep).ball K w)
    (order_ge : F ∈ (wittDiscNorm 1 x 1).ball K (-η)) : p * η ≤ w := by
  let order (G : JetRing K dep) := -log (wittDiscNorm 1 x 1 G)
  let weight (G : JetRing K dep) := log (weightValuation p K dep G)
  suffices le : p * order F ≤ weight F from calc
    _ ≤ p * order F := by
      grw [le_neg.1 (log_le_of_mem_ball (wittDiscNorm_one_ne_zero hF) order_ge)]
    _ ≤ w := le.trans (log_le_of_mem_ball (weightValuation_ne_zero hF) weight_le)
  have vanishes (G) : ∀ I, monomialWeight p I < order G → eval K dep x (hasseDeriv p K I G) = 0 :=
    mem_ball_wittDiscNorm_one.1 (by simp [order, mem_ball_log])
  have of_eval_ne {G} (ne : eval K dep x G ≠ 0) : p * order G ≤ weight G := by
    have order_le : order G ≤ 0 := by simpa using mt (vanishes G 0) (by simpa)
    grw [order_le, mul_zero]
    exact nonneg_of_mem_ball_weightValuation (ne_zero_of_map ne) (mem_ball_log G)
  have order_mul {G H} (hG : G ≠ 0) (hH : H ≠ 0) : order (G * H) = order G + order H := by
    simp [order, log_mul, wittDiscNorm_one_ne_zero, hG, hH, add_comm]
  have weight_mul {G H} (hG : G ≠ 0) (hH : H ≠ 0) : weight (G * H) = weight G + weight H := by
    simp [weight, log_mul, weightValuation_ne_zero, hG, hH]
  let B := supported K S
  have : UniqueFactorizationMonoid B :=
    (supportedEquivMvPolynomial S).symm.toMulEquiv.uniqueFactorizationMonoid inferInstance
  let φ := Polynomial.aeval (R := B) (X y : JetRing K dep)
  have mem_iff {F} : F ∈ supported K (insert y S) ↔ F ∈ φ.range := by
    rw [supported, Set.image_insert_eq, Set.insert_eq, Set.union_comm,
      Algebra.adjoin_union_eq_adjoin_adjoin, Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  obtain ⟨f, rfl⟩ : ∃ f, φ f = F := mem_iff.1 hFS
  clear hFS weight_le order_ge
  induction f using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hF
  | h₂ f unit => exact of_eval_ne ((unit.map φ).map _).ne_zero
  | h₃ f' f _ prime ih =>
    rw [map_mul] at hF ⊢
    obtain ⟨f_ne, f'_ne⟩ := mul_ne_zero_iff.1 hF
    suffices le : p * order (φ f) ≤ weight (φ f) by
      rw [order_mul f_ne f'_ne, weight_mul f_ne f'_ne]
      linarith [ih f'_ne]
    by_cases! f_zero : eval K dep x (φ f) ≠ 0
    · exact of_eval_ne f_zero
    by_contra! lt
    have higher : φ f ∉ supported K (firstCoords dep) := fun mem ↦
      f_ne (misses _ (supported_mono first mem) f_zero)
    obtain ⟨I, light, hI⟩ : ∃ I, monomialWeight p I < order (φ f) ∧ ¬φ f ∣ hasseDeriv p K I (φ f) :=
      exists_not_dvd_hasseDeriv higher (mem_ball_log _) lt
    obtain ⟨g, hg⟩ : ∃ g, φ g = hasseDeriv p K I (φ f) :=
      mem_iff.1 (hasseDeriv_mem_supported hS (mem_iff.2 ⟨f, rfl⟩) I)
    have not_dvd : ¬f ∣ g := fun dvd ↦ hI (hg ▸ map_dvd φ dvd)
    obtain ⟨b, b_ne, u, v, eq⟩ : ∃ b ≠ 0, ∃ u v, u * f + v * g = Polynomial.C b :=
      prime.irreducible.exists_mul_add_mul_eq_C not_dvd
    have b_eq : φ u * φ f + φ v * φ g = b := by simpa [φ] using congrArg φ eq
    have b_zero : eval K dep x b = 0 := by simp [← b_eq, f_zero, hg, vanishes _ I light]
    exact b_ne (Subtype.ext (misses b b.2 b_zero))

end Order

variable {γ : ℕ} (hQ : Q ∈ totalWeightLE p K dep γ)
include hQ

theorem exists_mem_span_smallWherever (first : firstCoords dep ⊆ S) (hS : IsLowerSet (insert y S))
    {θ ε η : ℝ} {w : ℕ} (hF : F ≠ 0) (hFS : F ∈ supported K (insert y S))
    (small : F ∈ smallWherever p Q γ θ (w, η)) (weight_lt : w < p * η) :
    ∃ G ∈ supported K S, G ≠ 0 ∧ G ∈ Ideal.span (smallWherever p Q γ (θ + ε) (γ, ε) : Set _) := by
  classical
  by_contra! misses
  let M := (supported K S).toSubmonoid ⊓ nonZeroDivisors _
  have mem_M {G} : G ∈ M ↔ G ∈ supported K S ∧ G ≠ 0 := by simp [M]
  obtain ⟨𝔮, prime, le, disjoint⟩ := (Ideal.span _).exists_le_prime_disjoint M
    (Set.disjoint_right.2 fun G hG ↦ (mem_M.1 hG).elim (misses G))
  let x (l) := WittVector.map (Ideal.Quotient.mkₐ K 𝔮).toRingHom (genericWittPoint p K dep l)
  have eq_zero_iff (G) : eval K dep x G = 0 ↔ G ∈ 𝔮 := by
    rw [← map_eval, eval_genericWittPoint, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have independent (G) (hG : G ∈ supported K S) (zero : eval K dep x G = 0) : G = 0 :=
    by_contra fun ne ↦ Set.disjoint_left.1 disjoint ((eq_zero_iff G).1 zero) (mem_M.2 ⟨hG, ne⟩)
  have Q_mem : Q ∈ (wittDiscNorm 1 x 1).ball K (-θ) := by
    refine mem_ball_wittDiscNorm_one.2 fun I light ↦ ?_
    have deriv_mem : hasseDeriv p K I Q ∈ smallWherever p Q γ (θ + ε) (γ, ε) :=
      hasseDeriv_mem_smallWherever (self_mem_smallWherever hQ) le_rfl (by linarith)
    exact (eq_zero_iff _).2 (le (Ideal.subset_span deriv_mem))
  have F_mem := small.2 (v := 1) (x := x) (σ := 0) (ρ := 1) (fun _ _ _ ↦ by simp [mem_ball_one])
    (by simpa using! Q_mem)
  exact weight_lt.not_ge (mul_order_le_weight independent first hS hF hFS small.1
    (by simpa using! F_mem))

theorem exists_mem_supported_smallWherever [Fintype ι] {N t : ℕ} (hN : 0 < N) (hγ : 0 < γ)
    (hQ₀ : Q ≠ 0)
    (hp : (N + 2) ^ (t + 2) < p) (hS : IsLowerSet S)
    (first : firstCoords dep ⊆ S) (ht : Sᶜ.ncard = t) :
    ∃ w : ℕ, 0 < w ∧ ∃ R ∈ supported K S,
      R ≠ 0 ∧ R ∈ smallWherever p Q γ ((t + 1) * (γ / N)) (w, w / (N + 2) ^ (t + 2)) := by
  induction t generalizing S with
  | zero =>
    obtain rfl : S = .univ := by simpa using (Set.ncard_eq_zero (Set.toFinite _)).1 ht
    simpa using exists_eliminant hN hγ hS hQ₀ (by simp)
      (Ideal.subset_span (self_mem_smallWherever hQ))
  | succ t ih =>
    obtain ⟨y, lowest⟩ := Sᶜ.toFinite.exists_minimal (Set.nonempty_of_ncard_ne_zero (by omega))
    have lower : IsLowerSet (insert y S) := by
      rintro a b le (rfl | ha)
      · exact or_iff_not_imp_right.2 fun hb ↦ lowest.eq_of_le hb le
      · exact .inr (hS le ha)
    have card_eq : (insert y S)ᶜ.ncard = t := by
      rw [Set.insert_eq, Set.compl_union, ← Set.sdiff_eq_compl_inter,
        Set.ncard_sdiff_singleton_of_mem lowest.prop, ht, t.add_sub_cancel]
    replace hp : (N + 2) ^ (t + 2) < p :=
      (Nat.pow_le_pow_right (N + 1).succ_pos (by omega)).trans_lt hp
    obtain ⟨w, pos, R, hRS, hR, small⟩ := ih hp lower (first.trans (Set.subset_insert ..)) card_eq
    have weight_lt : (w : ℝ) < p * (w / (N + 2) ^ (t + 2)) := by
      rw [← mul_div_assoc, lt_div_iff₀' (by positivity), mul_lt_mul_iff_left₀ (by positivity)]
      exact mod_cast hp
    obtain ⟨G, hGS, hG, mem⟩ := exists_mem_span_smallWherever hQ first lower hR hRS small weight_lt
    rw [Nat.cast_succ, add_one_mul, ← ht]
    exact exists_eliminant hN hγ hS hG hGS mem

end Descent

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {m : ℕ} {g : MvPolynomial ι K}
  {Q : JetRing K fun _ : ι ↦ m + 1}

variable (m) in
noncomputable abbrev renameFirst : MvPolynomial ι K →ₐ[K] JetRing K fun _ :
    ι ↦ m + 1 := rename (⟨·, 0⟩)

theorem first_injective : Function.Injective fun l ↦ (⟨l, 0⟩ : WittIndex fun _ : ι ↦ m + 1) :=
  fun _ _ ↦ congrArg Sigma.fst

omit [Fact p.Prime] in
theorem monomialWeight_first (a : ι →₀ ℕ) :
    monomialWeight p (dep := fun _ ↦ m + 1) (a.mapDomain (⟨·, 0⟩)) = a.degree := by
  simp [Finsupp.weight_mapDomain, coordWeight, Finsupp.degree_eq_weight_one]

omit [Fact p.Prime] in
theorem totalDegree_le_of_renameFirst_mem {d : ℕ} (hg : renameFirst m g ∈ totalWeightLE p K _ d) :
    g.totalDegree ≤ d := Finset.sup_le fun a ha ↦ by
  have mem : a.mapDomain (⟨·, 0⟩) ∈ (renameFirst m g).support := by
    rwa [mem_support_iff, coeff_rename_mapDomain _ first_injective, ← mem_support_iff]
  exact (monomialWeight_first a).ge.trans (mem_weightLE.1 hg _ mem)

theorem firstCoords_eq : firstCoords (fun _ : ι ↦ m + 1) = Set.range (⟨·, 0⟩) := by
  ext ⟨l, j⟩
  simp [eq_comm]

variable [CharP K p] [PerfectField K]

theorem _root_.MvPolynomial.exists_eq_sum_monomial_mul_pow (g : MvPolynomial ι K) (f : ℕ) :
    ∃ h : (ι →₀ ℕ) →₀ MvPolynomial ι K, (∀ β ∈ h.support, ∀ l, β l < p ^ f) ∧
      g = h.sum fun β a ↦ monomial β 1 * a ^ p ^ f := by
  classical
  induction g using MvPolynomial.induction_on' with
  | monomial a c =>
    obtain ⟨c, rfl⟩ := (iterateFrobeniusEquiv K p f).surjective c
    let β := a.mapRange (· % p ^ f) (by simp)
    let quot := a.mapRange (· / p ^ f) (by simp)
    have division : β + p ^ f • quot = a := Finsupp.ext fun l ↦ Nat.mod_add_div ..
    refine ⟨.single β (monomial quot c), fun _ mem l ↦ ?_, ?_⟩
    · obtain ⟨rfl, -⟩ := (Finsupp.mem_support_single ..).1 mem
      exact Nat.mod_lt _ (NeZero.pos _)
    · simp [NeZero.ne p, monomial_pow, monomial_mul_monomial, division, iterateFrobenius_def]
  | add g g' ih ih' =>
    obtain ⟨h, lt, rfl⟩ := ih
    obtain ⟨h', lt', rfl⟩ := ih'
    refine ⟨h + h', fun β mem ↦ ?_, ?_⟩
    · exact (Finset.mem_union.1 (Finsupp.support_add mem)).elim (lt β) (lt' β)
    · rw [Finsupp.sum_add_index' (by simp [NeZero.ne p]) (by simp [add_pow_char_pow, mul_add])]

variable [Fintype ι]

theorem exists_hasseDeriv_eq_pow (hg : g ≠ 0) (f : ℕ) :
    ∃ h ≠ 0, ∃ I, monomialWeight p I ≤ Fintype.card ι * p ^ f ∧
    hasseDeriv p K I (renameFirst m g) = renameFirst m h ^ p ^ f := by
  classical
  obtain ⟨h, lt, rfl⟩ := g.exists_eq_sum_monomial_mul_pow (p := p) f
  obtain ⟨β, mem, largest⟩ :=
    h.support.exists_max_image Finsupp.degree (Finset.nonempty_of_sum_ne_zero hg)
  let I : WittIndex (fun _ : ι ↦ m + 1) →₀ ℕ := β.mapDomain (⟨·, 0⟩)
  have I_lt (v) : I v < p ^ f := by
    obtain ⟨l, rfl⟩ | ne := em (v ∈ Set.range (⟨·, 0⟩))
    · exact (Finsupp.mapDomain_apply_of_injective first_injective ..).trans_lt (lt β mem l)
    · exact (Finsupp.mapDomain_of_notMem_range _ _ ne).trans_lt (NeZero.pos _)
  have picks (α) (hα : α ∈ h.support) :
      hasseDeriv p K I (renameFirst m (monomial α 1)) = if α = β then 1 else 0 := by
    rw [rename_monomial, hasseDeriv_eq_C_of_le_monomialWeight (monomial_mem_weightLE ..)
      (by simpa only [I, monomialWeight_first] using largest α hα)]
    simp [I, coeff_monomial, (Finsupp.mapDomain_injective first_injective).eq_iff, apply_ite C]
  refine ⟨h β, Finsupp.mem_support_iff.1 mem, I, ?_, ?_⟩
  · rw [monomialWeight_first, Finsupp.degree_eq_sum]
    exact Finset.univ.sum_le_card_nsmul _ _ fun l _ ↦ (lt β mem l).le
  ·
    simp +contextual only [Finsupp.sum, map_sum, map_mul, map_pow,
      hasseDeriv_mul_pow_char_pow_of_lt I_lt, picks]
    simp [mem]

theorem exists_mem_smallWherever_order_one {γ θ y κ : ℝ} (hg : g ≠ 0) (hy : 0 < y) (hκ : 1 ≤ κ)
    (small : renameFirst m g ∈ smallWherever p Q γ θ (y, y / κ)) :
    ∃ h ≠ 0, renameFirst m h ∈ smallWherever p Q γ θ ((Fintype.card ι + 2) * κ, 1) := by
  set r := Fintype.card ι
  obtain ⟨f, large⟩ : ∃ f : ℕ, y < p ^ f :=
    pow_unbounded_of_one_lt _ (mod_cast (Fact.out : p.Prime).one_lt)
  let i := ⌊(r + 2) * κ * p ^ f / y⌋₊
  have upper : i * y ≤ (r + 2) * κ * p ^ f := (le_div_iff₀ hy).1 (Nat.floor_le (by positivity))
  have lower : (r + 1) * p ^ f * κ ≤ i * y := by
    have lt : (r + 2) * κ * p ^ f < (i + 1) * y := (div_lt_iff₀ hy).1 (Nat.lt_floor_add_one _)
    linarith [le_mul_of_one_le_left (hy.trans large).le hκ]
  obtain ⟨h, ne, I, hI, deriv_eq⟩ := exists_hasseDeriv_eq_pow (p := p) (m := m) (pow_ne_zero i hg) f
  have order_le : p ^ f ≤ i * (y / κ) - monomialWeight p I := by
    grw [hI, ← mul_div_assoc, ← lower, mul_div_cancel_right₀ _ (by positivity)]
    exact le_of_eq (by push_cast; ring)
  have power : renameFirst m (g ^ i) ∈ smallWherever p Q γ θ (i * y, i * (y / κ)) := by
    simpa using SetLike.pow_mem_graded i small
  have deriv_mem : renameFirst m h ^ p ^ f ∈ smallWherever p Q γ θ ((r + 2) * κ * p ^ f, p ^ f) :=
    deriv_eq ▸ hasseDeriv_mem_smallWherever power upper order_le
  exact ⟨h, ne, mem_smallWherever_of_pow_mem (NeZero.ne (p ^ f))
    (by simpa [mul_comm] using deriv_mem)⟩

variable [Infinite K] {N θ : ℕ} (hN : 0 < N) (hθ : 0 < θ) (hQ : Q ≠ 0)
  (hp : eliminationDegree (Fintype.card ι) m N < p) (degree : Q ∈ totalWeightLE p K _ (N * θ))
include hN hθ hQ hp degree

local notation "κ" => eliminationDegree (Fintype.card ι) m N

theorem exists_renameFirst_mem_smallWherever :
    ∃ h ≠ 0, renameFirst m h ∈ smallWherever p Q (N * θ : ℕ) θ (κ, 1) := by
  set r := Fintype.card ι
  let N' := (r * m + 1) * N
  have card_eq : (firstCoords fun _ : ι ↦ m + 1)ᶜ.ncard = r * m := by
    rw [firstCoords_eq, Set.ncard_compl, Set.ncard_range_of_injective first_injective]
    simp [r, mul_add]
  have order_eq : ((r * m : ℕ) + 1) * ((N * θ : ℕ) / N' : ℝ) = θ := by
    push_cast [N']
    field
  obtain ⟨y, pos, R, hRS, R_ne, small⟩ :=
    exists_mem_supported_smallWherever degree (N := N') (by positivity) (by positivity) hQ
      ((Nat.le_mul_of_pos_left _ (by omega)).trans_lt hp) isLowerSet_firstCoords le_rfl card_eq
  rw [firstCoords_eq, mem_supported] at hRS
  obtain ⟨g, rfl⟩ := exists_rename_eq_of_vars_subset_range R _ first_injective hRS
  have κ_eq : (eliminationDegree r m N : ℝ) = (r + 2) * (N' + 2) ^ (r * m + 2) := by
    simp [eliminationDegree, N']
  rw [order_eq] at small
  rw [κ_eq]
  exact exists_mem_smallWherever_order_one (ne_zero_of_map R_ne) (by positivity) (by bound) small

theorem jet_elimination :
    ∃ h : MvPolynomial ι K, h ≠ 0 ∧ h.totalDegree ≤ κ ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] [CharP S p] (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
        {x : ι → WittVector p S} {σ ρ : ℝ}, 0 ≤ σ → 0 ≤ ρ → (∀ l, v.WittSizeLE K (m + 1) σ (x l)) →
          v.HasOrderAt x θ (θ * (N * σ - ρ)) Q →
          aeval (fun l ↦ firstCoordPow (m + 1) (x l)) h ∈ v.ball K ((κ * σ - ρ) * p ^ m) := by
  obtain ⟨h, ne, small⟩ := exists_renameFirst_mem_smallWherever hN hθ hQ hp degree
  have degree_le : h.totalDegree ≤ κ :=
    totalDegree_le_of_renameFirst_mem (mem_ball_weightValuation_natCast.1 small.1)
  let φ := iterateFrobenius K p m
  refine ⟨map φ h, (map_ne_zero_iff _ (map_injective φ φ.injective)).2 ne,
    (Finset.sup_mono (support_map_subset φ h)).trans degree_le,
    fun S _ _ _ v _ x σ ρ hσ hρ hx order ↦ ?_⟩
  have pow_eq : aeval (fun l ↦ firstCoordPow (m + 1) (x l)) (map φ h) =
      eval K _ x (renameFirst m h) ^ p ^ m := by
    rw [← map_pow, ← map_pow, ← map_iterateFrobenius_expand p, map_expand]
    simp [φ, eval, aeval_expand, aeval_rename, Function.comp_def, firstCoordPow_apply,
      Pi.pow_def]
  have Q_mem : Q ∈ (v.wittDiscNorm x fun _ ↦ ρ).ball K ((N * θ : ℕ) * σ - θ * ρ) :=
    (order.mono (le_of_eq (by push_cast; ring))).mem_ball hρ hσ hx degree le_rfl
  have on_disc : renameFirst m h ∈ (v.wittDiscNorm x fun _ ↦ ρ).ball K (κ * σ - 1 * ρ) :=
    small.2 (σ := .mk σ hσ) (ρ := .mk ρ hρ) hx Q_mem
  have value : eval K _ x (renameFirst m h) ∈ v.ball K (κ * σ - ρ) := by
    simpa using mem_ball_wittDiscNorm_iff_hasseDeriv.1 on_disc 0
  simpa [pow_eq, mul_comm] using pow_mem_ball value (p ^ m)

end WittJet
