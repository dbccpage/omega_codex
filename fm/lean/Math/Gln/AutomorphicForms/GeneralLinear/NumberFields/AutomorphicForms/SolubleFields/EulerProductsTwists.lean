import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.DescentSteps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SolubleFields.InductionLemmas

open NumberField Filter Complex RamanujanSelberg
open Automorphic.Curve (extend)
open scoped Classical ComplexConjugate
noncomputable section
namespace GeneralLinearForms.OneLevel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Soluble GeneralLinearForms.Main.Top GeneralLinearForms.Descent
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.Local (lr Has TraceMatchesFrobenius)
open GeneralLinearForms.Twisted (eW)
open GeneralLinearForms.ArchimedeanWhittaker (CharacterEntry GaussianGammaProductLeft GaussianGammaProductRight entrySums)
open GeneralLinearForms.SelbergMembership (ig)
open GeneralLinearForms.ConverseTheoremPreliminaries (IsEntireFiniteOrderInStrips)
open GeneralLinearForms.DeepCharacters (IsPlacesOverModulus dc)
open GeneralLinearForms.Arcs (FarRight)
open Module (finrank)
namespace Twist
variable {k : Type} [Field k] [NumberField k]

theorem finiteOrder_inv_exp_sum_sq (Y : Multiset CharacterEntry) : IsEntireFiniteOrderInStrips fun s => (exp (Y.map fun x => (s + x.2) ^ 2).sum)⁻¹ := by
  obtain ⟨mul, sh, cst, -⟩ := converseParameterLists_fo_holds
  have g : IsEntireFiniteOrderInStrips fun s => (exp (s ^ 2))⁻¹ := ⟨by simp only [← exp_neg]; fun_prop, fun _ => ⟨1, 2, fun s _ => by
    beta_reduce
    rw [← exp_neg, norm_exp, one_mul, Real.exp_le_exp, Real.rpow_two]
    refine (re_le_norm _).trans ?_
    rw [norm_neg, norm_pow]
    nlinarith [norm_nonneg s]⟩⟩
  induction Y using Multiset.induction_on with
  | empty => simpa using cst 1
  | cons x Y ih => simpa only [Multiset.map_cons, Multiset.sum_cons, exp_add, mul_inv, Pi.mul_def] using mul _ _ (sh _ x.2 g) ih

theorem eul_tw (a : Sys k) (e : Pl k → ℂ) (v) (X : ℂ) : eulerFactorPolynomial (tw a e v) X = eulerFactorPolynomial (a v) (e v * X) := by simp [eulerFactorPolynomial, tw, mul_assoc]
theorem partialL_conj (S : Finset (Pl k)) (γ : Sys k) (s : ℂ) : PartialEulerProduct₂ S (cj γ) s = conj (PartialEulerProduct₂ S γ (conj s)) := by
  rw [PartialEulerProduct₂, PartialEulerProduct₂, Function.LeftInverse.map_tprod _ (g := starRingEnd ℂ) (g' := starRingEnd ℂ) continuous_conj continuous_conj conj_conj]
  refine tprod_congr fun v => ?_
  rw [map_inv₀, ← EpsilonFactors₂.Loc.eul_conj, EpsilonFactors₂.Loc.residueCpow_conj, conj_conj]; rfl
theorem partialL_tw_indQ {T : Finset (Pl ℚ)} {S : Finset (Pl k)} (o : Over T S) {γ : Sys k} {e : Pl ℚ → ℂ} {n : ℕ}
    (h : ∀ v ∉ S, (γ v).card = n ∧ ‖characterBaseChange k e v‖ = 1 ∧ ∀ z ∈ γ v, ‖z‖ = 1) {s : ℂ} (hs : 2 < s.re) : PartialEulerProduct₂ T (tw (inductionToRat γ) e) s = PartialEulerProduct₂ S (tw γ (characterBaseChange k e)) s := by
  obtain ⟨H, _, hH⟩ := euler_product_functions_far_right k S γ (characterBaseChange k e) n fun v hv => ⟨(h v hv).1.le, (h v hv).2.1, fun z hz => by
    simpa [(h v hv).2.2 z hz] using (EpsilonFactors₂.Loc.q1 v).le⟩
  simp only [PartialEulerProduct₂, eul_tw]
  exact (s_WhittakerExponentBound_St_cL ℚ k T S γ e s _ o (hH s hs).1).tprod_eq.trans (hH s hs).1.tprod_eq.symm

theorem weaklyAutomorphic_twist {S : Finset (Pl k)} {e : Pl k → ℂ} (he : NoTransfers.IsCuspidalSystemOfRank S 1 (ch e)) {γ : Sys k} (h : IsWeaklyAutomorphic γ) : IsWeaklyAutomorphic (tw γ e) := by
  obtain ⟨θ, n, hθ⟩ := he
  obtain ⟨S', r, c, hc, eq⟩ := h.fam
  refine (IsWeaklyAutomorphic.sum Finset.univ (fun i => tw (c i) e) fun i _ => ?_).congr ((ev_notMem S').mono fun v hv => ?_)
  · obtain ⟨⟨f, hf⟩, -⟩ := hc i
    obtain ⟨g, -, hg, -⟩ := s_ExactTransfers_St_twI k f θ n
    have p : Par g (S ∪ S') (tw (c i) e) := fun v hv => hg v _ _ (hf v fun c => hv (by simp [c])) (hθ v fun c => hv (by simp [c]))
    exact ((was k).cuspCondition₂ (S ∪ S') _ ⟨⟨g, p⟩, fun v hv => unr k g v _ (p v hv)⟩).1
  · simp only [Finset.sum_apply, tw, eq _ hv]
    exact (map_sum (Multiset.mapAddMonoidHom _) _ _).symm
theorem norm_heckeCharacter_eq_one {S : Finset (Pl k)} {e : Pl k → ℂ} (he : NoTransfers.IsCuspidalSystemOfRank S 1 (ch e)) : ∀ v ∉ S, ‖e v‖ = 1 := fun v hv =>
  have ⟨θ, _, hθ⟩ := he
  unr k θ v _ (hθ v hv) _ (Multiset.mem_singleton_self _)
theorem weaklyAutomorphic_of_twist {S : Finset (Pl k)} {e : Pl k → ℂ} (he : NoTransfers.IsCuspidalSystemOfRank S 1 (ch e)) {γ : Sys k} (h : IsWeaklyAutomorphic (tw γ e)) : IsWeaklyAutomorphic γ :=
  (NoTransfers.weaklyAutomorphic_conj (weaklyAutomorphic_twist he (NoTransfers.weaklyAutomorphic_conj h))).congr ((ev_notMem S).mono fun v hv => by
    simp [cj, tw, mul_assoc, mul_conj', norm_heckeCharacter_eq_one he v hv])
theorem smoothVectors_dirichletCharacter {M j : ℕ} {S : Finset (Pl k)} {χ} (x : IsPlacesOverModulus M S) (hj : 0 < j) (h : EpsilonFactors₂.IsDeepEvenCharacterNegOne M j χ) : NoTransfers.IsCuspidalSystemOfRank S 1 (ch (dc χ)) := by
  obtain ⟨N, a, χ', d, c, -⟩ := EpsilonFactors₂.s_lift.2 k M j S χ x hj h
  obtain ⟨f, s⟩ := ideleClassCharacterIsCuspForm_holds k χ' d.ch
  exact ⟨⟨1, one_pos, _, f⟩, rfl, fun v hv => s v _ (c v hv)⟩
theorem pair_tw (b τ : Sys k) (e : Pl k → ℂ) : pair (tw b e) τ = tw (pair b τ) e := funext fun v => by
  simp [pair, tw, ten, Multiset.bind_map, Multiset.map_bind, mul_right_comm]
theorem ind_tw (γ : Sys k) {e : Pl ℚ → ℂ} {p} (h : ‖e p‖ = 1) : inductionToRat (tw γ (characterBaseChange k e)) p = tw (inductionToRat γ) e p := by
  have t {K : Type} [Field K] [NumberField K] (a : Sys K) (e) : tw a e = ProductsFromTransfers.tn a (ch e) := funext fun v => by
    simp [tw, ProductsFromTransfers.tn, ten, ch, Multiset.bind_singleton]
  rw [t, t, ← Cuspidal.Mem.baseChange_rankOneSystem, NoTransfers.prj (by simpa [ch] using h)]
theorem circ_pair {a b : Multiset ℂ} (ha : ∀ z ∈ a, ‖z‖ = 1) (hb : ∀ z ∈ b, ‖z‖ = 1) : (ten a b).card = a.card * b.card ∧ ∀ z ∈ ten a b, ‖z‖ = 1 :=
  ⟨by simp [ten], fun z hz => by
    obtain ⟨x, hx, hz⟩ := Multiset.mem_bind.1 hz
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hz
    simp [ha x hx, hb y hy]⟩

theorem sets (B : Finset (Pl k)) {M₀ : ℕ} (h : 0 < M₀) : ∃ (M : ℕ) (T : Finset (Pl ℚ)) (S : Finset (Pl k)), M₀ ∣ M ∧ IsPlacesOverModulus M T ∧ IsPlacesOverModulus M S ∧ Over T S ∧ B ⊆ S := by
  obtain ⟨M, S₁, x, hB⟩ := s_ArchimedeanModels_St_exT k B
  have two : 2 ≤ M₀ * M := x.1.trans (Nat.le_mul_of_pos_left _ h)
  obtain ⟨T, hT, -⟩ := number_field_places_third_quadratic_statement ℚ (M₀ * M : ℕ) (Nat.cast_ne_zero.2 (by omega))
  obtain ⟨S, hS, -⟩ := number_field_places_third_quadratic_statement k (M₀ * M : ℕ) (Nat.cast_ne_zero.2 (by omega))
  refine ⟨_, T, S, dvd_mul_right .., ⟨two, hT⟩, ⟨two, hS⟩, fun w => by rw [hS, hT, EpsilonFactors₂.ind.mem_under], fun v hv => (hS v).2 ?_⟩
  rw [Nat.cast_mul]
  exact Ideal.mul_mem_left _ _ ((x.2 v).1 (hB hv))
theorem ex_pow {M n : ℕ} {S : Finset (Pl k)} (x : IsPlacesOverModulus M S) (h : 0 < n) : IsPlacesOverModulus (M ^ n) S :=
  ⟨x.1.trans (Nat.le_self_pow h.ne' M), fun v => by rw [x.2, Nat.cast_pow, v.isPrime.pow_mem_iff_mem n h]⟩

def sums (l l' : Multiset ℂ) : Multiset ℂ := (l ×ˢ l').map fun p => p.1 + p.2
theorem tx_sums_eq_mul (l l' : Multiset ℂ) (ζ : ℂ) : tx (sums l l') ζ = tx l ζ * tx l' ζ := by
  have (x y : ℂ) : ex (x + y) ζ = ex x ζ * ex y ζ := by
    simp only [ex, ← exp_add, add_re, add_im]; congr 1; push_cast; ring
  induction l using Multiset.induction_on with
  | empty => simp [sums, tx]
  | cons x l ih =>
    simp only [sums, tx, Multiset.cons_product, Multiset.map_add, Multiset.sum_add, Multiset.map_cons, Multiset.sum_cons, add_mul] at ih ⊢
    rw [ih]; simp [this, Multiset.sum_map_mul_left]
theorem map_en_sums {l l' : Multiset ℂ} (h : ∀ z ∈ l', ∃ m : ℤ, 2 * z.re = m) : (sums l l').map en = entrySums (l.map en) (l'.map en) := by
  induction l using Multiset.induction_on with
  | empty => simp [sums, entrySums]
  | cons x l ih =>
    simp only [sums, entrySums, Multiset.cons_product, Multiset.map_add, Multiset.map_cons] at ih ⊢
    rw [ih]
    simp only [Multiset.map_map]
    refine congrArg (· + _) (Multiset.map_congr rfl fun z hz => ?_)
    obtain ⟨m, hm⟩ := h z hz
    simp [en, mul_add, hm, add_mul]
theorem re_shifts {Y : Multiset CharacterEntry} (h : ∀ x ∈ Y, x.2.re = 0) : (shifts Y).sum.re = (((Y.map (·.1.natAbs)).sum + Y.card : ℕ) : ℤ) := by
  induction Y using Multiset.induction_on with
  | empty => simp [shifts]
  | cons x Y ih =>
    have := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    simp only [shifts, Multiset.cons_bind, Multiset.sum_add, add_re] at this ⊢
    rw [this, Multiset.map_cons]
    generalize x.1.natAbs = m
    simp [h x (Multiset.mem_cons_self ..)]
    ring

end Twist
end GeneralLinearForms.OneLevel
