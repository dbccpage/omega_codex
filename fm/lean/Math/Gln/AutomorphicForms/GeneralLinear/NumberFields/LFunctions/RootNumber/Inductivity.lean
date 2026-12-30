import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.TwistedFamilyComparison
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.InverseRootsTwistInduction

open NumberField Filter Complex RamanujanSelberg
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Link GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.InductionLocalFactors
open GeneralLinearForms.DeepCharacters (dc IsPlacesOverModulus)
open GeneralLinearForms.GammaMultiplicativity (LR iv)
variable {K : Type} [Field K] [NumberField K] {M₁ n n' : ℕ} {S : Finset (Pl K)} {a a' β β' : Sys K} {C C' : Pl K → ℂ} {m m' : Pl K → ℤ}
namespace ind
variable {g g' : DirichletCharacterFamily}

theorem Fam.one : Fam M₁ S 0 0 1 0 1 0 :=
  ⟨1, 1, differentiable_const _, one_ne_zero, fun _ _ _ _ => ⟨1, norm_one, .of_forall fun _ _ _ => ⟨1, 1, 0, differentiable_const _, one_ne_zero, one_pos, fun _ _ =>
    ⟨1, 1, by simp [LR, iv, eulerFactorPolynomial, eul', hasProd_one]⟩⟩⟩⟩

theorem Fam.mul (h : Fam M₁ S a β C m g n) (h' : Fam M₁ S a' β' C' m' g' n') : Fam M₁ S (a + a') (β + β') (C * C') (m + m') (g * g') (n + n') := by
  obtain ⟨A, B, dA, A0, h⟩ := h
  obtain ⟨A', B', dA', A0', h'⟩ := h'
  refine ⟨A * A', B * B', dA.mul dA', mul_ne dA dA' A0 A0', fun M T dv ex => ?_⟩
  obtain ⟨ω, n, h⟩ := h M T dv ex
  obtain ⟨ω', n', h'⟩ := h' M T dv ex
  refine ⟨ω * ω', by simp [n, n'], (h.and h').mono fun j h χ x => ?_⟩
  obtain ⟨Z, ρ, σ, d, z, p, k⟩ := h.1 χ x
  obtain ⟨Z', ρ', σ', d', z', p', k'⟩ := h.2 χ x
  refine ⟨Z * Z', ρ * ρ', max σ σ', d.mul d', mul_ne d d' z z', mul_pos p p', fun s hs => ?_⟩
  obtain ⟨L, R, l, r, x, y, h1, h2⟩ := k s (max_lt_iff.1 hs).1
  obtain ⟨L', R', l', r', x', y', h1', h2'⟩ := k' s (max_lt_iff.1 hs).2
  refine ⟨L * L', R * R', mul_ne_zero l l', mul_ne_zero r r', by simpa only [LR, Pi.add_apply, eul_add, mul_inv] using x.mul x',
    by simpa only [LR, iv, Pi.add_apply, Multiset.map_add, eul_add, mul_inv] using y.mul y', ?_, ?_⟩
  · have := congrArg₂ (· * ·) h1 h1'
    rw [Finset.prod_congr rfl fun u hu => by beta_reduce; rw [Pi.add_apply m, zpow_add₀ (mul_ne_zero (conj_dirichletValue_ne_zero ex χ (Finset.mem_sdiff.1 hu).2) (residueCpow_place_ne_zero u s))]]
    simp only [eul', Pi.add_apply, Pi.mul_apply, eul_add, map_mul, Finset.prod_mul_distrib] at this ⊢
    linear_combination this
  · simp only [Pi.mul_apply, h2, h2']
    push_cast
    rw [mul_add, add_mul, add_mul, exp_add]; ring

theorem Fam.sum {ι : Type} (t : Finset ι) {a β : ι → Sys K} {C : ι → _} {m : ι → _} {g : ι → DirichletCharacterFamily} {n : ι → ℕ} (h : ∀ i, Fam M₁ S (a i) (β i) (C i) (m i) (g i) (n i)) :
    Fam M₁ S (∑ i ∈ t, a i) (∑ i ∈ t, β i) (∏ i ∈ t, C i) (∑ i ∈ t, m i) (∏ i ∈ t, g i) (∑ i ∈ t, n i) := by
  induction t using Finset.induction_on with
  | empty => exact Fam.one
  | insert i t hi ih => simpa only [Finset.sum_insert hi, Finset.prod_insert hi] using (h i).mul ih

theorem Fam.pow (h : Fam M₁ S a β C m g n) (r : ℕ) : Fam M₁ S (r • a) (r • β) (C ^ r) (r • m) (g ^ r) (r • n) := by
  simpa only [Finset.sum_const, Finset.prod_const, Finset.card_range] using Fam.sum (Finset.range r) fun _ => h

theorem Fam.congr (h : Fam M₁ S a β C m g n) (e : ∀ v ∉ S, a v = a' v) : Fam M₁ S a' β C m g n := by
  have (v : {v // v ∉ S}) : a v = a' v := e v v.2
  simpa only [Fam, Two, LR, iv, this] using h

theorem zpow_finset_sum₆ {F : Type} [Field F] {x : F} (h : x ≠ 0) (t : Finset (Pl K)) : x ^ ∑ v ∈ t, m v = ∏ v ∈ t, x ^ m v := by
  induction t using Finset.induction_on <;> simp [*, zpow_add₀]

theorem Fam.down {S₀} (e₀ : IsPlacesOverModulus M₁ S₀) (e : IsPlacesOverModulus M₁ S) (h : Fam M₁ S a β C m g n) : Fam M₁ S₀ (inductionToRat a) (inductionToRat β) (fun w => ∏ᶠ v ∈ {v : Pl K | v.under (𝓞 ℚ) = w}, C v)
    (fun w => ∑ᶠ v ∈ {v : Pl K | v.under (𝓞 ℚ) = w}, primeDegreeK v * m v) g n := by
  obtain ⟨A, B, dA, A0, h⟩ := h
  refine ⟨A, B, dA, A0, fun M T₀ dv ex => ?_⟩
  obtain ⟨T, o⟩ := (numberFieldPlaces_aux_holds ℚ K).1 T₀
  have O : Over S₀ S := fun v => by rw [e.2, e₀.2, mem_under]
  obtain ⟨ω, n, h⟩ := h M T dv ⟨ex.1, fun v => by rw [o, ex.2, mem_under]⟩
  refine ⟨ω, n, h.mono fun j h χ x => ?_⟩
  obtain ⟨Z, ρ, σ, d, z, p, k⟩ := h χ x
  refine ⟨Z, ρ, σ, d, z, p, fun s hs => ?_⟩
  obtain ⟨L, R, l, r, x, y, h1, h2⟩ := k s hs
  have res := congrFun (Proofs₂.QuadraticPoleOrdersProof.dc_eq_resC_dc (k := ℚ) (K := K) numberFieldPlaces_aux_holds χ)
  have cL := s_WhittakerExponentBound_St_cL ℚ K S₀ S
  refine ⟨L, R, l, r, cL _ _ _ _ O (by convert x; funext; simp [res, characterBaseChange]), s_WhittakerExponentBound_St_cIv ℚ K a ▸ cL _ _ _ _ O (by convert y; funext; simp [res, characterBaseChange]), ?_, h2⟩
  have mp : ∀ v ∈ S \ T, v.under (𝓞 ℚ) ∈ S₀ \ T₀ := by simp [O _, o _]
  have fb : ∀ w ∈ S₀ \ T₀, {v : Pl K | v.under (𝓞 ℚ) = w} = ↑((S \ T).filter fun v => v.under (𝓞 ℚ) = w) := fun w hw => Set.ext fun v => by
    simpa [O _, o _] using fun h : v.under (𝓞 ℚ) = w => h ▸ Finset.mem_sdiff.1 hw
  have up := (numberFieldPlaces_aux_holds ℚ K).2.2
  have pw (v : Pl K) : conj (dc χ v) * qs v s = (conj (dc χ (v.under (𝓞 ℚ))) * qs (v.under (𝓞 ℚ)) s) ^ v.asIdeal.inertiaDeg (𝓞 ℚ) := by
    rw [res, characterBaseChange, map_pow, mul_pow, ← q_pow_cpow_neg, ← (up v).2, qs]
  convert h1 <;> rw [← Finset.prod_fiberwise_of_maps_to mp] <;> refine Finset.prod_congr rfl fun w hw => ?_ <;>
    simp only [eul', WhittakerExponentBound.ind, fb w hw, finsum_mem_coe_finset, finprod_mem_coe_finset, eul_sum, map_prod]
  · rw [zpow_finset_sum₆ (mul_ne_zero (conj_dirichletValue_ne_zero ex χ (Finset.mem_sdiff.1 hw).2) (residueCpow_place_ne_zero w s)), ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v hv => ?_
    rw [pw, eul_bind _ (up v).1, (Finset.mem_filter.1 hv).2, ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).deg v).1, zpow_mul, zpow_natCast]
  · refine Finset.prod_congr rfl fun v hv => ?_
    rw [pw, eul_bind _ (up v).1, (up v).2, (Finset.mem_filter.1 hv).2, ofReal_pow, ← mul_pow, ← map_pow, one_div_pow]

theorem has_one {f : Form K} (h : ∀ᶠ v in cofinite, Sat v f.φ (a v)) : Has ⟨1, fun _ => f, 0⟩ a :=
  ⟨fun _ => rfl, h.mono fun u s => (LocalInverseRoots.sat_iff fun _ => rfl).2 ⟨fun _ => a u, fun _ => s, by simp⟩⟩

theorem lr_sum {Y : RealIsobaricSum K} (h : Has Y a) : lr a = ∑ i, lr (FunctorialLifts₂.sat (Y.f i)) := funext fun v => by
  choose o β ho p _ using fun i => LocalInverseRoots.form (v := v) (LocalInverseRoots.eigen h i)
  rw [LocalInverseRoots.eq ⟨Y, o, h, ho, LocalInverseRoots.poles_sum p⟩, Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => (LocalInverseRoots.eq ⟨_, fun _ => o i, has_one ((LocalInverseRoots.eigen h i).mono fun _ => FunctorialLifts₂.HasSatakeParameterAt.sat), fun _ => ho i, by simpa using p i⟩).symm

variable [RankinSelbergDefinitions.AdeleTopologyProperties K]

theorem sums (t : Twist K) : ∃ g : DirichletCharacterFamily, ∀ {M₁ S} {Y : RealIsobaricSum K} {a d}, IsPlacesOverModulus M₁ S → Has Y a → Dif d → (∀ v ∉ S, Y.HasIsobaricSatakeParameters v (a v) ∧ d v = 0) →
    Fam M₁ S a (lr a) (root Y) (cond Y + Y.rank • fun v => (d v : ℤ)) (g ^ Y.rank) (Y.rank * Module.finrank ℚ K) := t.imp fun g t M₁ S Y a d e h D x => by
  have u v hv := FunctorialLifts₂.members h.1 (x v hv).1
  convert (Fam.sum Finset.univ (β := fun i => lr (FunctorialLifts₂.sat (Y.f i))) (C := fun i u => (epsilonExponentAndRootNumber u (Y.f i)).2) (m := fun i u => (epsilonExponentAndRootNumber u (Y.f i)).1 + (Y.f i).n * d u)
    (g := fun i => g ^ (Y.f i).n) (n := fun i => (Y.f i).n * Module.finrank ℚ K) fun i => by
      simpa only [Fam, Nat.cast_mul, mul_assoc, Pi.pow_apply] using t M₁ S (Y.f i) _ d e (fun v hv => ((u v hv).1 _ (by simp)).sat) D fun v hv => (x v hv).2).congr (a' := a)
    fun v hv => by rw [← (u v hv).2, FunctorialLifts₂.sy_map_univ_eq_sum_sat, Finset.sum_apply] using 1
  exacts [lr_sum h, by funext; simp [root], by funext; simp [cond, RealIsobaricSum.rank, Finset.sum_add_distrib, Finset.sum_mul], (Finset.prod_pow_eq_pow_sum ..).symm, Finset.sum_mul ..]

theorem norm_root (l : Local K) {Y : RealIsobaricSum K} (h : Has Y a) (v) : ‖root Y v‖ = 1 := by
  rw [root, norm_prod]
  exact Finset.prod_eq_one fun i _ => ((l _ v (LocalInverseRoots.eigen h i) _ _ _).2 ⟨rfl, rfl⟩).2.1

theorem triv (A : All K) : ∃ Y : RealIsobaricSum K, Has Y (ch 1) ∧ Y.rank = 1 ∧ cond Y = 0 ∧ root Y = 1 ∧ ∀ v, Y.HasIsobaricSatakeParameters v {1} := by
  obtain ⟨f, n, s⟩ := A.2.2.2
  obtain ⟨d, D, -⟩ := A.2.1.dif
  have e v := A.2.2.1 f v _ d (.of_forall fun v => ⟨_, s v⟩) (s v) D
  exact ⟨_, has_one (.of_forall s), by simpa [RealIsobaricSum.rank], by funext; simp [cond, e], by funext; simp [root, e], fun v => ⟨fun _ => {1}, fun _ => s v, by simp⟩⟩

omit [RankinSelbergDefinitions.AdeleTopologyProperties K] in
theorem rank_ind (ur : Main.Unramified K) (uq : Main.Unramified ℚ) {Y : RealIsobaricSum K} {F F₀ : RealIsobaricSum ℚ} (h : Has Y a) (hF : Has F (inductionToRat a)) (h₀ : Has F₀ (inductionToRat (ch 1 : Sys K))) : F.rank = Y.rank * F₀.rank := by
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨w, ⟨x, x₀⟩, y⟩ := ((hF.2.and h₀.2).and ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).down _ h.2)).exists
  obtain ⟨T, hT⟩ := LocalRootsTwistInduction.fib (K := K) w
  rw [← (LocalInverseRoots.sat uq hF x).2.1, ← (LocalInverseRoots.sat uq h₀ x₀).2.1]
  simp only [WhittakerExponentBound.ind, hT, finsum_mem_coe_finset, Multiset.card_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  simp [Function.comp_def, Polynomial.nthRoots, IsAlgClosed.card_roots_eq_natDegree, -map_one, ch, (LocalInverseRoots.sat ur h (y v (hT.ge hv))).2.1]

theorem places {P : Pl ℚ → Prop} (h : ∀ᶠ v in cofinite, P v) (w : Pl ℚ) : ∃ M₀ M₁ S T, IsPlacesOverModulus M₁ S ∧ IsPlacesOverModulus M₀ T ∧ M₀ ∣ M₁ ∧ S \ T = {w} ∧ ∀ v ∉ S, P v := by
  obtain ⟨e, he⟩ := rational_places_aux_one
  have := (numberFieldPlaces_residueCard_holds ℚ).2.1
  obtain ⟨u, hu⟩ := exists_ne w
  have ex (T : Finset (Pl ℚ)) (hT : u ∈ T) : IsPlacesOverModulus (∏ v ∈ T, (e.symm v : ℕ)) T := ⟨(e.symm u).2.two_le.trans (Nat.le_of_dvd (Finset.prod_pos fun v _ => (e.symm v).2.pos) (Finset.dvd_prod_of_mem _ hT)),
    e.surjective.forall.2 fun p => by
      simp only [((he p).2 _).1, p.2.prime.dvd_finset_prod_iff, Nat.prime_dvd_prime_iff_eq p.2 (e.symm _).2, Nat.Primes.coe_nat_inj, e.eq_symm_apply, exists_eq_right']⟩
  let T := insert u ((eventually_cofinite.1 h).toFinset.erase w)
  refine ⟨_, _, insert w T, T, ex _ (by simp [T]), ex _ (by simp [T]), Finset.prod_dvd_prod_of_subset _ _ _ (T.subset_insert w), Finset.insert_sdiff_cancel (by simp [T, hu.symm]), fun v hv => ?_⟩
  simp [T] at hv; tauto

end ind
open ind

theorem s_ind : St_ind := fun li K _ _ _ _ A Q lri t t' Y γ F F₀ h hF h₀ w => by
  obtain ⟨g, t⟩ := sums t
  obtain ⟨g', t'⟩ := sums t'
  obtain ⟨U, hU, u1, u2, u3, -⟩ := triv A
  obtain ⟨d, D, d0⟩ := A.2.1.dif
  obtain ⟨d', D', d0'⟩ := Q.2.1.dif
  obtain ⟨M₀, M₁, S₀, T, e1, e0, dv, hw, x⟩ := places (((hF.2.and d0').and (h₀.2.and d0')).and ((s_deg (dirichletMeanRulesImplication_holds s_chr) K).down _ ((h.2.and d0).and (hU.2.and d0)))) w
  obtain ⟨S, o⟩ := (numberFieldPlaces_aux_holds ℚ K).1 S₀
  have e : IsPlacesOverModulus M₁ S := ⟨e1.1, fun v => by rw [o, e1.2, mem_under]⟩
  have y v (hv : v ∉ S) := (x _ (mt (o v).2 hv)).2 v rfl
  have l := ((t e h D fun v hv => (y v hv).1).down e1 e).mul ((t' e1 h₀ D' fun v hv => (x v hv).1.2).pow Y.rank)
  have r := (t' e1 hF D' fun v hv => (x v hv).1.1).mul (((t e hU D fun v hv => (y v hv).2).down e1 e).pow Y.rank)
  have rk := rank_ind A.1.1 Q.1.1 h hF h₀
  rw [(lri _ (LocalInverseRoots.wa A.1.1 h)).2, ← (lri _ (LocalInverseRoots.wa A.1.1 hU)).2, u1, u2, u3, rk, pow_one, mul_comm (g' ^ _), pow_mul', one_mul, mul_assoc, add_comm (Y.rank * _)] at r
  obtain ⟨P, hP⟩ := LocalRootsTwistInduction.fib (K := K) w
  have n₀ := norm_root Q.2.1.loc h₀ w
  obtain ⟨a, b⟩ := cmp li l r e1 e0 dv hw (by simp [hP, n₀, norm_root A.2.1.loc h, finprod_mem_finset_eq_prod, -Set.mem_ofPred_eq]) (by simp [norm_root Q.2.1.loc hF])
  simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, Pi.one_apply, Pi.natCast_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, hP, finsum_mem_coe_finset, finprod_mem_coe_finset, nsmul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm _ (Y.rank : ℤ), ← Finset.mul_sum, zero_add, one_smul, Nat.cast_mul] at a b ⊢
  exact ⟨by linear_combination a, eq_div_of_mul_eq (pow_ne_zero _ (norm_ne_zero_iff.1 (n₀ ▸ one_ne_zero))) (by simpa using b)⟩

end GeneralLinearForms.EpsilonFactors₂
