import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Statements.PeriodBound.NodeJets
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.WittGrids.ReesTaylor
import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.PolynomialValues.TruncatedPolynomials

open NumberField MvPolynomial
noncomputable section
namespace TranscendenceDegreeOne.E.GW
open MumfordTateTateForms.LG MumfordTateTateForms.LG.Raw Classical MumfordTateTateForms.AW PeriodBoundConeSystems
open MumfordTateTateForms.AS (hd)
open MumfordTateTateForms (slotwiseTensorAction)
variable {n : ℕ} {S T Λ : Type} [CommRing S] [CommRing T] [CommRing Λ]
def vanI (n L : ℕ) (S : Type) [CommRing S] : Ideal (PS n S) where
  carrier := {F | Van L F}
  add_mem' a b β h := by rw [map_add, a β h, b β h, add_zero]
  zero_mem' _ _ := map_zero _
  smul_mem' c x a β h := by
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p e => ?_
    rw [a p.2 fun i => lt_of_le_of_lt (by rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 e]; simp) (h i), mul_zero]
theorem van_map {L} {f : S →+* T} (i : Function.Injective f) {F : PS n S} (h : Van L (MvPowerSeries.map f F)) : Van L F := fun β b =>
  i (by rw [map_zero, ← h β b, MvPowerSeries.coeff_map])
def shiftVariables (y : Fin n → S) : MvPolynomial (Fin n) S →ₐ[S] MvPolynomial (Fin n) S := aeval fun i => C (y i) + X i
theorem taylorAt_eq_coe_shift (y : Fin n → S) (P) : pat y P = (shiftVariables y P : PS n S) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [pat, shiftVariables, MvPowerSeries.algebraMap_apply]
  | add p q a b => simp [a, b]
  | mul_X p i a => rw [map_mul, map_mul, coe_mul, a]; simp [pat, shiftVariables]
theorem taylorAt_C (y : Fin n → S) (a) : pat y (C a) = .C a := by simp [pat, MvPowerSeries.algebraMap_apply]
theorem taylorAt_X (y : Fin n → S) (i) : pat y (X i) = .C (y i) + .X i := aeval_X _ _
theorem coeff_hasseDerivative (P : MvPolynomial (Fin n) S) (α β) : (hd α P).coeff β = (∏ i, (β i + α i).choose (α i) : ℕ) * P.coeff (β + α) := by
  have e : ∀ P : MvPolynomial (Fin n) S, hd α P = (JetModuleSystems.Vl.sh P).coeff α := fun P => by simp [hd, JetModuleSystems.Vl.sh, add_comm]
  rw [e]
  induction P using MvPolynomial.induction_on' with
  | add p q a b => simp [a, b, mul_add]
  | monomial m c =>
    rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul, coeff_smul, coeff_smul, coeff_smul, JetModuleSystems.Vl.sh_mon, coeff_monomial, coeff_monomial]
    by_cases h : m = β + α
    · subst h; simp [mul_comm]
    · rw [if_neg h]
      split_ifs with k
      · have : ¬α ≤ m := fun l => h (by rw [← k, tsub_add_cancel_of_le l])
        obtain ⟨i, hi⟩ := not_forall.1 this
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (not_le.1 hi), Nat.cast_zero])]; simp
      · simp
theorem coeff_taylorAt_hasseDeriv (y : Fin n → S) (P α β) : MvPowerSeries.coeff β (pat y (hd α P)) = (∏ i, (β i + α i).choose (α i) : ℕ) * MvPowerSeries.coeff (β + α) (pat y P) := by
  rw [taylorAt_eq_coe_shift, taylorAt_eq_coe_shift, coeff_coe, coeff_coe, ← coeff_hasseDerivative]
  refine congrArg (fun P : MvPolynomial (Fin n) S => P.coeff β) ?_
  rw [shiftVariables, aeval_def, eval_hasseDeriv_eq_coeff_taylor, hd]
  refine congrArg (fun P : MvPolynomial (Fin n) (MvPolynomial (Fin n) S) => P.coeff α) ?_
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q a b => rw [map_add, map_add, map_add, a, b]
  | mul_X p i a => rw [map_mul, map_mul, map_mul, a]; simp [add_assoc]
theorem ex_trunc (L) (F : PS n S) : ∃ P : MvPolynomial (Fin n) S, Van L (F - (P : PS n S)) := ⟨MvPowerSeries.trunc' S (Finsupp.equivFunOnFinite.symm fun _ => L) F, fun β b => by
  rw [map_sub, coeff_coe, MvPowerSeries.coeff_trunc', if_pos (Finsupp.le_def.2 fun i => (b i).le), sub_self]⟩
theorem van_span {L} {F : PS n S} (θ : PS n S →+* Λ) (h : ∀ i, θ (.X i) ^ L = 0) (a : Van L F) : θ F = 0 := by
  let G : Fin n → PS n S := fun i β => if e : ∃ i, L ≤ β i then if e.choose = i then MvPowerSeries.coeff β F else 0 else 0
  have : F = ∑ i, G i := MvPowerSeries.ext fun β => by
    rw [map_sum]
    show _ = ∑ i, if e : ∃ i, L ≤ β i then if e.choose = i then MvPowerSeries.coeff β F else 0 else 0
    split_ifs with e
    · simp
    · simpa using a β fun i => not_le.1 fun l => e ⟨i, l⟩
  rw [this, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨H, e⟩ : MvPowerSeries.X i ^ L ∣ G i := MvPowerSeries.X_pow_dvd_iff.2 fun β l => by
    show (if e : ∃ i, L ≤ β i then if e.choose = i then MvPowerSeries.coeff β F else 0 else 0) = 0
    split_ifs with e k
    · exact absurd (k ▸ e.choose_spec) (not_le.2 l)
    all_goals rfl
  rw [e, map_mul, map_pow, h, zero_mul]
theorem ex_ev (L) (s : S →+* Λ) (ε : Fin n → Λ) (h : ∀ i, ε i ^ L = 0) : ∃ ψ : PS n S →+* Λ, (∀ a, ψ (.C a) = s a) ∧ ∀ i, ψ (.X i) = ε i := by
  let π := (Ideal.Quotient.mk (vanI n L S)).comp (coeToMvPowerSeries.ringHom (σ := Fin n) (R := S))
  have su : Function.Surjective π := fun x => by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨P, e⟩ := ex_trunc L F
    exact ⟨P, (Ideal.Quotient.eq.2 e).symm⟩
  have k : RingHom.ker π ≤ RingHom.ker (eval₂Hom s ε) := fun P a => by
    have a : Van L (P : PS n S) := Ideal.Quotient.eq_zero_iff_mem.1 a
    rw [RingHom.mem_ker, coe_eval₂Hom, eval₂_eq']
    refine Finset.sum_eq_zero fun β b => ?_
    obtain ⟨i, hi⟩ := not_forall.1 fun l => mem_support_iff.1 b (a β l)
    rw [Finset.prod_eq_zero (f := fun i => ε i ^ β i) (Finset.mem_univ i) (pow_eq_zero_of_le (not_lt.1 hi) (h i)), mul_zero]
  have e := fun P => RingHom.liftOfSurjective_comp_apply π su ⟨_, k⟩ P
  exact ⟨(π.liftOfSurjective su ⟨_, k⟩).comp (Ideal.Quotient.mk _), fun a => by simpa [π] using e (C a), fun i => by simpa [π] using e (X i)⟩
theorem ex_int {V : Type} (r : S) (h : ∀ x : S, ∃ a : ℤ, r ∣ x - a) (P : MvPolynomial V S) :
    ∃ (Z : MvPolynomial V ℤ) (Q : _), Z.totalDegree ≤ P.totalDegree ∧ P = Z.map (Int.castRingHom _) + C r * Q := by
  choose a b e using h
  refine ⟨∑ m ∈ P.support, monomial m (a (P.coeff m)), ∑ m ∈ P.support, monomial m (b (P.coeff m)),
    totalDegree_finsetSum_le fun m k => (totalDegree_monomial_le _ _).trans (le_totalDegree k), ?_⟩
  rw [map_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine P.as_sum.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [map_monomial, C_mul_monomial, ← map_add, ← e]; simp
theorem ev_int {V : Type} (φ : S →+* T) (x : V → T) (Z : MvPolynomial V ℤ) : eval₂Hom φ x (Z.map (Int.castRingHom _)) = aeval x Z := by
  rw [eval₂Hom_map_hom, aeval_eq_eval₂Hom]; exact eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl
theorem hom_int {V : Type} (φ : S →+* T) (x : V → S) (Z : MvPolynomial V ℤ) : φ (aeval x Z) = aeval (fun i => φ (x i)) Z := by
  rw [map_aeval, aeval_eq_eval₂Hom]; exact eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl
variable {K₀ : IntermediateField ℚ ℂ} {g : ℕ} {Φ : Raw K₀ n g} {K : IntermediateField ℚ ℂ} {v : Plc K} {L : Lcl v} {z : Φ.T} {D : NodeJetData Φ K z}
theorem q0 (v : Plc K) : (v.p.1 : PS n v.k) = 0 := by
  rw [← map_natCast (MvPowerSeries.C.comp v.ρ), RingHom.comp_apply, show v.ρ v.p.1 = 0 from Ideal.Quotient.eq_zero_iff_mem.2 v.mem, map_zero]
theorem qw (v : Plc K) (w) : (v.p.1 : WittVector v.p.1 (PS n v.k)) ^ w ∈ VI _ _ w := pow_mem_verschiebungIdeal (q0 v) (natCast_mem_verschiebungIdeal_one (q0 v)) w
theorem ex_div (w : ℕ) (x : K) (h : ‖L.io x‖ ≤ ((v.p.1 : ℝ) ^ w)⁻¹) : ∃ c : L.O, (v.p.1 : K) ^ w * c = x := by
  have p : (0 : ℝ) < v.p.1 := by exact_mod_cast v.p.2.pos
  have p' : (v.p.1 : K) ≠ 0 := by exact_mod_cast v.p.2.ne_zero
  have e : ‖(v.p.1 : ℂ_[v.p.1])‖ = (v.p.1 : ℝ)⁻¹ := by rw [← Padic.norm_p, ← norm_algebraMap' ℂ_[v.p.1] (v.p.1 : ℚ_[v.p.1]), map_natCast]
  refine ⟨⟨x / v.p.1 ^ w, (L.io_le _).2 ?_⟩, by field_simp⟩
  have : ((x / v.p.1 ^ w : K) : ℂ) = x / v.p.1 ^ w := by simp
  rw [this, map_div₀, map_pow, map_natCast, norm_div, norm_pow, e, div_le_one (by positivity), inv_pow]; exact h
end GW
open GW MumfordTateTateForms.LG MumfordTateTateForms.AW Classical
theorem witt_nilpotent_points : WitnessStatement := fun K₀ n g l _ Φ K _ _ _ _ v L z D E δ w C φ d f H M M' P c m m' => by
  choose Z Q _ e using fun t => ex_int _ (L.int · w) (P t)
  choose _ _ h hφ hh using H
  choose a ha using fun r l t β b => ex_div w _ (hh r l M M' P t β c m m' b)
  let A : ℕ → _ → PS n L.O := fun r t β => if k : r < w ∧ ∀ i, β i < v.p.1 ^ r * M' then a r k.1 t β k.2 else 0
  choose B hB using fun t => gh_lift (w := w) (aeval (fun i => WittVector.teichmuller v.p.1 (pat E.y (X i))) (Z t))
    (fun r => pat E.y (expand (v.p.1 ^ r) (P t)) + v.p.1 ^ w * A r t) fun r l => (pow_dvd_pow _ l).trans
      ⟨pat E.y (expand (v.p.1 ^ r) (Q t)) + A r t, by
        have := (ev_int (S := L.O) MvPolynomial.C X (Z t)).symm
        rw [coe_eval₂Hom, eval₂_eta] at this
        rw [e t, ← this, hom_int]
        simp only [map_add, map_mul, map_pow, map_natCast, WittVector.ghostComponent_teichmuller]
        have k := hom_int ((pat E.y).comp (expand (v.p.1 ^ r))).toRingHom X (Z t)
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, expand_X, map_pow] at k
        rw [k]; ring⟩
  refine ⟨B, fun t => ?_, fun r l t => ?_⟩
  · have k := sub_mem_verschiebungIdeal_iff (j := w) (x := WittVector.map L.dn (B t)) (y := WittVector.map L.dn (aeval (fun i => WittVector.teichmuller v.p.1 (pat E.y (X i))) (Z t))) |>.2 fun i l => by
      obtain ⟨u, hu⟩ := (hB t i l).2
      rw [WittVector.map_coeff, WittVector.map_coeff, ← sub_eq_zero, ← map_sub, hu, map_mul, map_natCast, q0, zero_mul]
    rw [hom_int] at k
    simp only [WittVector.map_teichmuller, taylorAt_X, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X] at k
    rw [JetsIntegralAt.te, e t, ← coe_eval₂Hom, map_add, ev_int, map_mul, eval₂Hom_C, map_pow, map_natCast, ← sub_sub]
    exact sub_mem k (Ideal.mul_mem_right _ _ (qw v w))
  · have k := congrFun (hφ r l) t
    rw [Pi.smul_apply, smul_eq_mul] at k
    rw [← k, MumfordTateTateForms.slotwiseTensorAction, MumfordTateTateForms.slotwiseTensorAction, ← Finset.sum_sub_distrib]
    refine (vanI n _ K).sum_mem fun s _ => ?_
    rw [← mul_sub]
    refine Ideal.mul_mem_left _ _ fun β b => ?_
    have := ha r l s β b
    rw [map_sub] at this
    rw [(hB s r l).1, map_add, map_sub, map_add, map_mul, map_pow, map_natCast, ← map_natCast MvPowerSeries.C, ← map_pow, MvPowerSeries.coeff_C_mul,
      MvPowerSeries.coeff_map (φ := A r s), show MvPowerSeries.coeff β (A r s) = a r l s β b from dif_pos ⟨l, b⟩]
    exact (congrArg (fun x => _ + x - _) this).trans (by ring)

end TranscendenceDegreeOne.E
