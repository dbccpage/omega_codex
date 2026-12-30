import Gln.Functoriality.SmallRank.PadicGroups.TameDivisionAlgebra.ResidueFieldAction
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.LocalDivisionRamification
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.WeightsExist
import Gln.Functoriality.SmallRank.PadicGroups.Steinberg.ExistenceAndTwists
import Gln.Functoriality.SmallRank.Algebra.CentralSimpleAlgebras.ReducedNormAbsoluteValue
section

open Polynomial DefiniteUnitaryGroup

namespace TameTaylorWilesSystems.UnitaryFormsExistence
variable {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
  [NormedDivisionRing D] [IsUltrametricDist D] [NormedAlgebra k D] [FiniteDimensional k D]
  {F κ : Type} [Field F] [Field κ] [Algebra F κ] [Fintype F] [Fintype κ] (r : Res k F) (ρ : Res D κ)
  (hρ : ∀ a, ρ.red (inc D a) = algebraMap F κ (r.red a))
  (H1 : ∀ x : D, ‖x‖ ≤ 1 → ∀ i, ‖(minpoly k x).coeff i‖ ≤ 1) {n : ℕ}

set_option linter.unusedSectionVars false

include hρ H1 in
theorem exists_min' (hn : 0 < n) (u : closedUnitBallSubring₉ k) (a : κ) (hd : (minpoly F a).natDegree = n)
    (hf : Module.finrank F κ = n) (hu : r.red u = Algebra.norm F a) :
    ∃ x : D, (minpoly k x).natDegree = n ∧ (-1) ^ n * (minpoly k x).coeff 0 = u := by
  have hi : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  have hc : (Algebra.lmul F κ a).charpoly = minpoly F a := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (LinearMap.charpoly_monic _) ?_ ?_
    · rw [← minpoly.algHom_eq _ (Algebra.lmul_injective (R := F)) a]
      exact LinearMap.minpoly_dvd_charpoly _
    · rw [LinearMap.charpoly_natDegree, hf, hd]
  have h0 : r.red u = (-1) ^ n * (minpoly F a).coeff 0 := by
    rw [hu, Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff, hf, ← hc]
  obtain ⟨p, h1, h2, h3⟩ := lifts_and_natDegree_eq_and_monic (f := r.red) (p := minpoly F a)
    ((lifts_iff_coeff_lifts _).2 fun i => r.surj _) (minpoly.monic hi)
  let g := p + C ((-1) ^ n * u - p.coeff 0)
  have hg : g.IsMonicOfDegree n :=
    IsMonicOfDegree.add_right ⟨h2.trans hd, h3⟩ (by rw [natDegree_C]; exact hn)
  have hs : ((-1 : F) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have hg1 : g.map r.red = minpoly F a := by
    rw [Polynomial.map_add, h1, map_C, map_sub, map_mul, h0, ← coeff_map, h1, map_pow, map_neg, map_one,
      ← mul_assoc, hs]
    simp
  obtain ⟨x, hx1, hx2⟩ := hensel r ρ hρ g a (by rw [hg1, minpoly.aeval]) (by
    rw [hg1]
    exact (Algebra.IsSeparable.isSeparable F a).aeval_derivative_ne_zero (minpoly.aeval _ _))
  have h4 := deg_red_le r ρ hρ H1 x
  rw [hx1, hd] at h4
  have h5 : g.map (closedUnitBallSubring₉ k).subtype = minpoly k (x : D) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      (hg.monic.map _) (minpoly.dvd _ _ ?_) ?_
    · rw [← coe_unitBallEval, hx2]; rfl
    · rwa [hg.monic.natDegree_map, hg.natDegree_eq]
  refine ⟨x, by rw [← h5, hg.monic.natDegree_map, hg.natDegree_eq], ?_⟩
  have h6 : g.coeff 0 = (-1) ^ n * u := by rw [coeff_add, coeff_C_zero, add_sub_cancel]
  rw [← h5, coeff_map, h6]
  simp [← mul_assoc, ← mul_pow]

include hρ H1 in
theorem norm_surj' (hn : 0 < n) (hf : Module.finrank F κ = n) (N : D → k)
    (hm : ∀ x y, N (x * y) = N x * N y)
    (hN : ∀ x, (minpoly k x).natDegree = n → N x = (-1) ^ n * (minpoly k x).coeff 0)
    (u : k) (hu : ‖u‖ = 1) : ∃ x, N x = u := by
  have key : ∀ (u : closedUnitBallSubring₉ k) (a : κ), (minpoly F a).natDegree = n → r.red u = Algebra.norm F a →
      ∃ x, N x = u := fun u a ha hu => by
    obtain ⟨x, h1, h2⟩ := exists_min' r ρ hρ H1 hn u a ha hf hu
    exact ⟨x, (hN x h1).trans h2⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := κˣ)
  have htop : IntermediateField.adjoin F {(g : κ)} = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx : x = 0
    · rw [hx]; exact zero_mem _
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 (hg (Units.mk0 x hx))
    have e : x = (g : κ) ^ i := by
      rw [← Units.val_zpow_eq_zpow_val, hi, Units.val_mk0]
    rw [e]
    exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (g : κ)) i
  have hgp : (minpoly F (g : κ)).natDegree = n := by
    rw [← hf]; exact (Field.primitive_element_iff_minpoly_natDegree_eq F _).1 htop
  obtain ⟨w0, hw0⟩ := r.surj (Algebra.norm F (g : κ))
  obtain ⟨y, hy⟩ := key w0 g hgp hw0
  lift u to closedUnitBallSubring₉ k using hu.le
  obtain ⟨a, ha⟩ := FiniteField.norm_surjective F κ (r.red u)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [Algebra.norm_zero] at ha
    exact r.ne.2 hu ha.symm
  obtain ⟨i, hi⟩ := (mem_powers_iff_mem_zpowers (x := g) (y := Units.mk0 a ha0)).2 (hg _)
  have hpos := orderOf_pos g
  obtain ⟨j, hj⟩ : ∃ j : ℕ, g ^ (j + 1) = Units.mk0 a ha0 :=
    ⟨i + orderOf g - 1, by rw [Nat.sub_add_cancel (by omega), pow_add, pow_orderOf_eq_one, mul_one]; exact hi⟩
  have hga : (g : κ) ^ (j + 1) = a := by rw [← Units.val_pow_eq_pow_val, hj, Units.val_mk0]
  have hN0 : Algebra.norm F (g : κ) ≠ 0 := Algebra.norm_ne_zero_iff.2 g.ne_zero
  have hw1 : ‖(w0 : k)‖ = 1 := r.ne.1 (hw0 ▸ hN0)
  have hw2 : (w0 : k) ^ j ≠ 0 := pow_ne_zero _ (by rw [← norm_ne_zero_iff, hw1]; simp)
  let vb : closedUnitBallSubring₉ k := ⟨(u : k) / (w0 : k) ^ j, by
    change ‖_‖ ≤ 1; rw [norm_div, norm_pow, hu, hw1]; simp⟩
  have hv : vb * w0 ^ j = u := Subtype.ext (by
    simp only [vb, Subring.coe_mul, Subring.coe_pow]; exact div_mul_cancel₀ _ hw2)
  have hred : r.red vb = Algebra.norm F (g : κ) := by
    have h1 := congrArg r.red hv
    rw [map_mul, map_pow, ← ha, ← hga, map_pow, hw0, pow_succ] at h1
    exact mul_right_cancel₀ (pow_ne_zero _ hN0) (h1.trans (mul_comm _ _))
  obtain ⟨x, hx⟩ := key vb g hgp hred
  have hp : ∀ m : ℕ, N (x * y ^ m) = N x * (w0 : k) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← mul_assoc, hm, ih, hy, pow_succ, mul_assoc]
  refine ⟨x * y ^ j, ?_⟩
  rw [hp, hx, ← hv]; rfl

include hρ in
theorem exists_frob' (hn : 0 < n) (hf : Module.finrank F κ = n)
    (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a) (P : Dˣ)
    (hP : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ = ‖(P : D)‖ ^ m) :
    ∃ s : ℕ, s.Coprime n ∧ ∀ t, ρ.red (cjD P t) = ρ.red t ^ Fintype.card F ^ s := by
  obtain ⟨σs, hσs⟩ := BaseChangeAndInduction.T.exists_sig r ρ hρ
  have hord : orderOf (σs P) = n :=
    (BaseChangeAndInduction.T.order_of_fix _ (BaseChangeAndInduction.T.fixed_sig r ρ hρ hc σs hσs P hP)).trans hf
  obtain ⟨s, hs⟩ := (FiniteField.bijective_frobeniusAlgHom_pow F κ).2 (σs P).toAlgHom
  have h1 : ∀ x : κ, σs P x = x ^ Fintype.card F ^ (s : ℕ) := fun x => by
    change (σs P).toAlgHom x = _
    rw [← hs, AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]
  refine ⟨s, ?_, fun t => by rw [← hσs, h1]⟩
  have hpow : ∀ (m : ℕ) (x : κ), (σs P ^ m) x = x ^ Fintype.card F ^ ((s : ℕ) * m) := fun m => by
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ, AlgEquiv.mul_apply, h1, ih, ← pow_mul, ← pow_add]
      ring_nf
  set g := Nat.gcd s n with hg
  have hgn : g ∣ n := Nat.gcd_dvd_right _ _
  have hgs : g ∣ s := Nat.gcd_dvd_left _ _
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hn
  have hcard : Fintype.card κ = Fintype.card F ^ n := by rw [Module.card_eq_pow_finrank (K := F), hf]
  have h2 : σs P ^ (n / g) = 1 := AlgEquiv.ext fun x => by
    rw [hpow, AlgEquiv.one_apply]
    obtain ⟨c, hc⟩ := hgs
    have e : (s : ℕ) * (n / g) = n * c := by
      rw [hc, mul_comm g c, mul_assoc, Nat.mul_div_cancel' hgn, mul_comm]
    rw [e, pow_mul, ← hcard, FiniteField.pow_card_pow]
  have h3 := orderOf_dvd_of_pow_eq_one h2
  rw [hord] at h3
  have h4 : 0 < n / g := Nat.div_pos (Nat.le_of_dvd hn hgn) hg0
  have h5 := Nat.le_of_dvd h4 h3
  have h6 := Nat.div_mul_cancel hgn
  change g = 1
  nlinarith

end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped NumberField TensorProduct Valued
open Polynomial IsDedekindDomain NumberField AutomorphyLiftingStatement DefiniteUnitaryGroup

namespace TameTaylorWilesSystems.UnitaryFormsExistence

theorem divMain {k D : Type} [NontriviallyNormedField k] [IsUltrametricDist k] [ProperSpace k]
    [DivisionRing D] [Algebra k D] [FiniteDimensional k D] {F : Type} [Field F] [Fintype F]
    (r : Res k F) {n : ℕ} (hn : 0 < n) (hd : Module.finrank k D = n ^ 2) (hu : IsUnit (n : k))
    (ex : ∀ x : D, ∃ q, IsPrd n k x q) (root : ∀ (x : D) q, IsPrd n k x q → aeval x q = 0)
    (mul : ∀ x y : D, reducedNorm₂ n k (x * y) = reducedNorm₂ n k x * reducedNorm₂ n k y)
    (hc : ∀ x : D, (∀ y, x * y = y * x) → ∃ a, x = algebraMap k D a)
    (π : k) (h0 : π ≠ 0) (hπ : ∀ c : k, c ≠ 0 → ∃ m : ℤ, ‖c‖ = ‖π‖ ^ m) :
    ∃ (O : Subring D) (P : Dˣ) (κ : Type) (_ : Field κ) (_ : Fintype κ) (red : O →+* κ) (s : ℕ),
      (∀ x, x ∈ O ↔ ‖reducedNorm₂ n k x‖ ≤ 1) ∧ @IsOpen _ (moduleTopology k D) (O : Set D) ∧
      @IsCompact _ (moduleTopology k D) (O : Set D) ∧ ‖reducedNorm₂ n k (P : D)‖ = ‖π‖ ∧
      Fintype.card κ = Fintype.card F ^ n ∧ Function.Surjective red ∧
      (∀ x : O, red x = 0 ↔ ‖reducedNorm₂ n k (x : D)‖ < 1) ∧ s.Coprime n ∧
      (∀ x y : O, (y : D) * P = P * x → red y = red x ^ Fintype.card F ^ s) ∧
      (∀ (x : O) (a : k), (x : D) = algebraMap _ _ a → red x ^ Fintype.card F = red x) ∧
      ∀ u : k, ‖u‖ = 1 → ∃ x : D, reducedNorm₂ n k x = u := by
  obtain ⟨a, a1, a2, a3, H1⟩ := exists_abs hn hd hu ex mul
  let _ : NormedDivisionRing D :=
    { toDivisionRing := inferInstance, __ := a.toNormedRing, norm_mul := a.map_mul }
  have : IsUltrametricDist D := IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm a2
  let _ : NormedAlgebra k D :=
    { toAlgebra := inferInstance
      norm_smul_le := fun c x => by
        rw [Algebra.smul_def, norm_mul]
        exact (congrArg (· * ‖x‖) (a3 c)).le }
  change ∀ x : D, ‖x‖ ^ n = _ at a1
  have := FiniteDimensional.proper k D
  have hmt : IsModuleTopology k D := isModuleTopologyOfFiniteDimensional
  rw [← eq_moduleTopology k D]
  obtain ⟨κ, _, _, ⟨ρ⟩⟩ := exists_res D
  obtain ⟨φ, hρ⟩ := exists_alg r ρ
  let _ := φ.toAlgebra
  have hdv : ∀ (x : D) q, IsPrd n k x q → minpoly k x ∣ q := fun x q h => minpoly.dvd _ _ (root x q h)
  have H2 : ∀ x : D, (minpoly k x).natDegree ≤ n := fun x => by
    obtain ⟨q, h⟩ := ex x
    exact (natDegree_le_of_dvd (hdv x q h) h.1.ne_zero).trans_eq (natDegree_eq_of_isPrd hn hd h)
  have H3 : ∀ x : D, x ≠ 0 → ∃ m : ℤ, ‖x‖ ^ n = ‖π‖ ^ m := fun x hx => by
    rw [a1]
    apply hπ
    rw [← norm_ne_zero_iff, ← a1]
    exact pow_ne_zero _ (norm_ne_zero_iff.2 hx)
  obtain ⟨hf, P, hP⟩ : Module.finrank F κ = n ∧ ∃ P : D, ‖P‖ ^ n = ‖π‖ := by
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · exact e_f r ρ hρ H1 H2 h1 hd π h0 H3
    have e1 : n = 1 := by omega
    subst e1
    refine ⟨le_antisymm ?_ Module.finrank_pos, algebraMap k D π, by simp⟩
    obtain ⟨x, hx⟩ := exists_gen (F := F) ρ
    exact hx ▸ (deg_red_le r ρ hρ H1 x).trans (H2 _)
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow hn.ne', eq_comm, norm_eq_zero] at hP
    exact h0 hP
  obtain ⟨s, hs, hs'⟩ := exists_frob' r ρ hρ hn hf hc (Units.mk0 P hP0) fun x hx => by
    obtain ⟨m, h⟩ := H3 x hx
    refine ⟨m, ?_⟩
    rw [← pow_left_inj₀ (norm_nonneg _) (zpow_nonneg (norm_nonneg _) _) hn.ne', h, ← hP,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
    rfl
  have hb : (closedUnitBallSubring₉ D : Set D) = Metric.closedBall 0 1 :=
    Set.ext fun x => mem_closedBall_zero_iff.symm
  refine ⟨closedUnitBallSubring₉ D, Units.mk0 P hP0, κ, ‹_›, ‹_›, ρ.red, s, fun x => ?_, ?_, ?_, ?_, ?_, ρ.surj,
    fun x => ?_, hs, fun x y h => ?_, fun x c h => ?_,
    norm_surj' r ρ hρ H1 hn hf _ mul fun x hx => ?_⟩
  · rw [← a1, pow_le_one_iff_of_nonneg (norm_nonneg _) hn.ne']; rfl
  · rw [hb]; exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  · rw [hb]; exact isCompact_closedBall _ _
  · rw [← a1]; exact hP
  · rw [Module.card_eq_pow_finrank (K := F), hf]
  · rw [ρ.ker, ← a1, pow_lt_one_iff_of_nonneg (norm_nonneg _) hn.ne']
  · rw [← hs']
    refine congrArg _ (Subtype.ext ?_)
    rw [coe_unitBallConj, ← h, Units.mul_inv_cancel_right]
  · have hc1 : ‖c‖ ≤ 1 := by rw [← norm_algebraMap' D, ← h]; exact norm_coe_closedUnitBallSubring_le_one x
    have e : x = inc D ⟨c, hc1⟩ := Subtype.ext h
    rw [e, hρ, ← map_pow, FiniteField.pow_card]
  · obtain ⟨q, h⟩ := ex x
    rw [reducedNorm_eq_neg_one_pow_mul_coeff_zero₃ hu h, eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral x)) h.1 (hdv x q h)
      (by rw [natDegree_eq_of_isPrd hn hd h, hx])]

end TameTaylorWilesSystems.UnitaryFormsExistence

namespace TameTaylorWilesSystems

theorem locDiv : ∀ (n : ℕ) (E : Type) [Field E] [NumberField E] [IsCMField E]
    (B : Type) [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
    (w : Pl E), 0 < n → Algebra.IsCentral E B → Module.finrank E B = n ^ 2 → ReducedNormProperties n E B →
    (∀ x : LocalAlgebraAt B w, x ≠ 0 → IsUnit x) → Nonempty (LocDiv n B w) := by
  intro n E _ _ _ B _ _ _ _ _ w hn _ hd nf hdiv
  have := res_fin w
  have := Fintype.ofFinite (IsLocalRing.ResidueField (w.adicCompletionIntegers E))
  have hF := card_res w
  rw [Nat.card_eq_fintype_card] at hF
  have := properSpace_adicCompletion₂ w
  obtain ⟨r⟩ := nonempty_residueData_adicCompletion w
  obtain ⟨π, hπ⟩ := exists_unif w
  have h0 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; exact WithZero.exp_ne_zero hπ.symm
  have : Nontrivial (LocalAlgebraAt B w) := Module.nontrivial_of_finrank_pos (R := Ew E w)
    (by rw [Module.finrank_baseChange, hd]; positivity)
  let _ : DivisionRing (LocalAlgebraAt B w) := DivisionRing.ofIsUnitOrEqZero fun x =>
    or_iff_not_imp_right.2 (hdiv x)
  obtain ⟨O, P, κ, _, _, red, s, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
    UnitaryFormsExistence.divMain (k := Ew E w) (D := LocalAlgebraAt B w) r hn
      (by rw [← hd]; exact Module.finrank_baseChange) (unit_n E _ hn) (nf.ex _) (nf.root _)
      (nf.mul _) exists_eq_algebraMap_of_central_baseChange π h0 (nzpow hπ)
  rw [hF] at h5 h9 h10
  exact ⟨⟨O, P, κ, red, s, fun x => (h1 x).trans (nle _), h2, h3, ((neq _ _).1 h4).trans hπ, h5, h6,
    fun x => (h7 x).trans (nlt _), h8, h9, h10,
    fun u hu => h11 u (by rw [← norm_one (α := Ew E w), neq, hu, map_one])⟩⟩

end TameTaylorWilesSystems

end
section

open scoped NumberField TensorProduct Matrix Topology Classical UnitaryBaseChange
open NumberField Filter
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E}

def reducedNormMonoidHom (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) (w : AutomorphyLiftingStatement.Pl E) : DefiniteUnitaryGroup.LocalAlgebraAt B w →* DefiniteUnitaryGroup.Ew E w where
  toFun := DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w)
  map_one' := nf.one _
  map_mul' := nf.mul _

def reducedNormUnitsHom (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) (w : AutomorphyLiftingStatement.Pl E) : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* (DefiniteUnitaryGroup.Ew E w)ˣ := Units.map (reducedNormMonoidHom nf w)

theorem coe_reducedNormUnitsHom (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) (w : AutomorphyLiftingStatement.Pl E) (x : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) :
    (reducedNormUnitsHom nf w x : DefiniteUnitaryGroup.Ew E w) = DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) (x : DefiniteUnitaryGroup.LocalAlgebraAt B w) := rfl

variable (E) in
def vE (w : AutomorphyLiftingStatement.Pl E) : (DefiniteUnitaryGroup.Ew E w)ˣ →* Multiplicative ℤ :=
  WithZero.unitsWithZeroEquiv.toMonoidHom.comp
    (Units.map (Valued.v : Valuation (DefiniteUnitaryGroup.Ew E w) (WithZero (Multiplicative ℤ))).toMonoidWithZeroHom.toMonoidHom)

theorem coe_vE_eq_valued (w : AutomorphyLiftingStatement.Pl E) (z : (DefiniteUnitaryGroup.Ew E w)ˣ) :
    ((vE E w z : Multiplicative ℤ) : (WithZero (Multiplicative ℤ))) = Valued.v (z : DefiniteUnitaryGroup.Ew E w) := by
  simp [vE, WithZero.coe_unitsWithZeroEquiv_eq_units_val]

def twR (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) {w : AutomorphyLiftingStatement.Pl E} {d : ℕ} (r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ)
    (χ : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ) : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ where
  toFun x := (χ (reducedNormUnitsHom nf w x) : ℂ) • r x
  map_one' := by simp
  map_mul' x y := by
    show (χ (reducedNormUnitsHom nf w (x * y)) : ℂ) • r (x * y) = ((χ (reducedNormUnitsHom nf w x) : ℂ) • r x) * ((χ (reducedNormUnitsHom nf w y) : ℂ) • r y)
    rw [map_mul, map_mul, Units.val_mul, map_mul, smul_mul_smul_comm]

theorem match_det (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) {w : AutomorphyLiftingStatement.Pl E} (g : GLv (Fin N) w) (g' : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ)
    (h : DefiniteUnitaryGroup.Match g g') : Matrix.GeneralLinearGroup.det g = reducedNormUnitsHom nf w g' := by
  refine Units.ext ?_
  have hex : ∃ q, DefiniteUnitaryGroup.IsPrd N (DefiniteUnitaryGroup.Ew E w) (g' : DefiniteUnitaryGroup.LocalAlgebraAt B w) q := ⟨_, h.2⟩
  rw [coe_reducedNormUnitsHom, Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin,
    DefiniteUnitaryGroup.reducedNorm₂, dif_pos hex, nf.uniq _ _ _ _ (Classical.choose_spec hex) h.2]

theorem ball_one {w : AutomorphyLiftingStatement.Pl E} (x : DefiniteUnitaryGroup.Ew E w) (h : ‖x - 1‖ < 1) : Valued.v x = 1 := by
  have h1 : ‖x‖ = ‖(1 : DefiniteUnitaryGroup.Ew E w)‖ := by
    have e : x = 1 + (x - 1) := by ring
    rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [norm_one]; exact h.ne'), norm_one]
    exact max_eq_left h.le
  rw [DefiniteUnitaryGroup.neq] at h1
  rw [h1, map_one]

theorem nhds_v1 (w : AutomorphyLiftingStatement.Pl E) : {x : DefiniteUnitaryGroup.Ew E w | Valued.v x = 1} ∈ 𝓝 (1 : DefiniteUnitaryGroup.Ew E w) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds (1 : DefiniteUnitaryGroup.Ew E w) one_pos) fun x hx =>
    ball_one x (by rwa [Metric.mem_ball, dist_eq_norm] at hx)

variable {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem local_twist_of_supercuspidal_transfer (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) (l : UnitaryBaseChange.HighestWeightDatum A) {π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)}
    {w : AutomorphyLiftingStatement.Pl E} {σ : Rp (GLv (Fin N) w)} (hσ : AutomorphicRepresentationsGL.SC σ) {d : ℕ} {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ}
    (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r) (hJL : SimpleTraceFormula.JLs (v := w) (fun g => (r g).trace) σ) (χ : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ)
    (hχ : ∀ u : (DefiniteUnitaryGroup.Ew E w)ˣ, Valued.v (u : DefiniteUnitaryGroup.Ew E w) = 1 → χ u = 1) (hcont : Continuous χ)
    (φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (h0 : φ ≠ 0) (hπ : ∀ y, φ y ∈ π')
    (hint : ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, φ (twR nf r χ (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (φ y)) :
    ∃ σ' : Rp (GLv (Fin N) w), UnitaryBaseChange.LocalJacquetLanglandsComponent π' w σ' ∧ DefiniteUnitaryGroup.IsUnramifiedTwist σ' σ := by
  refine ⟨AutomorphicRepresentationsGL.twC σ (χ.comp Matrix.GeneralLinearGroup.det), ⟨⟨hσ.1, LocalCoefficients.SteinbergJacquetFiltration.good_twist_det hσ.2.1 hcont, fun c hc y => ?_⟩,
    d, twR nf r χ, ⟨?_, hr.2.1, fun V hV => hr.2.2 V fun g v hv => ?_⟩, ?_, φ, h0, hπ, hint⟩,
    χ, hχ, LinearEquiv.refl ℂ _, fun g y => rfl⟩
  · refine Submodule.span_mono ?_ (hσ.2.2 c hc y)
    rintro _ ⟨u, hu, y', rfl⟩
    refine ⟨u, hu, y', ?_⟩
    show _ = ((χ (Matrix.GeneralLinearGroup.det u) : ℂ) • σ.π u) y' - y'
    rw [show Matrix.GeneralLinearGroup.det u = 1 from Units.ext (SymplecticTransfer.mem_unipotentRadicalGL.1 hu).det]; simp
  · haveI : IsModuleTopology (AdelicSymplecticBasics.Fv E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
    have : IsTopologicalRing (DefiniteUnitaryGroup.LocalAlgebraAt B w) := IsModuleTopology.isTopologicalRing (AdelicSymplecticBasics.Fv E w) _
    change IsOpen ((twR nf r χ).ker : Set (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ)
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    have h1 : {g : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ | r g = 1} ∈ 𝓝 1 := hr.1.mem_nhds (map_one r)
    have e : (UnitaryBaseChange.topologicalSpace_localAlgebra B w : TopologicalSpace (DefiniteUnitaryGroup.LocalAlgebraAt B w)) = moduleTopology (DefiniteUnitaryGroup.Ew E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := rfl
    have hc : Continuous fun x : DefiniteUnitaryGroup.LocalAlgebraAt B w => DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x := by
      rw [e]; exact nf.cont (DefiniteUnitaryGroup.Ew E w)
    have h2 : {x : DefiniteUnitaryGroup.LocalAlgebraAt B w | Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x) = 1} ∈ 𝓝 (1 : DefiniteUnitaryGroup.LocalAlgebraAt B w) :=
      hc.continuousAt.preimage_mem_nhds (by rw [nf.one (DefiniteUnitaryGroup.Ew E w)]; exact nhds_v1 w)
    have h3 : Units.val ⁻¹' {x : DefiniteUnitaryGroup.LocalAlgebraAt B w | Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x) = 1} ∈ 𝓝 (1 : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) :=
      (Units.continuous_val.continuousAt (x := (1 : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ))).preimage_mem_nhds (by rw [Units.val_one]; exact h2)
    filter_upwards [h1, h3] with g a b
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    have e2 : twR nf r χ g = (χ (reducedNormUnitsHom nf w g) : ℂ) • r g := rfl
    have e3 : χ (reducedNormUnitsHom nf w g) = 1 := hχ _ b
    rw [e2, e3, show r g = 1 from a, Units.val_one, one_smul]
  · have e : r g *ᵥ v = ((χ (reducedNormUnitsHom nf w g) : ℂ)⁻¹) • (twR nf r χ g *ᵥ v) := by
      simp only [twR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.smul_mulVec, smul_smul]
      rw [inv_mul_cancel₀ (Units.ne_zero _), one_smul]
    rw [e]
    exact V.smul_mem _ (hV g v hv)
  · obtain ⟨a, ha, H⟩ := hJL
    refine ⟨a, ha, fun g g' hm => ?_⟩
    have := LocalCoefficients.SteinbergJacquetFiltration.hasChar_tw (H g g' hm) (LocalCoefficients.SteinbergJacquetFiltration.nh hcont)
    convert this using 1
    show a * ((χ (reducedNormUnitsHom nf w g') : ℂ) • r g').trace = (χ (Matrix.GeneralLinearGroup.det g) : ℂ) * (a * (r g').trace)
    rw [Matrix.trace_smul, match_det nf g g' hm, smul_eq_mul]
    ring

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
section

open scoped NumberField TensorProduct Matrix Topology Classical DefiniteUnitaryGroup UnitaryBaseChange
open NumberField Filter
open AutomorphicComparison (Rp GLv)
open WeilDeligneTheory (Mat)
open DefiniteUnitaryGroup (FiniteAdelicUnitaryGroup₄ LocalUnitarySubgroup₂ RationalPoints prG jG Datum act)

namespace TameTaylorWilesSystems.UnitaryFormsExistence
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
  {B : Type} [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B] [FiniteDimensional E B]
  {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem vE_eq_one_iff_valued_eq_one {w : AutomorphyLiftingStatement.Pl E} (z : (DefiniteUnitaryGroup.Ew E w)ˣ) : vE E w z = 1 ↔ Valued.v (z : DefiniteUnitaryGroup.Ew E w) = 1 := by
  rw [← coe_vE_eq_valued, ← WithZero.coe_one, WithZero.coe_inj]

theorem nhds_units_v1 (w : AutomorphyLiftingStatement.Pl E) :
    Units.val ⁻¹' {z : DefiniteUnitaryGroup.Ew E w | Valued.v z = 1} ∈ 𝓝 (1 : (DefiniteUnitaryGroup.Ew E w)ˣ) :=
  (Units.continuous_val.continuousAt (x := (1 : (DefiniteUnitaryGroup.Ew E w)ˣ))).preimage_mem_nhds
    (by rw [Units.val_one]; exact nhds_v1 w)

def unramifiedChar₂ (w : AutomorphyLiftingStatement.Pl E) (c : ℂˣ) : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ := (zpowersHom ℂˣ c⁻¹).comp (vE E w)

theorem unramifiedChar_eq_one_of_valuation_eq_one (w : AutomorphyLiftingStatement.Pl E) (c : ℂˣ) (u : (DefiniteUnitaryGroup.Ew E w)ˣ) (h : Valued.v (u : DefiniteUnitaryGroup.Ew E w) = 1) :
    unramifiedChar₂ w c u = 1 := by
  rw [unramifiedChar₂, MonoidHom.comp_apply, (vE_eq_one_iff_valued_eq_one u).2 h, map_one]

theorem continuous_unramifiedChar (w : AutomorphyLiftingStatement.Pl E) (c : ℂˣ) : Continuous (unramifiedChar₂ w c) := by
  refine continuous_of_continuousAt_one _ ?_
  refine (tendsto_const_nhds (x := unramifiedChar₂ w c 1)).congr' ?_
  filter_upwards [nhds_units_v1 w] with u hu
  rw [map_one, unramifiedChar_eq_one_of_valuation_eq_one w c u hu]

set_option maxHeartbeats 800000 in
theorem exists_twist (hD : Datum B N C S) {F : DefiniteUnitaryGroup.Frame N B C S} (FF : DefiniteUnitaryGroup.FrameFacts F) (hN : 0 < N)
    (l : UnitaryBaseChange.HighestWeightDatum A) {π' : Submodule ℂ (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)} (hπ' : UnitaryBaseChange.ConstA l π') {w : AutomorphyLiftingStatement.Pl E} (hw : w ∈ S)
    {d : ℕ} {r : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Mat d ℂ} (hr : SimpleTraceFormula.IsIrreducibleSmoothDivisionRep r)
    (j' : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) (hj0 : j' ≠ 0) (hjπ : ∀ y, j' y ∈ π')
    (hjK : ∀ g ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w, ∀ y, j' (r (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (j' y)) :
    ∃ (nf : DefiniteUnitaryGroup.ReducedNormProperties N E B) (χ : (DefiniteUnitaryGroup.Ew E w)ˣ →* ℂˣ),
      (∀ u : (DefiniteUnitaryGroup.Ew E w)ˣ, Valued.v (u : DefiniteUnitaryGroup.Ew E w) = 1 → χ u = 1) ∧ Continuous χ ∧
      ∃ φ : (Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), φ ≠ 0 ∧ (∀ y, φ y ∈ π') ∧
        ∀ g ∈ LocalUnitarySubgroup₂ B C w, ∀ y, φ (twR nf r χ (prG C w g) *ᵥ y) = act UnitaryBaseChange.t1 g (φ y) := by
  have nf : DefiniteUnitaryGroup.ReducedNormProperties N E B := DefiniteUnitaryGroup.reducedNormStatement_holds N E B hN hD.central hD.dim
  obtain ⟨L⟩ := TameTaylorWilesSystems.locDiv N E B w hN hD.central hD.dim nf (hD.div w hw)
  obtain ⟨ι, hιc, hιr, hι, -⟩ := FF.iota w (hD.spl w hw).1
  have := FF.top
  let vD : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ →* Multiplicative ℤ := (vE E w).comp (reducedNormUnitsHom nf w)
  let O1 := vD.ker
  have mO1 : ∀ x, x ∈ O1 ↔ Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) (x : DefiniteUnitaryGroup.LocalAlgebraAt B w)) = 1 := fun x => by
    rw [MonoidHom.mem_ker]; exact vE_eq_one_iff_valued_eq_one _
  have hO1n : O1.Normal := MonoidHom.normal_ker _
  have hkn : r.ker.Normal := MonoidHom.normal_ker _
  have hKD : ∀ u ∈ O1, ι u ∈ DefiniteUnitaryGroup.LocalReducedNormUnitSet B N C w := fun u hu =>
    ⟨hιr ▸ ⟨u, rfl⟩, by rw [hι]; exact (mO1 u).1 hu⟩
  have hjO : ∀ u ∈ O1, ∀ y, j' (r u *ᵥ y) = act UnitaryBaseChange.t1 (ι u) (j' y) := fun u hu y => by
    have := hjK _ (hKD u hu) y; rwa [hι] at this
  have hO1o : IsOpen (O1 : Set (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) := by
    have e : (UnitaryBaseChange.topologicalSpace_localAlgebra B w : TopologicalSpace (DefiniteUnitaryGroup.LocalAlgebraAt B w)) = moduleTopology (DefiniteUnitaryGroup.Ew E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := rfl
    have : IsModuleTopology (AdelicSymplecticBasics.Fv E w) (DefiniteUnitaryGroup.LocalAlgebraAt B w) := ⟨rfl⟩
    have : IsTopologicalRing (DefiniteUnitaryGroup.LocalAlgebraAt B w) := IsModuleTopology.isTopologicalRing (AdelicSymplecticBasics.Fv E w) _
    have hc : Continuous fun x : DefiniteUnitaryGroup.LocalAlgebraAt B w => DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x := by
      rw [e]; exact nf.cont (DefiniteUnitaryGroup.Ew E w)
    have h2 : {x : DefiniteUnitaryGroup.LocalAlgebraAt B w | Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x) = 1} ∈ 𝓝 (1 : DefiniteUnitaryGroup.LocalAlgebraAt B w) :=
      hc.continuousAt.preimage_mem_nhds (by rw [nf.one (DefiniteUnitaryGroup.Ew E w)]; exact nhds_v1 w)
    have h3 : Units.val ⁻¹' {x : DefiniteUnitaryGroup.LocalAlgebraAt B w | Valued.v (DefiniteUnitaryGroup.reducedNorm₂ N (DefiniteUnitaryGroup.Ew E w) x) = 1} ∈ 𝓝 (1 : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) :=
      (Units.continuous_val.continuousAt (x := (1 : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ))).preimage_mem_nhds
        (by rw [Units.val_one]; exact h2)
    exact Subgroup.isOpen_of_mem_nhds O1 (g := 1) (Filter.mem_of_superset h3 fun x hx => (mO1 x).2 hx)
  have hfix : ∀ i : Fin d, ∃ U : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (U : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧
      ∀ u ∈ U, act UnitaryBaseChange.t1 u (j' (Pi.single i 1)) = j' (Pi.single i 1) := fun i =>
    (equivariant_and_smooth_of_mem_SFa l (hπ'.1 (hjπ _))).2
  choose Ui hUo hUf using hfix
  let U0 := ⨅ i, Ui i
  have hU0o : IsOpen (U0 : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
    rw [Subgroup.coe_iInf]; exact isOpen_iInter_of_finite hUo
  have hsing : ∀ (i : Fin d) (x : ℂ), (Pi.single i x : Fin d → ℂ) = x • Pi.single i 1 := fun i x => by
    ext k; by_cases h : k = i <;> simp [h, Pi.single_apply]
  have hU0f : ∀ u ∈ U0, ∀ y, act UnitaryBaseChange.t1 u (j' y) = j' y := fun u hu y => by
    have : (act UnitaryBaseChange.t1 u).comp j' = j' := LinearMap.pi_ext fun i x => by
      rw [LinearMap.comp_apply, hsing, map_smul, map_smul, hUf i u (Subgroup.mem_iInf.1 hu i)]
    exact LinearMap.congr_fun this y
  let hm := hmH FF ι hι hιr
  let U : Subgroup (FiniteAdelicUnitaryGroup₄ B C) := U0.comap hm ⊓ (r.ker ⊓ O1).comap (prG C w)
  have hUo : IsOpen (U : Set (FiniteAdelicUnitaryGroup₄ B C)) := by
    have hko : IsOpen (r.ker : Set (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ) := hr.1
    rw [Subgroup.coe_inf]
    refine (hU0o.preimage (continuous_awayPartHom FF ι hι hιr hιc)).inter ?_
    rw [Subgroup.coe_comap, Subgroup.coe_inf]
    exact (hko.inter hO1o).preimage (FF.projectionContinuous₂ w)
  have hUfix : ∀ g ∈ U, ∀ y, act UnitaryBaseChange.t1 g (j' y) = j' y := fun g hg y => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.mem_ker] at hg
    have e : g = ι (prG C w g) * hm g := by rw [awayPartHom_apply, mul_inv_cancel_left]
    rw [e, map_mul, Module.End.mul_apply, hU0f _ hg.1 y, ← hjO _ hg.2.2 y, hg.2.1, Matrix.one_mulVec]
  have hUconj : ∀ x : (DefiniteUnitaryGroup.LocalAlgebraAt B w)ˣ, ∀ g ∈ U, ι x * g * (ι x)⁻¹ ∈ U := fun x g hg => by
    simp only [U, Subgroup.mem_inf, Subgroup.mem_comap] at hg ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [map_mul, map_mul, map_inv, awayPartHom_localEmbedding, one_mul, inv_one, mul_one]; exact hg.1
    · rw [map_mul, map_mul, map_inv, hι]; exact hkn.conj_mem _ hg.2.1 x
    · rw [map_mul, map_mul, map_inv, hι]; exact hO1n.conj_mem _ hg.2.2 x
  let M : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :=
    { carrier := {j | (∀ y, j y ∈ π') ∧ (∀ u ∈ O1, ∀ y, j (r u *ᵥ y) = act UnitaryBaseChange.t1 (ι u) (j y)) ∧
        ∀ y, j y ∈ FixedAlgebraicForms C l U}
      add_mem' := fun {a b} ha hb => ⟨fun y => add_mem (ha.1 y) (hb.1 y), fun u hu y => by
          rw [LinearMap.add_apply, LinearMap.add_apply, ha.2.1 u hu y, hb.2.1 u hu y, map_add],
        fun y => add_mem (ha.2.2 y) (hb.2.2 y)⟩
      zero_mem' := ⟨fun y => zero_mem _, fun u hu y => by simp, fun y => zero_mem _⟩
      smul_mem' := fun c j hj => ⟨fun y => π'.smul_mem c (hj.1 y), fun u hu y => by
          rw [LinearMap.smul_apply, LinearMap.smul_apply, hj.2.1 u hu y, map_smul],
        fun y => Submodule.smul_mem _ c (hj.2.2 y)⟩ }
  have hfS : FiniteDimensional ℂ (FixedAlgebraicForms C l U) := finiteDimensional_fixedAlgebraicForms l U hUo (by rw [hD.dim]; positivity)
  let Φ : M →ₗ[ℂ] (Fin d → FixedAlgebraicForms C l U) :=
    { toFun := fun j i => ⟨j.1 (Pi.single i 1), j.2.2.2 _⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hMf : FiniteDimensional ℂ M := Module.Finite.of_injective Φ fun a b h => Subtype.ext
    (LinearMap.pi_ext fun i x => by
      rw [hsing, map_smul, map_smul]
      exact congrArg _ (congrArg Subtype.val (congrFun h i)))
  let T : ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) →ₗ[ℂ] ((Fin d → ℂ) →ₗ[ℂ] (FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ)) :=
    { toFun := fun j => (act UnitaryBaseChange.t1 (ι L.P)).comp (j.comp (Matrix.mulVecLin (r L.P⁻¹)))
      map_add' := fun a b => by ext; simp
      map_smul' := fun c a => by ext; simp }
  have hT : ∀ j y, T j y = act UnitaryBaseChange.t1 (ι L.P) (j (r L.P⁻¹ *ᵥ y)) := fun j y => rfl
  have hTM : ∀ j ∈ M, T j ∈ M := by
    rintro j ⟨h1, h2, h3⟩
    refine ⟨fun y => hπ'.2.2.1 _ _ (h1 _), fun u hu y => ?_, fun y => ⟨hπ'.1 (hπ'.2.2.1 _ _ (h1 _)),
      fun g hg => ?_⟩⟩
    · rw [hT, hT]
      have hu' : L.P⁻¹ * u * L.P ∈ O1 := by simpa using hO1n.conj_mem u hu L.P⁻¹
      have e1 : r L.P⁻¹ *ᵥ (r u *ᵥ y) = r (L.P⁻¹ * u * L.P) *ᵥ (r L.P⁻¹ *ᵥ y) := by
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_mul, ← map_mul]; congr 2; group
      rw [e1, h2 _ hu', ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, ← map_mul,
        ← map_mul]
      congr 3; group
    · have hg' : (ι L.P)⁻¹ * g * ι L.P ∈ U := by
        have := hUconj L.P⁻¹ g hg; rwa [map_inv, inv_inv] at this
      rw [hT, ← Module.End.mul_apply, ← map_mul, show g * ι L.P = ι L.P * ((ι L.P)⁻¹ * g * ι L.P) by group,
        map_mul, Module.End.mul_apply, (h3 _).2 _ hg']
  have hjM : j' ∈ M := ⟨hjπ, hjO, fun y => ⟨hπ'.1 (hjπ y), fun g hg => hUfix g hg y⟩⟩
  obtain ⟨φ, hφM, hφ0, c, hc⟩ := exists_eig T M hTM j' hjM hj0
  have hrP : ∀ y, r L.P⁻¹ *ᵥ (r L.P *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]
  have hrP' : ∀ y, r L.P *ᵥ (r L.P⁻¹ *ᵥ y) = y := fun y => by
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  have hinv : ∀ (x : FiniteAdelicUnitaryGroup₄ B C) (z : FiniteAdelicUnitaryGroup₄ B C → l.κ → ℂ), act UnitaryBaseChange.t1 x⁻¹ (act UnitaryBaseChange.t1 x z) = z := fun x z => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have hkey : ∀ z, act UnitaryBaseChange.t1 (ι L.P) (φ z) = c • φ (r L.P *ᵥ z) := fun z => by
    have := LinearMap.congr_fun hc (r L.P *ᵥ z)
    rwa [hT, hrP, LinearMap.smul_apply] at this
  have hc0 : c ≠ 0 := by
    rintro rfl
    refine hφ0 (LinearMap.ext fun z => ?_)
    have := hkey z
    rw [zero_smul] at this
    rw [← hinv (ι L.P) (φ z), this, map_zero, LinearMap.zero_apply]
  have hkinv : ∀ z, act UnitaryBaseChange.t1 (ι L.P⁻¹) (φ z) = c⁻¹ • φ (r L.P⁻¹ *ᵥ z) := fun z => by
    have h1 := hkey (r L.P⁻¹ *ᵥ z)
    rw [hrP'] at h1
    have h2 := congrArg (act UnitaryBaseChange.t1 (ι L.P)⁻¹) h1
    rw [hinv, map_smul] at h2
    rw [map_inv, h2, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  have hpow : ∀ m : ℤ, ∀ z, act UnitaryBaseChange.t1 (ι (L.P ^ m)) (φ z) = (c ^ m) • φ (r (L.P ^ m) *ᵥ z) := by
    intro m
    induction m using Int.induction_on with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [zpow_add_one, map_mul, map_mul, Module.End.mul_apply, hkey, map_smul, ih, smul_smul, map_mul,
        ← Matrix.mulVec_mulVec, zpow_add_one₀ hc0, mul_comm c]
    | pred k ih =>
      intro z
      rw [show -(k : ℤ) - 1 = -(k : ℤ) + (-1) by ring, zpow_add, zpow_neg_one, map_mul, map_mul,
        Module.End.mul_apply, hkinv, map_smul, ih, smul_smul, map_mul, ← Matrix.mulVec_mulVec,
        zpow_add₀ hc0, zpow_neg_one, mul_comm c⁻¹]
  have hvP : vD L.P = Multiplicative.ofAdd (-1 : ℤ) := by
    rw [← WithZero.coe_inj, show vD L.P = vE E w (reducedNormUnitsHom nf w L.P) from rfl, coe_vE_eq_valued, coe_reducedNormUnitsHom, L.unif]
    rfl
  refine ⟨nf, unramifiedChar₂ w (Units.mk0 c hc0), unramifiedChar_eq_one_of_valuation_eq_one w _, continuous_unramifiedChar w _, φ, hφ0, fun y => hφM.1 y, ?_⟩
  intro g hg y
  rw [← hιr] at hg
  obtain ⟨x, rfl⟩ := hg
  rw [hι]
  set m := Multiplicative.toAdd (vD x) with hm
  have hu : x * L.P ^ m ∈ O1 := by
    rw [MonoidHom.mem_ker, map_mul, map_zpow, hvP, ← ofAdd_toAdd (vD x), ← hm, ← ofAdd_zsmul, ← ofAdd_add]
    simp
  have ex : x = (x * L.P ^ m) * L.P ^ (-m) := by group
  have hchi : ((unramifiedChar₂ w (Units.mk0 c hc0) (reducedNormUnitsHom nf w x) : ℂˣ) : ℂ) = c ^ (-m) := by
    rw [unramifiedChar₂, MonoidHom.comp_apply, zpowersHom_apply, show vE E w (reducedNormUnitsHom nf w x) = vD x from rfl, ← hm,
      Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, Units.val_mk0, inv_zpow', zpow_neg]
  calc φ (twR nf r (unramifiedChar₂ w (Units.mk0 c hc0)) x *ᵥ y) = c ^ (-m) • φ (r x *ᵥ y) := by
        rw [show twR nf r (unramifiedChar₂ w (Units.mk0 c hc0)) x =
          ((unramifiedChar₂ w (Units.mk0 c hc0) (reducedNormUnitsHom nf w x) : ℂˣ) : ℂ) • r x from rfl, Matrix.smul_mulVec,
          map_smul, hchi]
    _ = act UnitaryBaseChange.t1 (ι x) (φ y) := by
        conv_rhs => rw [ex]
        rw [map_mul, map_mul, Module.End.mul_apply, hpow, map_smul, ← hφM.2.1 _ hu, Matrix.mulVec_mulVec,
          ← map_mul, ← ex]

end
end TameTaylorWilesSystems.UnitaryFormsExistence
end
