import Gln.Functoriality.SmallRank.AutomorphicForms.CMBaseChange.InducedPowerSums
import Gln.Functoriality.SmallRank.AutomorphicForms.Temperedness.UnitarityCriterion
import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.Composition
import Gln.Functoriality.SmallRank.AutomorphicForms.WeakLifts.ResidueDegreeSum
open NumberField Filter Topology Polynomial
open scoped Classical
set_option linter.unusedSectionVars false
noncomputable section
namespace CMBaseChange
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct
open BaseChangeAndInduction.UnitarityOfLifts (uu U sa sa_spec)
variable {k K : Fld} [NumberField k] [NumberField K]
def selfPairDirichletTerm (B : Isob K) (s₁ : ℝ) (w : AutomorphicTensorProduct.Pl K) (m : ℕ) : ℝ :=
  ‖pw (satI B w) (m + 1)‖ ^ 2 * SymplecticTransfer.qv w ^ (-(((m : ℝ) + 1) * s₁)) / ((m : ℝ) + 1)
theorem selfPairDirichletTerm_nonneg (B : Isob K) (s₁ : ℝ) (w : AutomorphicTensorProduct.Pl K) (m : ℕ) : 0 ≤ selfPairDirichletTerm B s₁ w m := by
  have : (0 : ℝ) < SymplecticTransfer.qv w := by linarith [one_lt_q w]
  unfold selfPairDirichletTerm
  positivity
theorem summable_selfPairDirichletTerm (I : In) {B : Isob K} (uB : AutomorphicTensorProduct.Unit B) (S : Finset (AutomorphicTensorProduct.Pl K)) (hS : ∀ w ∉ S, SphI B w) (s₁ : ℝ) (h1 : 1 < s₁) :
    Summable fun x : {w // w ∉ S} × ℕ => selfPairDirichletTerm B s₁ x.1.1 x.2 := by
  have hG := I.glob
  have mZ : ∀ i : B.toEnumFinset, i.1.1 ∈ B := fun i => Multiset.mem_of_mem_toEnumFinset i.2
  have sZ : ∀ i : B.toEnumFinset, RankinSelbergTheory.Sat i.1.1.f S (sa hG i.1.1) := fun i w hw =>
    (sa_spec hG i.1.1 w (hS w hw _ (mZ i))).1
  have J := fun i : B.toEnumFinset => (I.js K i.1.1.rk i.1.1.f S _ i.1.1.2 (uB _ (mZ i)) (sZ i)).2 s₁ h1
  let c : ℝ := Fintype.card B.toEnumFinset
  let D : {w // w ∉ S} × ℕ → ℝ := fun x => c * ∑ i : B.toEnumFinset,
    ‖∑ j, sa hG i.1.1 x.1.1 j ^ (x.2 + 1)‖ ^ 2 * SymplecticTransfer.qv x.1.1 ^ (-((x.2 + 1 : ℝ) * s₁)) / (x.2 + 1)
  have hD : Summable D := (summable_sum fun i _ => J i).mul_left c
  refine Summable.of_nonneg_of_le (fun x => selfPairDirichletTerm_nonneg _ _ _ _) (fun x => ?_) hD
  have b := bound_v hG B {1} (by simp) x.1.1 (hS _ x.1.2) (x.2 + 1)
  have e : tens {1} (satI B x.1.1) = satI B x.1.1 := by simp [tens]
  rw [e] at b
  simp only [Multiset.card_singleton, Nat.cast_one, one_pow, one_mul] at b
  have y0 : 0 ≤ SymplecticTransfer.qv x.1.1 ^ (-(((x.2 : ℝ) + 1) * s₁)) := (Real.rpow_pos_of_pos (by linarith [one_lt_q x.1.1]) _).le
  have m0 : (0 : ℝ) < (x.2 : ℝ) + 1 := by positivity
  have st : D x = (c * ∑ i : B.toEnumFinset, ‖∑ j, sa hG i.1.1 x.1.1 j ^ (x.2 + 1)‖ ^ 2) *
      SymplecticTransfer.qv x.1.1 ^ (-(((x.2 : ℝ) + 1) * s₁)) / ((x.2 : ℝ) + 1) := by
    simp only [D]
    rw [← Finset.sum_div, ← Finset.sum_mul]
    ring
  rw [st, selfPairDirichletTerm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b y0) m0.le
theorem term_le_selfPairDirichletTerm (h : k ≤ K) (B : Isob K) (s₁ : ℝ) (w : AutomorphicTensorProduct.Pl K) (N : ℕ) (N0 : 0 < N) (hd : fd h w ∣ N) :
    ‖pw (satI B w) (N / fd h w)‖ ^ 2 * SymplecticTransfer.qv (und h w) ^ (-((N : ℝ) * s₁)) / (N : ℝ) ≤ selfPairDirichletTerm B s₁ w (N / fd h w - 1) := by
  have f0 := BaseChangeAndInduction.fd_pos h w
  obtain ⟨c, rfl⟩ := hd
  have c0 : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at N0
  rw [Nat.mul_div_cancel_left _ f0, selfPairDirichletTerm]
  have e1 : c - 1 + 1 = c := Nat.sub_add_cancel c0
  have e2 : ((c - 1 : ℕ) : ℝ) + 1 = c := by exact_mod_cast e1
  rw [e1, e2]
  have q0 : (0 : ℝ) < SymplecticTransfer.qv (und h w) := by linarith [one_lt_q (und h w)]
  have e3 : SymplecticTransfer.qv w ^ (-((c : ℝ) * s₁)) = SymplecticTransfer.qv (und h w) ^ (-(((fd h w * c : ℕ) : ℝ) * s₁)) := by
    rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, ← Real.rpow_natCast, ← Real.rpow_mul q0.le]
    congr 1
    push_cast
    ring
  rw [e3]
  have c1 : (0 : ℝ) < c := by exact_mod_cast c0
  have c2 : (c : ℝ) ≤ ((fd h w * c : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_left c f0
  exact div_le_div_of_nonneg_left (by positivity) c1 c2
abbrev placesOverWithCoeff (h : k ≤ K) (S : Finset (AutomorphicTensorProduct.Pl k)) (y : {v // v ∉ S} × ℕ) : Type :=
  {w // w ∈ (ov h y.1.1).filter fun w => fd h w ∣ y.2 + 1}
theorem placesOverWithCoeff_index_injective (h : k ≤ K) (S : Finset (AutomorphicTensorProduct.Pl k)) :
    Function.Injective fun p : (Σ y : {v // v ∉ S} × ℕ, placesOverWithCoeff h S y) =>
      (((⟨p.2.1, fun hw => p.1.1.2 (by
        have := mem_placesOver_finset_iff.1 hw
        rwa [BaseChangeAndInduction.mem_placesOver₆.1 (Finset.mem_filter.1 p.2.2).1] at this)⟩ : {w // w ∉ ovF h S}), (p.1.2 + 1) / fd h p.2.1 - 1) :
        {w // w ∉ ovF h S} × ℕ) := by
  rintro ⟨⟨⟨v, hv⟩, m⟩, ⟨w, hw⟩⟩ ⟨⟨⟨v', hv'⟩, m'⟩, ⟨w', hw'⟩⟩ e
  have e1 : w = w' := congrArg (fun x : {w // w ∉ ovF h S} × ℕ => x.1.1) e
  have e2 : (m + 1) / fd h w - 1 = (m' + 1) / fd h w' - 1 := congrArg Prod.snd e
  subst e1
  have a1 := Finset.mem_filter.1 hw
  have a2 := Finset.mem_filter.1 hw'
  have hu : und h w = v := BaseChangeAndInduction.mem_placesOver₆.1 a1.1
  have hu' : und h w = v' := BaseChangeAndInduction.mem_placesOver₆.1 a2.1
  have hvv : v = v' := hu.symm.trans hu'
  subst hvv
  have f0 := BaseChangeAndInduction.fd_pos h w
  obtain ⟨c, hc⟩ : fd h w ∣ m + 1 := a1.2
  obtain ⟨c', hc'⟩ : fd h w ∣ m' + 1 := a2.2
  have c0 : 0 < c := Nat.pos_of_ne_zero fun e => by simp [e] at hc
  have c0' : 0 < c' := Nat.pos_of_ne_zero fun e => by simp [e] at hc'
  rw [hc, hc', Nat.mul_div_cancel_left _ f0, Nat.mul_div_cancel_left _ f0] at e2
  have ecc : c = c' := by omega
  subst ecc
  have emm : m = m' := by omega
  subst emm
  rfl
theorem weakInduction_partialL_norm_le (I : In) (h : k ≤ K) {B : Isob K} {A : Isob k} (uB : AutomorphicTensorProduct.Unit B) (S : Finset (AutomorphicTensorProduct.Pl k)) (r : ℕ)
    (gB : ∀ v ∉ S, ∀ w ∈ ov h v, SphI B w) (gF : ∀ v ∉ S, ∑ w ∈ ov h v, fd h w = r)
    (str : ∀ v ∉ S, satI A v = ∑ w ∈ ov h v, (satI B w).bind (nthRoots (fd h w)))
    (lt : ∀ v ∉ S, ∀ a ∈ satI A v, ‖a‖ ^ 2 < SymplecticTransfer.qv v) (s₁ : ℝ) (h1 : 1 < s₁) :
    ∃ C : ℝ, ∀ s : ℝ, s₁ ≤ s → ∀ L, HasProd (fun v : {v // v ∉ S} =>
      ((eulerPolynomial₂ (tens (satI A v.1) ((satI A v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹) L → ‖L‖ ≤ C := by
  have hS' : ∀ w ∉ ovF h S, SphI B w := fun w hw => gB (und h w) (fun e => hw (mem_placesOver_finset_iff.2 e)) w (BaseChangeAndInduction.mem_placesOver₆.2 rfl)
  have T := summable_selfPairDirichletTerm I uB (ovF h S) hS' s₁ h1
  have T' := (T.comp_injective (placesOverWithCoeff_index_injective h S)).sigma
  let D : {v // v ∉ S} × ℕ → ℝ := fun y => (r : ℝ) ^ 3 * ∑' c : placesOverWithCoeff h S y, selfPairDirichletTerm B s₁ c.1 ((y.2 + 1) / fd h c.1 - 1)
  have hD : Summable D := T'.mul_left _
  have D0 : ∀ y, 0 ≤ D y := fun y => mul_nonneg (by positivity) (tsum_nonneg fun _ => selfPairDirichletTerm_nonneg _ _ _ _)
  refine ⟨Real.exp (∑' x, D x), fun s hs L hL => ?_⟩
  have s1 : 1 < s := by linarith
  have qp : ∀ v : AutomorphicTensorProduct.Pl k, (0 : ℝ) < SymplecticTransfer.qv v := fun v => by linarith [one_lt_q v]
  have qc : ∀ v : AutomorphicTensorProduct.Pl k, (SymplecticTransfer.qv v : ℂ) ^ (-(s : ℂ)) = ((SymplecticTransfer.qv v ^ (-s) : ℝ) : ℂ) := fun v => by
    rw [Complex.ofReal_cpow (qp v).le]; push_cast; rfl
  have ex : ∀ v : {v // v ∉ S}, ∃ ρ : ℝ, HasSum (fun m : ℕ => ‖pw (satI A v.1) (m + 1)‖ ^ 2 * (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m : ℝ) + 1)) ρ ∧
      ‖((eulerPolynomial₂ (tens (satI A v.1) ((satI A v.1).map (starRingEnd ℂ)))).eval ((SymplecticTransfer.qv v.1 : ℂ) ^ (-(s : ℂ))))⁻¹‖ = Real.exp ρ := fun v => by
    rw [qc]
    obtain ⟨x, hx, x0, xq⟩ := qx v.1 s1
    have ex : SymplecticTransfer.qv v.1 ^ (-s) = x := by
      have := (qc v.1).symm.trans hx
      exact_mod_cast this
    refine eul_norm _ _ (by rw [ex]; exact x0.le) fun a ha => ?_
    rw [ex]
    have := lt v.1 v.2 a ha
    nlinarith
  choose ρ r1 r2 using ex
  refine prod_le_of D hD D0 _ _ ρ r1 r2 (fun v m => ?_) hL
  have ne : ∀ w ∈ ov h v.1, ∀ a ∈ satI B w, a ≠ 0 := fun w hw => satake_ne_zero₂ I (gB v.1 v.2 w hw)
  have b := induced_power_sum_bound (ov h v.1) (satI B) (fd h) (fun w _ => BaseChangeAndInduction.fd_pos h w) ne r (gF v.1 v.2) (m + 1)
  rw [← str v.1 v.2] at b
  have hy : (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) ≤ SymplecticTransfer.qv v.1 ^ (-(((m + 1 : ℕ) : ℝ) * s₁)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (qp v.1).le]
    refine Real.rpow_le_rpow_of_exponent_le (one_lt_q v.1).le ?_
    push_cast
    have : (0 : ℝ) ≤ (m : ℝ) + 1 := by positivity
    nlinarith
  set W := (ov h v.1).filter fun w => fd h w ∣ m + 1 with hW
  have y0 : 0 ≤ SymplecticTransfer.qv v.1 ^ (-(((m + 1 : ℕ) : ℝ) * s₁)) := (Real.rpow_pos_of_pos (qp v.1) _).le
  have x0 : 0 ≤ (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) := pow_nonneg (Real.rpow_pos_of_pos (qp v.1) _).le _
  have m0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have sD : D (v, m) = (r : ℝ) ^ 3 * ∑ w ∈ W, selfPairDirichletTerm B s₁ w ((m + 1) / fd h w - 1) := by
    simp only [D]
    rw [tsum_fintype]
    congr 1
    exact Finset.sum_coe_sort W fun w => selfPairDirichletTerm B s₁ w ((m + 1) / fd h w - 1)
  have e0 : ((m : ℝ) + 1) = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [sD, e0]
  calc ‖pw (satI A v.1) (m + 1)‖ ^ 2 * (SymplecticTransfer.qv v.1 ^ (-s)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
      ≤ ((r : ℝ) ^ 3 * ∑ w ∈ W, ‖pw (satI B w) ((m + 1) / fd h w)‖ ^ 2) * SymplecticTransfer.qv v.1 ^ (-(((m + 1 : ℕ) : ℝ) * s₁)) / ((m + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul b hy x0 (by positivity)) m0.le
    _ = (r : ℝ) ^ 3 * ∑ w ∈ W, ‖pw (satI B w) ((m + 1) / fd h w)‖ ^ 2 * SymplecticTransfer.qv v.1 ^ (-(((m + 1 : ℕ) : ℝ) * s₁)) / ((m + 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_div, ← Finset.sum_mul]; ring
    _ ≤ (r : ℝ) ^ 3 * ∑ w ∈ W, selfPairDirichletTerm B s₁ w ((m + 1) / fd h w - 1) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw => ?_) (by positivity)
        have a := Finset.mem_filter.1 hw
        have := term_le_selfPairDirichletTerm h B s₁ w (m + 1) (Nat.succ_pos m) a.2
        rwa [BaseChangeAndInduction.mem_placesOver₆.1 a.1] at this
theorem unitary_of_weakInduction (I : In) : WeakInductionUnitaryUnique := by
  intro k K _ _ h B A uB W
  have hG := I.glob
  have gA : ∀ᶠ v in cofinite, SphI A v := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have gU : ∀ᶠ v in cofinite, ∀ π ∈ A, ((uu π).loc v).Sph := by
    have := (Filter.eventually_all_finset A.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG (U π)
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have gB : ∀ᶠ v in cofinite, ∀ w ∈ ov h v, SphI B w := by
    refine BaseChangeAndInduction.eventually_iff_forall_placesOver.1 ?_
    have := (Filter.eventually_all_finset B.toFinset).2 fun π _ => BaseChangeAndInduction.UnitarityOfLifts.glob_sph hG π
    exact this.mono fun w hw π hπ => hw π (Multiset.mem_toFinset.2 hπ)
  have G := W.and (gA.and (gU.and (gB.and (fdSum k K h))))
  have fin := Filter.eventually_cofinite.1 G
  let S : Finset (AutomorphicTensorProduct.Pl k) := fin.toFinset
  have hS : ∀ v ∉ S, (eulerPolynomial₂ (satI A v) = ∏ᶠ w ∈ {w | und h w = v}, expand ℂ (fd h w) (eulerPolynomial₂ (satI B w))) ∧ SphI A v ∧
      (∀ π ∈ A, ((uu π).loc v).Sph) ∧ (∀ w ∈ ov h v, SphI B w) ∧ ∑ w ∈ ov h v, fd h w = k.relfinrank K := fun v hv => by
    by_contra hc
    exact hv (fin.mem_toFinset.2 hc)
  have str : ∀ v ∉ S, satI A v = ∑ w ∈ ov h v, (satI B w).bind (nthRoots (fd h w)) := fun v hv => by
    obtain ⟨e, a, -, b, -⟩ := hS v hv
    refine eq_sum_bind_nthRoots_of_eulerPolynomial_eq (ov h v) (satI B) (fd h) (fun w _ => BaseChangeAndInduction.fd_pos h w) (fun w hw => satake_ne_zero₂ I (b w hw)) _ (satake_ne_zero₂ I a) ?_
    rw [e, BaseChangeAndInduction.Ai.finprod_places_over_eq_prod]
  have lt : ∀ v ∉ S, ∀ a ∈ satI A v, ‖a‖ ^ 2 < SymplecticTransfer.qv v := fun v hv a ha => by
    rw [str v hv] at ha
    obtain ⟨w, hw, h'⟩ := Multiset.mem_sum.1 ha
    obtain ⟨b, hb, h'⟩ := Multiset.mem_bind.1 h'
    have f0 := BaseChangeAndInduction.fd_pos h w
    have e := (mem_nthRoots f0).1 h'
    have l := satake_normSq_lt I uB ((hS v hv).2.2.2.1 w hw) b hb
    rw [BaseChangeAndInduction.qv_eq_qv_placeUnder_pow_residueDegree h w, BaseChangeAndInduction.mem_placesOver₆.1 hw, ← e, norm_pow, ← pow_mul, mul_comm, pow_mul] at l
    exact lt_of_pow_lt_pow_left₀ _ (by linarith [one_lt_q v]) l
  have hex : ∃ w0, w0 ∉ S := by
    obtain ⟨w0, hw⟩ := G.exists
    exact ⟨w0, fun m => fin.mem_toFinset.1 m hw⟩
  obtain ⟨v0, hv0⟩ := hex
  refine unit_of_partial_lFunction_bounded I A S (fun v hv => (hS v hv).2.2.1) v0 hv0 ?_ (weakInduction_partialL_norm_le I h uB S _ (fun v hv => (hS v hv).2.2.2.1)
    (fun v hv => (hS v hv).2.2.2.2) str lt)
  rw [str v0 hv0]
  refine norm_prod_sum_bind_nthRoots_eq_one _ _ _ (fun w _ => BaseChangeAndInduction.fd_pos h w) fun w hw => ?_
  have a := (hS v0 hv0).2.2.2.1 w hw
  exact nprod _ (satake_map_conj_eq_map_inv I uB a) (satake_ne_zero₂ I a)
end CMBaseChange
