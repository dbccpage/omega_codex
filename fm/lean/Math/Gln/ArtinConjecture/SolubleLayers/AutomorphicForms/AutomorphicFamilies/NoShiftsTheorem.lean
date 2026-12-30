import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.NoShifts.PowerSumSieve
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.BorelFrames.TwistFamilies
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.RankinSelberg.SpectralTheory.PoincareSeries
import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelberg.Orthogonality
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LuoRudnickSarnak.Main
noncomputable section
namespace ArtinSoluble.X.Fr.Shift
open MeasureTheory Filter Topology
open ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.Pair ArtinGalois.Aut
open scoped Classical
variable {k : DworkFamily.St.Fld} [NumberField k] {r : ℕ} {Sg : Finset (RamanujanSelberg.Pl k)} {ν : Measure (Dat k)}

theorem q_cpow (v : RamanujanSelberg.Pl k) (z : ℂ) : (RamanujanSelberg.q v : ℂ) ^ z = .exp (Real.log (RamanujanSelberg.q v) * z) := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 (q_pos v).ne'), Complex.ofReal_log (q_pos v).le]

theorem term_eq (c x : Dat k) (z p) : term c x z p = c p.1 (p.2 + 1) / (p.2 + 1) * star (x p.1 (p.2 + 1)) * .exp (-(1 + z) * wt p) := by
  rw [term, q_cpow, ← div_div, div_eq_mul_inv _ (Complex.exp _), ← Complex.exp_neg, div_mul_eq_mul_div (c _ _), wt]
  push_cast; congr 2; ring

def Tame (c x : Dat k) (δ : ℝ) : Prop := ∃ M, ∀ z : ℂ, δ ≤ z.re → Summable (term c x z) → ‖ArtinGalois.Pair.Z c x z‖ ≤ ‖1 + z‖ * M

theorem OneSieve.tame [SFinite ν] (h : OneSieve r Sg ν)
    (ae : ∀ᵐ x ∂ν, ∀ v ∉ Sg, (∀ m, x v m = ∑ i, roots r x v i ^ m) ∧ ‖∏ i, roots r x v i‖ = 1)
    {c : Dat k} (hc : Conv c) (off : ∀ v ∈ Sg, c v = 0) {δ : ℝ} (hδ : 0 < δ) : ∀ᵐ x ∂ν, Tame c x δ := by
  have : Countable (RamanujanSelberg.Pl k) := ArtinGaloisProofs.sm2_L3.countable_finitePlaces₄
  obtain ⟨e, e0, eδ⟩ := exists_between hδ
  obtain ⟨C, hC, H⟩ := h.pow ae (σ := 1 + e) (by linarith)
  refine (ae_bounded (ν := ν) wt_nonneg wt_fin (X := fun p (x : Dat k) => c p.1 (p.2 + 1) / (p.2 + 1) * star (x p.1 (p.2 + 1)))
    (fun p => Measurable.const_mul (continuous_star.measurable.fun_comp (show Measurable fun x : Dat k => x p.1 (p.2 + 1) by fun_prop)) _) (σ := 1 + e) (τ := 1 + δ)
    (C := C * (1 + ∑' p, ‖term c c e p‖)) (fun u => ?_) (by linarith) (by linarith)).mono fun x h => h.imp fun M h z hz => by
      simpa only [← term_eq] using! h (1 + z) (by simpa)
  have le (p) (hp : p ∈ (wt_fin u).toFinset.filter (·.1 ∉ Sg)) : p.1 ∉ Sg ∧ Real.exp ((1 + e) * wt p) ≤ .exp ((1 + e) * u) := by
    obtain ⟨a, b⟩ : wt p < u ∧ p.1 ∉ Sg := by simpa using hp
    exact ⟨b, by gcongr⟩
  refine (H _ (fun p => star (c p.1 (p.2 + 1) / (p.2 + 1))) _ (Real.exp_pos _) le).mono (.of_forall fun x => ?_) ?_
  · rw [Finset.sum_filter_of_ne, ← norm_star]
    · simp only [star_sum, star_mul', star_star, le_rfl]
    · exact fun p _ n m => n (by simp [off _ m])
  rw [mul_assoc, one_add_mul (tsum _)]
  gcongr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ((hc e e0).sum_le_tsum ((wt_fin u).toFinset.filter (·.1 ∉ Sg)) fun _ _ => norm_nonneg _) (Real.exp_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun p hp => le_trans ?_ (mul_le_mul_of_nonneg_left (le p hp).2 (norm_nonneg _))
  rw [term_eq, norm_mul, mul_assoc, Complex.norm_exp, ← Real.exp_add, show (-(1 + (e : ℂ)) * wt p).re + (1 + e) * wt p = 0 by simp; ring,
    Real.exp_zero, mul_one, norm_mul, norm_star, norm_star, sq]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_div]; exact div_le_self (norm_nonneg _) (by norm_cast; omega)

def cut (T : Finset (RamanujanSelberg.Pl k)) (c : Dat k) : Dat k := fun v => if v ∈ T then 0 else c v

theorem pair_cut (T) {f g : RamanujanSelberg.Form k} (hf : Sph f.φ) (hg : Sph g.φ) :
    ArtinGalois.Pair.Pair (cut T (cuspFormDatum f)) (cuspFormDatum g) (if ArtinGalois.Pair.Near f g then 1 else 0) := by
  obtain ⟨-, -, -, -, h⟩ := ArtinGaloisProofs.e_orth.main f g hf hg
  obtain ⟨a, a0, ha⟩ := ArtinGaloisProofs.LuoRudnickSarnakBound₂.bound f hf
  obtain ⟨b, b0, hb⟩ := ArtinGaloisProofs.LuoRudnickSarnakBound₂.bound g hg
  have mono {a b} {c : Dat k} (h : Bd a c) (l : b ≤ a) : Bd b c := h.elim fun C h => ⟨|C|, fun v m hm => (h v m hm).trans
    (mul_le_mul (le_abs_self C) (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (two_le v)) (by gcongr)) (Real.rpow_nonneg (q_pos v).le _) (abs_nonneg C))⟩
  have ha := mono ha (min_le_left a b)
  exact ArtinGaloisProofs.e_adj.pair_ae (lt_min a0 b0) ha (Exists.imp (fun C h v m hm => le_trans (by unfold cut; split_ifs <;> simp) (h v m hm)) ha)
    (mono hb (min_le_right a b)) (T.eventually_cofinite_notMem.mono fun v h m _ => by simp [cut, h]) ⟨ArtinGaloisProofs.e_orth.conv f hf, ArtinGaloisProofs.e_orth.conv g hg, h⟩

theorem singular {S : RamanujanSelberg.RealIsobaricSum k} (sph : ∀ i, Sph (S.f i).φ) {T} {x : Dat k} (hx : ∀ v ∉ T, x v = isobaricSumDatum S v) {j} (min : ∀ i, S.x j ≤ S.x i)
    {B : ℝ → ℝ} (hB : Continuous B) : ¬ ∀ e > (0 : ℝ), Summable (term (cut T (cuspFormDatum (S.f j))) x (e - S.x j)) →
      ‖ArtinGalois.Pair.Z (cut T (cuspFormDatum (S.f j))) x (e - S.x j)‖ ≤ B e := fun H => by
  have P i := pair_cut T (sph j) (sph i)
  have sum (e : ℝ) (he : 0 < e) : HasSum (term (cut T (cuspFormDatum (S.f j))) x (e - S.x j))
      (∑ i, ArtinGalois.Pair.Z (cut T (cuspFormDatum (S.f j))) (cuspFormDatum (S.f i)) (e + (S.x i - S.x j) : ℝ)) := by
    refine (hasSum_sum fun i _ => (ArtinGaloisProofs.e_orth.summable_term (P i).1 (P i).2.1 (z := (e + (S.x i - S.x j) : ℝ))
      (add_pos_of_pos_of_nonneg he (sub_nonneg.2 (min i)))).hasSum).congr_fun fun p => ?_
    by_cases h : p.1 ∈ T
    · simp [term, cut, h]
    simp only [term_eq, hx _ h, isobaricSumDatum, star_sum, Finset.mul_sum, Finset.sum_mul, star_mul, mul_assoc]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal, Real.rpow_def_of_pos (q_pos _), Complex.ofReal_exp, ← Complex.exp_add, wt]
    congr 3; push_cast; ring
  have inv : Tendsto (fun e : ℝ => (Real.log (1 / e) : ℂ)⁻¹) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero).inv_tendsto_atTop.ofReal
  have lim i : Tendsto (fun e : ℝ => ArtinGalois.Pair.Z (cut T (cuspFormDatum (S.f j))) (cuspFormDatum (S.f i)) (e + (S.x i - S.x j) : ℝ) * (Real.log (1 / e) : ℂ)⁻¹) (𝓝[>] 0)
      (𝓝 (if S.x j = S.x i ∧ ArtinGalois.Pair.Near (S.f j) (S.f i) then 1 else 0)) := by
    obtain h | h := (min i).eq_or_lt
    · simpa only [h, sub_self, add_zero, true_and, div_eq_mul_inv] using (P i).2.2
    · have := (((ArtinGaloisProofs.e_orth.cont_Z (P i).1 (P i).2.1).continuousAt (Ioi_mem_nhds (sub_pos.2 h))).tendsto.comp
        ((Continuous.tendsto' (f := fun e : ℝ => e + (S.x i - S.x j)) (by fun_prop) 0 _ (zero_add _)).mono_left nhdsWithin_le_nhds)).mul inv
      rw [mul_zero] at this
      rwa [if_neg fun k => h.ne k.1]
  have := tendsto_nhds_unique (tendsto_finset_sum .univ fun i _ => lim i) (squeeze_zero_norm' (a := fun e => B e * ‖(Real.log (1 / e) : ℂ)⁻¹‖)
    (eventually_nhdsWithin_of_forall fun e he => by
      rw [← Finset.sum_mul, ← (sum e he).tsum_eq, norm_mul]
      exact mul_le_mul_of_nonneg_right (H e he (sum e he).summable) (norm_nonneg _))
    (by simpa only [norm_zero, mul_zero] using ((hB.tendsto 0).mono_left nhdsWithin_le_nhds).mul inv.norm))
  rw [Finset.sum_boole, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
  exact this (Finset.mem_univ j) ⟨rfl, .of_forall fun _ _ _ => rfl⟩

theorem CStep3P_holds : ArtinGalois.BaseChangeLemmaOfInputs.CStep3P := fun _ _ satake sv step1 k _ _ r Z hr Sg h ν unr hc hs hK => by
  have hw : Z.L2 Sg (Z.P h) := A12.P3.SmoothApproximation.p_l2 Z hc hs fun v hv x hx g => ((hK v hv).1 x hx g).1
  refine ⟨hw, fun sp => ?_⟩
  have := sp.1
  have : Countable (RamanujanSelberg.Pl k) := ArtinGaloisProofs.sm2_L3.countable_finitePlaces₄
  have ae : ∀ᵐ x ∂ν, ∀ v ∉ Sg, (∀ m, x v m = ∑ i, roots r x v i ^ m) ∧ ‖∏ i, roots r x v i‖ = 1 :=
    ae_all_iff.2 fun v => ae_all_iff.2 fun hv => ((ae_roots sp).mono fun _ h => (h v hv).1).and 
      (ae_unit sp hw (fun ht => by simpa only [UnitaryTraceFormula.tk, Fin.is_lt, if_true] using lam_top v hr ht) hv)
  let c (i : A12.XMeas.Idx Sg) T : Dat k := cut T fun v => ps (RamanujanSelberg.satR i.2.1.1 v)
  have tame : ∀ᵐ x ∂ν, ∀ i T, Sg ⊆ T → Conv (c i T) → ∀ n : ℕ, Tame (c i T) x (1 / (n + 1)) := by
    simp only [ae_all_iff]
    exact fun i T l cv n => (oneSieve satake sv hr unr hc hs hK sp hw).tame ae cv (fun v hv => if_pos (l hv)) (by positivity)
  filter_upwards [ae, tame, sp.2.1, step1 k r Z hr Sg _ ν hw.1 hw.2.1 hw.2.2.1 hw.2.2.2 sp] with x ae tame zero ⟨S, sph, rk, hS⟩
  refine ⟨S, ⟨?_, sph⟩, rk, zero.1, hS⟩
  choose a ha hx using hS
  choose b hb ab using ha
  obtain ⟨T, hT⟩ : ∃ T : Finset (RamanujanSelberg.Pl k), ∀ v ∉ T, v ∉ Sg ∧ ∀ i, ∃ b, RamanujanSelberg.Sat v (S.f i).φ b :=
    ⟨(eventually_cofinite.1 (Sg.eventually_cofinite_notMem.and (eventually_all.2 sph))).toFinset, fun v h => by rw [Set.Finite.mem_toFinset] at h; exact not_not.1 h⟩
  have eq v (hv : v ∉ T) m : x v m = ps (ArtinGaloisProofs.e_e23.shiftedSatakeSum S v) m := by
    rw [hx v (hT v hv).1, ab, ArtinGaloisProofs.e_e23.shiftedSatakeSum]
    simp only [fun i => A12.Tr.has_eq (sph i) (hb v (hT v hv).1 i) (ArtinGaloisProofs.e_orth.sat_spec ((hT v hv).2 i))]
  have : Infinite (RamanujanSelberg.Pl k) := CyclicBaseChange.ConjugateCuspForm.infinite_finitePlace_type
  obtain ⟨v, hv⟩ := Infinite.exists_notMem_finset T
  refine ArtinGaloisProofs.e_e23.unitary_of_det S (fun i => ?_) (hT v hv).2 ?_
  · have : Nonempty (Fin S.r) := ⟨i⟩
    obtain ⟨j, min⟩ := Finite.exists_min S.x
    refine le_trans (not_lt.1 fun neg => ?_) (min i)
    obtain ⟨ι, t, -, par⟩ := A12.XMeas.down Sg (S.f j) (sph j) (b · · j) (hb · · j)
    have tw (p : RamanujanSelberg.Pl k × ℕ) : cut T (cuspFormDatum (S.f j)) p.1 (p.2 + 1) = c ι T p.1 (p.2 + 1) * .exp (t * .I * wt p) := by
      by_cases h : p.1 ∈ T
      · simp [c, cut, h]
      simp only [c, cut, h, if_false, cuspFormDatum, A12.Tr.has_eq (sph j) (hb _ (hT _ h).1 j) (ArtinGaloisProofs.e_orth.sat_spec ((hT _ h).2 j)), par, A12.XMeas.par,
        ps, Multiset.map_map, Function.comp, mul_pow, Multiset.sum_map_mul_right, q_cpow, ← Complex.exp_nat_mul, wt]
      congr 2; push_cast; ring
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.2 neg)
    obtain ⟨M, hM⟩ := tame ι T (fun v h => by_contra fun n => (hT v n).1 h)
      (fun e he => ((pair_cut T (sph j) (sph j)).1 e he).congr fun p => by simp [ArtinGaloisProofs.e_orth.norm_term, tw, Complex.norm_exp]) n
    have sh z : term (cut T (cuspFormDatum (S.f j))) x z = term (c ι T) x (z - t * .I) := funext fun p => by
      rw [term_eq, term_eq, tw, show -(1 + (z - t * .I)) * wt p = t * .I * wt p + -(1 + z) * wt p by ring, Complex.exp_add]; ring
    refine singular sph (fun v hv => funext fun m => (eq v hv m).trans (ArtinGaloisProofs.e_e23.datS_shiftedSatakeSum S v m).symm) min
      (B := fun e => ‖1 + (e - S.x j - t * Complex.I)‖ * M) (by fun_prop) fun e he => ?_
    rw [ArtinGalois.Pair.Z, sh]
    exact hM _ (hn.le.trans (by simpa using he.le))
  · have h := ae v (hT v hv).1
    rw [ArtinGaloisProofs.WeakTransferDataEquality.eq_of_ps (a := ArtinGaloisProofs.e_e23.shiftedSatakeSum S v) (b := AutomorphicRepresentationsGL.ms (roots r x v)) ?_ (fun h => (Multiset.mem_map.1 h).elim fun i k => roots_ne x v i k.2)
      fun m _ => by rw [← eq v hv, h.1, ArtinGaloisProofs.e_orth.power_sum_multiset_eq_sum_pow]]
    · exact h.2
    simp only [ArtinGaloisProofs.e_e23.shiftedSatakeSum, Multiset.mem_sum, Multiset.mem_map, mul_eq_zero, Complex.ofReal_eq_zero, (Real.rpow_pos_of_pos (q_pos v) _).ne', or_false]
    rintro ⟨i, -, _, m, rfl⟩
    simpa [Multiset.prod_eq_zero m] using ArtinGaloisProofs.e_e23.prod_sat (S.f i) (ArtinGaloisProofs.e_orth.sat_spec ((hT v hv).2 i))

end ArtinSoluble.X.Fr.Shift
