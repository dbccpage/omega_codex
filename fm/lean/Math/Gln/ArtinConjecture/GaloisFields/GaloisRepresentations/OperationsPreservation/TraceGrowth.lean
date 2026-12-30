import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.Propositions
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallFamilies
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.InducedTraces
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.OperationsPreservation.SmallTraceBound
import Gln.ArtinConjecture.GaloisFields.LocalFields.Completions.LocalDegree
import Mathlib.RingTheory.DedekindDomain.Different
set_option autoImplicit false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SmallnessUnderOperations
set_option backward.isDefEq.respectTransparency false
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate
open LocalCorrespondence (lf WD)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem deg_v {v : RamanujanSelberg.Pl F} {w : RamanujanSelberg.Pl K} (h : w.under (𝓞 F) = v) {e : LocalCorrespondence.Ext (lf v) (lf w)} (he : e.Over) :
    e.deg = w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) ∧
      (lf w).q = (lf v).q ^ w.asIdeal.inertiaDeg (𝓞 F) := by
  subst h; exact ArtinGaloisProofs.e_deg.deg_eq w e he

theorem ae_over {P : RamanujanSelberg.Pl K → Prop} (h : ∀ᶠ w in cofinite, P w) :
    ∀ᶠ v : RamanujanSelberg.Pl F in cofinite, ∀ w : RamanujanSelberg.Pl K, w.under (𝓞 F) = v → P w := by
  rw [eventually_cofinite] at h ⊢
  refine (h.image fun w : RamanujanSelberg.Pl K => w.under (𝓞 F)).subset fun v hv => ?_
  simp only [Set.mem_setOf_eq, not_forall] at hv
  obtain ⟨w, hw, hP⟩ := hv
  exact ⟨w, hP, hw⟩

theorem ram_ae : ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  have hf := Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 K))
  filter_upwards [hf.compl_mem_cofinite] with w hw
  exact Ideal.ramificationIdx_eq_one_iff.2 (not_dvd_differentIdeal_iff.1 hw)

theorem ae_below {P : RamanujanSelberg.Pl F → Prop} (h : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ w : RamanujanSelberg.Pl K in cofinite, P (w.under (𝓞 F)) := by
  rw [eventually_cofinite] at h ⊢
  exact h.preimage' fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v

theorem cast_tr {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) (V : WD x n) : (h ▸ V : WD x m).tr = V.tr := by
  subst h; rfl

theorem tr_deg0 {x : LocalCorrespondence.LF} {n : ℕ} {V : WD x n} (hV : V.Unr) {w : x.W} (h : LocalCorrespondence.LF.deg w = 0) : V.tr w = n := by
  have h1 : V.ρ w = 1 := ArtinGaloisProofs.DegreeOneTowerBaseChange.rho_one hV.2 h
  unfold WD.tr
  rw [h1, Matrix.trace_one, Fintype.card_fin]

theorem ind_dat (hM : Main) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) {b : Dat K} (hb : HasDat φ' b) :
    HasDat φ (ind F b) := by
  filter_upwards [ae_over (F := F) hb, ae_over (F := F) φ'.unr,
    ae_over (F := F) (ram_ae (F := F) (K := K))] with v hbv hu he
  intro g m hg hm
  obtain ⟨ι, _, w, e, heo⟩ := ext_above (K := K) hM.llc v
  let fi : ι → ℕ := fun i => (w i).1.asIdeal.inertiaDeg (𝓞 F)
  have hd : ∀ i, (e i).deg = fi i := fun i => by
    rw [(deg_v (w i).2 (heo i)).1, he _ (w i).2, one_mul]
  have hq : ∀ i, (lf (w i).1).q = (lf v).q ^ fi i := fun i => (deg_v (w i).2 (heo i)).2
  choose R hR using fun i (d : ℤ) => deg_any hM.llc (lf (w i).1) d
  have hf : ∀ i, 0 < fi i := fun i => Ideal.inertiaDeg_pos _ _
  rw [ind_trace hM.llc e (h.1 v ι w e heo) fi hf hd hq (fun i => hu _ (w i).2)
    (fun i d => (φ'.fin (w i).1).tr (R i d)) (fun i w' => tr_deg (hu _ (w i).2) (hR i _).symm) g]
  have hfin : {u : RamanujanSelberg.Pl K | u.under (𝓞 F) = v}.Finite := RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v
  let _ : Fintype {u : RamanujanSelberg.Pl K // u.under (𝓞 F) = v} := Fintype.ofEquiv ι w
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ hfin]
  rw [Finset.sum_subtype (p := fun u : RamanujanSelberg.Pl K => u.under (𝓞 F) = v) _ (fun u => Set.Finite.mem_toFinset _)]
  refine Fintype.sum_equiv w _ _ fun i => ?_
  have hdvd : (fi i : ℤ) ∣ LocalCorrespondence.LF.deg g ↔ fi i ∣ m := by rw [hg, Int.dvd_neg, Int.natCast_dvd_natCast]
  show _ = if fi i ∣ m then (fi i : ℂ) * b (w i).1 (m / fi i) else 0
  by_cases hm' : fi i ∣ m
  · rw [if_pos (hdvd.2 hm'), if_pos hm']
    obtain ⟨c, rfl⟩ := hm'
    have hc : 0 < c := Nat.pos_of_mul_pos_left hm
    have h1 : LocalCorrespondence.LF.deg g / (fi i : ℤ) = -(c : ℤ) := by
      have h0 : (fi i : ℤ) ≠ 0 := by have := hf i; omega
      rw [hg]; push_cast
      rw [← mul_neg, Int.mul_ediv_cancel_left _ h0]
    rw [h1, Nat.mul_div_cancel_left _ (hf i), hbv _ (w i).2 _ c (hR i _) hc]
  · rw [if_neg (mt hdvd.1 hm'), if_neg hm']

theorem res_im (hM : Main) {φ : Fam F} {φ' : Fam K} (h : Res φ φ') (w : RamanujanSelberg.Pl K) (g' : (lf w).W) :
    ∃ g : (lf (w.under (𝓞 F))).W, LocalCorrespondence.LF.deg g = (w.asIdeal.inertiaDeg (𝓞 F) : ℕ) * LocalCorrespondence.LF.deg g' ∧
      (φ'.fin w).tr g' = (φ.fin (w.under (𝓞 F))).tr g := by
  obtain ⟨e0, h1, -⟩ := h
  obtain ⟨e, he⟩ := hM.llc.2.1.2.2 F K w
  obtain ⟨g, hg, -⟩ := hM.llc.2.1.2.1 _ _ e g'
  refine ⟨g, deg_im e (deg_v rfl he).2 hg, ?_⟩
  obtain ⟨X, -, hX⟩ := h1 w e he
  rw [← cast_tr e0 (φ.fin _)]
  unfold WD.tr
  have h2 := hX g' g hg
  have h3 : (φ'.fin w).ρ g' = X.val * (e0 ▸ φ.fin (w.under (𝓞 F)) : WD _ φ'.n).ρ g * X⁻¹.val := by
    rw [← h2, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  rw [h3, Matrix.trace_units_conj]

theorem res_dat (hM : Main) {φ : Fam F} {φ' : Fam K} (h : Res φ φ') {b : Dat F} (hb : HasDat φ b) :
    HasDat φ' (res K b) := by
  filter_upwards [ae_below (K := K) hb] with w hw
  intro g' m hg hm
  obtain ⟨g, hd, ht⟩ := res_im hM h w g'
  rw [ht, hw g (w.asIdeal.inertiaDeg (𝓞 F) * m) (by rw [hd, hg]; push_cast; ring)
    (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)]
  rfl

theorem hasDat_tensor {φ ψ η : Fam F} (h : IsTensorFamily₃ φ ψ η) {a b : Dat F} (ha : HasDat φ a) (hb : HasDat ψ b) :
    HasDat η (a * b) := by
  filter_upwards [ha, hb] with v hav hbv
  intro g m hg hm
  rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor (h.1 v), Pi.mul_apply, hav g m hg hm, hbv g m hg hm]
  rfl

theorem add_dat {φ ψ η : Fam F} (h : Add φ ψ η) {a b : Dat F} (ha : HasDat φ a) (hb : HasDat ψ b) :
    HasDat η (a + b) := by
  filter_upwards [ha, hb] with v hav hbv
  intro g m hg hm
  obtain ⟨hn, j, hj, hw⟩ := h.1 v
  let eb : Fin 2 ≃ Bool := finTwoEquiv
  have hS : WD.IsSum (fun i => (cond (eb i) φ ψ).fin v) (fun _ => (0 : ℂ)) (η.fin v) :=
    ⟨hn.trans (Equiv.sum_comp eb fun b => (cond b φ ψ).n).symm, fun i => j (eb i),
      by rw [← hj]; exact eb.iSup_comp (g := fun b => LinearMap.range (j b).mulVecLin),
      fun i => hw (eb i)⟩
  rw [(ArtinGaloisProofs.e_ranks.tr_sum hS).2, Finset.sum_apply, Fin.sum_univ_two]
  have h0 : LocalCorrespondence.LF.nrm (0 : ℂ) g = 1 := by simp [LocalCorrespondence.LF.nrm]
  simp [eb, finTwoEquiv, h0, hav g m hg hm, hbv g m hg hm]
  ring
  all_goals (first | (simp_all; done) | measurability | linarith | (push_cast; ring1) | (field_simp; done) | (field_simp; ring1) | (simp; ring1) | (norm_cast; done) | (congr 2; done) | (congr!; done) | (ext; rfl) | (funext; simp; done) | (dsimp only; rfl) | cat_disch | tauto | grind | aesop | with_unfolding_all rfl)

theorem ind_poly (hM : Main) {φ' : Fam K} {φ : Fam F} (h : Ind φ' φ) (hp : Poly φ') : Poly φ := by
  obtain ⟨B, hB⟩ := hp
  refine ⟨B, ?_⟩
  filter_upwards [ae_over (F := F) hB, ae_over (F := F) φ'.unr,
    ae_over (F := F) (ram_ae (F := F) (K := K))] with v hbv hu he
  intro g
  obtain ⟨ι, _, w, e, heo⟩ := ext_above (K := K) hM.llc v
  let fi : ι → ℕ := fun i => (w i).1.asIdeal.inertiaDeg (𝓞 F)
  have hd : ∀ i, (e i).deg = fi i := fun i => by
    rw [(deg_v (w i).2 (heo i)).1, he _ (w i).2, one_mul]
  have hq : ∀ i, (lf (w i).1).q = (lf v).q ^ fi i := fun i => (deg_v (w i).2 (heo i)).2
  choose R hR using fun i (d : ℤ) => deg_any hM.llc (lf (w i).1) d
  have hf : ∀ i, 0 < fi i := fun i => Ideal.inertiaDeg_pos _ _
  have hI := h.1 v ι w e heo
  rw [ind_trace hM.llc e hI fi hf hd hq (fun i => hu _ (w i).2)
    (fun i d => (φ'.fin (w i).1).tr (R i d)) (fun i w' => tr_deg (hu _ (w i).2) (hR i _).symm) g]
  have hn : (φ.n : ℝ) = ∑ i, (fi i : ℝ) * φ'.n := by
    have h1 : φ.n = ∑ i, fi i * φ'.n := hI.1.trans (Finset.sum_congr rfl fun i _ => by rw [hd i])
    rw [h1]; push_cast; rfl
  rw [hn, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hq0 : (0 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.e_adj.qpos v
  split_ifs with hdv
  · rw [norm_mul, Complex.norm_natCast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    refine (hbv _ (w i).2 _).trans (le_of_eq ?_)
    have hqw : RamanujanSelberg.q (w i).1 = RamanujanSelberg.q v ^ fi i := by
      have := ArtinGaloisProofs.e_adj.q_under (F := F) (w i).1
      rw [(w i).2] at this
      exact this
    rw [hR, hqw, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    congr 2
    obtain ⟨c, hc⟩ := hdv
    have h0 : (fi i : ℤ) ≠ 0 := by have := hf i; omega
    rw [hc, Int.mul_ediv_cancel_left _ h0]
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ fi i)]
    ring
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Real.rpow_nonneg hq0.le _)

theorem res_poly (hM : Main) {φ : Fam F} {φ' : Fam K} (h : Res φ φ') (hp : Poly φ) : Poly φ' := by
  obtain ⟨B, hB⟩ := hp
  refine ⟨B, ?_⟩
  filter_upwards [ae_below (K := K) hB] with w hw
  intro g'
  obtain ⟨g, hd, ht⟩ := res_im hM h w g'
  rw [ht, ← h.1]
  refine (hw g).trans (le_of_eq ?_)
  have hq0 : (0 : ℝ) < RamanujanSelberg.q (w.under (𝓞 F)) := ArtinGaloisProofs.e_adj.qpos _
  rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, hd, ← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  congr 2
  unfold ArtinGaloisProofs.e_adj.fd
  push_cast
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ (w.asIdeal.inertiaDeg (𝓞 F) : ℕ))]
  ring

theorem poly_tensor {φ ψ η : Fam F} (h : IsTensorFamily₃ φ ψ η) (hφ : Poly φ) (hψ : Poly ψ) : Poly η := by
  obtain ⟨A, hA⟩ := hφ
  obtain ⟨B, hB⟩ := hψ
  refine ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with v hAv hBv
  intro g
  have hn : η.n = φ.n * ψ.n := (h.1 v).1
  have hq0 : (0 : ℝ) < RamanujanSelberg.q v := ArtinGaloisProofs.e_adj.qpos v
  rw [ArtinGaloisProofs.e_ranks.trace_of_isTensor (h.1 v), Pi.mul_apply, norm_mul, hn, Nat.cast_mul, add_mul, Real.rpow_add hq0]
  refine (mul_le_mul (hAv g) (hBv g) (norm_nonneg _) ?_).trans (le_of_eq (by ring))
  exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg hq0.le _)

theorem small_poly {φ : Fam F} (hs : Small φ) : Poly φ :=
  ⟨((φ.n : ℝ) + 1) / 2, Eventually.of_forall fun v g => small_tr_le (φ.fin v) (hs.1 v) g⟩

theorem tr_eq_of_pos (hL : LocalCorrespondence.LLC) {x : LocalCorrespondence.LF} {n : ℕ} {U V : WD x n} (hU : U.Unr) (hV : V.Unr)
    (h : ∀ w, LocalCorrespondence.LF.deg w < 0 → U.tr w = V.tr w) : U.tr = V.tr := by
  obtain ⟨S, hS⟩ := deg_one_ex hL x
  set p : Polynomial ℂ := (U.ρ S⁻¹).charpoly * (V.ρ S⁻¹).charpoly with hp
  have hpU : Polynomial.aeval (U.ρ S⁻¹) p = 0 := by rw [hp, map_mul, Matrix.aeval_self_charpoly, zero_mul]
  have hpV : Polynomial.aeval (V.ρ S⁻¹) p = 0 := by rw [hp, map_mul, Matrix.aeval_self_charpoly, mul_zero]
  have hc0 : p.coeff 0 ≠ 0 := by
    rw [hp, Polynomial.mul_coeff_zero]
    refine mul_ne_zero (fun h0 => ?_) fun h0 => ?_
    · exact det_ne U S⁻¹ (by rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero])
    · exact det_ne V S⁻¹ (by rw [Matrix.det_eq_sign_charpoly_coeff, h0, mul_zero])
  have hrec : ∀ {W : WD x n}, Polynomial.aeval (W.ρ S⁻¹) p = 0 → ∀ k : ℕ,
      ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * W.tr (S⁻¹ ^ i * S ^ k) = 0 := by
    intro W hW k
    have h1 := congrArg (fun A => Matrix.trace (A * W.ρ (S ^ k))) hW
    simp only [Matrix.zero_mul, Matrix.trace_zero, Polynomial.aeval_eq_sum_range, Finset.sum_mul, Matrix.trace_sum,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h1
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h1
    unfold WD.tr
    rw [map_mul, map_pow]
  have key : ∀ k : ℕ, U.tr (S ^ k) = V.tr (S ^ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hU' := hrec hpU k
      have hV' := hrec hpV k
      rw [Finset.sum_range_succ'] at hU' hV'
      have he : ∀ i ∈ Finset.range p.natDegree,
          p.coeff (i + 1) * U.tr (S⁻¹ ^ (i + 1) * S ^ k) = p.coeff (i + 1) * V.tr (S⁻¹ ^ (i + 1) * S ^ k) := by
        intro i _
        congr 1
        have hd : LocalCorrespondence.LF.deg (S⁻¹ ^ (i + 1) * S ^ k) = (k : ℤ) - (i + 1 : ℕ) := by
          rw [deg_hom, deg_pow, deg_pow, deg_inv', hS]; ring
        rcases Nat.lt_or_ge k (i + 1) with hk | hk
        · exact h _ (by omega)
        · have hd' : LocalCorrespondence.LF.deg (S⁻¹ ^ (i + 1) * S ^ k) = LocalCorrespondence.LF.deg (S ^ (k - (i + 1))) := by
            rw [hd, deg_pow, hS, mul_one]; omega
          rw [tr_deg hU hd', tr_deg hV hd']
          exact ih _ (by omega)
      rw [Finset.sum_congr rfl he] at hU'
      have h2 : p.coeff 0 * U.tr (S⁻¹ ^ 0 * S ^ k) = p.coeff 0 * V.tr (S⁻¹ ^ 0 * S ^ k) := by
        linear_combination hU' - hV'
      simpa using mul_left_cancel₀ hc0 h2
  funext w
  rcases lt_or_ge (LocalCorrespondence.LF.deg w) 0 with hw | hw
  · exact h w hw
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hw
    have hd' : LocalCorrespondence.LF.deg w = LocalCorrespondence.LF.deg (S ^ k) := by rw [hk, deg_pow, hS, mul_one]
    rw [tr_deg hU hd', tr_deg hV hd']
    exact key k

theorem cast_unr {x : LocalCorrespondence.LF} {n m : ℕ} (h : n = m) {V : WD x n} (hV : V.Unr) : (h ▸ V : WD x m).Unr := by
  subst h; exact hV

theorem near_iff (hM : Main) {φ ψ : Fam F} {a b : Dat F} (ha : HasDat φ a) (hb : HasDat ψ b) :
    ArtinGalois.Par.Near φ ψ ↔ φ.n = ψ.n ∧ EqAtAlmostAllPlaces a b := by
  constructor
  · intro h
    obtain ⟨v, ⟨hv, hu⟩, hu'⟩ := ((h.and φ.unr).and ψ.unr).exists
    refine ⟨?_, ?_⟩
    · have e := congrFun hv 1
      have h1 : LocalCorrespondence.LF.deg (1 : (lf v).W) = 0 := by simp [LocalCorrespondence.LF.deg]
      rw [tr_deg0 hu h1, tr_deg0 hu' h1] at e
      exact_mod_cast e
    · filter_upwards [h, ha, hb] with u hu1 hau hbu
      intro m hm
      obtain ⟨g, hg⟩ := deg_any hM.llc (lf u) (-m)
      rw [← hau g m hg hm, ← hbu g m hg hm, hu1]
  · rintro ⟨hn, hab⟩
    filter_upwards [hab, ha, hb, φ.unr, ψ.unr] with v habv hav hbv hu hu'
    rw [← cast_tr hn (φ.fin v)]
    refine tr_eq_of_pos hM.llc (cast_unr hn hu) hu' fun g hg => ?_
    rw [cast_tr hn (φ.fin v)]
    obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -LocalCorrespondence.LF.deg g by omega)
    have hm' : 0 < m := by omega
    rw [hav g m (by omega) hm', hbv g m (by omega) hm', habv m hm']

end ArtinGaloisProofs.SmallnessUnderOperations
