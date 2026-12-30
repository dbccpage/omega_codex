import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.Main
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s3
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem
open ArtinGaloisProofs.e_adj (qpos one_lt_residueCard₁₈ bd_pos)

section one
variable {F : Type} [Field F] [NumberField F]

theorem bd_mono {ϑ ϑ' : ℝ} {a : Dat F} (h : Bd ϑ a) (hle : ϑ' ≤ ϑ) : Bd ϑ' a := by
  obtain ⟨C, hC, h⟩ := bd_pos h
  refine ⟨C, fun v m hm => (h v m hm).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  refine Real.rpow_le_rpow_of_exponent_le (one_lt_residueCard₁₈ v).le ?_
  have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith

theorem bd_mul_le {ϑ : ℝ} {a η : Dat F} (h : Bd ϑ a) (hη : ∀ v m, ‖η v m‖ ≤ 1) : Bd ϑ (η * a) := by
  obtain ⟨C, hC, h⟩ := bd_pos h
  refine ⟨C, fun v m hm => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, norm_mul]
  calc ‖η v m‖ * ‖a v m‖ ≤ 1 * ‖a v m‖ := mul_le_mul_of_nonneg_right (hη v m) (norm_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact h v m hm

theorem bd_add {ϑ : ℝ} {a b : Dat F} (ha : Bd ϑ a) (hb : Bd ϑ b) : Bd ϑ (a + b) := by
  obtain ⟨C, hC, ha⟩ := bd_pos ha
  obtain ⟨C', hC', hb⟩ := bd_pos hb
  refine ⟨C + C', fun v m hm => ?_⟩
  rw [Pi.add_apply, Pi.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha v m hm) (hb v m hm))

theorem bd_smul {ϑ : ℝ} {a : Dat F} (z : ℂ) (ha : Bd ϑ a) : Bd ϑ (z • a) := by
  obtain ⟨C, hC, ha⟩ := bd_pos ha
  refine ⟨‖z‖ * C, fun v m hm => ?_⟩
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha v m hm) (norm_nonneg _)

theorem bd_zero (ϑ : ℝ) : Bd ϑ (0 : Dat F) := ⟨0, fun v m _ => by simp⟩

theorem bd_neg {ϑ : ℝ} {a : Dat F} (ha : Bd ϑ a) : Bd ϑ (-a) := by
  have := bd_smul (-1) ha; rwa [neg_one_smul] at this

theorem bd_sub {ϑ : ℝ} {a b : Dat F} (ha : Bd ϑ a) (hb : Bd ϑ b) : Bd ϑ (a - b) := by
  rw [sub_eq_add_neg]; exact bd_add ha (bd_neg hb)

theorem bd_sum {ϑ : ℝ} {ι : Type} (s : Finset ι) (a : ι → Dat F) (ha : ∀ i ∈ s, Bd ϑ (a i)) :
    Bd ϑ (∑ i ∈ s, a i) := by
  induction s using Finset.induction_on with
  | empty => simpa using bd_zero ϑ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact bd_add (ha i (Finset.mem_insert_self _ _)) (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))

theorem ae_refl' (a : Dat F) : EqAtAlmostAllPlaces a a := Eventually.of_forall fun _ _ _ => rfl
theorem ae_symm' {a b : Dat F} (h : EqAtAlmostAllPlaces a b) : EqAtAlmostAllPlaces b a := h.mono fun _ h m hm => (h m hm).symm
theorem ae_trans' {a b c : Dat F} (h : EqAtAlmostAllPlaces a b) (h' : EqAtAlmostAllPlaces b c) : EqAtAlmostAllPlaces a c := by
  filter_upwards [h, h'] with v h1 h2 m hm using (h1 m hm).trans (h2 m hm)
theorem ae_mul {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a * b) (a' * b') := by
  filter_upwards [h, h'] with v h1 h2 m hm
  simp [Pi.mul_apply, h1 m hm, h2 m hm]
theorem ae_add {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a + b) (a' + b') := by
  filter_upwards [h, h'] with v h1 h2 m hm
  simp [Pi.add_apply, h1 m hm, h2 m hm]
theorem ae_sub {a a' b b' : Dat F} (h : EqAtAlmostAllPlaces a a') (h' : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (a - b) (a' - b') := by
  filter_upwards [h, h'] with v h1 h2 m hm
  simp [Pi.sub_apply, h1 m hm, h2 m hm]
theorem ae_smul {a a' : Dat F} (z : ℂ) (h : EqAtAlmostAllPlaces a a') : EqAtAlmostAllPlaces (z • a) (z • a') := by
  filter_upwards [h] with v h1 m hm
  simp [Pi.smul_apply, h1 m hm]

theorem ip_eq_of_ae_eq_left (hip : IsSemidefiniteInnerProduct) {a a' b : Dat F} {ϑ : ℝ} (hϑ : 0 < ϑ) (ha : Bd ϑ a) (ha' : Bd ϑ a') (hb : Bd ϑ b)
    (he : EqAtAlmostAllPlaces a a') (hfa : HasFiniteNorm a) (hfb : HasFiniteNorm b) : HasFiniteNorm a' ∧ ip a' b = ip a b :=
  (hip F F).2.2.1 a a' b ϑ hϑ ha ha' he hfa hfb hb

end one

section two
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem ae_ind {b b' : Dat K} (h : EqAtAlmostAllPlaces b b') : EqAtAlmostAllPlaces (ind F b) (ind F b') := by
  have h2 := RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_forall_under_eq₂ (F := F) (K := K) h
  filter_upwards [h2] with v hv m hm
  simp only [ind]
  refine finsum_mem_congr rfl fun w hw => ?_
  split_ifs with hd
  · have hf := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
    have : 0 < m / w.asIdeal.inertiaDeg (𝓞 F) := Nat.div_pos (Nat.le_of_dvd hm hd) hf
    rw [hv w hw _ this]
  · rfl

theorem ae_res {a a' : Dat F} (h : EqAtAlmostAllPlaces a a') : EqAtAlmostAllPlaces (res K a) (res K a') := by
  have h2 := RamanujanSelberg.CuspFormVectorClauses.eventually_cofinite_under₆ (F := F) (K := K) h
  filter_upwards [h2] with w hw m hm
  simp only [res]
  exact hw _ (Nat.mul_pos (ArtinGaloisProofs.e_adj.fd_pos (F := F) w) hm)

theorem bd_res {ϑ : ℝ} {a : Dat F} (ha : Bd ϑ a) : Bd ϑ (res K a) := by
  obtain ⟨C, hC, ha⟩ := bd_pos ha
  refine ⟨C, fun w m hm => ?_⟩
  simp only [res]
  have hf := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
  refine (ha _ _ (Nat.mul_pos hf hm)).trans (le_of_eq ?_)
  rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, ← Real.rpow_natCast, ← Real.rpow_mul (qpos _).le]
  congr 2
  push_cast [ArtinGaloisProofs.e_adj.fd]
  ring

theorem sum_fd_le (v : RamanujanSelberg.Pl F) :
    ∑ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset, (ArtinGaloisProofs.e_adj.fd F w : ℝ) ≤ Module.finrank F K := by
  rw [← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v, Nat.cast_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)

theorem bd_ind {ϑ : ℝ} {b : Dat K} (hb : Bd ϑ b) : Bd ϑ (ind F b) := by
  obtain ⟨C, hC, hb⟩ := bd_pos hb
  refine ⟨Module.finrank F K * C, fun v m hm => ?_⟩
  have hq := qpos v
  simp only [ind]
  rw [finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ v)]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ w ∈ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).toFinset,
      ‖if w.asIdeal.inertiaDeg (𝓞 F) ∣ m then (w.asIdeal.inertiaDeg (𝓞 F) : ℂ) * b w (m / w.asIdeal.inertiaDeg (𝓞 F))
        else 0‖ ≤ (ArtinGaloisProofs.e_adj.fd F w : ℝ) * (C * RamanujanSelberg.q v ^ ((1 / 2 - ϑ) * m)) := by
    intro w hw
    have hwv : w.under (𝓞 F) = v := by simpa using hw
    have hf := ArtinGaloisProofs.e_adj.fd_pos (F := F) w
    split_ifs with hd
    · rw [norm_mul, Complex.norm_natCast]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have := hb w _ (Nat.div_pos (Nat.le_of_dvd hm hd) hf)
      refine this.trans (le_of_eq ?_)
      rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, hwv, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
      congr 2
      obtain ⟨k, hk⟩ := hd
      have hf' : 0 < w.asIdeal.inertiaDeg (𝓞 F) := hf
      simp only [ArtinGaloisProofs.e_adj.fd] at hk ⊢
      rw [hk, Nat.mul_div_cancel_left _ hf']
      push_cast; ring
    · simp only [norm_zero]; positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (sum_fd_le v) (by positivity)

end two
end ArtinGaloisProofs.e_s3
