import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CharacterInduction.RankOneForms
import Gln.ArtinConjecture.GaloisFields.LFunctions.InductionAdjunction.ProjectionFormula
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_s1
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.InducedConverseTheorem ArtinGalois.BaseChangeIntermediate ArtinGaloisProofs.AutomorphicInductionCharacters
variable {F K M : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

def Eqv (a b : Dat F) : Prop := ∀ v m, 0 < m → a v m = b v m

theorem Eqv.ae {a b : Dat F} (h : Eqv a b) : EqAtAlmostAllPlaces a b := Eventually.of_forall h

theorem data_bound_of_equiv {a b : Dat F} (h : Eqv a b) (ha : HasPositiveBound a) : HasPositiveBound b := by
  obtain ⟨t, t0, C, hC⟩ := ha
  exact ⟨t, t0, C, fun v m hm => by rw [← h v m hm]; exact hC v m hm⟩

theorem data_bound_restrict {a : Dat F} (ha : HasPositiveBound a) : HasPositiveBound (res K a) := by
  obtain ⟨t, t0, C, hC⟩ := ha
  refine ⟨t, t0, C, fun w m hm => ?_⟩
  refine (hC _ _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)).trans (le_of_eq ?_)
  rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, ← Real.rpow_natCast (RamanujanSelberg.q _), ← Real.rpow_mul (ArtinGaloisProofs.e_adj.qpos _).le]
  congr 2
  simp only [ArtinGaloisProofs.e_adj.fd, Nat.cast_mul]
  ring

theorem hb_induced_datum {b : Dat K} (hb : HasPositiveBound b) : HasPositiveBound (ind F b) := by
  obtain ⟨t, t0, C, hC⟩ := hb
  refine ⟨t, t0, max C 0 * Module.finrank F K, fun v m hm => ?_⟩
  rw [ind, finsum_mem_eq_finite_toFinset_sum _ (RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v), ← ArtinGaloisProofs.e_adj.sum_ramificationIdx_mul_inertiaDeg_over (F := F) (K := K) v,
    Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w hw => ?_)
  have hq : (0 : ℝ) ≤ RamanujanSelberg.q v ^ ((1 / 2 - t) * m) := Real.rpow_nonneg (ArtinGaloisProofs.e_adj.qpos _).le _
  split_ifs with hd
  · have hv : w.under (𝓞 F) = v := by simpa using hw
    obtain ⟨j, hj⟩ := hd
    have hf : 0 < w.asIdeal.inertiaDeg (𝓞 F) := Ideal.inertiaDeg_pos _ _
    have hj0 : 0 < j := Nat.pos_of_mul_pos_left (hj ▸ hm : 0 < w.asIdeal.inertiaDeg (𝓞 F) * j)
    subst hj
    rw [Nat.mul_div_cancel_left _ hf, norm_mul, Complex.norm_natCast]
    have e : RamanujanSelberg.q w ^ ((1 / 2 - t) * j) = RamanujanSelberg.q v ^ ((1 / 2 - t) * ((w.asIdeal.inertiaDeg (𝓞 F) * j : ℕ) : ℝ)) := by
      rw [ArtinGaloisProofs.e_adj.q_under (F := F) w, hv, ← Real.rpow_natCast (RamanujanSelberg.q _), ← Real.rpow_mul (ArtinGaloisProofs.e_adj.qpos _).le]
      congr 1
      simp only [ArtinGaloisProofs.e_adj.fd, Nat.cast_mul]
      ring
    calc _ ≤ (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) * (max C 0 * RamanujanSelberg.q w ^ ((1 / 2 - t) * j)) := by
          refine mul_le_mul_of_nonneg_left ((hC w j hj0).trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (ArtinGaloisProofs.e_adj.qpos _).le _)
      _ ≤ _ := by
          rw [e, ← mul_assoc, mul_comm _ (max C 0)]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)) hq
          exact_mod_cast Nat.le_mul_of_pos_left _ (Ideal.ramificationIdx_pos _ _)
  · rw [norm_zero]; exact mul_nonneg (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)) hq

theorem res_ae {a a' : Dat F} (h : EqAtAlmostAllPlaces a a') : EqAtAlmostAllPlaces (res K a) (res K a') := by
  have hfin : {w : RamanujanSelberg.Pl K | ¬ ∀ m, 0 < m → a (w.under (𝓞 F)) m = a' (w.under (𝓞 F)) m}.Finite :=
    ((Filter.eventually_cofinite.1 h).biUnion fun v _ => RamanujanSelberg.CuspFormVectorClauses.finite_setOf_under_eq₂ (K := K) v).subset
      fun w hw => Set.mem_biUnion hw rfl
  filter_upwards [hfin.compl_mem_cofinite] with w hw m hm
  exact (not_not.1 hw) _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) hm)

theorem res_res [Field M] [NumberField M] [Algebra F M] [Algebra K M] [IsScalarTower F K M] (a : Dat F) :
    res M (res K a) = res M a := by
  funext w m
  have h : w.asIdeal.inertiaDeg (𝓞 F) = (w.under (𝓞 K)).asIdeal.inertiaDeg (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 K) := by
    have : w.asIdeal.LiesOver (w.under (𝓞 K)).asIdeal := ⟨rfl⟩
    exact Ideal.inertiaDeg_tower ..
  show a ((w.under (𝓞 K)).under (𝓞 F)) _ = a (w.under (𝓞 F)) _
  rw [h, mul_assoc]
  congr 1
  exact HeightOneSpectrum.ext (Ideal.under_under w.asIdeal)

theorem g_eqv (hI : IsSemidefiniteInnerProduct) {a b : Dat F} (h : Eqv a b) (ha : G a) : G b := g_ae hI ha (data_bound_of_equiv h ha.2) h.ae

theorem g_ind (hI : IsSemidefiniteInnerProduct) {b : Dat K} (hb : G b) : G (ind F b) := by
  have h0 : HasFiniteNorm (0 : Dat F) := ⟨fun x _ => by simp [term, summable_zero], 0, fun x _ _ => by simp [Z, term]⟩
  exact ⟨((hI F K).2.2.2.2 0 b h0 hb.1).1, hb_induced_datum hb.2⟩

theorem g_res (hI : IsSemidefiniteInnerProduct) {a : Dat F} (ha : G a) : G (res K a) := by
  have h0 : HasFiniteNorm (0 : Dat K) := ⟨fun x _ => by simp [term, summable_zero], 0, fun x _ _ => by simp [Z, term]⟩
  exact ⟨((hI F K).2.2.2.2 a 0 ha.1 h0).2.1, data_bound_restrict ha.2⟩

theorem inner_ind_left_eq_inner_res (hI : IsSemidefiniteInnerProduct) {a : Dat F} {b : Dat K} (ha : G a) (hb : G b) : ip (ind F b) a = ip b (res K a) :=
  ((hI F K).2.2.2.2 a b ha.1 hb.1).2.2.1

theorem inner_ind_right_eq_inner_res (hI : IsSemidefiniteInnerProduct) {a : Dat F} {b : Dat K} (ha : G a) (hb : G b) : ip a (ind F b) = ip (res K a) b := by
  rw [ip_conj_symm hI (g_ind hI hb) ha, inner_ind_left_eq_inner_res hI ha hb, ← ip_conj_symm hI hb (g_res hI ha)]

theorem inner_ind_ind_left (hI : IsSemidefiniteInnerProduct) [Field M] [NumberField M] [Algebra F M] [Algebra K M] [IsScalarTower F K M] {b : Dat M}
    {a : Dat F} (hb : G b) (ha : G a) : ip (ind F (ind K b)) a = ip (ind F b) a := by
  rw [inner_ind_left_eq_inner_res hI ha (g_ind hI hb), inner_ind_left_eq_inner_res hI (g_res hI ha) hb, inner_ind_left_eq_inner_res hI ha hb, res_res]

theorem ip_ind_ind_eq_ip_ind (hI : IsSemidefiniteInnerProduct) [Field M] [NumberField M] [Algebra F M] [Algebra K M] [IsScalarTower F K M] {b : Dat M}
    {a : Dat F} (hb : G b) (ha : G a) : ip a (ind F (ind K b)) = ip a (ind F b) := by
  rw [ip_conj_symm hI (g_ind hI (g_ind hI hb)) ha, inner_ind_ind_left hI hb ha, ← ip_conj_symm hI (g_ind hI hb) ha]

end ArtinGaloisProofs.e_s1
