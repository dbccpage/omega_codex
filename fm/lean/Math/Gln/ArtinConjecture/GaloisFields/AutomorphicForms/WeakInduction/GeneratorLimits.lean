import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.ClassWeights
import Gln.ArtinConjecture.GaloisFields.Statements.BaseChange.AuxiliaryStatement
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section stepT
variable {k K : Type} [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K]

theorem claim_lim (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hTP : WeakTensorProductExists k) (hTw : ArtinGalois.InducedDatumApproximation.Tw) (hR1 : ArtinGalois.EL.R1) (hCl : ArtinGalois.TemperedRankinSelbergFiniteness.Claim)
    (hCI : ∀ χ : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → Auto (ind k (cuspFormDatum χ)))
    {η : ℕ → RamanujanSelberg.Form K} (hη : ∀ i, ArtinGalois.InducedDatumApproximation.FinChar (η i)) {χ χ' : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ)
    (hχ' : ArtinGalois.InducedDatumApproximation.FinChar χ') {π π' : RamanujanSelberg.Form k} (hπ : Sph π.φ) (hπ' : Sph π'.φ) {r : ℕ → Dat k}
    (hr : ∀ i, r i = ind k (cuspFormDatum χ * cuspFormDatum (η i)) * star (ind k (cuspFormDatum χ' * cuspFormDatum (η i))) -
      ind k (cuspFormDatum χ * star (cuspFormDatum χ')))
    {i₀ : ℕ} (horth : ∀ i ≥ i₀, ∀ j ≥ i₀, ∃ n : ℕ, Pair (r i) (r j) n ∧ n ≤ Module.finrank k K ^ 4 ∧ (i ≠ j → n = 0)) :
    Tendsto (fun i => ip (r i * cuspFormDatum π) (cuspFormDatum π')) atTop (𝓝 0) := by
  obtain ⟨R, τ, hτ⟩ := hCl k hTP π π' hπ hπ'
  choose U hU using hτ
  have hU1 : ∀ h H1 H2, IsSum (U h H1 H2) := fun h H1 H2 => (hU h H1 H2).1
  have hU2 : ∀ h H1 H2, EqAtAlmostAllPlaces (isobaricSumDatum (U h H1 H2)) (cuspFormDatum π * cuspFormDatum h) := fun h H1 H2 => (hU h H1 H2).2.1
  let g : Fin R → RamanujanSelberg.Form k := fun j =>
    if H : ∃ h : RamanujanSelberg.Form k, Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces ∧ Near h (τ j) then H.choose else π
  have hg : ∀ j, Sph (g j).φ := fun j => by
    by_cases H : ∃ h : RamanujanSelberg.Form k, Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces ∧ Near h (τ j)
    · simp only [g]; rw [dif_pos H]; exact H.choose_spec.1
    · simp only [g]; rw [dif_neg H]; exact hπ
  have hgj : ∀ j, (∃ h : RamanujanSelberg.Form k, Sph h.φ ∧ h.IsTemperedAtAlmostAllPlaces ∧ Near h (τ j)) → Near (g j) (τ j) := fun j H => by
    simp only [g]; rw [dif_pos H]; exact H.choose_spec.2.2
  have hrf : ∀ i ≥ i₀, HasFiniteNorm (r i) := fun i hi => by
    obtain ⟨n, hn, -, -⟩ := horth i hi i hi; exact pair_fin hn
  have hrB : ∀ i, ∃ C, 0 ≤ C ∧ Bdd C (r i) := fun i => by rw [hr i]; exact r_bdd hR1 hχ hχ' (hη i)
  have hrb : ∀ i, HasExponentBound (r i) := fun i => by
    obtain ⟨C, hC, hb⟩ := hrB i; exact HasExponentBound.of_bdd hC hb
  have key : ∀ i ≥ i₀, ip (r i * cuspFormDatum π) (cuspFormDatum π') = ∑ j, phi π' τ U j * ip (r i) (cuspFormDatum (g j)) := by
    intro i _
    obtain ⟨P, N, hPs, hNs, hPt, hNt, hae⟩ := r_decomp hTP hTw hR1 hCI hχ hχ' (hη i)
    rw [← hr i] at hae
    have hW := ae_sub (ae_dL_mul_datF_sum_datS_Uc hU2 hPs hPt) (ae_dL_mul_datF_sum_datS_Uc hU2 hNs hNt)
    have hae2 : EqAtAlmostAllPlaces (r i * cuspFormDatum π)
        ((P.map fun h => isobaricSumDatum (ChosenIsobaricSum U h)).sum - (N.map fun h => isobaricSumDatum (ChosenIsobaricSum U h)).sum) := by
      refine ae_trans (ae_mul hae (ae_refl _)) ?_
      rw [sub_mul]; exact hW
    obtain ⟨C, hC, hCb⟩ := hrB i
    have hrpf : HasFiniteNorm (r i * cuspFormDatum π) := (tw (finiteNorm_formDatum hO hπ) hCb).1
    have hrpb : HasExponentBound (r i * cuspFormDatum π) := HasExponentBound.mul_bdd hC hCb (hasExponentBound_formDatum hL hπ)
    rw [← (ae_ip' hrpb ((bdP_sum_datS_Uc hL hU1 P).sub (bdP_sum_datS_Uc hL hU1 N)) (hasExponentBound_formDatum hL hπ') hae2 hrpf
      (finiteNorm_formDatum hO hπ')).2]
    rw [dataInner_sub_left (finN_sum_datS_Uc hO hU1 P) (finN_sum_datS_Uc hO hU1 N) (finiteNorm_formDatum hO hπ'), ip_sum_datS_Uc_eq_sum_val hO hπ' hU1, ip_sum_datS_Uc_eq_sum_val hO hπ' hU1,
      val_list hO hL hπ' hU g hg hgj hPs hPt, val_list hO hL hπ' hU g hg hgj hNs hNt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← dataInner_sub_left (finN_dL hO hPs) (finN_dL hO hNs) (finiteNorm_formDatum hO (hg j))]
    congr 1
    exact (ae_ip' ((bdP_dL hL hPs).sub (bdP_dL hL hNs)) (hrb i) (hasExponentBound_formDatum hL (hg j)) (ae_symm hae)
      (fin_sub (finN_dL hO hPs) (finN_dL hO hNs)) (finiteNorm_formDatum hO (hg j))).2.symm
  have hlim : ∀ j, Tendsto (fun i => ip (r i) (cuspFormDatum (g j))) atTop (𝓝 0) := by
    intro j
    have hM : (0 : ℝ) < (Module.finrank k K : ℝ) ^ 4 + 1 := by positivity
    have h := bessel_tend (r := fun n => r (n + i₀)) (w := cuspFormDatum (g j)) hM (fun n => hrf _ (by omega))
      (finiteNorm_formDatum hO (hg j)) (fun a b hab => by
        obtain ⟨n, hn, -, h0⟩ := horth (a + i₀) (by omega) (b + i₀) (by omega)
        rw [datumInner_eq_of_pair hn, h0 (by omega)]; simp) (fun a => by
        obtain ⟨n, hn, hn4, -⟩ := horth (a + i₀) (by omega) (a + i₀) (by omega)
        unfold nq; rw [datumInner_eq_of_pair hn]; simp only [Complex.natCast_re]
        have : (n : ℝ) ≤ (Module.finrank k K : ℝ) ^ 4 := by exact_mod_cast hn4
        linarith)
    exact (tendsto_add_atTop_iff_nat i₀).1 h
  have hsum : Tendsto (fun i => ∑ j, phi π' τ U j * ip (r i) (cuspFormDatum (g j))) atTop (𝓝 0) := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin R)) fun j _ => (hlim j).const_mul (phi π' τ U j)
    simpa using this
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop i₀] with i hi
  exact (key i hi).symm

def gen (χ : RamanujanSelberg.Form K) (π : RamanujanSelberg.Form k) : Dat K := cuspFormDatum χ * res K (cuspFormDatum π)

theorem proj (hAdj : Adj) (b : Dat K) (a : Dat k) : AgreeAtPositivePowers (ind k (b * res K a)) (ind k b * a) :=
  fun v m hm => (hAdj k K).2.2.2.1 b a v m hm

theorem ind_fin' (hIP : IsSemidefiniteInnerProduct) {b : Dat K} (hb : HasFiniteNorm b) : HasFiniteNorm (ind k b) :=
  ((hIP k K).2.2.2.2 0 b fin_zero hb).1

theorem res_fin' (hIP : IsSemidefiniteInnerProduct) {a : Dat k} (ha : HasFiniteNorm a) : HasFiniteNorm (res K a) :=
  ((hIP k K).2.2.2.2 a 0 ha fin_zero).2.1

theorem adj' (hIP : IsSemidefiniteInnerProduct) {a : Dat k} {b : Dat K} (ha : HasFiniteNorm a) (hb : HasFiniteNorm b) : ip (ind k b) a = ip b (res K a) :=
  ((hIP k K).2.2.2.2 a b ha hb).2.2.1

theorem normSq_ind_le (hIP : IsSemidefiniteInnerProduct) {b : Dat K} (hb : HasFiniteNorm b) : nq (ind k b) ≤ Module.finrank k K * nq b := by
  have h := ((hIP k K).2.2.2.2 0 b fin_zero hb).2.2.2.1
  rwa [norm_dataInner_self (ind_fin' hIP hb), norm_dataInner_self hb] at h

theorem normSq_res_le (hIP : IsSemidefiniteInnerProduct) {a : Dat k} (ha : HasFiniteNorm a) : nq (res K a) ≤ Module.finrank k K * nq a := by
  have h := ((hIP k K).2.2.2.2 a 0 ha fin_zero).2.2.2.2
  rwa [norm_dataInner_self (res_fin' hIP ha), norm_dataInner_self ha] at h

theorem gen_fin (hO : Orth) (hIP : IsSemidefiniteInnerProduct) (hR1 : ArtinGalois.EL.R1) {χ : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) {π : RamanujanSelberg.Form k}
    (hπ : Sph π.φ) : HasFiniteNorm (gen χ π) :=
  (tw (res_fin' (K := K) hIP (finiteNorm_formDatum hO hπ)) (char_bdd' hR1 hχ)).1

theorem bdP_gen (hL : LuoRudnickSarnakExponentBound) (hR1 : ArtinGalois.EL.R1) {χ : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) {π : RamanujanSelberg.Form k}
    (hπ : Sph π.φ) : HasExponentBound (gen χ π) :=
  HasExponentBound.mul_bdd (by norm_num) (char_bdd' hR1 hχ) (HasExponentBound.res (hasExponentBound_formDatum hL hπ))

theorem tendsto_inner_generators (hO : Orth) (hL : LuoRudnickSarnakExponentBound) (hTP : WeakTensorProductExists k) (hTw : ArtinGalois.InducedDatumApproximation.Tw) (hR1 : ArtinGalois.EL.R1) (hCl : ArtinGalois.TemperedRankinSelbergFiniteness.Claim)
    (hAdj : Adj) (hIP : IsSemidefiniteInnerProduct) (hCI : ∀ χ : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → Auto (ind k (cuspFormDatum χ)))
    {η : ℕ → RamanujanSelberg.Form K} (hη : ∀ i, ArtinGalois.InducedDatumApproximation.FinChar (η i))
    (hCh : ∀ χ χ' : RamanujanSelberg.Form K, ArtinGalois.InducedDatumApproximation.FinChar χ → ArtinGalois.InducedDatumApproximation.FinChar χ' → ∃ i₀ : ℕ,
      (∀ i ≥ i₀, Pair (ind k (cuspFormDatum χ * cuspFormDatum (η i))) (ind k (cuspFormDatum χ * cuspFormDatum (η i))) 1) ∧
      ∀ r : ℕ → Dat k, (∀ i, r i = ind k (cuspFormDatum χ * cuspFormDatum (η i)) * star (ind k (cuspFormDatum χ' * cuspFormDatum (η i))) -
        ind k (cuspFormDatum χ * star (cuspFormDatum χ'))) →
        ∀ i ≥ i₀, ∀ j ≥ i₀, ∃ n : ℕ, Pair (r i) (r j) n ∧ n ≤ Module.finrank k K ^ 4 ∧ (i ≠ j → n = 0))
    {χ χ' : RamanujanSelberg.Form K} (hχ : ArtinGalois.InducedDatumApproximation.FinChar χ) (hχ' : ArtinGalois.InducedDatumApproximation.FinChar χ') {π π' : RamanujanSelberg.Form k} (hπ : Sph π.φ)
    (hπ' : Sph π'.φ) :
    Tendsto (fun i => ip (ind k (cuspFormDatum (η i) * gen χ π)) (ind k (cuspFormDatum (η i) * gen χ' π'))) atTop
      (𝓝 (ip (gen χ π) (gen χ' π'))) := by
  obtain ⟨i₀, -, hrr⟩ := hCh χ χ' hχ hχ'
  set r : ℕ → Dat k := fun i => ind k (cuspFormDatum χ * cuspFormDatum (η i)) * star (ind k (cuspFormDatum χ' * cuspFormDatum (η i))) -
    ind k (cuspFormDatum χ * star (cuspFormDatum χ')) with hr
  have hlim := claim_lim hO hL hTP hTw hR1 hCl hCI hη hχ hχ' hπ hπ' (r := r) (fun i => rfl) (hrr r fun i => rfl)
  set B0 := ind k (cuspFormDatum χ * star (cuspFormDatum χ')) with hB0
  have hB0b : Bdd (Module.finrank k K * (1 * 1)) B0 :=
    ind_bdd (by norm_num) ((char_bdd' hR1 hχ).mul (char_bdd' hR1 hχ').star (by norm_num))
  have hπf := finiteNorm_formDatum hO hπ
  have hπf' := finiteNorm_formDatum hO hπ'
  have hB0f : HasFiniteNorm (B0 * cuspFormDatum π) := (tw hπf hB0b).1
  have h0 : ip (gen χ π) (gen χ' π') = ip (B0 * cuspFormDatum π) (cuspFormDatum π') := by
    unfold gen
    rw [ip_mul_right_eq_ip_star_mul]
    have hbf : HasFiniteNorm (star (cuspFormDatum χ') * (cuspFormDatum χ * res K (cuspFormDatum π))) := by
      rw [← mul_assoc]
      exact (tw (res_fin' (K := K) hIP hπf) (((char_bdd' hR1 hχ').star).mul (char_bdd' hR1 hχ) (by norm_num))).1
    rw [← adj' hIP hπf' hbf]
    refine ip_congr_of_eqP ?_ (agreeAtPositivePowers_refl _)
    have e : star (cuspFormDatum χ') * (cuspFormDatum χ * res K (cuspFormDatum π)) = (cuspFormDatum χ * star (cuspFormDatum χ')) * res K (cuspFormDatum π) := by ring
    rw [e]; exact proj hAdj _ _
  have hQ : ∀ i, ip (ind k (cuspFormDatum (η i) * gen χ π)) (ind k (cuspFormDatum (η i) * gen χ' π')) =
      ip (r i * cuspFormDatum π) (cuspFormDatum π') + ip (B0 * cuspFormDatum π) (cuspFormDatum π') := by
    intro i
    have e1 : cuspFormDatum (η i) * gen χ π = (cuspFormDatum χ * cuspFormDatum (η i)) * res K (cuspFormDatum π) := by unfold gen; ring
    have e2 : cuspFormDatum (η i) * gen χ' π' = (cuspFormDatum χ' * cuspFormDatum (η i)) * res K (cuspFormDatum π') := by unfold gen; ring
    rw [e1, e2, ip_congr_of_eqP (proj hAdj _ _) (proj hAdj _ _), ip_mul_right_eq_ip_star_mul]
    obtain ⟨C, hC, hCb⟩ := r_bdd (k := k) hR1 hχ hχ' (hη i)
    have hrf : HasFiniteNorm (r i * cuspFormDatum π) := (tw hπf hCb).1
    rw [← datumInner_add_left hrf hB0f hπf']
    congr 1
    simp only [hr, hB0]; ring
  rw [h0]
  have := hlim.add_const (ip (B0 * cuspFormDatum π) (cuspFormDatum π'))
  rw [zero_add] at this
  exact this.congr fun i => (hQ i).symm

end stepT
end ArtinGaloisProofs.e_core
