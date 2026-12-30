import Gln.ArtinConjecture.GaloisFields.Statements.LocalConstants.InducedCharacterStatements
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.CuspFormCombinations
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.UnramifiedComparison.UnramifiedWeilDeligne
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.BaseChangeFibres.CuspFormPairings
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.VirtualFamilySignPositivity
open ArtinGalois ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par
open ArtinGaloisProofs.UnramifiedTensorGaloisPlaces (IsPowerSumDatum)
variable {F : Type} [Field F] [NumberField F]

theorem conv_smul (z : ℂ) {a : Dat F} (h : Conv a) : Conv (fun v m => z * a v m) := by
  intro x hx
  refine ((h x hx).mul_left (‖z‖ * ‖z‖)).congr fun p => ?_
  simp only [term, norm_div, norm_mul, norm_star]
  ring

theorem pair_smul (z : ℂ) {a b : Dat F} {c : ℂ} (h : Pair a b c) : Pair (fun v m => z * a v m) b (z * c) := by
  refine ⟨conv_smul z h.1, h.2.1, (h.2.2.const_mul z).congr fun x => ?_⟩
  simp only [Z, term]
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  exact tsum_congr fun p => by ring

theorem boundedDatum_smul (z : ℂ) {a : Dat F} (h : ArtinGaloisProofs.BaseChangeFibres.HasPowerSaving a) : ArtinGaloisProofs.BaseChangeFibres.HasPowerSaving (fun v m => z * a v m) := by
  obtain ⟨ϑ, h0, C, hC⟩ := h
  refine ⟨ϑ, h0, ‖z‖ * C, fun v m hm => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC v m hm) (norm_nonneg _)

theorem one_form (ho : Orth) (hl : LuoRudnickSarnakExponentBound) {a : Dat F} (hV : IsVirtualSum a) (hb : Bd (1 / 2) a) (hp : Pair a a 1) :
    ∃ (f : RamanujanSelberg.Form F) (T : ℤ), Sph f.φ ∧ (T = 1 ∨ T = -1) ∧ EqAtAlmostAllPlaces a fun v m => (T : ℂ) * cuspFormDatum f v m := by
  obtain ⟨r, f, n, hf, he⟩ := hV
  let B : Dat F := fun v m => ∑ i, (n i : ℂ) * cuspFormDatum (f i) v m
  let s : Setoid (Fin r) := ⟨fun i j => Pair.Near (f i) (f j),
    fun i => Eventually.of_forall fun _ _ _ => rfl, fun h => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_symm h,
    fun h h' => ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.ae_trans h h'⟩
  let T : Quotient s → ℤ := fun q => ∑ i with Quotient.mk s i = q, n i
  have ga : ArtinGaloisProofs.BaseChangeFibres.HasPowerSaving a := ⟨1 / 2, by norm_num, hb⟩
  have gi : ∀ i, ArtinGaloisProofs.BaseChangeFibres.HasPowerSaving (fun v m => (n i : ℂ) * cuspFormDatum (f i) v m) :=
    fun i => boundedDatum_smul _ (ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_formDatum hl _ (hf i))
  have gB : ArtinGaloisProofs.BaseChangeFibres.HasPowerSaving B := ArtinGaloisProofs.BaseChangeFibres.hasPowerSaving_sum gi
  have ci : ∀ i, Conv (fun v m => (n i : ℂ) * cuspFormDatum (f i) v m) :=
    fun i => conv_smul _ (ArtinGaloisProofs.BaseChangeFibres.conv_form ho (hf i))
  have hB : ∀ j, Pair B (cuspFormDatum (f j)) (T (Quotient.mk s j) : ℂ) := by
    intro j
    have h := ArtinGaloisProofs.BaseChangeFibres.pair_sum ci (ArtinGaloisProofs.BaseChangeFibres.conv_form ho (hf j))
      fun i => pair_smul (n i : ℂ) (ho F (f i) (f j) (hf i) (hf j)).2
    have e : ∑ i, (n i : ℂ) * (if Pair.Near (f i) (f j) then 1 else 0) = (T (Quotient.mk s j) : ℂ) := by
      simp only [T, Int.cast_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by
        have : Quotient.mk s i = Quotient.mk s j ↔ Pair.Near (f i) (f j) := Quotient.eq
        simp [this]
    exact e ▸ h
  have hBB : Pair B B (∑ i, (n i : ℂ) * star (T (Quotient.mk s i) : ℂ)) :=
    ArtinGaloisProofs.BaseChangeFibres.pair_sum ci (ArtinGaloisProofs.BaseChangeFibres.conv_sum ci)
      fun i => pair_smul (n i : ℂ) (ArtinGaloisProofs.BaseChangeFibres.pair_symm (hB i))
  have h1 : Pair B B 1 :=
    ArtinGaloisProofs.BaseChangeFibres.pair_right (ArtinGaloisProofs.BaseChangeFibres.pair_left hp he ga gB ga) he gB ga gB
  have e1 : ∑ q, T q * T q = 1 := by
    have e := ArtinGaloisProofs.BaseChangeFibres.pair_unique hBB h1
    simp only [star_intCast] at e
    have e' : ∑ i, n i * T (Quotient.mk s i) = 1 := by exact_mod_cast e
    rw [← e', ← Finset.sum_fiberwise Finset.univ (Quotient.mk s)]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_lhs => arg 1; simp only [T]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
  obtain ⟨q, hq⟩ : ∃ q, T q ≠ 0 := by
    by_contra! h
    simp [h] at e1
  have e2 := Finset.add_sum_erase Finset.univ (fun q => T q * T q) (Finset.mem_univ q)
  rw [e1] at e2
  have hq1 : 1 ≤ T q * T q := (by have := mul_self_pos.2 hq; omega)
  have hr : 0 ≤ ∑ p ∈ Finset.univ.erase q, T p * T p := Finset.sum_nonneg fun p _ => mul_self_nonneg _
  have hT : T q * T q = 1 := by linarith
  have hz : ∀ p, p ≠ q → T p = 0 := fun p hp => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => mul_self_nonneg (T p)).1
      (show ∑ p ∈ Finset.univ.erase q, T p * T p = 0 by linarith) p (by simp [hp])
    simpa using this
  refine ⟨f q.out, T q, hf _, mul_self_eq_one_iff.1 hT, ?_⟩
  have hev : ∀ᶠ v in cofinite, ∀ i, ∀ m, 0 < m → cuspFormDatum (f i) v m = cuspFormDatum (f (Quotient.mk s i).out) v m :=
    eventually_all.2 fun i => (Quotient.exact (Quotient.out_eq (Quotient.mk s i)).symm : Pair.Near (f i) _)
  refine (he.and hev).mono fun v hv m hm => ?_
  rw [hv.1 m hm]
  beta_reduce
  rw [← Finset.sum_fiberwise Finset.univ (Quotient.mk s), Finset.sum_eq_single q ?_ (by simp)]
  · simp only [T, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [hv.2 i m hm, (Finset.mem_filter.1 hi).2]
  · intro p _ hp
    have h0 : (T p : ℂ) * cuspFormDatum (f p.out) v m = 0 := by simp [hz p hp]
    simp only [T, Int.cast_sum, Finset.sum_mul] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun i hi => by rw [hv.2 i m hm, (Finset.mem_filter.1 hi).2]

theorem rk_fam (hllc : LocalCorrespondence.LLC) (V : Fam F) {a : Dat F} (h : HasDat V a) : IsPowerSumDatum a V.n := by
  refine (h.and V.unr).mono fun v ⟨hd, hu⟩ => ?_
  obtain ⟨Φ, hΦ⟩ := (hllc.2.1.1 (LocalCorrespondence.lf v)).2.2
  obtain ⟨R, hR, hR0, hRt, -⟩ := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.eigs hu.2 hΦ
  exact ⟨R, hR, hR0, fun m hm =>
    (hd (Φ ^ m) m (by rw [ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.deg_pow, hΦ]; ring) hm).symm.trans (hRt m)⟩

theorem sign_pos {a : Dat F} {f : RamanujanSelberg.Form F} {n : ℕ} (hn : 0 < n) (hf : Sph f.φ) (ha : IsPowerSumDatum a n) {T : ℤ}
    (hT : T = 1 ∨ T = -1) (h : EqAtAlmostAllPlaces a fun v m => (T : ℂ) * cuspFormDatum f v m) : EqAtAlmostAllPlaces a (cuspFormDatum f) ∧ n = f.n := by
  rcases hT with rfl | rfl
  · have he : EqAtAlmostAllPlaces a (cuspFormDatum f) := h.mono fun v hv m hm => by simpa using hv m hm
    exact ⟨he, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_unique (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_ae he ha) (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_form f hf)⟩
  · have h2 := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_sum (fun b : Bool => cond b a (cuspFormDatum f)) (fun b => cond b n f.n)
      fun b => by cases b <;> simp [ha, ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_form f hf]
    have h0 : IsPowerSumDatum (fun _ _ => (0 : ℂ) : Dat F) 0 :=
      Eventually.of_forall fun v => ⟨0, rfl, by simp, fun m _ => by simp [ps]⟩
    have := ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_unique (ArtinGaloisProofs.UnramifiedTensorGaloisPlaces.rk_ae (b := fun _ _ => (0 : ℂ)) (h.mono fun v hv m hm => by
      simp [hv m hm]) h2) h0
    simp at this
    omega

end ArtinGaloisProofs.VirtualFamilySignPositivity

open ArtinGalois ArtinGalois.Par in
theorem ArtinGalois.LocalConstantInductionReductions.cuspidalAEReduction_holds : ArtinGalois.LocalConstantInductionReductions.CuspidalAEReduction := by
  intro _ hM _ hOps hMono hFG hFS h22 h41v a ε r hL F _ hH V hV
  obtain ⟨hm, hn, d, hd, hb, hp⟩ := hV
  obtain ⟨f, T, hf, hT, he⟩ := ArtinGaloisProofs.VirtualFamilySignPositivity.one_form hM.orth hM.lrs (h41v a ε r hL F hH V d hm hd) hb hp
  obtain ⟨he, hnf⟩ := ArtinGaloisProofs.VirtualFamilySignPositivity.sign_pos hn hf (ArtinGaloisProofs.VirtualFamilySignPositivity.rk_fam hM.llc V hd) hT he
  have hS : ArtinGalois.Pair.IsSum (single f) := ⟨fun _ => rfl, fun _ => hf⟩
  obtain ⟨⟨X, hX⟩, hXall⟩ := hM.comp a ε r hL F (single f) fun _ => hf
  obtain ⟨hXn, hXd, hXdet, -⟩ := hXall X hX
  obtain ⟨-, -, -, -, hsm, hnear⟩ := hOps.2.1 a ε r hL F F
  have hN : Par.Near X V := by
    refine (hnear X V _ d hXd hd).2 ⟨?_, he.mono fun v hv m hm => ?_⟩
    · rw [hXn, hnf]; exact Fin.sum_univ_one _
    · rw [hv m hm]; refine (Fin.sum_univ_one _).trans ?_; simp [single]
  obtain ⟨hVs, hVdet, hVfun⟩ := hMono.1 a ε r hL F V hm
  have hXs := hM.small a ε r hL F (single f) X hS hX
  have hg := hFG a ε r hL F X V hN (hFS a ε r hL F F (single f) (single f) X X X hS hS hX hX).1 hVfun
    ((hsm X X).2.2 hXs)
  obtain ⟨-, hre, hco⟩ := h22 a ε r hL F X V hN hXdet hVdet hg
  refine ⟨f, X, ((hOps.1 a ε r hL F F).2.2.2.2.2 f X).1 hX, hN, ?_, ?_⟩
  · funext w hw; exact hre w hw (hXs.2.1 w hw) (hVs.2.1 w hw)
  · funext w hw; exact hco w hw (hXs.2.2 w hw) (hVs.2.2 w hw)
