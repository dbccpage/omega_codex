import Gln.ArtinConjecture.GaloisFields.LocalFields.InducedConductors.InductionOfTwists

set_option autoImplicit false
set_option maxHeartbeats 400000
noncomputable section
namespace ArtinGaloisProofs.InducedConductorBound
open LocalCorrespondence LocalCorrespondence.LF Matrix
open scoped Classical

variable {x y : LF} {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} {n : ℕ}

theorem det_smul_on (A : Mat n) (S : Submodule ℂ (Fin n → ℂ)) {c : ℂ} (hc : c ≠ 0) :
    detOn (c • A) S = c ^ Module.finrank ℂ S * detOn A S := by
  have e : ∀ v, (c • A).mulVecLin v = c • A.mulVecLin v := fun v => by simp
  by_cases h : ∀ v ∈ S, A.mulVecLin v ∈ S
  · have h' : ∀ v ∈ S, (c • A).mulVecLin v ∈ S := fun v hv => by rw [e]; exact S.smul_mem c (h v hv)
    rw [detOn, detOn, dif_pos h, dif_pos h']
    have : (c • A).mulVecLin.restrict h' = c • A.mulVecLin.restrict h :=
      LinearMap.ext fun v => Subtype.ext (e v)
    rw [this, LinearMap.det_smul]
  · have h' : ¬ ∀ v ∈ S, (c • A).mulVecLin v ∈ S := fun h' => h fun v hv => by
      have := S.smul_mem c⁻¹ (h' v hv)
      rwa [e, smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [detOn, detOn, dif_neg h, dif_neg h', mul_zero]

theorem ratio (V : WD x n) (Φ : x.W) : ∃ (K : ℂ) (d : ℤ), d.natAbs ≤ n ∧ ∀ s : ℂ,
    detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inv / detOn (-(x.q : ℂ) ^ (-s) • V.ρ Φ) V.inertiaInvariantsKerMonodromy
      = K * (x.q : ℂ) ^ (-((d : ℂ) * s)) := by
  have e1 := Submodule.finrank_le V.inv
  have e2 := Submodule.finrank_le V.inertiaInvariantsKerMonodromy
  rw [Module.finrank_fin_fun] at e1 e2
  refine ⟨detOn (-V.ρ Φ) V.inv / detOn (-V.ρ Φ) V.inertiaInvariantsKerMonodromy,
    (Module.finrank ℂ V.inv : ℤ) - Module.finrank ℂ V.inertiaInvariantsKerMonodromy, by omega, fun s => ?_⟩
  have hq := ArtinGaloisProofs.e_e22.q_pow x (-s)
  have hA : -(x.q : ℂ) ^ (-s) • V.ρ Φ = (x.q : ℂ) ^ (-s) • (-V.ρ Φ) := by simp
  rw [hA, det_smul_on _ _ hq, det_smul_on _ _ hq, mul_div_mul_comm, mul_comm, ← Complex.cpow_nat_mul,
    ← Complex.cpow_nat_mul, ← Complex.cpow_sub _ _ (LocalFieldBasicFacts.q_ne x)]
  congr 2
  push_cast
  ring

theorem eps_pure (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (D : Ms x) (V : WD x n) :
    ∃ (b : ℂ) (g : ℤ), b ≠ 0 ∧ ∀ s, ε x D.ψ (V.tr * nrm s) = b * (x.q : ℂ) ^ (-((g : ℂ) * s)) := by
  obtain ⟨Φ, hΦ⟩ := (Fin1.parameterFacts_holds LocalCorrespondence.dic).phi x
  obtain ⟨b, f, hb, h⟩ := ArtinGaloisProofs.e_e22.eps_exp hP hL D V
  obtain ⟨K, d, -, hd⟩ := ratio V Φ
  have h' : ∀ s, ε x D.ψ (V.tr * nrm s) * (K * (x.q : ℂ) ^ (-((d : ℂ) * s)))
      = b * (x.q : ℂ) ^ (-((f : ℂ) * s)) := fun s => by
    rw [← hd, ← h Φ hΦ s]; rfl
  have hK : K ≠ 0 := fun e => mul_ne_zero hb (ArtinGaloisProofs.e_e22.q_pow x _) (by rw [← h' 0, e, zero_mul, mul_zero])
  refine ⟨b / K, f - d, div_ne_zero hb hK, fun s => ?_⟩
  have h3 : (x.q : ℂ) ^ (-((f : ℂ) * s))
      = (x.q : ℂ) ^ (-(((f - d : ℤ) : ℂ) * s)) * (x.q : ℂ) ^ (-((d : ℂ) * s)) := by
    rw [← Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x)]; congr 1; push_cast; ring
  refine mul_right_cancel₀ (mul_ne_zero hK (ArtinGaloisProofs.e_e22.q_pow x (-((d : ℂ) * s)))) ?_
  rw [h', h3]
  field_simp

theorem eps_sum (hε : IsEps a ε) (D : Ms x) : ∀ (k : ℕ) (d : Fin k → ℕ) (V : ∀ i, WD x (d i)) (l : ℕ)
    (S : WD x l), S.tr = ∑ i, (V i).tr → ε x D.ψ S.tr = ∏ i, ε x D.ψ (V i).tr := by
  intro k
  induction k with
  | zero =>
    intro d V l S h
    have h0 := hε.add x D l l l S S S (by rw [h]; simp)
    simpa using mul_right_cancel₀ (hε.ne x D l S) (h0.symm.trans (one_mul _).symm)
  | succ k ih =>
    intro d V l S h
    obtain ⟨S', hs⟩ := WeilDeligneDictionary.exSum x (Fin k) (fun i => d i.succ) (fun i => V i.succ) 0
    have ht : S'.tr = ∑ i : Fin k, (V i.succ).tr := by
      rw [(ArtinGaloisProofs.e_ranks.tr_sum hs).2]
      refine Finset.sum_congr rfl fun i _ => ?_
      funext w
      simp [WeilDeligneDictionary.WeilDeligneTempered.nrm_zero]
    rw [hε.add x D _ _ _ (V 0) S' S (by rw [ht, h, Fin.sum_univ_succ]), ih _ _ _ S' ht, Fin.prod_univ_succ]

theorem one_ind (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (hS : LocalDataNonempty) (e : Ext x y) (D : Ms x) {m : ℕ} (V : WD y m) :
    ∃ g : ℤ, ∀ (z : ℂ) (T : WD y m) (W : WD x (e.deg * m)), T.tr = V.tr * nrm z →
      WD.IsInd (fun _ : Unit => e) (fun _ => T) W →
      ∃ b : ℂ, ∀ s, ε x D.ψ (W.tr * nrm s) = b * (x.q : ℂ) ^ (-((g : ℂ) * s)) := by
  obtain ⟨D', hD'⟩ := psi_ex hS e D
  obtain ⟨U, hU⟩ := ind_ex e V
  obtain ⟨b, g, -, hg⟩ := eps_pure hP hL D U
  obtain ⟨c, f, hc, hf⟩ := eps_pure hP hL D' V
  refine ⟨g, fun z T W hT hW => ⟨ε y D'.ψ (V.tr * nrm z) / ε y D'.ψ V.tr * b, fun s => ?_⟩⟩
  have hε := hL.2.1
  have k1 := hε.ind x y e D D' _ _ _ V _ U hD' (ind_tw e T W s hW) hU
  have k2 := hε.ind x y e D D' _ _ _ V _ U hD' (ind_tw e V U s hU) hU
  simp only [LocalFieldBasicFacts.tr_tw] at k1 k2
  rw [hT, mul_assoc, show nrm z * nrm s = nrm (z + s) (x := y) from funext fun w => ArtinGaloisProofs.e_e22.nrm_add z s w] at k1
  have hne := hε.ne y D' m V
  have h0 := hf 0
  have e0 : ∀ t : y.W → ℂ, t * nrm 0 = t := fun t => funext fun w => by simp [WeilDeligneDictionary.WeilDeligneTempered.nrm_zero]
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one, e0] at h0
  have hq : (y.q : ℂ) ^ (-((f : ℂ) * (z + s))) = (y.q : ℂ) ^ (-((f : ℂ) * z)) * (y.q : ℂ) ^ (-((f : ℂ) * s)) := by
    rw [← Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne y)]; congr 1; ring
  rw [hf, hq, h0] at k1
  rw [hf, hg, h0] at k2
  rw [hf z, h0]
  field_simp
  refine mul_right_cancel₀ hc ?_
  linear_combination k1 - (y.q : ℂ) ^ (-((f : ℂ) * z)) * k2

theorem all_ind (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (hS : LocalDataNonempty) {k : ℕ} {y : Fin k → LF} (e : ∀ i, Ext x (y i))
    (D : Ms x) {m : ℕ} (V : ∀ i, WD (y i) m) : ∃ G : ℤ, ∀ (z : Fin k → ℂ) (T : ∀ i, WD (y i) m) (l : ℕ)
      (U : WD x l), (∀ i, (T i).tr = (V i).tr * nrm (z i)) → WD.IsInd e T U →
      ∃ b : ℂ, ∀ s, ε x D.ψ (U.tr * nrm s) = b * (x.q : ℂ) ^ (-((G : ℂ) * s)) := by
  choose g hg using fun i => one_ind hP hL hS (e i) D (V i)
  refine ⟨∑ i, g i, fun z T l U hT hU => ?_⟩
  choose W hW using fun i => ind_ex (e i) (T i)
  choose b hb using fun i => hg i (z i) (T i) (W i) (hT i) (hW i)
  refine ⟨∏ i, b i, fun s => ?_⟩
  have h := eps_sum hL.2.1 D k _ (fun i => LocalFieldBasicFacts.twistWeilDeligne₂ (W i) s) l (LocalFieldBasicFacts.twistWeilDeligne₂ U s)
    (by simp only [LocalFieldBasicFacts.tr_tw]; rw [ind_tr e T U hU W hW, Finset.sum_mul])
  simp only [LocalFieldBasicFacts.tr_tw] at h
  rw [h, Finset.prod_congr rfl fun i _ => hb i s, Finset.prod_mul_distrib]
  congr 1
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  clear h
  induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x), ih]

theorem unit_tr {m n : ℕ} {V : WD x n} {U : WD x m} {z : ℂ}
    (h : WD.IsSum (fun _ : Unit => V) (fun _ => z) U) : m = n ∧ U.tr = V.tr * nrm z := by
  obtain ⟨hn, j, hj, hc⟩ := h
  have h1 : WD.IsSum (fun _ : Fin 1 => V) (fun _ => z) U :=
    ⟨by simpa using hn, fun _ => j (), by rw [iSup_unique] at hj ⊢; exact hj, fun _ => hc ()⟩
  obtain ⟨a, b⟩ := ArtinGaloisProofs.e_ranks.tr_sum h1
  exact ⟨by simpa using a, by simpa using b⟩

theorem bound (hP : ArtinGalois.DeligneLocalConstants.Loc) (hL : IsLocalLanglandsData a ε r) (hS : LocalDataNonempty) {k : ℕ} {y : Fin k → LF} (e : ∀ i, Ext x (y i))
    (D : Ms x) (V : ∀ i, WD (y i) n) : ∃ c : ℕ, ∀ (m l : ℕ) (T : ∀ i, WD (y i) m) (U : WD x l),
      (∀ i, ArtinGalois.ConverseMainTheoremsReduction.UTw (V i) (T i)) → WD.IsInd e T U → ArtinGalois.LocalGlobalCompatibilityInputs.CondLe ε D U c := by
  obtain ⟨G, hG⟩ := all_ind hP hL hS e D V
  refine ⟨G.natAbs + ∑ i, (e i).deg * n, fun m l T U hT hI => ?_⟩
  choose z hz using hT
  have hl : l = ∑ i, (e i).deg * n := hI.1.trans (Finset.sum_congr rfl fun i _ => by rw [(unit_tr (hz i)).1])
  obtain ⟨T', hT', hI'⟩ : ∃ T' : ∀ i, WD (y i) n, (∀ i, (T' i).tr = (V i).tr * nrm (z i)) ∧ WD.IsInd e T' U := by
    rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i0⟩⟩
    · obtain ⟨-, j, hj, -⟩ := hI
      refine ⟨V, fun i => isEmptyElim i, hl, fun i => isEmptyElim i, ?_, fun i => isEmptyElim i⟩
      rw [iSup_of_empty] at hj ⊢
      exact hj
    · obtain rfl := (unit_tr (hz i0)).1
      exact ⟨T, fun i => (unit_tr (hz i)).2, hI⟩
  obtain ⟨b, hb⟩ := hG z T' l U hT' hI'
  intro Φ _
  obtain ⟨K, d, hd, hK⟩ := ratio U Φ
  refine ⟨b * K, G + d, ?_, fun s => ?_⟩
  · rw [Int.abs_eq_natAbs]
    have := Int.natAbs_add_le G d
    exact_mod_cast (show (G + d).natAbs ≤ G.natAbs + ∑ i, (e i).deg * n by omega)
  · show ε x D.ψ (U.tr * nrm s) * _ = _
    rw [hK, hb, mul_mul_mul_comm, ← Complex.cpow_add _ _ (LocalFieldBasicFacts.q_ne x)]
    congr 2
    push_cast
    ring

end ArtinGaloisProofs.InducedConductorBound
