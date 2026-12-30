import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.UnramifiedProduct
import Gln.ArtinConjecture.GaloisFields.LFunctions.FunctionalFamilies.SumsTensorsInductions
import Gln.Functoriality.Statements.Assembly.LocalGlobal.Main
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.condSumGe
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LocalCorrespondence.LF}

theorem nrm_deg0 (c : ℂ) {w : x.W} (hw : deg w = 0) : nrm c w = 1 := by
  simp [nrm, hw]

theorem twist_rep_of_deg_eq_zero {n : ℕ} (V : WD x n) (c : ℂ) {w : x.W} (hw : deg w = 0) :
    (LocalFieldBasicFacts.twistWeilDeligne₂ V c).ρ w = V.ρ w := by
  rw [ArtinGaloisProofs.e_s4.rho_norm_twist_apply, nrm_deg0 c hw, one_smul]

theorem tw_inv {n : ℕ} (V : WD x n) (c : ℂ) : (LocalFieldBasicFacts.twistWeilDeligne₂ V c).inv = V.inv := by
  unfold WD.inv
  refine iInf_congr fun w => iInf_congr fun hw => ?_
  rw [twist_rep_of_deg_eq_zero V c hw]

theorem twist_invN_eq {n : ℕ} (V : WD x n) (c : ℂ) : (LocalFieldBasicFacts.twistWeilDeligne₂ V c).inertiaInvariantsKerMonodromy = V.inertiaInvariantsKerMonodromy := by
  unfold WD.inertiaInvariantsKerMonodromy
  rw [tw_inv]
  rfl

theorem tw_ramFix {n : ℕ} (V : WD x n) (c : ℂ) (L : IntermediateField x.K x.Kb) (i : ℕ) :
    WeilDeligneDictionary.ramFix (LocalFieldBasicFacts.twistWeilDeligne₂ V c) L i = WeilDeligneDictionary.ramFix V L i := by
  unfold WeilDeligneDictionary.ramFix
  refine iInf_congr fun w => iInf_congr fun hw => ?_
  rw [twist_rep_of_deg_eq_zero V c hw.1]

theorem tw_through {n : ℕ} (V : WD x n) (c : ℂ) (L : IntermediateField x.K x.Kb) :
    WeilDeligneDictionary.Through (LocalFieldBasicFacts.twistWeilDeligne₂ V c) L ↔ WeilDeligneDictionary.Through V L := by
  unfold WeilDeligneDictionary.Through
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun w hw hz => by rw [← twist_rep_of_deg_eq_zero V c hw]; exact h3 w hw hz⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun w hw hz => by rw [twist_rep_of_deg_eq_zero V c hw]; exact h3 w hw hz⟩

theorem tw_artin {n : ℕ} (V : WD x n) (c : ℂ) (L : IntermediateField x.K x.Kb) :
    WeilDeligneDictionary.artinCond (LocalFieldBasicFacts.twistWeilDeligne₂ V c) L = WeilDeligneDictionary.artinCond V L := by
  unfold WeilDeligneDictionary.artinCond
  rw [tw_inv, twist_invN_eq]
  congr 1
  refine finsum_congr fun i => ?_
  rw [tw_ramFix]

theorem tw_isCond {n : ℕ} (V : WD x n) (c : ℂ) (f : ℕ) : WeilDeligneDictionary.IsCond (LocalFieldBasicFacts.twistWeilDeligne₂ V c) f ↔ WeilDeligneDictionary.IsCond V f := by
  unfold WeilDeligneDictionary.IsCond
  simp only [tw_through, tw_artin]

theorem isSum_tw {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {n : ℕ} {U : WD x n}
    (h : WD.IsSum V s U) : WD.IsSum (fun i => LocalFieldBasicFacts.twistWeilDeligne₂ (V i) (s i)) 0 U := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨hn, j, hsp, fun i => ⟨(hj i).1, fun w => ?_⟩⟩
  rw [(hj i).2 w, ArtinGaloisProofs.e_s4.rho_norm_twist_apply, Pi.zero_apply, ArtinGaloisProofs.FunctionalFamilySums.nrm_zero, one_smul, Matrix.mul_smul]

theorem isSum_fin {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {n : ℕ} {U : WD x n}
    (h : WD.IsSum V 0 U) (e : ι ≃ Fin (Fintype.card ι)) : WD.IsSum (fun k => V (e.symm k)) 0 U := by
  obtain ⟨hn, j, hsp, hj⟩ := h
  refine ⟨hn.trans (Fintype.sum_equiv e _ _ fun i => by simp), fun k => j (e.symm k), ?_, fun k => hj (e.symm k)⟩
  exact (e.symm.iSup_comp (g := fun i => LinearMap.range (j i).mulVecLin)).trans hsp

theorem q_gt_one (x : LocalCorrespondence.LF) : (1 : ℝ) < (x.q : ℝ) := by
  have h0 : Ideal.absNorm x.v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact x.v.ne_bot
  have h1 : Ideal.absNorm x.v.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]; exact x.v.isPrime.ne_top
  have : 1 < Ideal.absNorm x.v.asIdeal := by omega
  unfold LocalCorrespondence.LF.q
  exact_mod_cast this

theorem q_ne_zero (x : LocalCorrespondence.LF) : (x.q : ℂ) ≠ 0 := by
  have := q_gt_one x
  exact_mod_cast (by positivity : (x.q : ℝ) ≠ 0)

theorem cpow_prod (q : ℂ) (hq : q ≠ 0) {ι : Type} (s : Finset ι) (z : ι → ℂ) :
    ∏ i ∈ s, q ^ z i = q ^ (∑ i ∈ s, z i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, Complex.cpow_add _ _ hq]

theorem exponent_eq_of_monomial_eq {c c' : ℂ} {a b : ℕ} (hc : c ≠ 0)
    (h : ∀ s : ℂ, c * (x.q : ℂ) ^ (-((a : ℂ) * s)) = c' * (x.q : ℂ) ^ (-((b : ℂ) * s))) : a = b := by
  have h0 := h 0
  simp only [mul_zero, neg_zero, Complex.cpow_zero, mul_one] at h0
  have h1 := h 1
  rw [← h0, mul_right_inj' hc] at h1
  have hq1 := q_gt_one x
  have hn : (x.q : ℂ) = ((x.q : ℝ) : ℂ) := by push_cast; rfl
  rw [hn] at h1
  have h2 := congrArg norm h1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)] at h2
  have h3 : (-((a : ℂ) * 1)).re = (-((b : ℂ) * 1)).re :=
    le_antisymm ((Real.rpow_le_rpow_left_iff hq1).1 h2.le) ((Real.rpow_le_rpow_left_iff hq1).1 h2.ge)
  simp only [mul_one, Complex.neg_re, Complex.natCast_re, neg_inj] at h3
  exact_mod_cast h3

theorem level0 (D : Ms x) (hD : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) :
    IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} 0 :=
  ⟨(hD 0).2 le_rfl, fun d hd => (hD d).1 hd⟩

theorem cond_ex {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) {n : ℕ} (W : WD x n) (D : Ms x) {Φ : x.W}
    (hΦ : deg Φ = -1) (hD : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0) :
    ∃ (f : ℕ) (c : ℂ), WeilDeligneDictionary.IsCond W f ∧ c ≠ 0 ∧ ∀ s, W.eps ε Φ D.ψ s = c * (x.q : ℂ) ^ (-((f : ℂ) * s)) := by
  obtain ⟨f, c, hf, hc, he⟩ := ((WeilDeligneDictionary.conductorsS LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal).2.2 a ε r hL).1 x D n W Φ 0 hΦ (level0 D hD)
  exact ⟨f, c, hf, hc, fun s => by rw [he s]; simp⟩

theorem cond_sum {a : ArtinMapFamily} {ε : EpsilonFactorFunction} {r : Rec} (hL : IsLocalLanglandsData a ε r) (D : Ms x) {Φ : x.W}
    (hΦ : deg Φ = -1) (hD : ∀ m : ℤ, (∀ y : x.K, ‖y‖ ≤ (x.q : ℝ) ^ m → D.ψ y = 1) ↔ m ≤ 0)
    {ι : Type} [Fintype ι] {d : ι → ℕ} {V : ∀ i, WD x (d i)} {s : ι → ℂ} {n : ℕ} {U : WD x n}
    (hS : WD.IsSum V s U) {fU : ℕ} (hfU : WeilDeligneDictionary.IsCond U fU) (i : ι) {fi : ℕ} (hfi : WeilDeligneDictionary.IsCond (V i) fi) :
    fi ≤ fU := by
  let e := Fintype.equivFin ι
  have hT := isSum_fin (isSum_tw hS) e
  have htr := ArtinGaloisProofs.FunctionalFamilySums.tr_sum hT fun _ => rfl
  have hprod := fun t => ArtinGaloisProofs.e_s4.eps_isSum (Φ := Φ) hL.2.1 D hT htr t
  choose f c hf hc he using fun k : Fin (Fintype.card ι) =>
    cond_ex hL (LocalFieldBasicFacts.twistWeilDeligne₂ (V (e.symm k)) (s (e.symm k))) D hΦ hD
  obtain ⟨fU', cU, hfU', hcU, heU⟩ := cond_ex hL U D hΦ hD
  obtain rfl := WeilDeligneDictionary.NewVectorWeilDeligne.cond_uniq hfU hfU'
  have hsum : fU = ∑ k, f k := by
    refine exponent_eq_of_monomial_eq (x := x) hcU (c' := ∏ k, c k) fun t => ?_
    rw [← heU t, hprod t]
    simp only [he, Finset.prod_mul_distrib]
    rw [cpow_prod _ (q_ne_zero x)]
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  have hi : WeilDeligneDictionary.IsCond (V (e.symm (e i))) (f (e i)) := (tw_isCond _ _ _).1 (hf (e i))
  rw [Equiv.symm_apply_apply] at hi
  obtain rfl := WeilDeligneDictionary.NewVectorWeilDeligne.cond_uniq hfi hi
  rw [hsum]
  exact Finset.single_le_sum (fun k _ => Nat.zero_le (f k)) (Finset.mem_univ (e i))

end ArtinGaloisProofs.condSumGe
