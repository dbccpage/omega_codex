import Gln.AutomorphicForms.GeneralLinear.ForcedZeros.PartialLFunctionZeros
import Gln.AutomorphicForms.GeneralLinear.Proofs.ForcedZeros.GlobalIntegral.VectorLevel
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.UnequalRankBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.RankinSelbergIntegrals.PairIntegral.EqualRankContinuity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ZerosFromWhittaker
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.SmoothVectors₃ GeneralLinearForms.RankinSelbergIntegrals GeneralLinearForms.WhittakerRays GeneralLinearForms.ForcedZeros GeneralLinearForms.Proofs₂.ForcedZeros_Lib_g2

variable {k : Type} [Field k] [NumberField k]

theorem unif_ex (v : Pl k) : ∃ ϖ, Unif v ϖ := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer k
  have e := v.valuedAdicCompletion_eq_valuation' π
  have hne : (π : v.adicCompletion k) ≠ 0 := by
    intro h; rw [h, map_zero, hπ] at e; exact WithZero.exp_ne_zero e.symm
  exact ⟨Units.mk0 _ hne, by rw [Unif, Units.val_mk0, e, hπ]⟩

theorem mod_v (hq : NumberFieldPlaces.St_q1) (hb : AdeleComponentProperties k) (v : Pl k) : ∃ M : (Ad k)ˣ, IsModulus₂ {v} M ∧ ‖pv v M.val‖ < 1 := by
  obtain ⟨ϖ, hϖ⟩ := unif_ex v
  have key : ∀ x y : v.adicCompletion k, x * y = 1 → (1 + ev v (x - 1)) * (1 + ev v (y - 1)) = (1 : Ad k) := by
    intro x y hxy
    apply hb.ext
    · simp [(hb.ev v _).1]
    · intro u
      by_cases hu : u = v
      · subst hu; simp [(hb.ev u _).2.1, hxy]
      · simp [(hb.ev v _).2.2 u hu]
  let w : (Ad k)ˣ := ⟨1 + ev v (ϖ.val - 1), 1 + ev v ((ϖ⁻¹ : (v.adicCompletion k)ˣ).val - 1), key _ _ ϖ.mul_inv, key _ _ ϖ.inv_mul⟩
  have hv : pv v w.val = ϖ.val := by
    show pv v (1 + ev v (ϖ.val - 1)) = _
    rw [map_add, map_one, (hb.ev v _).2.1, add_sub_cancel]
  have hn : ‖ϖ.val‖ = q v ^ (-(1 : ℤ)) := ((hb.nrm v ϖ.val).2.1 1).1 hϖ
  have hq2 := (hq k).1 v
  have hlt : ‖ϖ.val‖ < 1 := by
    rw [hn, _root_.zpow_neg, zpow_one]; exact inv_lt_one_of_one_lt₀ (by linarith)
  have hu : ∀ u, u ≠ v → pv u w.val = 1 := fun u hu => by
    show pv u (1 + ev v (ϖ.val - 1)) = _
    rw [map_add, map_one, (hb.ev v _).2.2 u hu, add_zero]
  refine ⟨w, ⟨?_, fun u => ?_, fun u hu' => ?_⟩, by rw [hv]; exact hlt⟩
  · show pinf (1 + ev v (ϖ.val - 1)) = _
    rw [map_add, map_one, (hb.ev v _).1, add_zero]
  · by_cases h : u = v
    · subst h; rw [hv]; exact hlt.le
    · rw [hu u h, norm_one]
  · rw [hu u hu', norm_one]

theorem lev_mono' [AdeleTopologyProperties k] {n : ℕ} {S : Set (Pl k)} {M M' : (Ad k)ˣ} {φ : G k n → ℂ} (h : Lev S M φ) (hM : ∀ u, ‖pv u M'.val‖ ≤ ‖pv u M.val‖) : Lev S M' φ :=
  fun y g hy => h y g (near_mono hy subset_rfl hM)

theorem psi_int (hb : AdeleComponentProperties k) {D : (Ad k)ˣ} (hD : IsDif D) (v : Pl k) (x : v.adicCompletion k) (hx : ‖x‖ ≤ 1) : psi (ev v x) = 1 := by
  have h1 := (hD.2.2 v (pv v (D⁻¹).val)).2 (hD.2.1 v) x hx
  have e : D.val * ev v (pv v (D⁻¹).val * x) = ev v x := by
    apply hb.ext
    · rw [map_mul, (hb.ev v _).1, (hb.ev v _).1, mul_zero]
    · intro u
      by_cases hu : u = v
      · subst hu
        rw [map_mul, (hb.ev u _).2.1, (hb.ev u _).2.1, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
      · rw [map_mul, (hb.ev v _).2.2 u hu, (hb.ev v _).2.2 u hu, mul_zero]
  rwa [e] at h1

theorem whittaker_zeros_aux (Q : ℝ) (hQ : 0 < Q) (m n : ℕ) (hm : 0 < m) (hmn : m ≤ n) (z : ℂ) :
    z / ((√Q : ℂ) ^ (n - 1) * (√Q : ℂ) ^ (m - 1)) * (Q : ℂ) ^ (m - 1) * ((Q ^ (((n : ℝ) - m) / 2) : ℝ) : ℂ) = z := by
  have hs : 0 < √Q := Real.sqrt_pos.2 hQ
  have key : √Q ^ (n - 1) * √Q ^ (m - 1) = Q ^ (m - 1) * Q ^ (((n : ℝ) - m) / 2) := by
    have e1 : Q ^ (((n : ℝ) - m) / 2) = √Q ^ (n - m) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hQ.le, Nat.cast_sub hmn]; congr 1; ring
    have e2 : Q ^ (m - 1) = √Q ^ (2 * (m - 1)) := by rw [pow_mul, Real.sq_sqrt hQ.le]
    rw [e1, e2, ← pow_add, ← pow_add]; congr 1; omega
  have keyc : ((√Q : ℂ) ^ (n - 1) * (√Q : ℂ) ^ (m - 1)) = (Q : ℂ) ^ (m - 1) * ((Q ^ (((n : ℝ) - m) / 2) : ℝ) : ℂ) := by exact_mod_cast key
  have hne : (Q : ℂ) ^ (m - 1) * ((Q ^ (((n : ℝ) - m) / 2) : ℝ) : ℂ) ≠ 0 := by
    rw [← keyc]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hs.ne')) (pow_ne_zero _ (by exact_mod_cast hs.ne'))
  rw [keyc, mul_assoc, div_mul_cancel₀ _ hne]

theorem core [AdeleTopologyProperties k] (hq : NumberFieldPlaces.St_q1) (hbas : St_bas) (hzcut : ForcedZeros.CutoffAtRayPlace) (hzV : ForcedZeros.PrescribedLevelWhittakerVectors) (hzFc : ForcedZeros.St_zFc) (hlcRL : ForcedZeros.LocalFactorGeometricSeries) (hrs1 : ForcedZeros.St_rs1) (hrs3 : ForcedZeros.St_rs3)
    (m n : ℕ) (hmn : m ≤ n) (h2n : 2 ≤ n) (hm0 : 0 < m) (v : Pl k) (α α' : ℂ) (S : Finset (Pl k)) (hv : v ∈ S) (a b : Sys k) (X : Dat k k) (hXι : X.ι = RingHom.id _) (hXc : X.c = 1)
    (D : (Ad k)ˣ) (hD : IsDif D) (t' : Fin n → (Ad k)ˣ) (ht1 : ∀ i : Fin n, i.val + 1 = n → t' i = 1) (hB : Base 1 D (S : Set (Pl k)) t')
    (η η' : (Ad k)ˣ →* ℂ) (M₁ Mv M₁' Mv' : (Ad k)ˣ) (φ : AdelicBoundedContinuous k n) (φ' : AdelicBoundedContinuous k m) (hP : IsCuspidalVectorWithRay v 1 α S a t' η M₁ Mv φ) (hP' : IsCuspidalVectorWithRay v (-1) α' S b (t' ∘ Fin.castLE hmn) η' M₁' Mv' φ') :
    ∃ u σ₀ : ℝ, 1 ≤ σ₀ ∧ ∀ R : ℝ, 1 < R → ∃ B, Good (S.erase v) (ModifiedEulerFactor v (α * α') fun w => ten (a w) (b w)) (1 + u * I) σ₀ R B True := by
  obtain ⟨Mϖ, hMϖ, hMϖ1⟩ := mod_v hq (hbas k) v
  set Mb : (Ad k)ˣ := Mv' * Mϖ with hMb
  have hMbMd : IsModulus₂ {v} Mb := L_c69.isModulus_mul hP'.mdv hMϖ
  have hMb1 : ‖pv v Mb.val‖ < 1 := lt_of_le_of_lt (nmul_le_right _ _ hP'.mdv.2.1 v) hMϖ1
  obtain ⟨l, hl⟩ : ∃ l, (m = n ∧ l + 1 = n) ∨ (m < n ∧ l = m) := by
    rcases hmn.eq_or_lt with h | h
    · exact ⟨n - 1, Or.inl ⟨h, by omega⟩⟩
    · exact ⟨m, Or.inr ⟨h, rfl⟩⟩
  have hl1 : 1 ≤ l := by omega
  have hln : l < n := by omega
  have htv : ∀ i, pv v (t' i).val = 1 := fun i => (hB i).2.1 v hv
  obtain ⟨Mv₂, ϑ, φ₁, hShp, hMd2, hle2, hIn, hSm, hL1, hL2, hW, hfac⟩ := hzcut k n l v α S a D t' η M₁ Mv Mb φ h2n hl1 hln hv hD hMbMd htv hP
  have hcard : ∀ u ∉ S, (a u).card = n := fun u hu => (hIn.2.2 u hu).1
  obtain ⟨V, hcl, hinf, hmem⟩ := hzV k n η S v a (M₁ * M₁') Mv₂ {g | IsUnipotentFromRow l g} ϑ hcard
  have hSv : insert v (S.erase v) = S := Finset.insert_erase hv
  have hφ₁V : φ₁ ∈ V := (hmem φ₁).2 ⟨hIn, lev_mono' hL1 (nmul_le_left _ _ hP'.md.2.1), hL2, fun g hg y hy => hfac g y hg hy⟩
  let d : GivenVectorRankinSelbergData k m n := ⟨X, hmn, v, S.erase v, η, a, M₁ * M₁', Mv₂, D, V, φ₁, t'⟩
  have hdSv : d.PlacesWithChosenPlace = S := hSv
  have hd : d.Ok := by
    refine ⟨hXι, hXc, Finset.notMem_erase v S, hm0, hP.ch, L_c69.isModulus_mul hP.md hP'.md, hMd2, hD, ?_, ht1, hcl, fun w hw => ?_, hinf, ⟨hφ₁V, hSm⟩, hW, ?_⟩
    · rw [hdSv]; exact hB
    · rw [hdSv]; exact ⟨((hmem w).1 hw).1, ((hmem w).1 hw).2.1, ((hmem w).1 hw).2.2.1⟩
    · rw [hdSv]; exact hP.prod
  have hMv2' : ∀ u, ‖pv u Mv₂.val‖ ≤ ‖pv u Mv'.val‖ := fun u => by
    by_cases hu : u = v
    · subst hu; exact hle2.trans (nmul_le_left _ _ hMϖ.2.1 u)
    · rw [hMd2.2.2 u hu, hP'.mdv.2.2 u hu]
  have h2 : d.IsSecondCuspidalVector η' b φ' := by
    refine ⟨hP'.ch, ⟨?_, lev_mono' hP'.lev.1 (nmul_le_right _ _ hP.md.2.1), lev_mono' hP'.lev.2 hMv2'⟩, hP'.w0, ?_⟩
    · rw [hdSv]; exact hP'.mem
    · rw [hdSv]; exact hP'.prod
  obtain ⟨C₀, hFc, hLc⟩ := hzFc k m n l d α α' ϑ Mb η' b φ' h2n hl hd h2 (fun w hw g y hg hy => ((hmem w).1 hw).2.2.2 g hg y hy) hShp hP'.ray hMbMd
    (lev_mono' hP'.lev.2 (nmul_le_left _ _ hMϖ.2.1)) (fun x hx => psi_int (hbas k) hD v x (hx.trans hMb1.le)) hle2 hMb1
  have hq0 : 0 < q v := by have := (hq k).1 v; linarith
  have hRL := hlcRL k v m (((n : ℝ) - m) / 2) _ (α * α') C₀ hm0 hLc (whittaker_zeros_aux (q v) hq0 m n hm0 hmn _)
  have hEz : Function.update (fun w Y => eulerFactorPolynomial (ten (a w) (b w)) Y) v (fun Y => 1 - α * α' * Y) = ModifiedEulerFactor v (α * α') fun w => ten (a w) (b w) := by
    funext w Y
    by_cases hw : w = v
    · subst hw; simp [ModifiedEulerFactor]
    · simp [ModifiedEulerFactor, hw, Function.update_of_ne hw]
  rcases hmn.eq_or_lt with h | h
  · subst h
    rw [sub_self, zero_div] at hRL
    obtain ⟨u, σ₀, hσ, hG⟩ := hrs1 k m d η' b φ' C₀ _ hd h2 hFc hRL
    refine ⟨u, σ₀, hσ, fun R hR => ?_⟩
    obtain ⟨B, hB'⟩ := hG R hR
    exact ⟨B, PairIntegralEqualRank.good_mono (hEz ▸ hB') le_rfl fun _ => trivial⟩
  · obtain ⟨u, σ₀, hσ, hG⟩ := hrs3 k m n d η' b φ' C₀ _ h hd h2 hFc hRL
    refine ⟨u, σ₀, hσ, fun R hR => ?_⟩
    obtain ⟨B, hB'⟩ := hG R hR
    exact ⟨B, PairIntegralEqualRank.good_mono (hEz ▸ hB') le_rfl fun _ => trivial⟩

theorem main : NumberFieldPlaces.St_q1 → AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → AdelicAnalysis.St_dif → AdelicAnalysis.TrivialExtensionDatumExists → ReductionTheory.St_mat → MirabolicExpansion.St_co1 → MirabolicExpansion.St_base → WhittakerRays.RayIndependentOfCharacter → ForcedZeros.ExistsPreparedVectorOfRay → ForcedZeros.CutoffAtRayPlace → ForcedZeros.PrescribedLevelWhittakerVectors → ForcedZeros.St_zFc →
    ForcedZeros.LocalFactorGeometricSeries → ForcedZeros.St_rs1 → ForcedZeros.St_rs3 → ForcedZeros.ForcedZerosRankAtLeastTwo := by
  intro hq hbas _ hdif hdat _ _ hbase hrayc hzprep hzcut hzV hzFc hlcRL hrs1 hrs3 k _ _ _ _ v c d α α' ⟨hmn, h2n⟩ hR hR'
  obtain ⟨X, hXι, hXc, _⟩ := hdat k
  obtain ⟨D, hD⟩ := hdif k
  have hR'' : ClassHasWhittakerRay v (-1) d α' := (hrayc k v (-1) d α' (by simp)).2 hR'
  obtain ⟨S₁, hS₁⟩ := hzprep k v 1 c α one_ne_zero hR
  obtain ⟨S₂, hS₂⟩ := hzprep k v (-1) d α' (by simp) hR''
  refine ⟨S₁ ∪ S₂, fun S hS a b hv hPa hPb => ?_⟩
  obtain ⟨⟨t', ht1, htB⟩, _⟩ := hbase k c.n 1 D (S : Set (Pl k)) one_ne_zero hD
  have hB : Base 1 D (S : Set (Pl k)) t' := htB S subset_rfl fun u hu hu' => absurd hu hu'
  obtain ⟨η, M₁, Mv, φ, hP⟩ := hS₁ S (Finset.union_subset_left hS) a D t' hv hPa hD hB
  obtain ⟨η', M₁', Mv', φ', hP'⟩ := hS₂ S (Finset.union_subset_right hS) b D (t' ∘ Fin.castLE hmn) hv hPb hD (PairIntegralUnequalRank.base_res hmn hB)
  exact core hq hbas hzcut hzV hzFc hlcRL hrs1 hrs3 d.n c.n hmn h2n d.pos v α α' S hv a b X hXι hXc D hD t' ht1 hB η η' M₁ Mv M₁' Mv' φ φ' hP hP'

end GeneralLinearForms.Proofs₂.ZerosFromWhittaker
