import Gln.AnabelianGeometry.Foundations.Statements.CuspFormsGLn.HoweMean
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.Irreducibility.PeriodPairingVanishing
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.HoweVectors.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.RankinSelberg.InverseTwist
noncomputable section
open Classical Pointwise
namespace PadicSections.G.FunctionFieldLanglands.B2
open DoubleCosetMass
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ} {N N' : B.HDiv ka K}
  (g0 : G0) {gen K0} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} (fr : IsGlobalCharacterFrame ka K Om gen K0 om ψ)
include g0 fr

theorem itg_eq_of_right_translate_Kx (fs : CuspFormsFiniteSupport) (m0 : M0) {φ F Q : Fam ka K k → Om} (h : IsCuspFormWithoutCentralCharacter N' φ) (au : IsLeftRightInvariantOfLevel ⊤ N (φ * F)) {y : Fam ka K k} (hy : ∀ V, y V ∈ Kx k V)
    (hQ : ∀ g, IsAdelicFamily g → Q g = (φ * F) (g * y)) (d : ℤ) : DegreeClassIntegral N d Q = DegreeClassIntegral N d (φ * F) := by
  have := fr.2.2.1
  obtain ⟨g1, gc, gN⟩ := g0 ka K Om gen K0 om ψ k fr
  obtain ⟨gJ, -, -, gI⟩ := gN N au.1
  have ay := ad_of_forall_mem_Kx hy
  have aq : IsLeftRightInvariantOfLevel ⊤ N Q := ⟨au.1, fun g hg γ hγ x hx => by
    rw [hQ g hg, hQ _ (adelic_mul (adelic_mul (gc γ).1 hg) (ad_of_forall_mem_Kx fun V => (hx V).1)),
      ← au.2 _ (adelic_mul hg ay) γ hγ (y⁻¹ * x * y⁻¹⁻¹) fun V => cong_conj_of_mem_Kx (inv_mem (hy V)) (hx V)]
    group⟩
  have H := ((m0 _ Om _ _ _ 0 (finiteSupport_degree_part_cusp_mul g0 fs fr h au d)).2.2.2 1 y).2
  have e : MulAut.conj y • AdelicCongruenceSubgroup k N = AdelicCongruenceSubgroup k N := by
    ext x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, gJ, gJ]
    refine forall_congr' fun V => ⟨fun H => ?_, fun H => ?_⟩
    · simpa [mul_assoc] using cong_conj_of_mem_Kx (hy V) H
    · simpa [mul_assoc] using cong_conj_of_mem_Kx (inv_mem (hy V)) H
  rw [map_one, e, one_smul] at H
  rw [(gI _ _ au).2, (gI _ _ aq).2, ← H]
  congr 1
  funext g
  rw [inv_one, one_mul, cut, cut, isDeg_mul_of_mem_Kx g hy]
  exact (if_ctx_congr (and_congr_left' ((AdelicSubgroup ka K k).mul_mem_cancel_right ay)) (fun a => (hQ g a.1).symm) fun _ => rfl).symm

theorem exists_sum_translates_cuspForm_level_zero (g1 : G1) {sq : Om} {S : ValuationSubringSet K} {A : Sat ka K Om} {φ : Fam ka K (k + 1) → Om} {v : P ka K} (hv : v.1 ∈ S) (h : IsHeckeEigenOrZero sq S A φ)
    (x : GL (Fin (k + 1)) K) : ∃ (n : ℕ) (y : Fin n → GL (Fin (k + 1)) K) (N : B.HDiv ka K) (f : Fam ka K (k + 1) → Om), n ≠ 0 ∧ (∀ i, y i ∈ Kx _ v) ∧
      (∀ g, f g = ∑ i, φ (g * Pi.mulSingle v (y i * x))) ∧ IsFiniteOrderCuspForm N f ∧ N v = 0 ∧ ∀ V : P ka K, V.1 ∉ S → N V = 0 ∧ EigAt sq f V (A V) := by
  have up : ∀ V : P ka K, ∃ t : Kˣ, B.IsUnif V (t : K) := fun V => by
    obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 V
    lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero V ht (by rw [e, map_zero])
    exact ⟨t, ht⟩
  choose pi hpi using up
  have sp := fun f => isHeckeEigenOrZero_of_mem_translateSpan (S := {v}) (f := f) g0 g1 fr hpi (by simpa using hv) h
  have me : ∀ x, (fun g => φ (g * Pi.mulSingle v x)) ∈ TranslateSpan {v} φ := fun x =>
    Submodule.subset_span ⟨_, fun V hV => Pi.mulSingle_eq_of_ne (by simpa using hV) _, rfl⟩
  obtain ⟨L, cL, -⟩ := sp _ (me x)
  obtain ⟨-, -, gN⟩ := g0 ka K Om gen K0 om ψ (k + 1) fr
  obtain ⟨gJ, ri, -⟩ := gN L cL.1
  have g0J := (gN 0 le_rfl).1
  have : ((AdelicCongruenceSubgroup (k + 1) L).subgroupOf (AdelicCongruenceSubgroup _ 0)).FiniteIndex := ⟨ri⟩
  have := Fintype.ofFinite (AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K) ⧸ (AdelicCongruenceSubgroup (k + 1) L).subgroupOf (AdelicCongruenceSubgroup _ 0))
  obtain ⟨M, cM, eM⟩ := sp _ (Submodule.sum_mem _ (t := Finset.univ) fun (c : AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K) ⧸ (AdelicCongruenceSubgroup (k + 1) L).subgroupOf (AdelicCongruenceSubgroup _ 0)) _ => me (c.out.1 v * x))
  have e0 : M.erase v v = 0 := Finsupp.erase_same
  refine ⟨_, fun i => ((Fintype.equivFin (AdelicCongruenceSubgroup (k + 1) (0 : B.HDiv ka K) ⧸ (AdelicCongruenceSubgroup (k + 1) L).subgroupOf (AdelicCongruenceSubgroup _ 0))).symm i).out.1 v, M.erase v, _, Fintype.card_ne_zero, fun i => ((g0J _).1 (Subtype.prop _) v).1, fun g => ?_,
    ⟨fun V => ?_, cM.2.1, fun g y hg hy => ?_, cM.2.2.2⟩, e0, fun V hV => ⟨?_, (eM V hV).2⟩⟩
  · rw [Finset.sum_apply]
    exact (Equiv.sum_comp (Fintype.equivFin _).symm _).symm
  · rw [Finsupp.erase_apply]
    split_ifs
    exacts [le_rfl, cM.1 V]
  · have e : y = Pi.mulSingle v (y v) * Function.update y v 1 := funext fun W => by
      by_cases e : W = v
      · subst e; simp
      · simp [e]
    rw [e, ← mul_assoc, cM.2.2.1 (g * Pi.mulSingle v (y v)) (Function.update y v 1) (adelic_mul hg (isAdelicFamily_placeInclusionGL _)) fun W => by
      by_cases e : W = v
      · subst e; simpa using cong_one₂ W _
      · simpa [e] using hy W]
    have := sum_cosets_mul_left_eq ((AdelicCongruenceSubgroup (k + 1) L).subgroupOf (AdelicCongruenceSubgroup _ 0)) (fun u => φ (g * Pi.mulSingle v (u.1 v * x))) (fun u l hl => by
      simpa [Pi.mulSingle_mul, mul_assoc] using cL.2.2.1 _ _ (adelic_mul hg (isAdelicFamily_placeInclusionGL (V := v) (u.1 v))) ((kn_placeInclusionGL_iff_cong _).2 ((gJ _).1 hl v)))
      ⟨y, (g0J y).2 fun V => cong_zero_of_mem_Kx (hy V).1⟩
    simpa [Pi.mulSingle_mul, mul_assoc] using this
  · rw [Finsupp.erase_apply, (eM V hV).1, ite_self]

omit g0 fr in
theorem cuspForm_lemma_of_irreducibility : Irr → FiniteCuspDataOfLevel → CuspFormOrthogonalUnlessDual → R0 → DoubleCosetMass.MassLevelChange → DoubleCosetMass.M0 → G0 → G1 → CuspFormsFiniteSupport → CuspidalEigensystemTwoPlaces := by
  intro ir cl ot r0 lv m0 g0 g1 fs ka K Om _ _ _ _ gen K0 om ψ k fr sq S A v v' hsq ne h1 h2
  by_cases hv : v ∈ S
  · rwa [Finset.insert_eq_of_mem hv] at h1
  have := fr.2.2.1
  obtain ⟨⟨-, φ', N₂, c2, n2, e2⟩, -⟩ := r0 ka K Om gen K0 om ψ k fr sq _ A hsq (Finset.insert_nonempty _ _) h2
  obtain ⟨hk, φ, N₁, c1, n1, e1⟩ := h1
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨h, N, e, hh, ⟨he, au, pe⟩, nz⟩ := ir ka K Om gen K0 om ψ k fr sq (insert v (insert v' S)) A φ φ' hsq
    ⟨_, c1, n1, fun V hV => e1 V (by simp only [val_mem_sS_iff_mem, Finset.mem_insert] at hV ⊢; tauto)⟩
    ⟨_, c2, n2, fun V hV => e2 V (by simp only [val_mem_sS_iff_mem, Finset.mem_insert] at hV ⊢; tauto)⟩
  obtain ⟨z2, ev⟩ := e2 v (by rw [val_mem_sS_iff_mem]; simp [hv, ne])
  obtain ⟨n, y, N₀, F, n0, hy, hF, cF, z0, eF⟩ := exists_sum_translates_cuspForm_level_zero g0 fr g1 (val_mem_sS_iff_mem.2 (Finset.mem_insert_self v S)) ⟨_, c1, e1⟩ (h v)
  have ad : IsAdelicFamily (Function.update h v 1) := (ad_of_onS hh).subset fun V hV => by
    by_cases e : V = v
    · subst e; simp at hV
    · simpa [e] using hV
  have x1 : Function.update h v 1 v = 1 := Function.update_self ..
  obtain ⟨-, L, l1, o1, k1⟩ := ((g0 ka K Om gen K0 om ψ (k + 1) fr).2.2 N₀ cF.1).2.2.1 _ ad
  have L0 := cF.1.trans l1
  obtain ⟨t, ht⟩ := fr.2.2.2.2.1.2.2.1 v
  lift t to Kˣ using Ne.isUnit fun e => B.Voc_unif_ne_zero v ht (by rw [e, map_zero])
  obtain ⟨M, hM, eM⟩ := cF.2.2.2.1
  obtain ⟨M', hM', eM'⟩ := c2.2.2.2.1
  have cz := centralElementAtPlace_mem_center (k := k + 1) v t
  have az := isAdelicFamily_centralElementAtPlace (k := k + 1) v t
  have dz : IsDeg (CentralElementAtPlace v t (M * (M' * e)) : Fam ka K (k + 1)) ((M * M' * (k + 1) * v.deg * e : ℕ) : ℤ) := by
    convert isDeg_centralElementAtPlace (k := k + 1) v _ ht (M * (M' * e)) using 1
    push_cast; ring
  have zf : ∀ g, IsAdelicFamily g → F (CentralElementAtPlace v t (M * (M' * e)) * g) = F g := fun g hg => by
    rw [← centralElementAtPlace_pow]; exact eM g _ hg (az _) (cz _)
  have zf' : ∀ g, IsAdelicFamily g → φ' (CentralElementAtPlace v t (M * (M' * e)) * g) = φ' g := fun g hg => by
    rw [mul_left_comm, ← centralElementAtPlace_pow]; exact eM' g _ hg (az _) (cz _)
  have hm : 1 ≤ M * M' * (k + 1) * v.deg := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hM hM') k.succ_pos) (one_le_place_degree fr.1 fr.2.1 v)
  have hE := Nat.mul_pos hm he
  replace nz := (sum_range_mul_of_periodic₂ (fun d => DegreeClassIntegral N d fun g => φ (g * h) * φ' g) e pe _).trans_ne (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.ne_of_gt hm)) nz)
  generalize M * M' * (k + 1) * v.deg * e = E at dz hE nz
  have c0 := isC0_of_isFiniteOrderCuspForm cF
  have d0 := isC0_of_isFiniteOrderCuspForm c2
  have d1 := cuspForm_level_add d0 L0
  have d2 := cuspForm_level_add d1 au.1
  obtain ⟨m, f, f', A', _, -, du, sp, pr⟩ := cl ka K Om gen K0 om ψ k fr sq _ _ _ hsq c0.1 hE (az _) (cz _) dz
  obtain ⟨c, hc⟩ := sp F c0 zf
  have ec : (fun g => φ (g * h) * φ' g) = φ' * fun g => φ (g * h) := funext fun g => mul_comm _ _
  rw [ec] at au nz
  have a2 : IsLeftRightInvariantOfLevel ⊤ (N₂ + L + N) _ := add_comm (N₂ + L) N ▸ au_top_add_level au d1.1
  have s1 : ∀ d, DegreeClassIntegral (N₂ + L + N) d ((fun g => F (g * Function.update h v 1)) * φ') = n * DegreeClassIntegral (N₂ + L + N) d (φ' * fun g => φ (g * h)) := fun d => by
    rw [degreeClassIntegral_linear_combination fs fr d2 (fun i g => φ (g * Pi.mulSingle v (y i) * h)) (fun _ => 1) fun g _ => by
      rw [hF]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul]
      congr 1
      funext W
      by_cases e : W = v
      · subst e; simp [mul_assoc]
      · simp [e], Finset.sum_congr rfl fun i _ => congrArg _ (itg_eq_of_right_translate_Kx g0 fr fs m0 d0 a2 (fun V => ((kn_placeInclusionGL_iff_mem_Kg z2 _).2 (hy i) V).1)
        (fun g hg => by rw [Pi.mul_apply, Pi.mul_apply, d0.2.2.1 g _ hg ((kn_placeInclusionGL_iff_mem_Kg z2 _).2 (hy i)), mul_comm]; rfl) d)]
    simp
  have s2 : ∑ i, c i * ∑ d ∈ Finset.range E, DegreeClassIntegral (N₂ + L + N) d ((fun g => f i (g * Function.update h v 1)) * φ') ≠ 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← degreeClassIntegral_linear_combination fs fr d2 (fun i g => f i (g * Function.update h v 1)) c fun g hg => hc _ (adelic_mul hg ad), s1, ← Finset.mul_sum]
    exact mul_ne_zero (Nat.cast_ne_zero.2 n0) fun z => nz (sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr d0 ⟨_, a2, z⟩ au)
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero s2
  obtain ⟨cf, cf', zi, ei⟩ := pr i
  refine ⟨hk, f i, N₀, cf, ?_, fun V hV => ?_⟩
  · by_contra! H
    have := du i i
    simp [degreeClassIntegral_linear_combination (n := 0) (φ := f i) fs fr (isC0_of_isFiniteOrderCuspForm cf') (fun _ => 0) (fun _ => 0) (fun g hg => by simp [H g hg])] at this
  by_cases e : V = v
  · subst e
    have a3 : IsLeftRightInvariantOfLevel ⊤ (N₂ + L) _ := add_comm N₂ L ▸ au_top_add_level (isC0_au_top (cuspForm_translate_of_conj_level (isC0_of_isFiniteOrderCuspForm cf) ad L0 k1)) d0.1
    have a4 := isLeftRightInvariantOfLevel_mul (isC0_au_top d1) a3
    have q := ot ka K Om gen K0 om ψ _ fr sq _ E φ' _ V _ _ hsq d1 a3 (by rw [Finsupp.add_apply, z2, o1 V (x1.symm ▸ one_mem _), z0, add_zero]) ev
      (heckeEigenAt_translate_of_apply_eq_one (ei V z0).1 ad x1) ⟨hE, a4, itg_add_deg_of_central_invariant g0 fs fr m0 d0 a4 (az _) (cz _) dz fun g hg =>
        congrArg₂ (· * ·) (zf' g hg) (by simpa only [mul_assoc] using (zi _ (adelic_mul hg ad)).1)⟩
      fun z => right_ne_zero_of_mul hi (by rw [mul_comm]; exact sum_itg_eq_zero_of_periodPairingVanishes g0 fs lv fr d0 ⟨_, a4, z⟩ (au_top_add_level a4 au.1))
    exact ⟨z0, by simpa [q, Sat.inv] using (ei V z0).1⟩
  · obtain ⟨a, b⟩ := eF V (by simp only [val_mem_sS_iff_mem, Finset.mem_insert] at hV ⊢; tauto)
    have au' := isLeftRightInvariantOfLevel_mul (isC0_au_top c0) (au_top_of_isFiniteOrderCuspForm cf')
    have q : A' i V = A V := Multiset.map_injective inv_injective (ot ka K Om gen K0 om ψ _ fr sq _ E F (f' i) V _ _ hsq c0 (au_top_of_isFiniteOrderCuspForm cf') a b (ei V a).2.1
      ⟨hE, au', itg_add_deg_of_central_invariant g0 fs fr m0 c0 au' (az _) (cz _) dz fun g hg => congrArg₂ (· * ·) (zf g hg) (zi g hg).2⟩ (by
        simp only [degreeClassIntegral_linear_combination fs fr (isC0_of_isFiniteOrderCuspForm cf') f c hc]
        rw [Finset.sum_comm]
        simpa [← Finset.mul_sum, du] using left_ne_zero_of_mul hi))
    exact ⟨a, q ▸ (ei V a).1⟩
end PadicSections.G.FunctionFieldLanglands.B2
