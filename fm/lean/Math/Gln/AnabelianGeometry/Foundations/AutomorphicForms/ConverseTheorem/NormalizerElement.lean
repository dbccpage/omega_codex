import Gln.AnabelianGeometry.Foundations.AutomorphicForms.ConverseTheorem.FormSpace
import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerUnfolding.Unfolding
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.FunctionalEquation
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldPlaces.Main
import Gln.AnabelianGeometry.Foundations.LFunctions.GodementJacquet.EulerProduct
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Cv.NormalizerElement
open B2 ConverseTheoremTwists HeckeRootBoundMain
variable {ka K Om : Type} [Field ka] [Field K] [Algebra ka K] [Field Om] {k : ℕ}
variable {gen : ℤ} {K0 : B.HDiv ka K} {om : (P ka K → K) →ₗ[ka] ka} {ψ : AddChar ka Om} {pi : P ka K → Kˣ} {sq : Om}
theorem parts (E : WhittakerTranslateFrame gen K0 om ψ pi sq) (c0 : C0) (S : Finset (P ka K)) {N : B.HDiv ka K} (hN : ∀ V, V ∉ S → N V = 0) {X : Type} {φ : Fam ka K (k + 1) → X → Om}
    (h0 : ∀ g, ¬ IsAdelicFamily g → φ g = 0) {n : ℕ} (c : X → Fin n → Om) (f : Fin n → Fam ka K (k + 1) → Om) (A : Fin n → Sat ka K Om)
    (h1 : ∀ ξ g, IsAdelicFamily g → φ g ξ = ∑ i, c ξ i * f i g) (h2 : ∀ i, IsFiniteOrderCuspForm N (f i) ∧ ∀ V, N V = 0 → EigAt sq (f i) V (A i V)) :
    ∃ (ι : Type) (s : Finset ι) (u : ι → Fam ka K (k + 1) → X → Om), φ = ∑ j ∈ s, u j ∧ ∀ j, (∃ A', ∀ ξ, IsCuspidalEigenformOrZero sq S A' fun g => u j g ξ) ∧
      ∀ (y : Fam ka K (k + 1)) (a b : Om) ξ ξ', (∀ V, V ∉ S → ∀ h, y V * h = h * y V) → (∀ g, φ (g * y) ξ * a = b * φ g ξ') → ∀ g, u j (g * y) ξ * a = b * u j g ξ' := by
  have := E.fr.2.2.1
  let T : {V // V ∉ S} × ℕ → (Fam ka K (k + 1) → Om) →ₗ[Om] (Fam ka K (k + 1) → Om) := fun j => HeckeOperatorLinearMap₂ E j.1.1 j.2
  let la : Fin n → {V // V ∉ S} × ℕ → Om := fun i j => sq ^ ((k + 1 - 1) * j.1.1.deg * j.2) * FunctionFieldLFunctionRoots.hC (A i j.1.1) j.2
  have e1 : ∀ i V, V ∉ S → EigAt sq (tr (f i)) V (A i V) := fun i V hV => eig_congr ((h2 i).2 V (hN V hV)) fun _ => tr_ad
  have e2 : ∀ i j, T j (tr (f i)) = la i j • tr (f i) := fun i j => ((eig_iff E fun _ => truncation_eq_zero_of_not_isAdelicFamily).1 (e1 i _ j.1.2)).2 _
  have e4 : ∀ g ξ, φ g ξ = ∑ i, c ξ i * tr (f i) g := fun g ξ => by
    by_cases hg : IsAdelicFamily g
    · simp [h1 ξ g hg, tr_ad hg]
    · simp [h0 g hg, truncation_eq_zero_of_not_isAdelicFamily hg]
  refine ⟨_, Finset.univ.image la, fun μ g ξ => (∑ i with la i = μ, c ξ i • tr (f i)) g, ?_, fun μ => ⟨?_, fun y a b ξ ξ' hy h g => ?_⟩⟩
  · funext g ξ
    simp only [Finset.sum_apply]
    rw [Finset.sum_fiberwise_of_maps_to fun i hi => Finset.mem_image_of_mem la hi, e4]; rfl
  · by_cases hz : ∃ i, la i = μ ∧ tr (f i) ≠ 0
    · obtain ⟨i₀, rfl, hi⟩ := hz
      obtain ⟨g, hg⟩ := Function.ne_iff.mp hi
      have hg' : IsAdelicFamily g := by_contra fun e => hg (truncation_eq_zero_of_not_isAdelicFamily e)
      have hc : Cusp (k + 1) sq (sS S) (A i₀) := ⟨by omega, f i₀, N, (h2 i₀).1, ⟨g, hg', by rwa [tr_ad hg'] at hg⟩,
        fun V hV => ⟨hN V (by rwa [mem_valuationSubring_set_iff] at hV), (h2 i₀).2 V (hN V (by rwa [mem_valuationSubring_set_iff] at hV))⟩⟩
      refine ⟨A i₀, fun ξ => (E.CuspidalEigenspace k S (A i₀)).sum_mem fun i hi => (E.CuspidalEigenspace k S (A i₀)).smul_mem _ ⟨fun _ => truncation_eq_zero_of_not_isAdelicFamily, Or.inr ⟨hc, N,
        c0_congr E c0 (isC0_of_isFiniteOrderCuspForm₂ (h2 i).1) fun _ => tr_ad, fun V hV => ⟨hN V hV, (eig_iff E fun _ => truncation_eq_zero_of_not_isAdelicFamily).2 ⟨(e1 i₀ V hV).1, fun m => ?_⟩⟩⟩⟩⟩
      have := e2 i (⟨V, hV⟩, m)
      rwa [(Finset.mem_filter.mp hi).2] at this
    · refine ⟨0, fun ξ => ?_⟩
      beta_reduce
      rw [Finset.sum_eq_zero]
      · exact isCuspidalEigenformOrZero_zero _ _
      · intro i hi
        have : tr (f i) = 0 := by_contra fun e => hz ⟨i, (Finset.mem_filter.mp hi).2, e⟩
        simp [this]
  · have := indep_part T la μ (fun i g => c ξ i * tr (f i) (g * y) * a - b * (c ξ' i * tr (f i) g)) (fun i j => funext fun g => by
      have cm : ∀ h, Pi.mulSingle j.1.1 h * y = y * Pi.mulSingle j.1.1 h := fun h => funext fun W => by
        by_cases e : W = j.1.1
        · subst e; simp [hy _ j.1.2]
        · simp [e]
      have p : ∀ g, ∑ c ∈ _, _ = la i j * tr (f i) g := fun g => congrFun (e2 i j) g
      change ∑ c ∈ _, _ = la i j * _
      simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc g, cm]
      simp only [← mul_assoc g, p]; ring) LinearMap.id (fun _ _ => rfl) (funext fun g => by
        simp only [LinearMap.id_apply, Finset.sum_apply, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← e4, h, sub_self, Pi.zero_apply])
    simpa [sub_eq_zero, Finset.sum_mul, Finset.mul_sum] using congrFun this g
theorem exists_pow_central_of_normalizer_element {π : Kˣ} {β : GL (Fin (k + 1)) K} (h : β.val = -(∑ i : Fin k, single i.castSucc i.succ (π : K) + single (Fin.last k) 0 ((π : K) ^ 2))) :
    ∃ n : ℕ, 1 ≤ n ∧ ∀ g, g * β ^ n = β ^ n * g := by
  let r := finRotate (k + 1)
  have h1 : ∀ a c, c ≠ r a → β.val a c = 0 := fun a c e => by
    induction a using Fin.lastCases with
    | last => rw [finRotate_last] at e; simp [h, Matrix.sum_apply, e.symm]
    | cast i => rw [WhittakerUnfolding.rot_cs] at e; simp [h, Matrix.sum_apply, single_apply, (Fin.castSucc_lt_last _).ne', ite_and, e.symm]
  have h2 : ∀ (n : ℕ) a c, c ≠ (r ^ n) a → (β ^ n).val a c = 0 := fun n => by
    induction n with
    | zero => intro a c e; exact one_apply_ne e.symm
    | succ n ih =>
      intro a c e
      rw [pow_succ, Units.val_mul, mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases q : j = (r ^ n) a
      · rw [h1 j c (by rwa [q, ← Equiv.Perm.mul_apply, ← pow_succ']), mul_zero]
      · rw [ih a j q, zero_mul]
  refine ⟨orderOf r, orderOf_pos r, fun g => Units.ext ?_⟩
  have h3 : (β ^ orderOf r).val = diagonal fun a => (β ^ orderOf r).val a a :=
    (IsDiag.diagonal_diag fun a c e => h2 _ a c (by rw [pow_orderOf_eq_one]; exact e.symm)).symm
  have h4 := congrArg Units.val ((pow_succ β (orderOf r)).symm.trans (pow_succ' β _))
  simp only [Units.val_mul] at h4 ⊢
  generalize (fun a => (β ^ orderOf r).val a a) = p at h3
  rw [h3] at h4 ⊢
  have h5 : ∀ a, p a = p 0 := fun a => by
    induction a using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have := congrFun (congrFun h4 i.castSucc) i.succ
      rw [diagonal_mul, mul_diagonal, mul_comm] at this
      exact (mul_left_cancel₀ (by simp [h, Matrix.sum_apply, single_apply, (Fin.castSucc_lt_last _).ne']) this).symm.trans ih
  ext a c
  rw [diagonal_mul, mul_diagonal, h5 a, h5 c, mul_comm]
theorem normalizesIwahoriCharacter_zpow {O : ValuationSubring K} {π : Kˣ} {β : GL (Fin (k + 1)) K} (a : WhittakerUnfolding.NormalizesIwahoriCharacter O π β) (n : ℤ) : WhittakerUnfolding.NormalizesIwahoriCharacter O π (β ^ n) := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact a.pow m
  · intro h
    have := a.pow m ((β ^ m)⁻¹ * h * β ^ m)
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one, _root_.zpow_neg, zpow_natCast, inv_inv] at this ⊢
    exact ⟨this.1.symm, this.2.symm⟩
theorem exists_b {F : AdditiveCharacterFrame ka K Om} (hF : F.IsAdmissibleAdditiveCharacterFrame) : ∃ (b : Fam ka K (k + 1)) (e n : ℕ), 1 ≤ e ∧ 1 ≤ n ∧ IsAdelicFamily b ∧ IsDeg b e ∧ (∀ b', IsFrameShiftElement F b' → b' = b) ∧
    (∀ V, V ≠ F.v → ∀ h, b V * h = h * b V) ∧ WhittakerUnfolding.NormalizesIwahoriCharacter F.v.1 (F.pi F.v) (b F.v) ∧ b ^ n ∈ Subgroup.center _ := by
  obtain ⟨β, b1, b2, b3⟩ := WhittakerUnfolding.exists_matrix_valuation_det_eq_zpow_add_two (O := F.v.1) (π := F.pi F.v) (k := k)
  obtain ⟨n, n1, n2⟩ := exists_pow_central_of_normalizer_element b1
  have := hF.1.1
  have hb := FunctionFieldLFunctionRoots.base_holds ka K hF.1.2.1
  have hW := hF.1.2.2.2.2.1
  have g0 := (hW.1.1 0).2
  rw [hb.2.2.2.1, show (0 : B.HDiv ka K).deg = 0 by simp [B.HDiv.deg]] at g0
  have d1 : (F.D - (2 * F.m) • FunctionFieldLFunctionRoots.fD F.S).deg = F.D.deg - (2 * F.m) • ∑ z ∈ F.S, B.HDiv.deg (Finsupp.single z 1) :=
    (map_sub (B.degHom ka K) _ _).trans (by rw [map_nsmul, FunctionFieldLFunctionRoots.fD, map_sum]; rfl)
  have d2 : (0 : ℤ) < ∑ z ∈ F.S, B.HDiv.deg (Finsupp.single z 1) := Finset.sum_pos (fun z _ => by
    rw [WhittakerUnfolding.deg_single, one_mul]; exact_mod_cast (hb.2.2.2.2.2.2.1 z).1) hF.2.2.1
  have d3 : 0 ≤ F.D.deg := by
    have := hF.2.2.2.1
    rw [hW.2.1, nsmul_eq_mul] at d1; push_cast at d1 g0; nlinarith
  have d4 := (hb.2.2.2.2.2.2.1 F.v).1
  let b : Fam ka K (k + 1) := Function.update (tp F.pi fun _ => F.D) F.v β
  have c : ∀ V, V ≠ F.v → b V = Lo.pw (F.pi V) fun _ => F.D V := fun V hV => Function.update_of_ne hV _ _
  have cv : b F.v = β := Function.update_self _ _ _
  have cm : ∀ V, V ≠ F.v → ∀ h, b V * h = h * b V := fun V hV h => by rw [c V hV, WhittakerUnfolding.pw_const_mul_eq_mul_pw_const]
  refine ⟨b, (k + 1) * F.D.deg.toNat + (k + 2) * F.v.deg, n, by nlinarith, n1, ad_off (insert F.v F.D.support) fun V hV => ?_,
    ⟨(k + 1 : ℤ) • F.D + Finsupp.single F.v (k + 2 : ℤ), ?_, fun V t ht => ?_⟩, fun b' h => funext fun V => ?_, cm, cv ▸ b3, Subgroup.mem_center_iff.2 fun g => funext fun V => ?_⟩
  · simp at hV; rw [c V hV.1, hV.2]; exact WhittakerUnfolding.uniformizerDiagonal_zero₂
  · rw [WhittakerUnfolding.deg_add, GodementJacquetCoefficient.deg_smul, WhittakerUnfolding.deg_single]; push_cast; rw [Int.toNat_of_nonneg d3]
  · rw [unif_eq ht (hF.2.1 V)]
    by_cases e : V = F.v
    · subst e; rw [cv, b2]; simp [hF.2.2.2.2.2.1]
    · rw [c V e, WhittakerUnfolding.det_pw_eq_zpow_sum, map_zpow₀]; simp [e]
  · by_cases e : V = F.v
    · subst e; rw [cv]; exact Units.ext (h.2.trans b1.symm)
    · rw [c V e, h.1 V e]
  · by_cases e : V = F.v
    · subst e; simpa [cv] using n2 _
    · exact (Commute.pow_left (cm V e (g V)) n).symm
end PadicSections.G.FunctionFieldLanglands.Cv.NormalizerElement
