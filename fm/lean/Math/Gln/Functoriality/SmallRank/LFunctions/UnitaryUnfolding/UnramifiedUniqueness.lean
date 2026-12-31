import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.UnipotentDecomposition
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.FixedUniformiser
import Gln.Functoriality.SmallRank.RepresentationTheory.SchurFunctions.SymplecticDenominatorFormula
import Gln.Functoriality.SmallRank.LFunctions.LocalZetaIntegrals.UnramifiedComputation
import Gln.Functoriality.SmallRank.PadicGroups.GelfandKazhdan.SphericalWhittaker
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ArchimedeanNonvanishing
import Gln.Functoriality.SmallRank.LFunctions.UnitaryUnfolding.UnipotentAutomorphism
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
theorem avg {G ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G) [CompactSpace K]
    (M : Submodule ℂ (ι → G → ℂ)) (hM : ∀ F ∈ M, ∀ k ∈ K, (fun z => rt k (F z)) ∈ M) {F : ι → G → ℂ} (hF : F ∈ M)
    (hJ : IsOpen {h | ∀ z, rt h (F z) = F z}) :
    ∃ F' ∈ M, (∀ z, ∀ k ∈ K, rt k (F' z) = F' z) ∧ ∀ z, (∀ k ∈ K, rt k (F z) = F z) → F' z = F z := by
  classical
  have rmul : ∀ (a b : G) (f : G → ℂ), rt (a * b) f = rt a (rt b f) := fun a b f => funext fun g => by
    simp [rt, mul_assoc]
  let J : Subgroup G :=
    { carrier := {h | ∀ z, rt h (F z) = F z}
      one_mem' := fun z => funext fun g => by simp [rt]
      mul_mem' := fun {a b} ha hb z => by
        show rt (a * b) (F z) = F z
        rw [rmul, hb z, ha z]
      inv_mem' := fun {a} ha z => by
        show rt a⁻¹ (F z) = F z
        calc rt a⁻¹ (F z) = rt a⁻¹ (rt a (F z)) := by rw [ha z]
          _ = F z := by rw [← rmul]; simp [rt] }
  let H : Subgroup K := J.subgroupOf K
  have hH : IsOpen (H : Set K) := hJ.preimage continuous_subtype_val
  have : Finite (K ⧸ H) := Subgroup.quotient_finite_of_isOpen H hH
  letI := Fintype.ofFinite (K ⧸ H)
  have hN : (Fintype.card (K ⧸ H) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  let F' : ι → G → ℂ := fun z => (Fintype.card (K ⧸ H) : ℂ)⁻¹ • ∑ q : K ⧸ H, rt (q.out : K).1 (F z)
  refine ⟨F', ?_, fun z k hk => ?_, fun z hz => ?_⟩
  · have : F' = (Fintype.card (K ⧸ H) : ℂ)⁻¹ • ∑ q : K ⧸ H, fun z => rt (q.out : K).1 (F z) := by
      funext z; simp [F', Finset.sum_apply]
    rw [this]; exact M.smul_mem _ (M.sum_mem fun q _ => hM F hF _ q.out.2)
  · have e1 : ∀ (q : K ⧸ H) (g : G), F z (g * k * (q.out : K).1) = F z (g * (((⟨k, hk⟩ : K) • q : K ⧸ H).out : K).1) := by
      intro q g
      obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H ((⟨k, hk⟩ : K) * q.out)
      have : ((⟨k, hk⟩ : K) • q : K ⧸ H) = QuotientGroup.mk (⟨k, hk⟩ * q.out) := by
        conv_lhs => rw [← QuotientGroup.out_eq' q]
        rfl
      rw [this, hh]
      have hJ' : (h : K).1 ∈ J := Subgroup.mem_subgroupOf.1 h.2
      have := congrFun (hJ' z) (g * k * (q.out : K).1)
      simp only [rt] at this
      simp only [Subgroup.coe_mul, ← mul_assoc]
      exact this.symm
    funext g
    simp only [F', rt, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    exact Fintype.sum_equiv (MulAction.toPerm (⟨k, hk⟩ : K)) _ _ fun q => e1 q g
  · have : ∀ q : K ⧸ H, rt (q.out : K).1 (F z) = F z := fun q => hz _ q.out.2
    simp only [F', this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    funext g
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.natCast_apply, smul_eq_mul]
    field_simp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem yV_ne_zero {𝔉 : FamilyOverPlaces n v} {χ : ZZ 𝔉} (hχ : ∀ j, ‖χ j‖ = 1) (z : ZZ 𝔉) (w i) : yV 𝔉 χ z w i ≠ 0 := by
  simp only [yV, Fam.y, zc]
  refine mul_ne_zero (fun h => by have := hχ ⟨w, (𝔉 w).β.blk i⟩; rw [h] at this; simp at this) ?_
  rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; left; exact_mod_cast (residueCard_pos₃ _).ne'
variable (ψ : Psi v) (𝔉 : FamilyOverPlaces n v)
theorem uniq (hF : StFlat ψ 𝔉) (hC : CasselmanShalikaFamilies ψ 𝔉) (ho : UnitaryLift.Odd ψ) (hu : IsUnramifiedFamily 𝔉) :
    ∃ (χ : ZZ 𝔉) (Wc : ZZ 𝔉 → FnL n v), IsSat 𝔉 χ ∧ (∀ j, ‖χ j‖ = 1) ∧ (∀ z, IsTensorCasselmanShalika ψ (yV 𝔉 χ z) (Wc z)) ∧
      (∀ z, Wc z 1 = 1) ∧ (∀ z (s : ℂ) a, Wc (fun j => z j + s) a = (abA a : ℂ) ^ s * Wc z a) ∧
      ∀ z, ∀ W ∈ WhittakerModelOverPlaces 𝔉 ψ false z, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • Wc z := by
  obtain ⟨Λ, hΛ⟩ := hF.1
  have A := hF.2 Λ hΛ false
  obtain ⟨hC1, hC2⟩ := hC ho
  obtain ⟨⟨χ, hχ, h1⟩, h2⟩ := hC2 hu
  obtain ⟨W, lam, c1, -, c3, -, -, c6, c7, -⟩ := h2 χ Λ hχ hΛ
  have one : ∀ z, W z 1 = 1 := fun z => (hC1 _ _ (yV_ne_zero h1 z) (c1 z)).1
  refine ⟨χ, W, hχ, h1, c1, one, c3, fun z W' hW' hK => ?_⟩
  obtain ⟨F, hF, eF⟩ := A.surj z W' hW'
  obtain ⟨F', hF', k1, k2⟩ := avg (SemilocalIntegralGL (Fin n) v) (flatWhittakerFamilies 𝔉 Λ false) A.compact_stable hF (A.lev F hF)
  obtain ⟨c, hc⟩ := c7 F' hF' k1
  have e : W' = (c * lam z) • W z := by
    rw [← eF, ← k2 z (by rw [eF]; exact hK), hc]
  have e1 : W' 1 = c * lam z := by rw [e]; simp [one z]
  rw [e1]; exact e
variable {ψ 𝔉}
theorem dualU_injective {W W' : FnL n v} (h : dualWhittakerFunction₂ W = dualWhittakerFunction₂ W') : W = W' := by
  funext b
  have := congrFun h (stU ((dSign n (SemilocalCompletion v))⁻¹ * b))
  simpa [dualWhittakerFunction₂, outerInvolution_outerInvolution] using this
theorem uniq_dual {Wc : FnL n v} {P : Submodule ℂ (FnL n v)}
    (hu : ∀ W ∈ P, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • Wc) :
    ∀ W ∈ dualWhittakerSpace P, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • dualWhittakerFunction₂ Wc := by
  intro W hW hK
  obtain ⟨W0, h0, rfl⟩ := mem_dualFunctionSpace_iff.1 hW
  have hK0 : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W0 = W0 := fun k hk => by
    have := hK (stU k) (outerInvolution_mem_integralGL_iff.2 hk)
    rw [rightTranslate_dualU, outerInvolution_outerInvolution] at this
    exact dualU_injective this
  have e := hu W0 h0 hK0
  have e1 : dualWhittakerFunction₂ W0 1 = W0 1 := by
    simp only [dualWhittakerFunction₂, outerInvolution_one, mul_one]
    have := congrFun (hK0 _ signDiagonal_mem_integralGL) 1
    simpa [rt] using this
  rw [e1]
  conv_lhs => rw [e]
  funext a; simp [dualWhittakerFunction₂]
theorem sec_maximalCompactInvariant {P : Submodule ℂ (FnL n v)} {g : LocalEvenUnitary n v → FnL n v} (hg : IsSec P 0 g)
    (hK : ∀ x, ∀ k ∈ EvenUnitaryIntegralPoints n v, g (x * k) = g x) : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (g 1) = g 1 := by
  intro k hk
  have e := hg.2.1 k 0 1
  rw [UnramifiedZetaComputation₂.skewUnipotent_zero, mul_one, mul_one, absDet_eq_one_of_mem_integralGL hk] at e
  have e2 := hK 1 (mH k) (evenLevi_mem_evenIntegralSubgroup_iff.2 hk)
  rw [one_mul] at e2
  rw [e2] at e; simpa using e.symm
theorem isSph_smul (c : ℂ) {W : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (h : IsSph W f) : IsSph (c • W) (c • f) := by
  refine ⟨⟨fun _ => trivial, fun a b x => ?_, ?_⟩, fun k hk => by simp [h.2 k hk]⟩
  · simp only [Pi.smul_apply, h.1.2.1 a b x]
    rw [smul_comm]; congr 1
  · by_cases hc : c = 0
    · subst hc
      have : {h : LocalEvenUnitary n v | rt h ((0 : ℂ) • f) = (0 : ℂ) • f} = Set.univ := by
        ext h; simp [rt]
      show IsOpen {h : LocalEvenUnitary n v | rt h ((0 : ℂ) • f) = (0 : ℂ) • f}
      rw [this]; exact isOpen_univ
    · have : {h : LocalEvenUnitary n v | rt h (c • f) = c • f} = {h | rt h f = f} := by
        ext h; simp only [Set.mem_setOf_eq]
        constructor
        · intro e; funext x; have := congrFun e x; simp only [rt, Pi.smul_apply] at this
          exact smul_right_injective _ hc this
        · intro e; funext x; have := congrFun e x; simp only [rt] at this ⊢; simp only [Pi.smul_apply]; rw [this]
      show IsOpen {h : LocalEvenUnitary n v | rt h (c • f) = c • f}
      rw [this]; exact h.1.2.2
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
def eM (n m : ℕ) : Fin n → ℤ := fun i => if (i : ℕ) = 0 then m else 0
theorem eM_anti (n m : ℕ) : Antitone (eM n m) := by
  intro i j hij
  have : (i : ℕ) ≤ j := hij
  simp only [eM]; split_ifs <;> omega
theorem schur_eM {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (y : Fin n → ℂ) : schur (eM n m) y = hc y m := by
  have hl : lastZ (eM n m) = 0 := by
    simp only [lastZ, dotProduct, eA, eM]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with h1 h2 <;> simp_all <;> omega
  rw [schur, hl, zpow_zero, one_mul, Matrix.det_of_isUpperTriangular fun i j hij => by
    rw [of_apply, WhittakerFunctionals.hc_eq, if_neg (by
      have : (j : ℕ) < i := hij
      simp only [eM, if_neg (show (i : ℕ) ≠ 0 by omega)]; omega)]]
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Fin.prod_univ_succ]
  simp only [of_apply, eM, Fin.val_zero, if_pos rfl, Fin.val_succ, Nat.succ_ne_zero, if_false]
  rw [Finset.prod_eq_one fun i _ => by rw [WhittakerFunctionals.hc_eq, if_pos (by omega)]; simp [WhittakerFunctionals.completeHomogeneous_zero₂]]
  simp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem hc_eq_of_isTensorCasselmanShalika {ψ : Psi v} {α y : Ov v → Fin n → ℂ} {W : FnL n v} (hα : IsTensorCasselmanShalika ψ α W) (hy : IsTensorCasselmanShalika ψ y W)
    (hn : 2 ≤ n) (w : Ov v) (m : ℕ) : hc (α w) m = hc (y w) m := by
  classical
  let μ : LocalCocharacter n v := fun u => if u = w then eM n m else 0
  have e := (UnramifiedZetaComputation₂.tensorCasselmanShalika_apply_tA hα μ).symm.trans (UnramifiedZetaComputation₂.tensorCasselmanShalika_apply_tA hy μ)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w), ← Finset.prod_erase_mul _ _ (Finset.mem_univ w)] at e
  have h0 : ∀ t : Ov v → Fin n → ℂ, ∏ u ∈ Finset.univ.erase w,
      (if Antitone (μ u) then (δnh u.1 (μ u) : ℂ) * schur (μ u) (t u) else 0) = 1 := fun t =>
    Finset.prod_eq_one fun u hu => by
      have : μ u = 0 := if_neg (Finset.ne_of_mem_erase hu)
      rw [this, if_pos (show Antitone (0 : Fin _ → ℤ) from fun _ _ _ => le_rfl), LC.schur_zero]; simp [δnh]
  rw [h0, h0, one_mul, one_mul] at e
  simp only [μ, if_pos rfl, if_pos (eM_anti n m), schur_eM hn] at e
  refine mul_left_cancel₀ ?_ e
  exact_mod_cast (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (residueCard_pos₃ _) _).ne'
theorem multiset_map_eq_of_hc_eq {α y : Fin n → ℂ} (h : ∀ m : ℕ, hc α m = hc y m) :
    Finset.univ.val.map α = Finset.univ.val.map y := by
  classical
  set R : ℝ := 1 + ∑ i, ‖α i‖ + ∑ i, ‖y i‖
  have hR : 0 < R := by positivity
  have key : ∀ x : ℂ, R < ‖x‖ → ∏ i, (x - α i) = ∏ i, (x - y i) := by
    intro x hx
    have x0 : x ≠ 0 := fun e => by rw [e, norm_zero] at hx; linarith
    have sm : ∀ (t : Fin n → ℂ), (∀ i, ‖t i‖ ≤ ∑ i, ‖t i‖) → (∑ i, ‖t i‖) < ‖x‖ → ∀ a, ‖t a * x⁻¹‖ < 1 := by
      intro t ht hx a
      rw [norm_mul, norm_inv, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact (ht a).trans_lt hx
    have bα := WhittakerFunctionals.hc_sum (t := α) (x := x⁻¹) (sm α (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (α j))
      (Finset.mem_univ i)) (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (y i)])) 0
    have by' := WhittakerFunctionals.hc_sum (t := y) (x := x⁻¹) (sm y (fun i => Finset.single_le_sum (fun j _ => norm_nonneg (y j))
      (Finset.mem_univ i)) (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (α i)])) 0
    have es : (∑' l : ℕ, x⁻¹ ^ l * hc α ((l : ℤ) - ((0 : ℕ) : ℤ))) = ∑' l : ℕ, x⁻¹ ^ l * hc y ((l : ℤ) - ((0 : ℕ) : ℤ)) :=
      tsum_congr fun l => by simp only [Nat.cast_zero, sub_zero]; rw [h l]
    have e1 := bα.2; have e2 := by'.2
    rw [es] at e1
    have S0 : (∑' l : ℕ, x⁻¹ ^ l * hc y ((l : ℤ) - ((0 : ℕ) : ℤ))) ≠ 0 := fun z => by rw [z, zero_mul] at e2; simp at e2
    have e3 : ∏ a, (1 - α a * x⁻¹) = ∏ a, (1 - y a * x⁻¹) := mul_left_cancel₀ S0 (e1.trans e2.symm)
    have f : ∀ t : Fin n → ℂ, ∏ i, (x - t i) = x ^ n * ∏ i, (1 - t i * x⁻¹) := fun t => by
      rw [show ∏ i, (x - t i) = ∏ i, (x * (1 - t i * x⁻¹)) from Finset.prod_congr rfl fun i _ => by field_simp,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [f, f, e3]
  let Q : Polynomial ℂ := ∏ i, (Polynomial.X - Polynomial.C (α i)) - ∏ i, (Polynomial.X - Polynomial.C (y i))
  have hQ : Q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot Q (Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ => ((R + 1 + k : ℝ) : ℂ)) (fun a b e => by simpa using e) fun k => ?_)
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Q, Polynomial.eval_sub, Polynomial.eval_prod,
      Polynomial.eval_X, Polynomial.eval_C]
    rw [key _ (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]; linarith [(k.cast_nonneg : (0:ℝ) ≤ k)]),
      sub_self]
  have e : ∏ i, (Polynomial.X - Polynomial.C (α i)) = ∏ i, (Polynomial.X - Polynomial.C (y i)) := sub_eq_zero.1 hQ
  have r : ∀ t : Fin n → ℂ, (∏ i, (Polynomial.X - Polynomial.C (t i))).roots = Finset.univ.val.map t := fun t => by
    rw [Finset.prod_eq_multiset_prod, show (fun i => Polynomial.X - Polynomial.C (t i)) =
      (fun a => Polynomial.X - Polynomial.C a) ∘ t from rfl, ← Multiset.map_map, Polynomial.roots_multiset_prod_X_sub_C]
  rw [← r, ← r, e]
theorem prod_eq_of_multiset_map_eq {α y : Fin n → ℂ} (h : Finset.univ.val.map α = Finset.univ.val.map y) (g : ℂ → ℂ) :
    ∏ i, g (α i) = ∏ i, g (y i) := by
  rw [Finset.prod_eq_multiset_prod, Finset.prod_eq_multiset_prod, show (fun i => g (α i)) = g ∘ α from rfl,
    show (fun i => g (y i)) = g ∘ y from rfl, ← Multiset.map_map g α, ← Multiset.map_map g y, h]
theorem exists_eq_of_multiset_map_eq₂ {α y : Fin n → ℂ} (h : Finset.univ.val.map α = Finset.univ.val.map y) (i : Fin n) : ∃ j, α j = y i := by
  have : y i ∈ Finset.univ.val.map y := Multiset.mem_map.2 ⟨i, Finset.mem_univ_val i, rfl⟩
  rw [← h] at this
  obtain ⟨j, -, e⟩ := Multiset.mem_map.1 this
  exact ⟨j, e⟩
theorem multiset_eq_of_isTensorCasselmanShalika {ψ : Psi v} {α y : Ov v → Fin n → ℂ} {W : FnL n v} (hα : IsTensorCasselmanShalika ψ α W) (hy : IsTensorCasselmanShalika ψ y W) (w : Ov v) :
    Finset.univ.val.map (α w) = Finset.univ.val.map (y w) := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · rcases Nat.lt_or_ge n 1 with h1 | h1
    · obtain rfl : n = 0 := by omega
      simp
    · obtain rfl : n = 1 := by omega
      let μ : LocalCocharacter 1 v := fun u => if u = w then fun _ => 1 else 0
      have e := (UnramifiedZetaComputation₂.tensorCasselmanShalika_apply_tA hα μ).symm.trans (UnramifiedZetaComputation₂.tensorCasselmanShalika_apply_tA hy μ)
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ w), ← Finset.prod_erase_mul _ _ (Finset.mem_univ w)] at e
      have h0 : ∀ t : Ov v → Fin 1 → ℂ, ∏ u ∈ Finset.univ.erase w,
          (if Antitone (μ u) then (δnh u.1 (μ u) : ℂ) * schur (μ u) (t u) else 0) = 1 := fun t =>
        Finset.prod_eq_one fun u hu => by
          have : μ u = 0 := if_neg (Finset.ne_of_mem_erase hu)
          rw [this, if_pos (show Antitone (0 : Fin _ → ℤ) from fun _ _ _ => le_rfl), LC.schur_zero]; simp [δnh]
      rw [h0, h0, one_mul, one_mul] at e
      simp only [μ, if_pos rfl, if_pos (show Antitone (fun _ : Fin 1 => (1:ℤ)) from antitone_const)] at e
      have d0 : (δnh w.1 (fun _ : Fin 1 => (1 : ℤ)) : ℂ) ≠ 0 := by
        exact_mod_cast (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (residueCard_pos₃ _) _).ne'
      have e' := mul_left_cancel₀ d0 e
      have sc : ∀ t : Fin 1 → ℂ, schur (fun _ : Fin 1 => (1 : ℤ)) t = t 0 := fun t => by
        have hl : lastZ (fun _ : Fin 1 => (1 : ℤ)) = 1 := by simp [lastZ, dotProduct, eA]
        rw [schur, hl, zpow_one]
        simp [WhittakerFunctionals.hc_eq, WhittakerFunctionals.completeHomogeneous_zero₂]
      rw [sc, sc] at e'
      have : α w = y w := funext fun i => by rw [Subsingleton.elim i 0]; exact e'
      rw [this]
  · exact multiset_map_eq_of_hc_eq (hc_eq_of_isTensorCasselmanShalika hα hy hn w)
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem rt_tensorOverPlaces₃ (W : ∀ w : Ov v, GL (Fin n) (Fv E w.1) → ℂ) (a : LocalSiegelLevi n v) :
    rt a (tensorOverPlaces W) = tensorOverPlaces fun w => rt (gw w a) (W w) := funext fun b => by simp [tensorOverPlaces, rt, map_mul]
theorem rightInvariant_PV {P : ∀ w : Ov v, Submodule ℂ (GL (Fin n) (Fv E w.1) → ℂ)} (h : ∀ w, IsRightInvariantSpace (P w)) : IsRightInvariantSpace (PlaceTensorSpan P) :=
  SymplecticTransfer.isRightInvariantSpace_span fun a f hf => by
    obtain ⟨X, hX, rfl⟩ := hf
    rw [rt_tensorOverPlaces₃]; exact Submodule.subset_span ⟨_, fun w => h w _ _ (hX w), rfl⟩
theorem rightInvariant_span_whittaker₂ {w : Pl E} (ρ : AutomorphicComparison.Rp (GL (Fin n) (Fv E w))) (χ : AddChar (Fv E w) Circle) :
    IsRightInvariantSpace (Submodule.span ℂ (AutomorphicRepresentationsGL.Wh ρ χ)) := SymplecticTransfer.isRightInvariantSpace_span fun a f hf => by
  obtain ⟨Λ, hΛ, y, rfl⟩ := hf
  exact Submodule.subset_span ⟨Λ, hΛ, ρ.π a y, funext fun g => by simp [rt, map_mul]⟩
theorem rightInvariant_dualS {P : Submodule ℂ (FnL n v)} (h : IsRightInvariantSpace P) : IsRightInvariantSpace (dualWhittakerSpace P) := by
  intro x f hf
  obtain ⟨W, hW, rfl⟩ := Submodule.mem_map.1 hf
  refine Submodule.mem_map.2 ⟨rt (stU x) W, h _ _ hW, funext fun a => ?_⟩
  simp [LinearMap.funLeft, rt, outerInvolution_mul, mul_assoc]
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem rightInvariant_UV (du : Bool) (v : V E) : IsRightInvariantSpace (UV ψ π du v) := by
  cases du
  · simp only [UV, Bool.false_eq_true, ↓reduceIte, id]; exact rightInvariant_PV fun w => rightInvariant_span_whittaker₂ _ _
  · simp only [UV, ↓reduceIte]; exact rightInvariant_dualS (rightInvariant_PV fun w => rightInvariant_span_whittaker₂ _ _)
theorem UV_le_whittakerModelOverPlaces₂ (p : CuspLocalWhittakerData ψ π) (du : Bool) (v : V E) : UV ψ π du v ≤ WhittakerModelOverPlaces (p.F v) (ψ.at v) du (p.Z v) := by
  have : PlaceTensorSpan (fun w : Ov v => Submodule.span ℂ (AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1))) ≤
      PlaceTensorSpan fun w => (p.F v w).FamilyWhittakerModel (ψ.at v w) (zc (p.Z v) w) :=
    Submodule.span_mono (Set.image_mono fun W hW w => Submodule.span_le.2 (p.le w.1) (hW w))
  cases du
  · simpa [UV, WhittakerModelOverPlaces] using this
  · simp only [UV, WhittakerModelOverPlaces, ↓reduceIte]; exact Submodule.map_mono this
theorem sph_sec {P : Submodule ℂ (FnL n v)} (hP : IsRightInvariantSpace P) (hI : UnitaryLift.IwasawaProperties n v) {W : FnL n v} (hW : W ∈ P)
    {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W f) : IsSec P 0 f := by
  refine ⟨fun x => ?_, hf.1.2.1, hf.1.2.2⟩
  obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 x
  rw [UnramifiedZetaComputation₂.sph_at hf a b hk]
  exact P.smul_mem _ (hP _ _ hW)
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def yS (du : Bool) (y0 : Ov v → Fin n → ℂ) (s : ℂ) : Ov v → Fin n → ℂ := fun w i =>
  (if du then (y0 (cO w) i)⁻¹ else y0 w i) * (qv w.1 : ℂ) ^ (-s)
theorem qc_ne (w : Pl E) : ((qv w : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (residueCard_pos₃ w).ne'
theorem yV_add_const_apply (𝔉 : FamilyOverPlaces n v) (χ z : ZZ 𝔉) (s : ℂ) (w i) :
    yV 𝔉 χ (fun j => z j + s) w i = yV 𝔉 χ z w i * (qv w.1 : ℂ) ^ (-s) := by
  simp only [yV, Fam.y, zc, neg_add, Complex.cpow_add _ _ (qc_ne w.1)]; ring
theorem yV_add_const_eq_yS_false (𝔉 : FamilyOverPlaces n v) (χ z : ZZ 𝔉) (s : ℂ) : yV 𝔉 χ (fun j => z j + s) = yS false (yV 𝔉 χ z) s :=
  funext fun w => funext fun i => by simp [yS, yV_add_const_apply]
theorem yD_yV_add_neg_eq_yS_true (𝔉 : FamilyOverPlaces n v) (χ z : ZZ 𝔉) (s : ℂ) : yD (yV 𝔉 χ (fun j => z j + -s)) = yS true (yV 𝔉 χ z) s := by
  funext w i
  simp only [yD, yS, yV_add_const_apply, ↓reduceIte, neg_neg, mul_inv, residueCard_conjPlaceOver, Complex.cpow_neg]
theorem rt_smul_FnL (k : LocalSiegelLevi n v) (c : ℂ) (W : FnL n v) : rt k (c • W) = c • rt k W := funext fun _ => by simp [rt]
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
structure SphericalLocalData (ψ : UnramifiedTraceCharacter E) (π : AutomorphicRepresentationsGL.Cusp E (Fin n)) (p : CuspLocalWhittakerData ψ π) (v : V E) (du : Bool)
    (fA : LocalEvenUnitary n v → FnL n v) (χ : ZZ (p.F v)) : Prop where
  sat : IsSat (p.F v) χ
  nrm : ∀ j, ‖χ j‖ = 1
  sec : IsSec (UV ψ π du v) 0 fA
  one : IsNormalizedSphericalFunction (fA 1)
  sphericalInvariant : ∀ k ∈ EvenUnitaryIntegralPoints n v, fA k = fA 1
  uniq : ∀ g : LocalEvenUnitary n v → FnL n v, IsSec (UV ψ π du v) 0 g → (∀ x, ∀ k ∈ EvenUnitaryIntegralPoints n v, g (x * k) = g x) → g = g 1 1 • fA
  hecke : ∀ w : Ov v, ∃ α, AutomorphicRepresentationsGL.HeckeM (π.loc w.1) α ∧
    Finset.univ.val.map α = Finset.univ.val.map (yV (p.F v) χ (p.Z v) w)
  zeta : ∀ s : ℂ, ∃ (W' : FnL n v) (f : LocalEvenUnitary n v → FnL n v), IsTensorCasselmanShalika (ψ.at v) (yS du (yV (p.F v) χ (p.Z v)) s) W' ∧
    IsSph W' f ∧ ∀ W : LocalOddUnitary n v → ℂ, EvenUnitaryZetaIntegral W (localHeightTwist s fA) = EvenUnitaryZetaIntegral W f
theorem exists_sphericalLocalData (p : CuspLocalWhittakerData ψ π) (hF : StFlat (ψ.at v) (p.F v)) (hC : CasselmanShalikaFamilies (ψ.at v) (p.F v))
    (hS : UnitaryLift.StSec (ψ.at v) (p.F v)) (hI : UnitaryLift.IwasawaProperties n v)
    (hhv : ∀ (a : LocalSiegelLevi n v) (b : Skew n (SemilocalCompletion v)) (k : LocalEvenUnitary n v), k ∈ EvenUnitaryIntegralPoints n v → UnitaryWhittaker.hv (UnitaryLift.mH a * UnitaryLift.nH b * k) = abA a)
    (hG : ∀ w, (π.loc w).Good ∧ AutomorphicRepresentationsGL.Generic (π.loc w) (ψ.loc w)) (ho : UnitaryLift.Odd (ψ.at v)) (hok : IsUnramifiedAdditiveDatum (ψ.at v))
    (hu : IsUnramifiedFamily (p.F v)) (hs : ∀ w : Ov v, (π.loc w.1).Sph) (du : Bool) : ∃ fA χ, SphericalLocalData ψ π p v du fA χ := by
  classical
  obtain ⟨χ, Wc, hχ, h1, hcs, hone, hsh, hu1⟩ := uniq (ψ.at v) (p.F v) hF hC ho hu
  have hk : ∀ w : Ov v, ∃ α W, AutomorphicRepresentationsGL.HeckeM (π.loc w.1) α ∧ W ∈ AutomorphicRepresentationsGL.Wh (π.loc w.1) (ψ.loc w.1) ∧
      IsCasselmanShalika (ψ.loc w.1) α W := fun w => by
    obtain ⟨α, hα⟩ := RankinSelbergTheory.hecke_ex (hG w.1).1 (hs w)
    obtain ⟨W, hW, hc⟩ := RankinSelbergTheory.sph_cs (hG w.1).1 hα (hok.cont w) (ho w).2 (hG w.1).2
    exact ⟨α, W, hα, hW, hc⟩
  choose α Wa hα hWa hcsa using hk
  have α0 : ∀ w i, α w i ≠ 0 := fun w i => RankinSelbergTheory.hecke_ne (hα w) i
  have csvA : IsTensorCasselmanShalika (ψ.at v) α (tensorOverPlaces Wa) := ⟨Wa, hcsa, rfl⟩
  have C1 := (hC ho).1
  obtain ⟨a1, -, a3, -⟩ := C1 α (tensorOverPlaces Wa) α0 csvA
  have memU : tensorOverPlaces Wa ∈ UV ψ π false v := by
    simp only [UV, Bool.false_eq_true, ↓reduceIte, id]
    exact Submodule.subset_span ⟨Wa, fun w => Submodule.subset_span (hWa w), rfl⟩
  set Z := p.Z v
  have eW : tensorOverPlaces Wa = Wc Z := by
    have := hu1 Z (tensorOverPlaces Wa) (UV_le_whittakerModelOverPlaces₂ p false v memU) a3
    rw [this, a1, one_smul]
  have ms : ∀ w, Finset.univ.val.map (α w) = Finset.univ.val.map (yV (p.F v) χ Z w) :=
    multiset_eq_of_isTensorCasselmanShalika csvA (by rw [eW]; exact hcs Z)
  have memW : Wc Z ∈ UV ψ π false v := eW ▸ memU
  obtain ⟨Λ, hΛ⟩ := hF.1
  have SA := hS Λ (fun du => hF.2 Λ hΛ du) du
  have y0 := yV_ne_zero h1 (𝔉 := p.F v)
  obtain ⟨b1, -, b3, b4, -⟩ := C1 _ (Wc Z) (y0 Z) (hcs Z)
  obtain ⟨W0, hW0, memW0, K0, one0, uq⟩ : ∃ W0 : FnL n v, (W0 = if du then dualWhittakerFunction₂ (Wc Z) else Wc Z) ∧
      W0 ∈ UV ψ π du v ∧ (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W0 = W0) ∧
      W0 1 = 1 ∧ ∀ W ∈ WhittakerModelOverPlaces (p.F v) (ψ.at v) du Z, (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W = W) → W = W 1 • W0 := by
    cases du
    · exact ⟨Wc Z, rfl, memW, b3, b1, hu1 Z⟩
    · have yd : ∀ w i, yD (yV (p.F v) χ Z) w i ≠ 0 := fun w i => inv_ne_zero (y0 Z _ i)
      obtain ⟨d1, -, d3, -⟩ := C1 _ _ yd b4
      refine ⟨dualWhittakerFunction₂ (Wc Z), rfl, ?_, d3, d1, ?_⟩
      · simp only [UV, ↓reduceIte]; exact Submodule.mem_map.2 ⟨Wc Z, memW, rfl⟩
      · simp only [WhittakerModelOverPlaces, ↓reduceIte]
        exact uniq_dual (P := PlaceTensorSpan fun w => (p.F v w).FamilyWhittakerModel (ψ.at v w) (zc Z w)) (hu1 Z)
  obtain ⟨fA, hfA, -⟩ := SA.sph W0 K0
  have fA1 : fA 1 = W0 := hfA.2 1 (one_mem _)
  refine ⟨fA, χ, hχ, h1, sph_sec (rightInvariant_UV du v) hI memW0 hfA, ⟨by rw [fA1, one0], fun k hk => by rw [fA1, K0 k hk]⟩,
    fun k hk => by rw [hfA.2 k hk, fA1], fun g hg hK => ?_, fun w => ⟨α w, hα w, ms w⟩, fun s => ?_⟩
  ·
    have e1 := uq (g 1) (UV_le_whittakerModelOverPlaces₂ p du v (hg.1 1)) (sec_maximalCompactInvariant hg hK)
    have sg : IsSph (g 1) g := ⟨⟨fun _ => trivial, hg.2.1, hg.2.2⟩, fun k hk => by simpa using hK 1 k hk⟩
    have sf : IsSph (g 1) (g 1 1 • fA) := by
      have := isSph_smul (g 1 1) hfA; rwa [← e1] at this
    have Kg : ∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k (g 1) = g 1 := sec_maximalCompactInvariant hg hK
    exact (SA.sph (g 1) Kg).unique sg sf
  ·
    obtain ⟨W', csW', KW', eW'⟩ : ∃ W' : FnL n v, IsTensorCasselmanShalika (ψ.at v) (yS du (yV (p.F v) χ Z) s) W' ∧
        (∀ k ∈ SemilocalIntegralGL (Fin n) v, rt k W' = W') ∧ ∀ a, W' a = (abA a : ℂ) ^ s * W0 a := by
      cases du
      · have hcs' := hcs (fun j => Z j + s)
        obtain ⟨-, -, e3, -⟩ := C1 _ _ (y0 _) hcs'
        simp only [Bool.false_eq_true, ↓reduceIte] at hW0
        subst hW0
        exact ⟨Wc (fun j => Z j + s), by rw [← yV_add_const_eq_yS_false]; exact hcs', e3, fun a => hsh Z s a⟩
      · have hcs' := hcs (fun j => Z j + -s)
        obtain ⟨-, -, -, e4, -⟩ := C1 _ _ (y0 _) hcs'
        have yd : ∀ w i, yD (yV (p.F v) χ (fun j => Z j + -s)) w i ≠ 0 := fun w i => inv_ne_zero (y0 _ _ i)
        obtain ⟨-, -, f3, -⟩ := C1 _ _ yd e4
        simp only [↓reduceIte] at hW0
        subst hW0
        refine ⟨dualWhittakerFunction₂ (Wc (fun j => Z j + -s)), by rw [← yD_yV_add_neg_eq_yS_true]; exact e4, f3, fun a => ?_⟩
        simp only [dualWhittakerFunction₂, hsh, absDet_signDiagonal_mul_outerInvolution]
        have hp : ((abA a : ℝ) : ℂ).arg ≠ Real.pi := by
          rw [Complex.arg_ofReal_of_nonneg (absDet_pos₃ a).le]; exact Real.pi_pos.ne
        rw [Complex.ofReal_inv, Complex.inv_cpow _ _ hp, Complex.cpow_neg, inv_inv]
    obtain ⟨f, hf, -⟩ := SA.sph W' KW'
    refine ⟨W', f, csW', hf, fun W => ?_⟩
    simp only [EvenUnitaryZetaIntegral]
    congr 1; funext h
    obtain ⟨a, b, k, hk, rfl⟩ := hI.2.1 h
    simp only [localHeightTwist, Pi.smul_apply, smul_eq_mul, hhv a b k hk, UnramifiedZetaComputation₂.sph_at hfA a b hk, UnramifiedZetaComputation₂.sph_at hf a b hk, rt, one_mul,
      eW']
    ring
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def InverseLocalLFactor (𝔉 : FamilyOverPlaces n v) (ℓ : LTv n v) (Z : ZZ 𝔉) (du : Bool) (s : ℂ) : ℂ :=
  if du then UnitaryLift.iLd 𝔉 ℓ (fun j => s + 1 / 2 - Z j) else UnitaryLift.iL 𝔉 ℓ (fun j => s + 1 / 2 + Z j)
theorem prod_blk {w : Pl E} {𝔣 : Fam n w} (h : 𝔣.Unr) (g : Fin 𝔣.β.r → ℂ) : ∏ i : Fin n, g (𝔣.β.blk i) = ∏ r, g r :=
  Fintype.prod_bijective _ ⟨h.1, 𝔣.β.surj⟩ _ _ fun _ => rfl
theorem iL_eq_prod_of_unramified {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {t χ} (hu : IsUnramifiedFamily 𝔉) (hχ : IsSat 𝔉 χ) (hℓ : IsUnramifiedLocalFactor ℓ t) (z : ZZ 𝔉) :
    UnitaryLift.iL 𝔉 ℓ z = ∏ w, ∏ i : Fin n, ∏ a, (1 - t w a * χ ⟨w, (𝔉 w).β.blk i⟩ * (qv w.1 : ℂ) ^ (-z ⟨w, (𝔉 w).β.blk i⟩)) := by
  simp only [UnitaryLift.iL, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [prod_blk (hu w) (fun r => ∏ a, (1 - t w a * χ ⟨w, r⟩ * (qv w.1 : ℂ) ^ (-z ⟨w, r⟩)))]
  exact Finset.prod_congr rfl fun r _ => ((hℓ 𝔉 χ hu hχ ⟨w, r⟩).2.2 _).1
theorem iLd_unr {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {t χ} (hu : IsUnramifiedFamily 𝔉) (hχ : IsSat 𝔉 χ) (hℓ : IsUnramifiedLocalFactor ℓ t) (z : ZZ 𝔉) :
    UnitaryLift.iLd 𝔉 ℓ z = ∏ w, ∏ i : Fin n, ∏ a,
      (1 - (t w a)⁻¹ * (χ ⟨w, (𝔉 w).β.blk i⟩)⁻¹ * (qv w.1 : ℂ) ^ (-z ⟨w, (𝔉 w).β.blk i⟩)) := by
  simp only [UnitaryLift.iLd, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [prod_blk (hu w) (fun r => ∏ a, (1 - (t w a)⁻¹ * (χ ⟨w, r⟩)⁻¹ * (qv w.1 : ℂ) ^ (-z ⟨w, r⟩)))]
  exact Finset.prod_congr rfl fun r _ => ((hℓ 𝔉 χ hu hχ ⟨w, r⟩).2.2 _).2
theorem cO_cO (w : Ov v) : cO (cO w) = w := Subtype.ext (AutomorphyLiftingStatement.cPl_cPl w.1)
theorem uEig_sym (z : Fin n → ℂˣ) (x : ℂ) : ∏ a, (1 - uEig z a * x) = ∏ a, (1 - (uEig z a)⁻¹ * x) := by
  have e : ∀ g : ℂ → ℂ, ∏ a, g (uEig z a) = (∏ i, g (z i)) * (∏ i, g ((z i)⁻¹ : ℂˣ)) * g 1 := fun g => by
    rw [Fintype.prod_equiv (ixE n).symm (fun a => g (uEig z a)) (fun b => g (Sum.elim (symplecticEigenvalues z) (fun _ => 1) b))
      (fun a => rfl)]
    simp only [Fintype.prod_sum_type, symplecticEigenvalues, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, Finset.prod_singleton]
  rw [e (fun c => 1 - c * x), e (fun c => 1 - c⁻¹ * x)]
  simp only [Units.val_inv_eq_inv_val, inv_inv, inv_one]; ring
theorem satake_conj_place_eq_inv {t : Ov v → Fin (2 * n + 1) → ℂ} {W : LocalOddUnitary n v → ℂ} (h : UnitaryCasselmanShalikaFormula t W) (w : Ov v) (x : ℂ) :
    ∏ a, (1 - t (cO w) a * x) = ∏ a, (1 - (t w a)⁻¹ * x) := by
  unfold UnitaryCasselmanShalikaFormula at h
  split_ifs at h with hs
  · exact Finset.prod_congr rfl fun a _ => by rw [(h.1 w a).2]
  · obtain ⟨z, hz, -⟩ := h
    rw [hz, hz]; exact uEig_sym z x
theorem yS_ne_zero {y0 : Ov v → Fin n → ℂ} (h : ∀ w i, y0 w i ≠ 0) (du : Bool) (s : ℂ) (w i) : yS du y0 s w i ≠ 0 := by
  refine mul_ne_zero ?_ (by rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl (qc_ne _))
  cases du <;> simp [h]
theorem prod_eq_inverseLocalLFactor_false {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {t χ} (hu : IsUnramifiedFamily 𝔉) (hχ : IsSat 𝔉 χ) (hℓ : IsUnramifiedLocalFactor ℓ t)
    (Z : ZZ 𝔉) (s : ℂ) : ∏ w, ∏ a, ∏ i, (1 - t w a * yS false (yV 𝔉 χ Z) s w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)) =
      InverseLocalLFactor 𝔉 ℓ Z false s := by
  simp only [InverseLocalLFactor, Bool.false_eq_true, ↓reduceIte, iL_eq_prod_of_unramified hu hχ hℓ]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun a _ => ?_
  simp only [yS, yV, Fam.y, zc, Bool.false_eq_true, ↓reduceIte]
  have h := qc_ne w.1
  rw [show -(s + 1 / 2 + Z ⟨w, (𝔉 w).β.blk i⟩) = -Z ⟨w, (𝔉 w).β.blk i⟩ + -s + (-1 / 2) by ring,
    Complex.cpow_add _ _ h, Complex.cpow_add _ _ h]
  ring
theorem prod_eq_inverseLocalLFactor_true {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {t χ} (hu : IsUnramifiedFamily 𝔉) (hχ : IsSat 𝔉 χ) (hℓ : IsUnramifiedLocalFactor ℓ t)
    {W : LocalOddUnitary n v → ℂ} (hW : UnitaryCasselmanShalikaFormula t W) (Z : ZZ 𝔉) (s : ℂ) :
    ∏ w, ∏ a, ∏ i, (1 - t w a * yS true (yV 𝔉 χ Z) s w i * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ)) = InverseLocalLFactor 𝔉 ℓ Z true s := by
  simp only [InverseLocalLFactor, ↓reduceIte, iLd_unr hu hχ hℓ]
  rw [← Fintype.prod_equiv (Function.Involutive.toPerm cO cO_cO) (fun w => ∏ a, ∏ i,
    (1 - t (cO w) a * yS true (yV 𝔉 χ Z) s (cO w) i * (qv (cO w).1 : ℂ) ^ (-1 / 2 : ℂ))) _ (fun w => rfl)]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  have X := satake_conj_place_eq_inv hW w ((yV 𝔉 χ Z w i)⁻¹ * (qv w.1 : ℂ) ^ (-s) * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ))
  simp only [yS, ↓reduceIte, cO_cO, residueCard_conjPlaceOver]
  rw [show (∏ a, (1 - t (cO w) a * ((yV 𝔉 χ Z w i)⁻¹ * (qv w.1 : ℂ) ^ (-s)) * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ))) =
    ∏ a, (1 - t (cO w) a * ((yV 𝔉 χ Z w i)⁻¹ * (qv w.1 : ℂ) ^ (-s) * (qv w.1 : ℂ) ^ (-1 / 2 : ℂ))) from
    Finset.prod_congr rfl fun a _ => by ring, X]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp only [yV, Fam.y, zc]
  have h := qc_ne w.1
  rw [show -(s + 1 / 2 - Z ⟨w, (𝔉 w).β.blk i⟩) = Z ⟨w, (𝔉 w).β.blk i⟩ + -s + (-1 / 2) by ring,
    Complex.cpow_add _ _ h, Complex.cpow_add _ _ h, mul_inv, Complex.cpow_neg (qv w.1 : ℂ) (Z _), inv_inv]
  ring
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem zeta_unr (hT : UnramifiedZetaComputation n (ψ.at v)) (ho : UnitaryLift.Odd (ψ.at v)) {p : CuspLocalWhittakerData ψ π} {du fA χ} (D : SphericalLocalData ψ π p v du fA χ)
    (hu : IsUnramifiedFamily (p.F v)) {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) (hW' : IsUnitaryWhittakerFunction (ψ.at v) W) {t} (ht : UnitaryCasselmanShalikaFormula t W) {ℓ : LTv n v}
    (hℓ : IsUnramifiedLocalFactor ℓ t) {s : ℂ} (hb : ∀ w a i, ‖t w a * yS du (yV (p.F v) χ (p.Z v)) s w i‖ < qv w.1 ^ (1 / 2 : ℝ)) :
    EvenUnitaryZetaIntegral W (localHeightTwist s fA) * InverseLocalLFactor (p.F v) ℓ (p.Z v) du s = invAsaiLValueAtOne (yS du (yV (p.F v) χ (p.Z v)) s) := by
  obtain ⟨W', f, h1, h2, h3⟩ := D.zeta s
  have := (hT ho W t _ W' f hW hW' ht h1 (yS_ne_zero (yV_ne_zero D.nrm _) du s) h2 hb).2
  rw [h3]
  cases du
  · rwa [← prod_eq_inverseLocalLFactor_false hu D.sat hℓ]
  · rwa [← prod_eq_inverseLocalLFactor_true hu D.sat hℓ ht]
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
theorem near_prod {ι : Type} [Fintype ι] (x : ι → ℂ) {ε : ℝ} (h : ∀ i, ‖x i‖ ≤ ε) (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    ∏ i, (1 - x i) ≠ 0 ∧ ‖∏ i, (1 - x i) - 1‖ ≤ 2 ^ Fintype.card ι * ε := by
  have := prod_near' Finset.univ (fun i => -x i) (ε := ε) (fun i _ => by simpa using h i) h0 h1
  simpa [sub_eq_add_neg, Finset.card_univ] using this
theorem eps_le (v : V E) : residueCardAbove v ^ (-2 : ℝ) ≤ 1 / 4 := by
  have h2 : (2 : ℝ) ≤ residueCardAbove v := two_le_residueCard₃ _
  rw [Real.rpow_neg (by linarith), Real.rpow_two]
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
theorem eps_pos (v : V E) : 0 < residueCardAbove v ^ (-2 : ℝ) := Real.rpow_pos_of_pos (placeResidueCard_pos v) _
theorem norm_residueCard_cpow₅ (w : Pl E) (s : ℂ) : ‖(qv w : ℂ) ^ s‖ = qv w ^ s.re := Complex.norm_cpow_eq_rpow_re_of_pos (residueCard_pos₃ w) s
theorem mul_near {A B : ℂ} {a b : ℝ} (hA : ‖A - 1‖ ≤ a) (hB : ‖B - 1‖ ≤ b) : ‖A * B - 1‖ ≤ a * (1 + b) + b := by
  have hb : ‖B‖ ≤ 1 + b := by
    calc ‖B‖ = ‖(B - 1) + 1‖ := by ring_nf
      _ ≤ ‖B - 1‖ + 1 := by simpa using norm_add_le (B - 1) 1
      _ ≤ 1 + b := by linarith
  calc ‖A * B - 1‖ = ‖(A - 1) * B + (B - 1)‖ := by ring_nf
    _ ≤ ‖A - 1‖ * ‖B‖ + ‖B - 1‖ := by rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ a * (1 + b) + b := by gcongr; exact (norm_nonneg _).trans hA
theorem iAs_near {y : Ov v → Fin n → ℂ} (h : ∀ w i, ‖y w i‖ ≤ residueCardAbove v ^ (-2 : ℝ)) :
    invAsaiLValueAtOne y ≠ 0 ∧ ‖invAsaiLValueAtOne y - 1‖ ≤ 3 * 2 ^ (n * n + n) * residueCardAbove v ^ (-2 : ℝ) := by
  classical
  set ε := residueCardAbove v ^ (-2 : ℝ)
  have e0 := (eps_pos v).le
  have e1 := eps_le v
  have q1 : 1 ≤ residueCardAbove v := (one_lt_placeResidueCard v).le
  have hyy : ∀ w w' i j, ‖y w i * y w' j / residueCardAbove v‖ ≤ ε := fun w w' i j => by
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (placeResidueCard_pos v)]
    rw [div_le_iff₀ (placeResidueCard_pos v)]
    calc ‖y w i‖ * ‖y w' j‖ ≤ ε * ε := mul_le_mul (h w i) (h w' j) (norm_nonneg _) e0
      _ ≤ ε * residueCardAbove v := mul_le_mul_of_nonneg_left (by linarith) e0
  have p2 : (2 : ℝ) ^ (n * n) ≤ 2 ^ (n * n + n) := pow_le_pow_right₀ (by norm_num) (by omega)
  unfold invAsaiLValueAtOne
  split_ifs with hs
  · rw [← Fintype.prod_prod_type' (f := fun i j => 1 - y (chosenPlaceAbove₂ v) i * y (cO (chosenPlaceAbove₂ v)) j / residueCardAbove v)]
    obtain ⟨a, b⟩ := near_prod (fun p : Fin n × Fin n => y (chosenPlaceAbove₂ v) p.1 * y (cO (chosenPlaceAbove₂ v)) p.2 / residueCardAbove v)
      (fun p => hyy _ _ _ _) e0 (by linarith)
    refine ⟨a, b.trans ?_⟩
    simp only [Fintype.card_prod, Fintype.card_fin]
    calc (2 : ℝ) ^ (n * n) * ε ≤ 2 ^ (n * n + n) * ε := mul_le_mul_of_nonneg_right p2 e0
      _ ≤ 3 * 2 ^ (n * n + n) * ε := by
        have : 0 ≤ (2 : ℝ) ^ (n * n + n) * ε := by positivity
        linarith
  · have hA := near_prod (fun i => y (chosenPlaceAbove₂ v) i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) (ε := ε) (fun i => by
      rw [norm_mul, show ((residueCardAbove v : ℝ) : ℂ) = ((qv (chosenPlaceAbove₂ v).1 : ℝ) : ℂ) from rfl, norm_residueCard_cpow₅]
      have : qv (chosenPlaceAbove₂ v).1 ^ ((-1 / 2 : ℂ)).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (one_lt_residueCard₇ _).le (by norm_num)
      calc _ ≤ ε * 1 := mul_le_mul (h _ i) this (by positivity) e0
        _ = ε := mul_one _) e0 (by linarith)
    rw [Finset.prod_sigma']
    obtain ⟨b0, b1⟩ := prod_near' (Finset.univ.sigma fun i : Fin n => Finset.Ioi i)
      (fun p => -(y (chosenPlaceAbove₂ v) p.1 * y (chosenPlaceAbove₂ v) p.2 / residueCardAbove v)) (ε := ε) (fun p _ => by rw [norm_neg]; exact hyy _ _ _ _) e0
      (by linarith)
    have hc : (Finset.univ.sigma fun i : Fin n => Finset.Ioi i).card ≤ n * n := by
      rw [Finset.card_sigma]
      calc ∑ i : Fin n, (Finset.Ioi i).card ≤ ∑ _i : Fin n, n := Finset.sum_le_sum fun i _ => by
            simpa using Finset.card_le_univ (Finset.Ioi i)
        _ = n * n := by simp
    have p3 : (2 : ℝ) ^ (Finset.univ.sigma fun i : Fin n => Finset.Ioi i).card ≤ 2 ^ (n * n) :=
      pow_le_pow_right₀ (by norm_num) hc
    simp only [sub_eq_add_neg] at hA
    refine ⟨mul_ne_zero (by simpa [sub_eq_add_neg] using hA.1) b0, ?_⟩
    have hB : ‖∏ p ∈ Finset.univ.sigma fun i : Fin n => Finset.Ioi i, (1 + -(y (chosenPlaceAbove₂ v) p.1 * y (chosenPlaceAbove₂ v) p.2 / residueCardAbove v)) - 1‖ ≤
        2 ^ (n * n) * ε := b1.trans (by gcongr)
    have hA' : ‖∏ i, (1 - y (chosenPlaceAbove₂ v) i * (residueCardAbove v : ℂ) ^ (-1 / 2 : ℂ)) - 1‖ ≤ 2 ^ n * ε := by
      simpa [Fintype.card_fin, sub_eq_add_neg] using hA.2
    have := mul_near hA' hB
    simp only [sub_eq_add_neg] at this ⊢
    refine this.trans ?_
    have q0 : (1 : ℝ) ≤ 2 ^ (n * n) := one_le_pow₀ (by norm_num)
    have q0' : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have A0 : 1 + (2 : ℝ) ^ (n * n) * ε ≤ 2 * 2 ^ (n * n) := by nlinarith
    have A1 : (2 : ℝ) ^ n * ε * (1 + 2 ^ (n * n) * ε) ≤ 2 ^ n * ε * (2 * 2 ^ (n * n)) :=
      mul_le_mul_of_nonneg_left A0 (by positivity)
    have A2 : (2 : ℝ) ^ (n * n) * ε ≤ 2 ^ (n * n + n) * ε :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) e0
    have p4 : (2 : ℝ) ^ (n * n + n) = 2 ^ (n * n) * 2 ^ n := pow_add _ _ _
    have A3 : (2 : ℝ) ^ n * ε * (2 * 2 ^ (n * n)) = 2 * (2 ^ (n * n + n) * ε) := by rw [p4]; ring
    linarith
theorem t_bd {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {t : Ov v → Fin (2 * n + 1) → ℂ} {χ : ZZ 𝔉} (hn : 1 ≤ n) (hu : IsUnramifiedFamily 𝔉)
    (hχ : IsSat 𝔉 χ) (h1 : ∀ j, ‖χ j‖ = 1) (hℓ : IsUnramifiedLocalFactor ℓ t)
    (hb : ∀ j : FamilyBlockIndex 𝔉, ∀ Q ∈ ({(lf 𝔉 ℓ j).P, (lf 𝔉 ℓ j).Pd} : Set (Polynomial ℂ)), ∀ x, Q.eval x = 0 →
      qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖) (w : Ov v) (a : Fin (2 * n + 1)) :
    ‖t w a‖ ≤ qv w.1 ^ (1 / 2 : ℝ) ∧ ‖(t w a)⁻¹‖ ≤ qv w.1 ^ (1 / 2 : ℝ) := by
  set j : FamilyBlockIndex 𝔉 := ⟨w, (𝔉 w).β.blk ⟨0, hn⟩⟩
  obtain ⟨-, -, hP⟩ := hℓ 𝔉 χ hu hχ j
  have q0 := residueCard_pos₃ w.1
  have hq : qv w.1 ^ (1 / 2 : ℝ) = (qv w.1 ^ (-1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg q0.le]; norm_num
  have qp : 0 < qv w.1 ^ (-1 / 2 : ℝ) := Real.rpow_pos_of_pos q0 _
  by_cases ht : t w a = 0
  · simp only [ht, norm_zero, _root_.inv_zero]; exact ⟨by positivity, by positivity⟩
  have hχj : χ j ≠ 0 := fun e => by have := h1 j; rw [e, norm_zero] at this; exact zero_ne_one this
  have tp : 0 < ‖t w a‖ := norm_pos_iff.2 ht
  constructor
  · have r := hb j _ (Set.mem_insert _ _) (t w a * χ j)⁻¹ (by
      rw [(hP _).1]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by rw [mul_inv_cancel₀ (mul_ne_zero ht hχj), sub_self]))
    rw [norm_inv, norm_mul, h1, mul_one] at r
    rw [hq]; exact (le_inv_comm₀ qp tp).1 r
  · have r := hb j _ (Set.mem_insert_of_mem _ rfl) (t w a * χ j) (by
      rw [(hP _).2]
      exact Finset.prod_eq_zero (Finset.mem_univ a) (by
        rw [show (t w a)⁻¹ * (χ j)⁻¹ * (t w a * χ j) = 1 by field_simp, sub_self]))
    rw [norm_mul, h1, mul_one] at r
    rw [hq, norm_inv]; exact inv_anti₀ qp r
variable {ψ : UnramifiedTraceCharacter E} {π : AutomorphicRepresentationsGL.Cusp E (Fin n)}
theorem y0_bd {p : CuspLocalWhittakerData ψ π} {du fA χ} (D : SphericalLocalData ψ π p v du fA χ) {C : ℝ}
    (hC : ∀ (w : Pl E) α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α → ∀ i, ‖α i‖ ≤ qv w ^ C ∧ ‖(α i)⁻¹‖ ≤ qv w ^ C)
    (w : Ov v) (i : Fin n) :
    ‖yV (p.F v) χ (p.Z v) w i‖ ≤ residueCardAbove v ^ C ∧ ‖(yV (p.F v) χ (p.Z v) w i)⁻¹‖ ≤ residueCardAbove v ^ C := by
  obtain ⟨α, hα, hm⟩ := D.hecke w
  obtain ⟨j, hj⟩ := exists_eq_of_multiset_map_eq₂ hm i
  rw [← hj, ← qv_placeOver_eq_qE w]; exact hC _ _ hα j
theorem norm_yS_le {y0 : Ov v → Fin n → ℂ} {C : ℝ} (h : ∀ w i, ‖y0 w i‖ ≤ residueCardAbove v ^ C ∧ ‖(y0 w i)⁻¹‖ ≤ residueCardAbove v ^ C)
    (du : Bool) (s : ℂ) (w i) : ‖yS du y0 s w i‖ ≤ residueCardAbove v ^ (C - s.re) := by
  have e : ‖(qv w.1 : ℂ) ^ (-s)‖ = residueCardAbove v ^ (-s.re) := by rw [norm_residueCard_cpow₅, qv_placeOver_eq_qE, Complex.neg_re]
  rw [Real.rpow_sub (placeResidueCard_pos v), div_eq_mul_inv, ← Real.rpow_neg (placeResidueCard_pos v).le]
  cases du
  · simp only [yS, Bool.false_eq_true, ↓reduceIte, norm_mul, e]
    exact mul_le_mul_of_nonneg_right (h w i).1 (Real.rpow_pos_of_pos (placeResidueCard_pos v) _).le
  · simp only [yS, ↓reduceIte, norm_mul, e]
    exact mul_le_mul_of_nonneg_right (h (cO w) i).2 (Real.rpow_pos_of_pos (placeResidueCard_pos v) _).le
theorem inverseLocalLFactor_near {𝔉 : FamilyOverPlaces n v} {ℓ : LTv n v} {t χ} (hu : IsUnramifiedFamily 𝔉) (hχ : IsSat 𝔉 χ) (hℓ : IsUnramifiedLocalFactor ℓ t)
    {W : LocalOddUnitary n v → ℂ} (hW : UnitaryCasselmanShalikaFormula t W) (ht : ∀ w a, ‖t w a‖ ≤ qv w.1 ^ (1 / 2 : ℝ)) (Z : ZZ 𝔉) (du : Bool) (s : ℂ)
    (hy : ∀ w i, ‖yS du (yV 𝔉 χ Z) s w i‖ ≤ residueCardAbove v ^ (-2 : ℝ)) :
    InverseLocalLFactor 𝔉 ℓ Z du s ≠ 0 ∧ ‖InverseLocalLFactor 𝔉 ℓ Z du s - 1‖ ≤ 2 ^ (2 * ((2 * n + 1) * n)) * residueCardAbove v ^ (-2 : ℝ) := by
  have e : InverseLocalLFactor 𝔉 ℓ Z du s = ∏ p : Ov v × (Fin (2 * n + 1) × Fin n),
      (1 - t p.1 p.2.1 * yS du (yV 𝔉 χ Z) s p.1 p.2.2 * (qv p.1.1 : ℂ) ^ (-1 / 2 : ℂ)) := by
    rw [Fintype.prod_prod_type]
    simp only [Fintype.prod_prod_type]
    cases du
    · exact (prod_eq_inverseLocalLFactor_false hu hχ hℓ Z s).symm
    · exact (prod_eq_inverseLocalLFactor_true hu hχ hℓ hW Z s).symm
  rw [e]
  have bd : ∀ p : Ov v × (Fin (2 * n + 1) × Fin n),
      ‖t p.1 p.2.1 * yS du (yV 𝔉 χ Z) s p.1 p.2.2 * (qv p.1.1 : ℂ) ^ (-1 / 2 : ℂ)‖ ≤ residueCardAbove v ^ (-2 : ℝ) := fun p => by
    rw [norm_mul, norm_mul, norm_residueCard_cpow₅]
    have hre : ((-1 / 2 : ℂ)).re = -1 / 2 := by norm_num
    rw [hre]
    have q0 := residueCard_pos₃ p.1.1
    calc _ ≤ qv p.1.1 ^ (1 / 2 : ℝ) * residueCardAbove v ^ (-2 : ℝ) * qv p.1.1 ^ (-1 / 2 : ℝ) := by
          gcongr
          · exact ht _ _
          · exact hy _ _
      _ = residueCardAbove v ^ (-2 : ℝ) := by
          rw [mul_comm (qv p.1.1 ^ (1 / 2 : ℝ)), mul_assoc, ← Real.rpow_add q0]; norm_num
  obtain ⟨a, b⟩ := near_prod _ bd (eps_pos v).le (by linarith [eps_le v])
  refine ⟨a, b.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (eps_pos v).le)⟩
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (card_Ov_le_two v)
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}
def IsLocalHeightEquivariant (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) : Prop :=
  ∀ (v : V E) (a : LocalSiegelLevi n v) b g, UnitaryWhittaker.hv (UnitaryLift.mH a * UnitaryLift.nH b * g) = abA a * UnitaryWhittaker.hv g ∧ 0 < UnitaryWhittaker.hv g ∧
    ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, UnitaryWhittaker.hv (g * k) = UnitaryWhittaker.hv g ∧ UnitaryWhittaker.hv k = 1
def LocalZetaIntegrand (W : LocalOddUnitary n v → ℂ) (s : ℂ) (f : LocalEvenUnitary n v → FnL n v) (h : LocalEvenUnitary n v) : ℂ := W (emb h) * ((UnitaryWhittaker.hv h : ℂ) ^ s * f h 1)
theorem intQ_Fv_eq_ZH (W : LocalOddUnitary n v → ℂ) (s : ℂ) (f : LocalEvenUnitary n v → FnL n v) :
    doubleCosetIntegral (EvenUnitaryBorelRadical n _) (UnitaryLift.EvenUnitaryIntegralPoints n v) (LocalZetaIntegrand W s f) = EvenUnitaryZetaIntegral W (localHeightTwist s f) := rfl
theorem continuous_localHeight_cpow (hh : IsLocalHeightEquivariant E n) (s : ℂ) : Continuous fun h : LocalEvenUnitary n v => (UnitaryWhittaker.hv h : ℂ) ^ s := by
  refine (FSmooth.isLocallyConstant (smooth_iff_exists_open_subgroup.2 ⟨UnitaryLift.EvenUnitaryIntegralPoints n v, isOpen_evenIntegralSubgroup, fun j hj => funext fun h => ?_⟩)).continuous
  simp only [rt, ((hh v 1 0 h).2.2 j hj).1]
theorem continuous_Fv (hh : IsLocalHeightEquivariant E n) {W : LocalOddUnitary n v → ℂ} (hW : FSmooth W) {P : Submodule ℂ (FnL n v)} {f : LocalEvenUnitary n v → FnL n v}
    (hf : IsSec P 0 f) (s : ℂ) : Continuous (LocalZetaIntegrand W s f) := by
  have c1 : Continuous W := hW.isLocallyConstant.continuous
  have c2 : Continuous fun h : LocalEvenUnitary n v => f h 1 :=
    ((FSmooth.isLocallyConstant hf.2.2).comp (fun g : FnL n v => g 1)).continuous
  exact (c1.comp UnitaryLift.emb_cont).mul ((continuous_localHeight_cpow hh s).mul c2)
theorem hv_mul_left_of_mem_NH (hh : IsLocalHeightEquivariant E n) {u : LocalEvenUnitary n v} (hu : u ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v)) (g : LocalEvenUnitary n v) : UnitaryWhittaker.hv (u * g) = UnitaryWhittaker.hv g := by
  obtain ⟨a, b, ha, rfl⟩ := UnramifiedZetaComputation₂.evenUnipotent_eq_levi_mul_skew hu
  rw [(hh v a b g).1, absDet_eq_one_of_unitriangular ha, one_mul]
theorem Fv_mul_left_of_mem_NH (hh : IsLocalHeightEquivariant E n) {ψ : Psi v} {W : LocalOddUnitary n v → ℂ} (hW : IsUnitaryWhittakerFunction ψ W) {P : Submodule ℂ (FnL n v)}
    {f : LocalEvenUnitary n v → FnL n v} (hf : IsSec P 0 f) (hw : ∀ h, WhL ψ (f h)) (s : ℂ) :
    ∀ u ∈ EvenUnitaryBorelRadical n (SemilocalCompletion v), ∀ g, LocalZetaIntegrand W s f (u * g) = LocalZetaIntegrand W s f g := by
  intro u hu g
  have := UnramifiedZetaComputation₂.Fz_inv hW hf hw u hu g
  simp only [UnramifiedZetaComputation₂.UnitaryZetaIntegrand] at this
  simp only [LocalZetaIntegrand, hv_mul_left_of_mem_NH hh hu g]
  linear_combination ((UnitaryWhittaker.hv g : ℂ) ^ s) * this
theorem apply_mul_right_of_isSph_of_mem_KH {W' : FnL n v} {f : LocalEvenUnitary n v → FnL n v} (hI : UnitaryLift.IwasawaProperties n v) (hf : IsSph W' f) (h : LocalEvenUnitary n v)
    {k : LocalEvenUnitary n v} (hk : k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v) : f (h * k) = f h := by
  obtain ⟨a, b, k', hk', rfl⟩ := hI.2.1 h
  rw [mul_assoc, UnramifiedZetaComputation₂.sph_at hf a b (mul_mem hk' hk), UnramifiedZetaComputation₂.sph_at hf a b hk']
theorem Fv_one_and_KH_invariant_of_isSph (hh : IsLocalHeightEquivariant E n) (hI : UnitaryLift.IwasawaProperties n v) {W : LocalOddUnitary n v → ℂ} (hW : IsNormalizedSphericalOddUnitary W) {W' : FnL n v}
    {f : LocalEvenUnitary n v → FnL n v} (hf : IsSph W' f) (h1 : W' 1 = 1) (s : ℂ) :
    LocalZetaIntegrand W s f 1 = 1 ∧ ∀ k ∈ UnitaryLift.EvenUnitaryIntegralPoints n v, rt k (LocalZetaIntegrand W s f) = LocalZetaIntegrand W s f := by
  refine ⟨?_, fun k hk => funext fun h => ?_⟩
  · have e1 : W (emb (1 : LocalEvenUnitary n v)) = 1 := by rw [map_one]; exact hW.1
    simp only [LocalZetaIntegrand, e1, ((hh v 1 0 1).2.2 1 (one_mem _)).2, Complex.ofReal_one, Complex.one_cpow,
      hf.2 1 (one_mem _), h1, one_mul]
  · have e1 : W (emb (h * k)) = W (emb h) := by
      rw [map_mul]; exact congrFun (hW.2 _ (UnramifiedZetaComputation₂.emb_mem_oddUnitaryIntegralPoints₂ hk)) (emb h)
    simp only [rt, LocalZetaIntegrand, e1, ((hh v 1 0 h).2.2 k hk).1, apply_mul_right_of_isSph_of_mem_KH hI hf h hk]
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
def Phi (ψ : UnramifiedTraceCharacter E) (m : BorelRadicalQuotientMeasure E n) (φ : AdelicOddUnitary E n → ℂ) (f : AdelicUnitaryNN E n → ℂ) (s : ℂ) (h : AdelicUnitaryNN E n) : ℂ :=
  Wφ ψ m φ (emb h) * ((hH h : ℂ) ^ s * SectionWhittakerValue₂ ψ f h)
def fR (WR : AdelicOddUnitary E n → ℂ) (FR : AdelicUnitaryNN E n → ℂ) (s : ℂ) (y : AdelicUnitaryNN E n) : ℂ := WR (emb y) * ((hH y : ℂ) ^ s * FR y)
theorem hI_fin {x : AdelicUnitaryNN E n} (hx : x ∈ FinitePartUnitaryNN E n) : UnfoldingPlaceByPlace.hI x = 1 :=
  UnfoldingPlaceByPlace.adelicUnitaryNN_ext₂ (fun w => by rw [UnfoldingPlaceByPlace.pCH_hI_eq, map_one, UnfoldingPlaceByPlace.mem_finitePartUnitaryNN₂.1 hx w]) fun v => by rw [UnfoldingPlaceByPlace.evenFinitePlaceProjection_hI, map_one]
theorem phi_fac (hs : SiegelHeightProperties E n) (hG : StGSec ψ n) {φ : AdelicOddUnitary E n → ℂ} {WR : AdelicOddUnitary E n → ℂ} {W : ∀ v : V E, LocalOddUnitary n v → ℂ}
    (hφ : ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * h) = WR g * ∏ᶠ v, W v (pV v h))
    (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v)) {f FR : AdelicUnitaryNN E n → ℂ} {fv : LocalSectionFamily₃ E n} (hp : IsPureTensorSection ψ f FR fv)
    (hl : LocSec ψ π du fv) (s : ℂ) {y x : AdelicUnitaryNN E n} (hy : y ∈ ArchimedeanPartUnitaryNN E n) (hx : x ∈ FinitePartUnitaryNN E n) :
    Phi ψ m φ f s (y * x) = fR WR FR s y * ∏ᶠ v, LocalZetaIntegrand (W v) s (fv v) (evenFinitePlaceProjection v x) := by
  have e0 : UnfoldingPlaceByPlace.hI (y * x) = y := by rw [map_mul, UnfoldingPlaceByPlace.hI_inf hy, hI_fin hx, mul_one]
  have e1 : ∀ v, evenFinitePlaceProjection v (y * x) = evenFinitePlaceProjection v x := fun v => by rw [map_mul, UnfoldingPlaceByPlace.mem_archimedeanPartUnitaryNN₂.1 hy v, one_mul]
  obtain ⟨c1, c2⟩ := UnfoldingPlaceByPlace.pure_split hs hG hp hl s (y * x)
  simp only [e0, e1] at c1 c2
  have e3 := hφ (emb y) hy (emb x) hx
  simp only [UnfoldingPlaceByPlace.pV_emb_eq_emb_evenFinitePlaceProjection] at e3
  have hA : (Function.mulSupport fun v => W v (emb (evenFinitePlaceProjection v x))).Finite := by
    refine Filter.eventually_cofinite.1 ((UnfoldingPlaceByPlace.ae_K x).and hW |>.mono fun v h => ?_)
    have := congrFun (h.2.2 _ (UnramifiedZetaComputation₂.emb_mem_oddUnitaryIntegralPoints₂ h.1)) 1
    simpa [rt, h.2.1] using this
  have hB : (Function.mulSupport fun v => localHeightTwist s (fv v) (evenFinitePlaceProjection v x) 1).Finite := Filter.eventually_cofinite.1 c1
  rw [Phi, map_mul, e3, c2, fR]
  simp only [LocalZetaIntegrand, ← UnfoldingPlaceByPlace.localFlatSection_apply]
  rw [finprod_mul_distrib hA hB]
  ring
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {ψ : UnramifiedTraceCharacter E} {m : BorelRadicalQuotientMeasure E n}
  {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
theorem fR_cont (hs : SiegelHeightProperties E n) {φ' : AdelicOddUnitary E n → ℂ} (hc : Continuous φ') {h0 : AdelicOddUnitary E n} {WR : AdelicOddUnitary E n → ℂ}
    (hWR : ∀ g ∈ ArchimedeanUnitarySubgroup E n, WR g = Wφ ψ m φ' (g * h0)) {f0 : AdelicUnitaryNN E n → ℂ} (hf0 : Continuous f0) {x0 : AdelicUnitaryNN E n}
    {FR : AdelicUnitaryNN E n → ℂ} (hFR : ∀ y ∈ ArchimedeanPartUnitaryNN E n, FR y = SectionWhittakerValue₂ ψ f0 (y * x0)) (s : ℂ) :
    Continuous fun y : ArchimedeanPartUnitaryNN E n => fR WR FR s y.1 := by
  have e : (fun y : ArchimedeanPartUnitaryNN E n => fR WR FR s y.1) = fun y : ArchimedeanPartUnitaryNN E n =>
      Wφ ψ m φ' (emb y.1 * h0) * ((hH y.1 : ℂ) ^ s * SectionWhittakerValue₂ ψ f0 (y.1 * x0)) := funext fun y => by
    rw [fR, hWR _ y.2, hFR _ y.2]
  rw [e]
  have c1 : Continuous fun y : ArchimedeanPartUnitaryNN E n => (hH y.1 : ℂ) ^ s :=
    ((Complex.continuous_ofReal.comp (hs.1.comp continuous_subtype_val)).cpow continuous_const fun y =>
      Complex.ofReal_mem_slitPlane.2 (hs.2.1 _))
  exact ((ZetaIntegralNonvanishing₂.W_cont hc).comp ((UnitaryLift.emb_cont.comp continuous_subtype_val).mul continuous_const)).mul
    (c1.mul ((ZetaIntegralNonvanishing₂.continuous_sectionWhittakerValue hf0).comp (continuous_subtype_val.mul continuous_const)))
theorem fR_N (hs : SiegelHeightProperties E n) (me : StMeas (unitaryDatumG E n)) {φ' : AdelicOddUnitary E n → ℂ} (hΓ : ∀ γ ∈ ΓG E n, ∀ g, φ' (γ * g) = φ' g)
    {h0 : AdelicOddUnitary E n} {WR : AdelicOddUnitary E n → ℂ} (hWR : ∀ g ∈ ArchimedeanUnitarySubgroup E n, WR g = Wφ ψ m φ' (g * h0)) {f0 : AdelicUnitaryNN E n → ℂ}
    (hf0 : Sec π du f0) {x0 : AdelicUnitaryNN E n} {FR : AdelicUnitaryNN E n → ℂ} (hFR : ∀ y ∈ ArchimedeanPartUnitaryNN E n, FR y = SectionWhittakerValue₂ ψ f0 (y * x0)) (s : ℂ) :
    ∀ u ∈ EvenUnitaryBorelRadical n (AdeleRingProduct E), u ∈ ArchimedeanPartUnitaryNN E n → ∀ y ∈ ArchimedeanPartUnitaryNN E n, fR WR FR s (u * y) = fR WR FR s y := by
  intro u hu hu' y hy
  have huy : u * y ∈ ArchimedeanPartUnitaryNN E n := mul_mem hu' hy
  have hN : emb u ∈ OddUnitaryBorelRadical n (AdeleRingProduct E) := emb_mem_oddUnitaryBorelRadical_iff.2 hu
  rw [fR, fR, hWR _ huy, hWR _ hy, hFR _ huy, hFR _ hy, map_mul, mul_assoc (emb u), ZetaIntegralNonvanishing₂.W_left me hΓ hN, ZetaIntegralNonvanishing₂.hH_mul_left_of_mem_NH hs hu,
    show u * y * x0 = u * (y * x0) from mul_assoc _ _ _, ZetaIntegralNonvanishing₂.whittaker_mul_left_of_mem_NH hf0 hu]
  have := ψ.ps.ne (UnitaryLift.whittakerArgument (emb u))
  field_simp
theorem phi_zero (hs : SiegelHeightProperties E n) (hG : StGSec ψ n) {φ : AdelicOddUnitary E n → ℂ} {WR : AdelicOddUnitary E n → ℂ} {W : ∀ v : V E, LocalOddUnitary n v → ℂ}
    (hφ : ∀ g ∈ ArchimedeanUnitarySubgroup E n, ∀ h ∈ FiniteAdelicSubgroup E n, Wφ ψ m φ (g * h) = WR g * ∏ᶠ v, W v (pV v h))
    (hW : ∀ᶠ v in cofinite, IsNormalizedSphericalOddUnitary (W v)) {f FR : AdelicUnitaryNN E n → ℂ} {fv : LocalSectionFamily₃ E n} (hp : IsPureTensorSection ψ f FR fv)
    (hl : LocSec ψ π du fv) (s : ℂ)
    (hc : ∀ x ∈ FinitePartUnitaryNN E n, (Function.mulSupport fun v => LocalZetaIntegrand (W v) s (fv v) (evenFinitePlaceProjection v x)).Finite)
    (h0 : (∀ y ∈ ArchimedeanPartUnitaryNN E n, fR WR FR s y = 0) ∨ ∃ v, ∀ h, LocalZetaIntegrand (W v) s (fv v) h = 0) (g : AdelicUnitaryNN E n) :
    Phi ψ m φ f s g = 0 := by
  rw [← UnfoldingPlaceByPlace.hI_hF g, phi_fac hs hG hφ hW hp hl s (UnfoldingPlaceByPlace.hI_mem g) (UnfoldingPlaceByPlace.hF_mem g)]
  rcases h0 with h0 | ⟨v, hv⟩
  · rw [h0 _ (UnfoldingPlaceByPlace.hI_mem g), zero_mul]
  · rw [finprod_eq_zero _ v (hv _) (hc _ (UnfoldingPlaceByPlace.hF_mem g)), mul_zero]
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : UnramifiedTraceCharacter E}
  {π : AutomorphicRepresentationsGL.Cusp E (Fin n)} {du : Bool}
theorem unr_pack (hn : 1 ≤ n) (hT : UnramifiedZetaComputation n (ψ.at v)) (hSph : StSphOne n (ψ.at v)) (ho : UnitaryLift.Odd (ψ.at v))
    {p : CuspLocalWhittakerData ψ π} {fA χ} (D : SphericalLocalData ψ π p v du fA χ) (hu : IsUnramifiedFamily (p.F v))
    {𝒲v : Submodule ℂ (LocalOddUnitary n v → ℂ)} (hwm : IsUnitaryWhittakerModel (ψ.at v) 𝒲v) {W : LocalOddUnitary n v → ℂ} (hW : W ∈ 𝒲v) (hWs : IsNormalizedSphericalOddUnitary W)
    {ℓ : LTv n v} (hg : ∃ W' ∈ 𝒲v, ∃ t, IsNormalizedSphericalOddUnitary W' ∧ UnitaryCasselmanShalikaFormula t W' ∧ IsUnramifiedLocalFactor ℓ t)
    (hb : ∀ j : FamilyBlockIndex (p.F v), ∀ Q ∈ ({(lf (p.F v) ℓ j).P, (lf (p.F v) ℓ j).Pd} : Set (Polynomial ℂ)), ∀ x,
      Q.eval x = 0 → qv j.1.1 ^ (-1 / 2 : ℝ) ≤ ‖x‖)
    {C : ℝ} (hC : ∀ (w : Pl E) α, AutomorphicRepresentationsGL.HeckeM (π.loc w) α → ∀ i, ‖α i‖ ≤ qv w ^ C ∧ ‖(α i)⁻¹‖ ≤ qv w ^ C)
    {s : ℂ} (hs : C + 2 ≤ s.re) :
    (InverseLocalLFactor (p.F v) ℓ (p.Z v) du s ≠ 0 ∧
      ‖InverseLocalLFactor (p.F v) ℓ (p.Z v) du s - 1‖ ≤ 2 ^ (2 * ((2 * n + 1) * n)) * residueCardAbove v ^ (-2 : ℝ)) ∧
    (invAsaiLValueAtOne (yS du (yV (p.F v) χ (p.Z v)) s) ≠ 0 ∧
      ‖invAsaiLValueAtOne (yS du (yV (p.F v) χ (p.Z v)) s) - 1‖ ≤ 3 * 2 ^ (n * n + n) * residueCardAbove v ^ (-2 : ℝ)) ∧
    EvenUnitaryZetaIntegral W (localHeightTwist s fA) = invAsaiLValueAtOne (yS du (yV (p.F v) χ (p.Z v)) s) * (InverseLocalLFactor (p.F v) ℓ (p.Z v) du s)⁻¹ := by
  obtain ⟨W', hW', t, hs', hcsg, hL⟩ := hg
  obtain rfl : W = W' := (hSph ho).2 𝒲v ⟨hwm.1, fun W hW u hu g => hwm.2.1 W hW u hu g⟩ W hW W' hW' hWs hs'
  have yb : ∀ w i, ‖yS du (yV (p.F v) χ (p.Z v)) s w i‖ ≤ residueCardAbove v ^ (-2 : ℝ) := fun w i =>
    (norm_yS_le (y0_bd D hC) du s w i).trans (Real.rpow_le_rpow_of_exponent_le (one_lt_placeResidueCard v).le (by linarith))
  have tb := t_bd hn hu D.sat D.nrm hL hb
  have L1 := inverseLocalLFactor_near hu D.sat hL hcsg (fun w a => (tb w a).1) (p.Z v) du s yb
  refine ⟨L1, iAs_near yb, ?_⟩
  have bd : ∀ w a i, ‖t w a * yS du (yV (p.F v) χ (p.Z v)) s w i‖ < qv w.1 ^ (1 / 2 : ℝ) := fun w a i => by
    rw [norm_mul]
    have q0 : 0 < qv w.1 ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (residueCard_pos₃ _) _
    have e1 : residueCardAbove v ^ (-2 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (one_lt_placeResidueCard v) (by norm_num)
    calc ‖t w a‖ * ‖yS du (yV (p.F v) χ (p.Z v)) s w i‖ ≤ qv w.1 ^ (1 / 2 : ℝ) * residueCardAbove v ^ (-2 : ℝ) :=
          mul_le_mul (tb w a).1 (yb w i) (norm_nonneg _) q0.le
      _ < qv w.1 ^ (1 / 2 : ℝ) * 1 := mul_lt_mul_of_pos_left e1 q0
      _ = _ := mul_one _
  have z := zeta_unr hT ho D hu hWs (hwm.2.1 W hW) hcsg hL bd
  rw [← z, mul_inv_cancel_right₀ L1.1]
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.UnramifiedFixedVectorUnique
open SymplecticTransfer UnitaryLift
open AdelicSymplecticBasics (Pl Fv)
theorem tprod_split {V : Type} (Z : V → ℂ) (T : Finset V) (h : Multipliable fun v : {v // v ∉ T} => Z v) :
    ∏' v, Z v = (∏ v ∈ T, Z v) * ∏' v : {v // v ∉ T}, Z v :=
  ((T.hasProd Z).mul_compl (s := (T : Set V)) h.hasProd).tprod_eq
theorem euler_fin {V : Type} {Z a b : V → ℂ} {A : ℂ} (S : Finset V) (hA : HasProd Z A) (hZ : ∀ v ∉ S, Z v = a v * b v)
    (ha : Multipliable fun v : {v // v ∉ S} => a v) (hb : Multipliable fun v : {v // v ∉ S} => b v) :
    A = (∏ v ∈ S, Z v) * ((∏' v : {v // v ∉ S}, a v) * ∏' v : {v // v ∉ S}, b v) := by
  have e : (fun v : {v // v ∉ S} => Z v) = fun v : {v // v ∉ S} => a v * b v := funext fun v => hZ v v.2
  rw [← hA.tprod_eq, tprod_split Z S (e ▸ ha.mul hb), e, ha.tprod_mul hb]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {κ : ℝ} {ψ : UnramifiedTraceCharacter E}
theorem multipliable_inv_local_factor_and_tprod_ne_zero {S : Finset (V E)} {L : V E → ℂ} {K : ℝ} (h : ∀ v ∉ S, L v ≠ 0 ∧ ‖L v - 1‖ ≤ K * residueCardAbove v ^ (-2 : ℝ)) :
    Multipliable (fun v : {v // v ∉ S} => (L v)⁻¹) ∧ ∏' v : {v // v ∉ S}, (L v)⁻¹ ≠ 0 := by
  obtain ⟨-, h2, h3, h4⟩ := eulerProduct_ne_zero_and_tprod_inv h
  exact ⟨h3, by rw [h4]; exact inv_ne_zero h2⟩
end UnitaryWhittaker.UnramifiedFixedVectorUnique
end
end
