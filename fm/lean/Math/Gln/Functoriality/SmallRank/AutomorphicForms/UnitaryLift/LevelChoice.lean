import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.DiagonalConjugation
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Statements02
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.ExtensionByZero
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.SphericalWhittakerNonvanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.AdelicComponents
import Gln.Functoriality.SmallRank.PadicGroups.WhittakerTensorProducts.KroneckerProducts
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.FunctionBounds
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.OpenCellSections
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.Main
import Gln.Functoriality.SmallRank.RepresentationTheory.ClassicalGroupCharacters.SymplecticCauchyIdentity
import Gln.Functoriality.SmallRank.LFunctions.UnitarySections.SphericalSections
import Gln.Functoriality.SmallRank.LFunctions.UnitaryZetaIntegrals.AdditiveCharacter
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.LiftStatements
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.SplitExponents
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.SphericalFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryLift.GammaFromCuspidalSupport
import Gln.Functoriality.SmallRank.PadicGroups.CasselmanShalika.SplitCase
import Gln.Functoriality.SmallRank.LFunctions.UnitaryLocalFactors.Statements
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

variable (v n) in
def LL : List (Ov v × Fin n) := (Finset.univ : Finset (Ov v)).toList.flatMap fun w => List.ofFn fun i => (w, i)
theorem nodup_LL : (LL n v).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun w _ => List.nodup_ofFn.2 fun i j h => by simpa using h, ?_⟩
  refine (Finset.nodup_toList _).pairwise_of_forall_ne fun a _ b _ hab => ?_
  simp only [Function.onFun]
  rw [List.disjoint_iff_ne]
  intro x hx y hy e
  simp only [List.mem_ofFn] at hx hy
  obtain ⟨i, rfl⟩ := hx; obtain ⟨j, rfl⟩ := hy
  exact hab (congrArg Prod.fst e)
theorem mem_placeIndexList (p : Ov v × Fin n) : p ∈ LL n v := by
  simp only [LL, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_ofFn]
  exact ⟨p.1, p.2, rfl⟩
variable (v n) in
def eL : Fin (LL n v).length ≃ Ov v × Fin n :=
  Equiv.ofBijective (LL n v).get ⟨List.nodup_iff_injective_get.1 nodup_LL, fun p => List.mem_iff_get.1 (mem_placeIndexList p)⟩
theorem prod_flatMap' {α M : Type} [Monoid M] (f : α → List M) : ∀ l : List α,
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod
  | [] => by simp
  | a :: l => by rw [List.flatMap_cons, List.prod_append, prod_flatMap' f l, List.map_cons, List.prod_cons]
theorem prod_placeIndexList {M : Type} [Monoid M] (g : Ov v → Fin n → M) :
    (((Finset.univ : Finset (Ov v)).toList.map fun w => (List.ofFn fun i => g w i).prod).prod) =
      (List.ofFn fun k => g (eL n v k).1 (eL n v k).2).prod := by
  have h1 : (List.ofFn fun k => g (eL n v k).1 (eL n v k).2) = (LL n v).map fun p => g p.1 p.2 := by
    conv_rhs => rw [← List.ofFn_get (LL n v)]
    rw [List.map_ofFn]; rfl
  rw [h1, LL, List.map_flatMap, prod_flatMap']
  simp [List.map_ofFn, Function.comp_def]
theorem continuous_whittakerArgument : Continuous (whittakerArgument : LocalOddUnitary n v → SemilocalCompletion v) := by
  unfold whittakerArgument supA
  refine Continuous.add (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
    (continuous_finset_sum _ fun i _ => continuous_const.mul (mat_entry_cont _ _))
  by_cases hij : i ⋖ j
  · simp only [hij, if_true]; exact mat_entry_cont _ _
  · simp only [hij, if_false]; exact continuous_const
theorem semilocalAddChar_zero₃ (ψ : Psi v) : semilocalAddChar₂ ψ 0 = 1 := Finset.prod_eq_one fun w _ => by
  show ((ψ w 0 : Circle) : ℂ) = 1; rw [AddChar.map_zero_eq_one]; rfl
theorem psi_J {ψ : Psi v} (hψ : IsUnramifiedAdditiveDatum ψ) : ∃ m, 0 < m ∧ ∀ a ∈ J (n := n) m, semilocalAddChar₂ ψ (whittakerArgument a) = 1 := by
  have ho : IsOpen {g : LocalOddUnitary n v | semilocalAddChar₂ ψ (whittakerArgument g) = 1} :=
    ((isLocallyConstant_semilocalChar hψ).comp_continuous continuous_whittakerArgument).isOpen_fiber 1
  obtain ⟨m, hm, h⟩ := exists_J (ho.mem_nhds (by simp [whittakerArg_one₂, semilocalAddChar_zero₃]))
  exact ⟨m, hm, h⟩
theorem conj_J (μ : LocalCocharacter n v) {m₀ : ℕ} (hm₀ : 0 < m₀) : ∃ m₁, ∀ m ≥ m₁, ∀ j ∈ J m,
    (mG (tA μ))⁻¹ * j * mG (tA μ) ∈ J m₀ := by
  choose M hM hM' using fun w : Ov v => exists_level_cong_torusConj (v := w.1) (-wtM μ w) m₀
  refine ⟨∑ w, M w, fun m hm j hj => mem_J.2 fun w => (mem_principalCongruenceSubgroupGL_pos hm₀).2 ?_⟩
  have hD : ((cw w (mG (tA μ)))⁻¹).val = diagonal fun x => ((dU μ w x)⁻¹).val := d_inv (cw_mG_tA_eq_diagonal μ w)
  have := congruent_diagonal_conj_iff hD (norm_dUi μ w) (cw w j) m₀
  rw [inv_inv] at this
  rw [map_mul, map_mul, map_inv, this]
  refine hM' w _ ((mem_J.1 (J_anti ?_ hj) w).1)
  exact (Finset.single_le_sum (fun w _ => Nat.zero_le (M w)) (Finset.mem_univ w)).trans hm
theorem semilocalTorus_zero : tA (0 : LocalCocharacter n v) = 1 := semilocalGL_ext fun w => by rw [placeComponent_tA, map_one]; exact tμ_zero
theorem tA_nsmul_eq_pow (μ : LocalCocharacter n v) (b : ℕ) : tA (b • μ) = tA μ ^ b := by
  induction b with
  | zero => simp [semilocalTorus_zero]
  | succ b ih => rw [succ_nsmul, cocharacterTorusElement_add, ih, pow_succ]
theorem t_prodV : ∀ (k : ℕ) (ν : Fin k → LocalCocharacter n v) (b : Fin k → ℕ),
    (List.ofFn fun i => mG (tA (ν i)) ^ b i).prod = mG (tA (∑ i, b i • ν i))
  | 0, _, _ => by simp [semilocalTorus_zero, oddLevi_one]
  | k + 1, ν, b => by
    rw [List.ofFn_succ, List.prod_cons, t_prodV k, Fin.sum_univ_succ, cocharacterTorusElement_add, oddLevi_mul, tA_nsmul_eq_pow]
    simp only [mG, map_pow]
theorem sum_smul_fundamentalCoweight (a : Ov v → Fin n → ℕ) :
    ∑ k, a (eL n v k).1 (eL n v k).2 • omV (eL n v k).1 n ((eL n v k).2 + 1) =
      fun w => ∑ i : Fin n, a w i • om n (i + 1) := by
  classical
  rw [Equiv.sum_comp (eL n v) (fun p => a p.1 p.2 • omV p.1 n (p.2 + 1)), Fintype.sum_prod_type]
  funext w
  rw [Finset.sum_apply, Finset.sum_eq_single w]
  · rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [omV]
  · intro w' _ hw
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [omV, Pi.single_apply, Ne.symm hw]
  · simp
theorem cumulativeCocharacter_prod (c : ℕ) (a : Ov v → Fin n → ℕ) :
    (List.ofFn fun k => mG (tA (omV (eL n v k).1 n ((eL n v k).2 + 1))) ^ a (eL n v k).1 (eL n v k).2).prod *
      mG (tA (cumulativeCocharacter c 0)) = mG (tA (cumulativeCocharacter c a)) := by
  rw [t_prodV, ← oddLevi_mul, ← cocharacterTorusElement_add, sum_smul_fundamentalCoweight]
  congr 2
  funext w
  simp only [cumulativeCocharacter, Pi.add_apply]
  rw [cumulativeExponent_eq_sum c (a w)]; rfl
end UnitaryLift.UnitaryMatrixIdentities
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

theorem emb_cont : Continuous (emb : LocalEvenUnitary n v →* LocalOddUnitary n v) :=
  continuous_unitaryGroupOfForm_of_matrix oddFormMatrix_mul_self (by simp only [mat_emb]; exact Continuous.matrix_fromBlocks mat_cont continuous_const continuous_const continuous_const)
theorem δG_pos (μ : LocalCocharacter n v) : 0 < δG μ := Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => zpow_pos (residueCard_pos₃ _) _
variable {ψ : Psi v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem whittaker_eq_matrix_product (hψ : IsUnramifiedAdditiveDatum ψ) (θ : ℝ) (h : IsUnitaryWhittakerModel ψ 𝒲) (hE : OddUnitaryExponentBound 𝒲 θ) {W : LocalOddUnitary n v → ℂ} (hW : W ∈ 𝒲) :
    ∃ c0 : ℕ, ∀ c ≥ c0, ∃ (D : ℕ) (U : Ov v → Fin n → Matrix (Fin D) (Fin D) ℂ) (l : Fin D → ℂ)
    (u : EvenUnitaryIntegralPoints n v → Fin D → ℂ), IsLocallyConstant u ∧
    (∀ w i, ∀ e ∈ spectrum ℂ (U w i), ‖e‖ ≤ δG (omV w n (i + 1)) * qv w.1 ^ (((i : ℕ) + 1 : ℝ) * θ)) ∧
    ∀ k : EvenUnitaryIntegralPoints n v, (∀ a, W (emb (mH (tA (cumulativeCocharacter c a)) * k.1)) = l ⬝ᵥ matrixPowerProduct U a *ᵥ u k) ∧
      ∀ μ, (∀ a, μ ≠ cumulativeCocharacter c a) → W (emb (mH (tA μ) * k.1)) = 0 := by
  obtain ⟨c0, h0⟩ := supp hψ h hW
  refine ⟨c0, fun c hc => ?_⟩
  let π := h.1.1.rep
  have hs : Smooth π := fun x => by
    simp only [Subtype.ext_iff]
    exact h.1.2.2.1 x.1 x.2
  obtain ⟨m₀, hm₀, hJ0⟩ := exists_J ((h.1.2.2.1 W hW).mem_nhds (rightTranslate_one₃ W))
  obtain ⟨m₁, hm₁⟩ := conj_J (cumulativeCocharacter (n := n) (v := v) c 0) hm₀
  obtain ⟨m₂, hm₂, hψJ⟩ := psi_J (n := n) hψ
  set m := m₀ + m₁ + m₂ with hmdef
  have hm : 0 < m := by omega
  have hfd : FiniteDimensional ℂ (fx π (J m)) := by
    obtain ⟨S, hS, hS'⟩ := h.1.2.2.2.2 _ (J_open m)
    refine FiniteDimensional.of_injective ((𝒲.subtype ∘ₗ (fx π _).subtype).codRestrict S fun x =>
      hS' _ x.1.2 fun j hj => congrArg Subtype.val (x.2 j hj)) fun x y e => ?_
    have := congrArg Subtype.val e
    exact Subtype.ext (Subtype.ext this)
  obtain ⟨D, U, l, u, -, -, -, h1, h2⟩ := abs_mat (Z := Unit) (fun _ => π) π (fun _ => hs) hs (J_compact m)
    (fun _ _ _ => rfl) hfd (fun k => mG (tA (omV (eL n v k).1 n ((eL n v k).2 + 1)))) _
    (fun k => iwU hm (dominant_fundamentalCoweight _ _)) (fun _ => LinearMap.proj 1 ∘ₗ 𝒲.subtype) (fun _ a ha x => by
      have e : semilocalAddChar₂ ψ (whittakerArgument a) = 1 := hψJ a (J_anti (by omega) ha.1)
      show x.1 (1 * a) = x.1 1
      rw [one_mul, ← mul_one a, h.2.1 x.1 x.2 a ha.2, e, inv_one, one_mul])
    (fun _ => True) (by simp) (by simp) (mG (tA (cumulativeCocharacter (n := n) (v := v) c 0)))
  have hlc : IsLocallyConstant (fun k : EvenUnitaryIntegralPoints n v => u (π (emb k.1) ⟨W, hW⟩) ()) := by
    have h1 : IsLocallyConstant (fun g : LocalOddUnitary n v => π g ⟨W, hW⟩) := orb_lc hs _
    have h2 : Continuous (fun k : EvenUnitaryIntegralPoints n v => emb k.1) := emb_cont.comp continuous_subtype_val
    exact (h1.comp_continuous h2).comp (fun x => u x ())
  refine ⟨D, fun w i => U ((eL n v).symm (w, i)) (), l (), fun k => u (π (emb k.1) ⟨W, hW⟩) (), hlc,
    fun w i e he => ?_, fun k => ⟨fun a => ?_, fun μ hμ => ?_⟩⟩
  · by_cases e0 : e = 0
    · rw [e0, norm_zero]; exact (mul_pos (δG_pos _) (Real.rpow_pos_of_pos (residueCard_pos₃ _) _)).le
    · have h3 := h1 ((eL n v).symm (w, i)) () e he e0
      simp only [Equiv.apply_symm_apply] at h3
      have := hE w (i + 1) e (by omega) i.2
        (jacEig_of π 𝒲.subtype Subtype.val_injective (fun f => by simp) (fun _ _ => rfl) h3)
      push_cast at this; exact this
  · have hpr : matrixPowerProduct (fun w i => U ((eL n v).symm (w, i)) ()) a =
        (List.ofFn fun k => U k () ^ a (eL n v k).1 (eL n v k).2).prod := by
      simp only [matrixPowerProduct]; rw [prod_placeIndexList (fun w i => U ((eL n v).symm (w, i)) () ^ a w i)]; simp
    rw [hpr, ← h2 () _ ?_ (fun k => a (eL n v k).1 (eL n v k).2)]
    · show W (emb (mH (tA (cumulativeCocharacter c a)) * k.1)) = W (1 * (_ * _) * emb k.1)
      rw [cumulativeCocharacter_prod, one_mul, map_mul]
    · intro j hj
      refine Subtype.ext (funext fun g => ?_)
      show W (g * j * mG (tA (cumulativeCocharacter c 0)) * emb k.1) = W (g * mG (tA (cumulativeCocharacter c 0)) * emb k.1)
      set s := mG (tA (cumulativeCocharacter (n := n) (v := v) c 0))
      have hy : (emb k.1)⁻¹ * (s⁻¹ * j * s) * emb k.1 ∈ J m₀ := by
        have := J_conj (inv_mem (emb_mem_oddUnitaryIntegralPoints k.2)) (hm₁ m (by omega) j hj)
        simpa using this
      have := congrFun (hJ0 _ hy) (g * s * emb k.1)
      simp only [rt] at this
      rw [← this]; congr 1; group
  · by_contra hne
    have h3 := h0 μ k.1 k.2 hne
    choose a ha using fun w => exists_eq_cumulativeExponent c (μ w) (next_sub_le_of_succ_sub_le (μ w) c
      (fun i j e => by have := (h3 w).2 i j e; omega) (by have := (h3 w).1; omega))
    exact hμ a (funext ha)
end UnitaryLift.UnitaryMatrixIdentities
end
end
section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.UnitaryMatrixIdentities
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer LocalHarmonicAnalysis.Jac SymplecticTransfer.LB
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E}

def Lθ (θ : ℝ) : LocalCocharacter n v →+ ℝ where
  toFun μ := ∑ w, ∑ i : Fin n, (θ - ((n : ℝ) - i)) * (μ w i : ℝ)
  map_zero' := by simp
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
theorem δG_eq (μ : LocalCocharacter n v) : δG μ = residueCardAbove v ^ (∑ w, ∑ i : Fin n, (-((n : ℝ) - i)) * (μ w i : ℝ)) := by
  have hq := residueCardAbove_pos₂ v
  rw [δG, Real.rpow_sum_of_pos hq]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Real.rpow_sum_of_pos hq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [qv_placeOver_eq_qE, ← Real.rpow_intCast]; push_cast; ring_nf
theorem δG_L (θ : ℝ) (μ : LocalCocharacter n v) : δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) = residueCardAbove v ^ Lθ θ μ := by
  rw [δG_eq, ← Real.rpow_add (residueCardAbove_pos₂ v)]
  congr 1
  simp only [Lθ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun i _ => by ring
theorem sum_fundamentalCoweight (w : Ov v) (i : Fin n) : ∑ w', ∑ j, (omV w n (i + 1) w' j : ℝ) = (i : ℝ) + 1 := by
  classical
  rw [Finset.sum_eq_single w]
  · simp only [omV, Pi.single_eq_same]; exact_mod_cast LC.sum_fundamentalCoweight₂ i
  · intro w' _ hw; simp [omV, Pi.single_apply, hw]
  · simp
theorem B_eq (θ : ℝ) (w : Ov v) (i : Fin n) :
    δG (omV w n (i + 1)) * qv w.1 ^ (((i : ℕ) + 1 : ℝ) * θ) = residueCardAbove v ^ Lθ θ (omV w n (i + 1)) := by
  rw [← δG_L, sum_fundamentalCoweight, qv_placeOver_eq_qE, mul_comm θ]
theorem dot_bd {D : ℕ} (l u : Fin D → ℂ) (M : Matrix (Fin D) (Fin D) ℂ) {Cl Cu X : ℝ} (h0 : 0 ≤ Cl) (h0' : 0 ≤ X)
    (hl : ∀ j, ‖l j‖ ≤ Cl) (hu : ∀ j, ‖u j‖ ≤ Cu) (hM : ∀ j k, ‖M j k‖ ≤ X) :
    ‖l ⬝ᵥ M *ᵥ u‖ ≤ D * (Cl * (D * (X * Cu))) := by
  simp only [dotProduct, mulVec]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Cl * (D * (X * Cu))) fun j _ => ?_).trans (by simp))
  rw [norm_mul]
  refine mul_le_mul (hl j) ((norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Cu) fun k _ => ?_).trans (by simp)))
    (norm_nonneg _) h0
  rw [norm_mul]; exact mul_le_mul (hM j k) (hu k) (norm_nonneg _) h0'
theorem cumulativeCocharacter_eq (c : ℕ) (a : Ov v → Fin n → ℕ) : cumulativeCocharacter (n := n) (v := v) c a =
    (∑ k, a (eL n v k).1 (eL n v k).2 • omV (eL n v k).1 n ((eL n v k).2 + 1)) + cumulativeCocharacter c 0 := by
  rw [sum_smul_fundamentalCoweight]; funext w; simp only [cumulativeCocharacter, Pi.add_apply]; rw [cumulativeExponent_eq_sum c (a w)]; rfl
theorem prod_pow_eq_cumulativeCocharacter (θ : ℝ) (c : ℕ) (a : Ov v → Fin n → ℕ) :
    ∏ k, (residueCardAbove v ^ Lθ θ (omV (eL n v k).1 n ((eL n v k).2 + 1))) ^ a (eL n v k).1 (eL n v k).2 =
      residueCardAbove v ^ Lθ θ (cumulativeCocharacter (n := n) (v := v) c a) * residueCardAbove v ^ (-Lθ θ (cumulativeCocharacter (n := n) (v := v) c 0)) := by
  have hq := residueCardAbove_pos₂ v
  rw [← Real.rpow_add hq, cumulativeCocharacter_eq, map_add, add_neg_cancel_right, map_sum]
  simp only [map_nsmul]
  simp only [nsmul_eq_mul, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
  rw [← Real.rpow_sum_of_pos hq]
  exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
theorem a_bd (c : ℕ) (a : Ov v → Fin n → ℕ) (w : Ov v) (i : Fin n) :
    (a w i : ℝ) ≤ (c + 2) * (1 + ∑ w, ∑ j, |(cumulativeCocharacter (n := n) (v := v) c a w j : ℝ)|) := by
  refine (a_le c (a w) (cumulativeExponent c (a w)) i (.inl (by rw [cumulative_succ c (a w) i]; ring))).trans ?_
  gcongr
  exact Finset.single_le_sum (f := fun w => ∑ j, |(cumulativeCocharacter (n := n) (v := v) c a w j : ℝ)|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ w)
variable {ψ : Psi v} {𝒲 : Submodule ℂ (LocalOddUnitary n v → ℂ)}
theorem oddUnitary_whittaker_bound (hψ : IsUnramifiedAdditiveDatum ψ) (θ : ℝ) (h : IsUnitaryWhittakerModel ψ 𝒲) (hE : OddUnitaryExponentBound 𝒲 θ) {W : LocalOddUnitary n v → ℂ} (hW : W ∈ 𝒲) :
    ∃ (C : ℝ) (c : ℤ) (D : ℕ), ∀ μ, ∀ k ∈ EvenUnitaryIntegralPoints n v,
    (W (emb (mH (tA μ) * k)) ≠ 0 → ∀ w, -c ≤ lastZ (μ w) ∧ ∀ i j : Fin n, (j : ℕ) = i + 1 → μ w j - c ≤ μ w i) ∧
    ‖W (emb (mH (tA μ) * k))‖ ≤ C * δG μ * residueCardAbove v ^ (θ * ∑ w, ∑ i, (μ w i : ℝ)) *
      (1 + ∑ w, ∑ i, |(μ w i : ℝ)|) ^ D := by
  obtain ⟨c0, h0⟩ := supp hψ h hW
  obtain ⟨c1, hc1⟩ := whittaker_eq_matrix_product hψ θ h hE hW
  set c := max c0 c1
  obtain ⟨D, U, l, u, hu, h1, h2⟩ := hc1 c (le_max_right _ _)
  obtain ⟨C₁, hC₁⟩ := lc_bd hu (fun x C => ∀ j, ‖x j‖ ≤ C) (fun _ _ _ h h' j => (h' j).trans h)
    fun k => ⟨‖u k‖, fun j => norm_le_pi_norm (u k) j⟩
  set N := (LL n v).length
  let U' : Fin N → Matrix (Fin D) (Fin D) ℂ := fun k => U (eL n v k).1 (eL n v k).2
  let B : Fin N → ℝ := fun k => residueCardAbove v ^ Lθ θ (omV (eL n v k).1 n ((eL n v k).2 + 1))
  have hBp : ∀ k, 0 < B k := fun k => Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) _
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ ∀ k, b ≤ B k := by
    rcases isEmpty_or_nonempty (Fin N) with hN | hN
    · exact ⟨1, one_pos, fun k => (IsEmpty.false k).elim⟩
    · obtain ⟨k0, hk0⟩ := Finite.exists_min B; exact ⟨B k0, hBp k0, hk0⟩
  obtain ⟨C₂, hC₂⟩ := (Set.finite_range fun p : Fin N × Fin D × Fin D => ‖U' p.1 p.2.1 p.2.2‖).bddAbove
  obtain ⟨C₃, hC₃⟩ := (Set.finite_range B).bddAbove
  obtain ⟨K, E, hK⟩ := LocalFactorsTheory.matBound N D (max C₂ C₃) b hb0
  set R := residueCardAbove v ^ (-Lθ θ (cumulativeCocharacter (n := n) (v := v) c 0))
  have hR : 0 < R := Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) _
  refine ⟨D * (‖l‖ * (D * (|K| * (1 + N * (c + 2)) ^ E * R * |C₁|))), c, E, fun μ k hk => ⟨fun hne w => ?_, ?_⟩⟩
  · have := h0 μ k hk hne w
    have hc0 : (c0 : ℤ) ≤ c := by exact_mod_cast le_max_left c0 c1
    exact ⟨by linarith [this.1], fun i j e => by linarith [this.2 i j e]⟩
  by_cases hμ : ∀ a, μ ≠ cumulativeCocharacter c a
  · rw [(h2 ⟨k, hk⟩).2 μ hμ, norm_zero]
    have := δG_pos μ
    have := Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) (θ * ∑ w, ∑ i, (μ w i : ℝ))
    positivity
  push Not at hμ
  obtain ⟨a, rfl⟩ := hμ
  rw [(h2 ⟨k, hk⟩).1 a]
  set a' : Fin N → ℕ := fun k => a (eL n v k).1 (eL n v k).2
  set S := ∑ w, ∑ i, |(cumulativeCocharacter (n := n) (v := v) c a w i : ℝ)|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpr : matrixPowerProduct U a = (List.ofFn fun k => U' k ^ a' k).prod := by
    simp only [matrixPowerProduct]; rw [prod_placeIndexList (fun w i => U w i ^ a w i)]
  have hsum : 1 + ∑ k, (a' k : ℝ) ≤ (1 + N * (c + 2)) * (1 + S) := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun k => (a' k : ℝ)) ((c + 2) * (1 + S))
      fun k _ => a_bd c a _ _
    simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    nlinarith
  set X := |K| * ((1 + N * (c + 2)) * (1 + S)) ^ E *
    (residueCardAbove v ^ Lθ θ (cumulativeCocharacter (n := n) (v := v) c a) * R)
  have hX : ∀ j j', ‖(List.ofFn fun k => U' k ^ a' k).prod j j'‖ ≤ X := fun j j' => by
    refine (hK U' B (fun i j k => (hC₂ ⟨(i, j, k), rfl⟩).trans (le_max_left _ _))
      (fun i => ⟨hb i, (hC₃ ⟨i, rfl⟩).trans (le_max_right _ _)⟩) (fun i e he _ => ?_) a' j j').trans ?_
    · have := h1 (eL n v i).1 (eL n v i).2 e he
      rwa [B_eq] at this
    · rw [prod_pow_eq_cumulativeCocharacter θ c a]
      exact mul_le_mul (mul_le_mul (le_abs_self K) (pow_le_pow_left₀ (by positivity) hsum E) (by positivity)
        (abs_nonneg K)) le_rfl (mul_pos (Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) _) hR).le (by positivity)
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (abs_nonneg K) (pow_nonneg (by positivity) E))
    (mul_pos (Real.rpow_pos_of_pos (residueCardAbove_pos₂ v) _) hR).le
  rw [hpr]
  refine (dot_bd l (u ⟨k, hk⟩) _ (norm_nonneg _) hX0 (fun j => norm_le_pi_norm l j)
    (fun j => (hC₁ ⟨k, hk⟩ j).trans (le_abs_self _)) hX).trans (le_of_eq ?_)
  have e := δG_L θ (cumulativeCocharacter (n := n) (v := v) c a)
  simp only [X, mul_pow]
  linear_combination (-((D : ℝ) * ‖l‖ * D * |K| * (1 + N * (c + 2)) ^ E * (1 + S) ^ E * R * |C₁|)) * e
end UnitaryLift.UnitaryMatrixIdentities
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift
theorem tMatG : OddUnitaryMatrixExpansionAll := fun E _ _ _ n v ψ hn hψ 𝔉 𝒲 θ h hE W hW =>
  ⟨UnitaryMatrixIdentities.whittaker_eq_matrix_product hψ θ h hE hW, UnitaryMatrixIdentities.oddUnitary_whittaker_bound hψ θ h hE hW⟩
end UnitaryLift
end
end
section
namespace UnitaryLift
theorem sphOne : TSphOne := tSphOne iwasawaPropertiesAll_holds
theorem sec : SectionPropertiesAll := tSec iwasawaPropertiesAll_holds
theorem local_zeta_integral_rational : LocalZetaIntegralRationalAll := localZetaIntegralRationalAll_of_TIwa_TMatG_TMatL iwasawaPropertiesAll_holds tMatG tMatL
theorem local_zeta_integral_spherical_section : ZetaSphericalSectionAll := T22c_of_casselmanShalikaFamiliesAll iwasawaPropertiesAll_holds tMatG casselmanShalikaFamiliesAll_holds
theorem unramified_zeta_integral_formula : UnramifiedZetaIntegralAll := unramifiedZetaIntegralAll_of_TIwa iwasawaPropertiesAll_holds
theorem ext : ExtensionByZeroAll := tExt tQ iwasawaPropertiesAll_holds
end UnitaryLift
end
section
namespace UnitaryLift
theorem tLift (cs : UnitaryCasselmanShalikaAll) (hS : RankinSelbergTheory.Sha) (hF : RankinSelbergTheory.GlobalFunctionalEquation₂) (h2 : RankinSelbergTheory.H2) : LocalFactorsLiftProperties :=
  fun k _ _ n κ ψ m σ0 a st τ ℒ hn hu hψ hL =>
  ⟨lift_exp (tFam' hS) exponentBoundOfFamilyBound_holds k n κ ψ m σ0 a st τ ℒ hn hu hψ hL,
   lift_good cs tLF (tFam' hS) hS k n κ ψ m σ0 a st τ ℒ hn hu hψ hL,
   lift_basic tLF (tFam' hS) hS k n κ ψ m σ0 a st τ ℒ hn hu hψ hL,
   lift_mul hS k n κ ψ m σ0 a st τ ℒ hn hu hψ hL,
   lift_tw tLF (tFam' hS) hS k n κ ψ m σ0 a st τ ℒ hn hu hψ hL,
   lift_rankinSelberg_functional_equation hS hF h2 k n κ ψ m σ0 a st τ ℒ hn hu hψ hL⟩
end UnitaryLift
end
