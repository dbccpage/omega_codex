import Gln.ArtinConjecture.AllFieldsProofs.AdelicLevels.ResidualEigenform.ResidualCharacter
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsProofs.ResidualEigenfunction
open NumberField
open scoped Classical Matrix
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicComparison (GLv)
open UnitaryLift (cP)
open UnitaryBaseChange
open ArtinAllFieldsProofs.EligibleFormCount.Count
attribute [local instance] UnitaryBaseChange.DefiniteFrameBoxes.dS UnitaryBaseChange.DefiniteFrameBoxes.starModule_matrixAlgebra

variable {k : CharactersWithLocalConditions.Fld} [NumberField k] [IsCMField k] {n : ℕ}

structure HeckeOperatorIndex₄ (Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) (p : ℕ) (W₀ : Finset (Pl k)) (w₁ : Pl k) where
  w : Pl k
  i : ℕ
  J : Finset (GLv (Fin (2 * n + 1)) w)
  ok : OkD (n := n) p W₀ w₁ (w, i)
  reps : IsHeckeCosetRepresentatives W₀ w i J

theorem reps_unique {w : Pl k} {t : GLv (Fin (2 * n + 1)) w} {J : Finset (GLv (Fin (2 * n + 1)) w)}
    (hJ : DefiniteUnitaryGroup.IsReps (SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) t J) {a b : GLv (Fin (2 * n + 1)) w} (ha : a ∈ J) (hb : b ∈ J)
    (h : a⁻¹ * b ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * n + 1))) : a = b := by
  obtain ⟨x, hx, y, hy, ea⟩ := hJ.1 a ha
  obtain ⟨j, -, huniq⟩ := hJ.2 x hx y hy
  have h1 : a = j := huniq _ ⟨ha, by rw [← ea, inv_mul_cancel]; exact one_mem _⟩
  have h2 : b = j := huniq _ ⟨hb, by rw [← ea]; simpa using inv_mem h⟩
  exact h1.trans h2.symm

variable {Z : Fr k n (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} {p : ℕ} [Fact p.Prime] {κ : ℕ} {W₀ P : Finset (Pl k)} {w₁ : Pl k} {dξ : ℕ}
  {ξ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) →* Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p)} {Δ : Subgroup (UnitarySubgroupOfUnits (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))}
  {g₀ : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}

namespace PGroupSetting

variable (A : PGroupSetting Z p κ W₀ P w₁ ξ Δ g₀)
include A

theorem operator_place_conditions (b : HeckeOperatorIndex₄ Z p W₀ w₁) : cP b.w ≠ b.w ∧ b.w ≠ w₁ ∧ cP b.w ≠ w₁ ∧ b.i ≤ 2 * n + 1 ∧
    (b.w ∈ W₀ ∨ (p : 𝓞 k) ∉ b.w.asIdeal) := by
  have h := b.ok
  simp only [OkD] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, fun e => h3 ((UnitaryLift.conjPlace_conjPlace₆ b.w).symm.trans (congrArg cP e)), h4, h5.symm⟩

def term (b : HeckeOperatorIndex₄ Z p W₀ w₁) (x : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Matrix (Fin dξ) (Fin dξ) (AutomorphyLiftingStatement.Ql p) :=
  sc (p := p) n κ W₀ b.w b.i • A.M.ξ0 x

theorem term_int (b : HeckeOperatorIndex₄ Z p W₀ w₁) {c : GLv (Fin (2 * n + 1)) b.w} (hc : c ∈ b.J) :
    ∀ r s, ‖A.term b (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) r s‖ ≤ 1 := by
  obtain ⟨hcc, -, -, hi, hor⟩ := A.operator_place_conditions b
  intro r s
  rcases em (b.w ∈ W₀) with hW | hW
  · obtain ⟨x, hx, y, hy, e⟩ := b.reps.1 c hc
    rw [e, if_pos hW]
    exact A.M.intW b.w hW (A.hS b.w) b.i hi x hx y hy r s
  · have hp : (p : 𝓞 k) ∉ b.w.asIdeal := hor.resolve_left hW
    show ‖sc (p := p) n κ W₀ b.w b.i * A.M.ξ0 _ r s‖ ≤ 1
    rw [sc, if_neg hW, one_mul]
    refine A.M.intK _ (fun u hu => ?_) r s
    rw [A.dec.off b.w (A.hS b.w) hcc c u (fun e => hp (e ▸ hu)) (fun e => hp (prime_mem_conjPlace_asIdeal_iff.1 (e ▸ hu)))]
    exact one_mem _

def residualTerm (b : HeckeOperatorIndex₄ Z p W₀ w₁) (x : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Matrix (Fin dξ) (Fin dξ) (Res p) := rdM (A.term b x)

theorem residualTerm_mul_right (b : HeckeOperatorIndex₄ Z p W₀ w₁) {x q : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hx : ∀ r s, ‖A.term b x r s‖ ≤ 1) (hq : q ∈ IntegralAbovePSubgroup Z p) :
    A.residualTerm b (x * q) = A.residualTerm b x * A.rho q := by
  show rdM (_ • A.M.ξ0 (x * q)) = _
  rw [map_mul, ← Matrix.smul_mul]
  exact reduction_matrix_mul _ _ hx (A.M.intK q hq)

theorem residualTerm_mul_left (b : HeckeOperatorIndex₄ Z p W₀ w₁) {x q : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hx : ∀ r s, ‖A.term b x r s‖ ≤ 1) (hq : q ∈ IntegralAbovePSubgroup Z p) :
    A.residualTerm b (q * x) = A.rho q * A.residualTerm b x := by
  show rdM (_ • A.M.ξ0 (q * x)) = _
  rw [map_mul, ← Matrix.mul_smul]
  exact reduction_matrix_mul _ _ (A.M.intK q hq) hx

def Tr (b : HeckeOperatorIndex₄ Z p W₀ w₁) (F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : Fin dξ → Res p :=
  ∑ c ∈ b.J, A.residualTerm b (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) *ᵥ F (g * unitaryElementAtSplitPlace Z b.w (A.hS b.w) c)

theorem cmp₁_perm (b : HeckeOperatorIndex₄ Z p W₀ w₁) {q u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)}
    (h : ∀ v, v ≠ b.w → v ≠ cP b.w → cmp Z A.hS v q = cmp Z A.hS v u) : cmp Z A.hS w₁ q = cmp Z A.hS w₁ u :=
  h w₁ (A.operator_place_conditions b).2.1.symm (A.operator_place_conditions b).2.2.1.symm

theorem Tr_equiv (b : HeckeOperatorIndex₄ Z p W₀ w₁) (S : Subgroup (FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k))) (hSK : S ≤ EverywhereIntegralSubgroup Z)
    (hSq : ∀ u ∈ S, ∀ q ∈ EverywhereIntegralSubgroup Z, (∀ v, v ≠ b.w → v ≠ cP b.w → cmp Z A.hS v q = cmp Z A.hS v u) → q ∈ S)
    {F : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k) → Fin dξ → Res p} (hF : ∀ u ∈ S, ∀ g, F (g * u) = A.rho u⁻¹ *ᵥ F g)
    {u : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)} (hu : u ∈ S) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) :
    A.Tr b F (g * u) = A.rho u⁻¹ *ᵥ A.Tr b F g := by
  obtain ⟨σ, hσ⟩ := perm A.dec (hS := A.hS) (A.operator_place_conditions b).1 b.reps (hSK hu)
  simp only [Tr, ← Finset.sum_coe_sort b.J, Matrix.mulVec_sum, Matrix.mulVec_mulVec]
  refine Fintype.sum_equiv σ _ _ fun c => ?_
  obtain ⟨q, hq, e, -, hoff⟩ := hσ c
  have hqS := hSq u hu q hq hoff
  have hqi : q⁻¹ ∈ IntegralAbovePSubgroup Z p := inv_mem (level_KA_le_KP hq)
  have hui : u⁻¹ ∈ IntegralAbovePSubgroup Z p := inv_mem (level_KA_le_KP (hSK hu))
  rw [← A.residualTerm_mul_left b (A.term_int b (σ c).2) hui, mul_assoc, e, ← mul_assoc, hF q hqS, Matrix.mulVec_mulVec,
    ← A.residualTerm_mul_right b (A.term_int b c.2) hqi]
  congr 2
  rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul, e]

def cv (b : HeckeOperatorIndex₄ Z p W₀ w₁) : AutomorphyLiftingStatement.Ql p :=
  if b.w ∈ W₀ then sc (p := p) n κ W₀ b.w b.i * A.M.χ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) (UnitaryTraceFormula.tk b.w (2 * n + 1) b.i)⁻¹)
  else (b.J.card : AutomorphyLiftingStatement.Ql p)

theorem norm_characterEigenvalue_eq_one (b : HeckeOperatorIndex₄ Z p W₀ w₁) (hW : b.w ∈ W₀) : ‖A.cv b‖ = 1 := by
  obtain ⟨-, -, -, hi, -⟩ := A.operator_place_conditions b
  have hwp := (A.half.mem b.w (A.half.sub hW)).1
  have htri : (UnitaryTraceFormula.tk b.w (2 * n + 1) b.i)⁻¹.val.BlockTriangular id := by
    rw [uniformiserDiagonal_inv_val]; exact Matrix.blockTriangular_diagonal _
  obtain ⟨hor, hcard, -⟩ := upper_coset hi htri (one_mem _) (one_mem _) (by group)
  rw [cv, if_pos hW]
  refine (A.norm_term hW hwp hi htri hor hcard).1 fun j hj => ?_
  rw [uniformiserDiagonal_inv_val, Matrix.diagonal_apply_eq, if_pos hj, Units.val_inv_eq_inv_val, norm_inv, SymplecticTransfer.norm_unif, inv_inv]

theorem exists_cv_eq_algebraMap_padic (b : HeckeOperatorIndex₄ Z p W₀ w₁) : ∃ c : ℚ_[p], A.cv b = algebraMap ℚ_[p] (AutomorphyLiftingStatement.Ql p) c := by
  by_cases hW : b.w ∈ W₀
  · have htri : (UnitaryTraceFormula.tk b.w (2 * n + 1) b.i)⁻¹.val.BlockTriangular id := by
      rw [uniformiserDiagonal_inv_val]; exact Matrix.blockTriangular_diagonal _
    obtain ⟨c, hc⟩ := A.M.character_padic_blockTriangular b.w hW (A.hS b.w) _ htri
    refine ⟨(Ideal.absNorm b.w.asIdeal : ℚ_[p]) ^ ((κ - 1) * b.i * (2 * n + 1 - b.i) / 2) * c, ?_⟩
    rw [cv, if_pos hW, sc, if_pos hW, hc, map_mul, map_pow, map_natCast]
  · exact ⟨(b.J.card : ℚ_[p]), by rw [cv, if_neg hW, map_natCast]⟩

theorem norm_characterEigenvalue_le_one (b : HeckeOperatorIndex₄ Z p W₀ w₁) : ‖A.cv b‖ ≤ 1 := by
  by_cases hW : b.w ∈ W₀
  · exact (A.norm_characterEigenvalue_eq_one b hW).le
  · rw [cv, if_neg hW]; exact norm_natCast_le _

theorem Tr_psi (b : HeckeOperatorIndex₄ Z p W₀ w₁) (g : FiniteAdelicUnitaryGroup₃ k (UnitaryBaseChange.MatrixAlgebraWithInvolution₂ n k)) : A.Tr b A.psi g = rd (A.cv b) • A.psi g := by
  obtain ⟨hcc, -, -, hi, hor⟩ := A.operator_place_conditions b
  by_cases hW : b.w ∈ W₀
  swap
  · have hp : (p : 𝓞 k) ∉ b.w.asIdeal := hor.resolve_left hW
    have hK : ∀ c, unitaryElementAtSplitPlace Z b.w (A.hS b.w) c ∈ IntegralAbovePSubgroup Z p := fun c u hu => by
      rw [A.dec.off b.w (A.hS b.w) hcc c u (fun e => hp (e ▸ hu)) (fun e => hp (prime_mem_conjPlace_asIdeal_iff.1 (e ▸ hu)))]
      exact one_mem _
    rw [cv, if_neg hW, Tr, reduction_natCast₂]
    rw [Finset.sum_congr rfl (g := fun _ => A.psi g) fun c _ => by
      show rdM (sc (p := p) n κ W₀ b.w b.i • A.M.ξ0 _) *ᵥ _ = _
      rw [sc, if_neg hW, one_smul, A.psi_equiv (hK c), Matrix.mulVec_mulVec]
      show (A.rho _ * A.rho _) *ᵥ _ = _
      rw [← A.rho_mul (hK c) (inv_mem (hK c)), mul_inv_cancel, A.rho_one, Matrix.one_mulVec]]
    rw [Finset.sum_const, Nat.cast_smul_eq_nsmul]
  obtain ⟨β, u₀, hβ, hu₀, e₀⟩ := A.exists_iwasawa_decomposition₁₁ (g₀⁻¹ * g)
  have eg : g = g₀ * β * u₀ := by rw [mul_assoc, ← e₀, mul_inv_cancel_left]
  rw [eg, A.Tr_equiv b (EverywhereIntegralSubgroup Z) le_rfl (fun _ _ q hq _ => hq) (fun u hu g => A.psi_equiv (level_KA_le_KP hu) g) hu₀,
    A.psi_equiv (level_KA_le_KP hu₀), ← Matrix.mulVec_smul]
  congr 1
  have hwp := (A.half.mem b.w (A.half.sub hW)).1
  have hrep := b.reps
  simp only [IsHeckeCosetRepresentatives, if_pos hW] at hrep
  set t := UnitaryTraceFormula.tk b.w (2 * n + 1) b.i with ht
  obtain ⟨c₀, ⟨hc₀, hc₀'⟩, huq⟩ := hrep.2 1 (one_mem _) 1 (one_mem _)
  rw [one_mul, mul_one] at hc₀' huq
  have hv : A.psi (g₀ * β) = rdV A.M.v := by
    rw [A.psi_eq (β := β) (u := 1) hβ (one_mem _) (by group), inv_one, A.rho_one, Matrix.one_mulVec]
  have key : ∀ c ∈ b.J, A.residualTerm b (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) *ᵥ A.psi (g₀ * β * unitaryElementAtSplitPlace Z b.w (A.hS b.w) c) =
      (if c = c₀ then rd (A.cv b) else 0) • rdV A.M.v := by
    intro c hc
    obtain ⟨β', u', hβ', hu', e'⟩ := A.exists_iwasawa_decomposition₁₁ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c)
    have hb : (cmp Z A.hS b.w β').val.BlockTriangular id := A.up_iff.1 hβ' b.w (A.half.sub hW)
    have hk : cmp Z A.hS b.w u' ∈ SymplecticTransfer.IntegralGLSubgroup b.w (Fin (2 * n + 1)) := (cmp_mem_integralGLSubgroup Z A.hS _ _).2 (hu' _)
    obtain ⟨x, hx, y, hy, ec⟩ := hrep.1 c hc
    have ecb : c = cmp Z A.hS b.w β' * cmp Z A.hS b.w u' := by rw [← map_mul, ← e', A.dec.cmp_j b.w hcc]
    obtain ⟨hor', hcard, hlast⟩ := upper_coset hi hb hx (mul_mem hy (inv_mem hk)) (by
      calc cmp Z A.hS b.w β' = c * (cmp Z A.hS b.w u')⁻¹ := by rw [ecb]; group
        _ = _ := by rw [ec, ← ht]; group)
    rw [A.psi_eq (β := β * β') (u := u') (A.up_mul hβ hβ') (level_KA_le_KP hu') (by rw [e']; group), Matrix.mulVec_mulVec,
      ← A.residualTerm_mul_right b (A.term_int b hc) (inv_mem (level_KA_le_KP hu')),
      show unitaryElementAtSplitPlace Z b.w (A.hS b.w) c * u'⁻¹ = β' by rw [e']; group]
    obtain ⟨h, hh1, hh2, eh⟩ := A.dec.split b.w (A.hS b.w) hcc β'
    change β' = unitaryElementAtSplitPlace Z b.w (A.hS b.w) (cmp Z A.hS b.w β') * h at eh
    set bb := cmp Z A.hS b.w β' with hbb
    have hjU : Up Z P (unitaryElementAtSplitPlace Z b.w (A.hS b.w) bb) := by
      rw [A.up_iff]
      intro v hv
      by_cases h1 : v = b.w
      · subst h1; rw [A.dec.cmp_j _ hcc]; exact hb
      · rw [A.dec.cmp_off hcc _ h1 (fun e => (A.half.mem b.w (A.half.sub hW)).2 (e ▸ hv))]
        simp [Matrix.blockTriangular_one]
    have hhU : Up Z P h := by
      have := A.up_mul (A.up_inv hjU) hβ'
      rwa [eh, inv_mul_cancel_left] at this
    have hhK : IsIntegralAboveP₂ Z p h := by
      intro v hv
      by_cases h1 : v = b.w
      · subst h1; rw [hh1]; exact one_mem _
      by_cases h2 : v = cP b.w
      · subst h2; rw [hh2]; exact one_mem _
      have e1 : h = (unitaryElementAtSplitPlace Z b.w (A.hS b.w) bb)⁻¹ * (unitaryElementAtSplitPlace Z b.w (A.hS b.w) c * u'⁻¹) := by
        rw [show unitaryElementAtSplitPlace Z b.w (A.hS b.w) c * u'⁻¹ = β' by rw [e']; group, eh, inv_mul_cancel_left]
      rw [e1]
      simpa [A.dec.off b.w (A.hS b.w) hcc _ v h1 h2] using inv_mem (hu' v)
    have hχ := A.M.χ_one h hhU hhK
    set a := sc (p := p) n κ W₀ b.w b.i * A.M.χ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) bb) with hadef
    have hterm : A.term b β' *ᵥ A.M.v = (a * A.M.χ h) • A.M.v := by
      show (sc (p := p) n κ W₀ b.w b.i • A.M.ξ0 β') *ᵥ A.M.v = _
      rw [Matrix.smul_mulVec, A.M.hv β' hβ', smul_smul, hadef, mul_assoc,
        ← A.chi_mul hjU hhU, ← eh]
    have hint : ∀ r s, ‖A.term b β' r s‖ ≤ 1 := by
      have e1 : β' = unitaryElementAtSplitPlace Z b.w (A.hS b.w) c * u'⁻¹ := by rw [e']; group
      intro r s
      show ‖(sc (p := p) n κ W₀ b.w b.i • A.M.ξ0 β') r s‖ ≤ 1
      rw [e1, map_mul, ← Matrix.smul_mul]
      exact norm_mul_le' _ _ (A.term_int b hc) (A.M.intK _ (inv_mem (level_KA_le_KP hu'))) r s
    obtain ⟨hge, hlt⟩ := A.norm_term hW hwp hi hb hor' hcard
    have ha1 : ‖a‖ ≤ 1 := by
      by_cases hf : ∀ j : Fin (2 * n + 1), j.val < b.i → ‖bb.val j j‖ = SymplecticTransfer.qv b.w
      · exact (hge hf).le
      · exact (hlt hf).le
    have hχle : ‖A.M.χ h‖ ≤ 1 := by
      have := IsUltrametricDist.norm_add_le_max (A.M.χ h - 1) 1
      rw [sub_add_cancel, norm_one] at this
      exact this.trans (max_le hχ.le le_rfl)
    show rdM (A.term b β') *ᵥ rdV A.M.v = _
    rw [← reduction_mulVec₂ _ _ hint A.M.v_le, hterm]
    funext r
    show rd (a * A.M.χ h * A.M.v r) = (if c = c₀ then rd (A.cv b) else 0) * rd (A.M.v r)
    rw [reduction_mul₅ (by rw [norm_mul]; exact mul_le_one₀ ha1 (norm_nonneg _) hχle) (A.M.v_le r), reduction_mul₅ ha1 hχle,
      (reduction_eq_iff_norm_sub_lt_one hχle norm_one.le).2 hχ, reduction_one₄, mul_one]
    congr 1
    by_cases hf : ∀ j : Fin (2 * n + 1), j.val < b.i → ‖bb.val j j‖ = SymplecticTransfer.qv b.w
    · have hc0 : c = c₀ := huq c ⟨hc, by
        have := mul_mem (hlast hf) hk
        rw [mul_assoc, ← ecb] at this
        simpa using inv_mem this⟩
      have htb := hlast hf
      have hsplit : bb = t⁻¹ * (t * bb) := by group
      have htU : Up Z P (unitaryElementAtSplitPlace Z b.w (A.hS b.w) t⁻¹) := by
        rw [A.up_iff]
        intro v hv
        by_cases h1 : v = b.w
        · subst h1; rw [A.dec.cmp_j _ hcc, ht, uniformiserDiagonal_inv_val]; exact Matrix.blockTriangular_diagonal _
        · rw [A.dec.cmp_off hcc _ h1 (fun e => (A.half.mem b.w (A.half.sub hW)).2 (e ▸ hv))]
          simp [Matrix.blockTriangular_one]
      have htbU : Up Z P (unitaryElementAtSplitPlace Z b.w (A.hS b.w) (t * bb)) := by
        have := A.up_mul (A.up_inv htU) hjU
        rwa [← A.dec.inv _ hcc, inv_inv, ← A.dec.mul _ _ hcc] at this
      have htbK : IsIntegralAboveP₂ Z p (unitaryElementAtSplitPlace Z b.w (A.hS b.w) (t * bb)) := fun v _ => A.dec.unitaryElementAtSplitPlace_mem_integralAdelicSubgroup A.hS hcc htb v
      have h1 := A.M.χ_one _ htbU htbK
      have hχle' : ‖A.M.χ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) (t * bb))‖ ≤ 1 := by
        have := IsUltrametricDist.norm_add_le_max (A.M.χ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) (t * bb)) - 1) 1
        rw [sub_add_cancel, norm_one] at this
        exact this.trans (max_le h1.le le_rfl)
      rw [if_pos hc0, hadef, hsplit, A.dec.mul _ _ hcc, A.chi_mul htU htbU, ← mul_assoc,
        show sc (p := p) n κ W₀ b.w b.i * A.M.χ (unitaryElementAtSplitPlace Z b.w (A.hS b.w) t⁻¹) = A.cv b by rw [cv, if_pos hW],
        reduction_mul₅ (A.norm_characterEigenvalue_le_one b) hχle', (reduction_eq_iff_norm_sub_lt_one hχle' norm_one.le).2 h1, reduction_one₄, mul_one]
    · rw [if_neg, norm_lt_one_iff ha1]
      · exact hlt hf
      · rintro rfl
        refine hf fun j hj => ?_
        have htb : t * bb ∈ SymplecticTransfer.IntegralGLSubgroup b.w (Fin (2 * n + 1)) := by
          have := mul_mem (inv_mem hc₀') (inv_mem hk)
          rw [ecb] at this
          simpa [mul_assoc] using this
        have hn : ∀ j : Fin (2 * n + 1), b.i ≤ j.val → ‖bb.val j j‖ ≠ SymplecticTransfer.qv b.w := fun j hj e => by
          have h1 := (SymplecticTransfer.mem_integralGLSubgroup.1 htb).1 j j
          rw [Units.val_mul, ht, uniformiserDiagonal_val, Matrix.diagonal_mul, if_neg (not_lt.2 hj), one_mul, e] at h1
          exact absurd h1 (not_le.2 (SymplecticTransfer.one_lt_residueCard₇ b.w))
        by_contra hne
        have hsub : (Finset.univ.filter fun j => ‖bb.val j j‖ = SymplecticTransfer.qv b.w) ⊆
            (Finset.univ.filter fun j : Fin (2 * n + 1) => j.val < b.i).erase j := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase] at hr ⊢
          exact ⟨fun e => hne (e ▸ hr), not_le.1 fun h => hn r h hr⟩
        have := Finset.card_le_card hsub
        rw [hcard, Finset.card_erase_of_mem (by simp [hj]), Fin.card_filter_val_lt, min_eq_right hi] at this
        omega
  rw [Tr, Finset.sum_congr rfl key, hv]
  simp [ite_smul, Finset.sum_ite_eq', hc₀]

end PGroupSetting
end ArtinAllFieldsProofs.ResidualEigenfunction
