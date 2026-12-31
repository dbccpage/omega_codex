import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.CartanBruhatDecomposition
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryLift.Wh
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer
open LocalHarmonicAnalysis.GelfandKazhdan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {v : V E} {ψ : Psi v}
theorem det_int {X : MM n (SemilocalCompletion v)} (h : ∀ a b, ‖X a b‖ ≤ 1) : ‖X.det‖ ≤ 1 := semilocalCompletion_norm_le_iff.2 fun w => by
  rw [(evO w).map_det]
  exact IsIntegralMatrix₃.det (v := w.1) fun a b => (norm_semilocalEval_le w _).trans (h a b)
theorem IsCayleyTransform.K {X : MM n (SemilocalCompletion v)} {y} (h : SU X) (c : IsCayleyTransform X y) (i : ∀ a b, ‖X a b‖ ≤ 1) : y ∈ OddUnitaryIntegralPoints n v := by
  have s : ∀ {x y : SemilocalCompletion v}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x - y‖ ≤ 1 := fun a b => by
    rw [sub_eq_add_neg]; exact localAlgebra_norm_add_le a (by rwa [norm_neg])
  have d : ∀ a b, ‖(X - sig X) a b‖ ≤ 1 := fun a b => s (i a b) (by rw [sig_apply, norm_star]; exact i _ _)
  refine mem_K.2 fun a b => ?_
  rw [c.eq h, ← one_mul (1 : ℝ)]
  refine norm_semilocal_matrix_mul_apply_le zero_le_one zero_le_one (fun a b => localAlgebra_norm_add_le (one_int a b) (d a b)) (fun a b => ?_) a b
  rw [adjugate_apply]
  refine det_int fun i j => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact s (one_int _ _) (d _ _)
def IsDiagonalWithExponents (t : LocalOddUnitary n v) (l : Ov v → FlagIndex n → ℤ) : Prop :=
  (∀ a, Sg t a a) ∧ ∀ w a, ‖evO w (M t a a)‖ = qv w.1 ^ (-l w a)
theorem isMonomialElement_one_of_diagonal {t : LocalOddUnitary n v} (h : ∀ a, Sg t a a) : IsMonomialElement t 1 := fun w a b e => by rw [h a b e, map_zero]
theorem exists_isDiagonalWithExponents {t : LocalOddUnitary n v} (h : ∀ a, Sg t a a) : ∃ l, IsDiagonalWithExponents t l := by
  choose k hk using fun w a => exists_norm_zpow ((isMonomialElement_one_of_diagonal h).ne w a)
  exact ⟨-k, h, fun w a => by simpa using hk w a⟩
theorem IsDiagonalWithExponents.K {t : LocalOddUnitary n v} {l} (h : IsDiagonalWithExponents t l) (w : Ov v) : (tμ _ w.1 (l w))⁻¹ * toGL w t ∈ IntegralGLSubgroup w.1 _ := by
  have e : ((tμ _ w.1 (l w))⁻¹ * toGL w t).val = diagonal fun a => ((unif w.1 ^ l w a)⁻¹).val * evO w (M t a a) := by
    ext a b
    rw [tμ, ← diagonalGL_inv₃, Units.val_mul, diagonalGL_val, diagonal_mul, toGL_val, diagonal_apply]
    split_ifs with z
    · rw [z]; rfl
    · rw [h.1 a b (Ne.symm z), map_zero, mul_zero]
  have o : ∀ a, ‖((unif w.1 ^ l w a)⁻¹).val * evO w (M t a a)‖ = 1 := fun a => by
    rw [norm_mul, ← _root_.zpow_neg, norm_unif_zpow, h.2, ← zpow_add₀ (residueCard_ne_zero₄ _)]; simp
  refine mem_integralGL_iff_norm_det.2 ⟨fun a b => ?_, by rw [e, det_diagonal, norm_prod]; exact Finset.prod_eq_one fun a _ => o a⟩
  rw [e, diagonal_apply]; split_ifs
  exacts [(o a).le, by simp]
theorem K_to (w : Ov v) {k : LocalOddUnitary n v} (h : k ∈ OddUnitaryIntegralPoints n v) : toGL w k ∈ IntegralGLSubgroup w.1 _ :=
  mem_integralGLSubgroup.2 ⟨fun a b => (norm_semilocalEval_le w _).trans (mem_K.1 h a b),
    fun a b => by rw [← map_inv]; exact (norm_semilocalEval_le w _).trans (mem_K.1 (inv_mem h) a b)⟩
theorem singleEntry_of_offDiagonal_eq_zero {t : LocalOddUnitary n v} (h : ∀ i j, i ≠ j → mat t i j = 0) (a) : Sg t a a := fun b e =>
  h _ _ ((ixE n).symm.injective.ne e.symm)
theorem sph (I : IwasawaProperties n v) (h : IsUnramifiedAdditiveDatum ψ) (o : Odd ψ) : LocalHarmonicAnalysis.SphOne (OddUnitaryBorelRadical n (SemilocalCompletion v) : Set (LocalOddUnitary n v)) (inverseGenericCharacter ψ) (OddUnitaryIntegralPoints n v) := by
  intro 𝒲 H W m h0 hK h1
  choose t ht using fun l : {l : Ov v → FlagIndex n → ℤ // ∃ t : LocalOddUnitary n v, IsDiagonalWithExponents t l} => l.2
  refine h0 (sph_ind (K := OddUnitaryIntegralPoints n v) (N := OddUnitaryBorelRadical n (SemilocalCompletion v)) (κ := inverseGenericCharacter ψ) t (fun l => ∀ w, Antitone (l.1 w))
    (fun l => ∑ w, (hI (l.1 w)).toNat) (fun g => ?_) (fun μ hμ => ?_)
    (fun μ ν hμ hν u hu k hk k' hk' e => ?_) (H.1.2.2.1 W m) (H.2 W m) hK
    (sph_zero isOpen_oddIntegralSubgroup tau_antiInvolution tau_K tau_mem_doubleCoset H.1 m h0 hK h1))
  · obtain ⟨x, hx, μ, ε, k, hk, rfl⟩ := I.2.2.1 g
    obtain ⟨l, hl⟩ := exists_isDiagonalWithExponents (t := mG (tA μ) * anisotropicDiagonalElement ε) fun a => (singleEntry_of_offDiagonal_eq_zero (by
      show ∀ i j, i ≠ j → fromBlocks (fromBlocks (diagonal fun i => (tU μ i).val) 0 0
        (diagonal fun i => ((tU μ i)⁻¹).val)ᴴ) 0 0 1 i j = 0
      rintro ((i | i) | i) ((j | j) | j) e <;> simp_all [eq_comm (a := j)]) a).mul (singleEntry_of_offDiagonal_eq_zero (by
      rintro (i | i) (j | j) e <;> simp_all [anisotropicDiagonalElement, mkU, mat]) a)
    refine ⟨x, hx, ⟨l, _, hl⟩, (t ⟨l, _, hl⟩)⁻¹ * (mG (tA μ) * anisotropicDiagonalElement ε) * k, mul_mem (K_of (chosenPlaceAbove₂ v) ?_) hk, by group⟩
    simpa [mul_assoc] using mul_mem (inv_mem ((ht ⟨l, _, hl⟩).K (chosenPlaceAbove₂ v))) (hl.K (chosenPlaceAbove₂ v))
  · obtain ⟨w, hw⟩ := not_forall.1 hμ
    obtain ⟨a, b, e, l⟩ := not_anti hw
    obtain ⟨x, hx, h1⟩ := (o w).2.2
    have ab : a < b := by show (a : ℕ) < b; omega
    have mn := isMonomialElement_one_of_diagonal (ht μ).1
    have n1 : evO w (M (t μ) a a) ≠ 0 := mn.ne w a
    have n2 : evO w (M (t μ) b b) ≠ 0 := mn.ne w b
    have n3 : ‖dl (Fv E w.1) a‖ = 1 := by unfold dl; split_ifs <;> simp
    have n4 : dl (Fv E w.1) a ≠ 0 := norm_ne_zero_iff.1 (by simp [n3])
    obtain ⟨c, hc⟩ : ∃ c, c = x * evO w (M (t μ) b b) / (2 * dl _ a * evO w (M (t μ) a a)) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ := exists_isCayleyTransform (SU.single ab (singleTerm₂ w c))
    have hy' := hy.conj (t μ)
    erw [mn.single w a b c] at hy'
    refine ⟨y, hy.K (SU.single ab _) fun i j => semilocalCompletion_norm_le_iff.2 fun u => ?_, (hy'.N (SU.single ab _)).1, ?_⟩
    · rw [single_apply]
      split_ifs
      swap; · simp
      by_cases z : u = w
      swap; · simp [eval_single_eq_zero_of_ne z]
      subst z
      have := small_c hx (show 0 < μ.1 u b - μ.1 u a by omega)
      rw [norm_mul, norm_unif_zpow, neg_sub, zpow_sub₀ (residueCard_ne_zero₄ _)] at this
      rw [eval_single_same, hc, norm_div, norm_mul, norm_mul, norm_mul, (o u).1, n3, (ht μ).2, (ht μ).2, _root_.zpow_neg, _root_.zpow_neg]
      refine le_of_eq_of_le ?_ this
      have := residueCard_ne_zero₄ u.1
      field_simp
    · rw [inverseGenericCharacter, psi_root h ab w _ hy', if_pos e]
      have : 2 * dl _ a * (evO w (M (t μ) a a) * (evO w (M (t μ) b b))⁻¹ * c) = x := by rw [hc]; field_simp
      erw [this]
      simpa using fun z => h1 (Circle.ext z)
  · have T : ∀ w, (ν.1 w = μ.1 w ∧ ∀ a b : FlagIndex n, (b : ℕ) = a + 1 → ‖evO w (M u a b)‖ ≤ 1) ∨
        (hI (ν.1 w)).toNat < (hI (μ.1 w)).toNat := fun w => by
      have kk := mul_mem (mul_mem ((ht μ).K w) (inv_mem (K_to w hk'))) (inv_mem ((ht ν).K w))
      have e0 := congrArg (toGL w) e
      simp only [map_mul] at e0
      have e' : toGL w u * tμ _ w.1 (ν.1 w) = toGL w k * tμ _ w.1 (μ.1 w) * ((tμ _ w.1 (μ.1 w))⁻¹ * toGL w (t μ) *
          (toGL w k')⁻¹ * ((tμ _ w.1 (ν.1 w))⁻¹ * toGL w (t ν))⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_inv_cancel_right, e0]; group
      have uu : UniT (toGL w u) := fun a b l => by
        rw [toGL_val, mem_N.1 hu a b l]; simp [one_apply, apply_ite (evO w)]
      generalize (tμ _ w.1 (μ.1 w))⁻¹ * toGL w (t μ) * (toGL w k')⁻¹ * ((tμ _ w.1 (ν.1 w))⁻¹ * toGL w (t ν))⁻¹ = κ at kk e'
      have d := congrArg (fun g : GL (FlagIndex n) (Fv E w.1) => ‖g.val.det‖) e'
      simp only [Units.val_mul, det_mul, norm_mul, norm_det_integralGLSubgroup kk, norm_det_integralGLSubgroup (K_to w hk), uu.det, norm_det_tμ,
        norm_one, one_mul, mul_one, zpow_right_inj₀ (residueCard_pos₃ _) (one_lt_residueCard₇ _).ne', neg_inj] at d
      exact tri_mat (hμ w) (hν w) uu (mem_integralGLSubgroup.1 (K_to w hk)).1 (mem_integralGLSubgroup.1 kk).1 (congrArg Units.val e') d
    by_cases z : ∀ w, ¬ (hI (ν.1 w)).toNat < (hI (μ.1 w)).toNat
    · refine .inl ⟨Subtype.ext (funext fun w => ((T w).resolve_right (z w)).1), ?_⟩
      rw [inverseGenericCharacter, semilocalChar_eq_one_of_norm_le_one o, inv_one]
      rw [whittakerArg_eq_flagMatrix]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun a _ =>
        IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun b _ => ?_
      split_ifs with e
      exacts [semilocalCompletion_norm_le_iff.2 fun w => ((T w).resolve_right (z w)).2 a b e.1, by simp]
    · push Not at z
      obtain ⟨w, z⟩ := z
      exact .inr (Finset.sum_lt_sum (fun w _ => (T w).elim (fun x => by rw [x.1]) le_of_lt) ⟨w, by simp, z⟩)
end UnitaryLift.Wh
namespace UnitaryLift
theorem tSphOne (hI : IwasawaPropertiesAll) : TSphOne := by
  intro E _ _ _ n v ψ hn h o
  have := Wh.sph (hI E n v ψ hn h) h o
  refine ⟨this, fun 𝒲 H W m W' m' a b => sub_eq_zero.1 (not_not.1 fun z => this 𝒲 H _ (sub_mem m m') z
    (fun k hk => ?_) (by simp [a.1, b.1]))⟩
  funext g
  exact congrArg₂ (· - ·) (congrFun (a.2 k hk) g) (congrFun (b.2 k hk) g)
end UnitaryLift
