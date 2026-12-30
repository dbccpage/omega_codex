import Gln.AnabelianGeometry.Foundations.HeckeAlgebras.HeckeKernels.KernelTrace
import Gln.AnabelianGeometry.Foundations.TraceFormula.LiftedWeights.Part03
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

theorem linearIndependent_iterates_of_irreducible (φ : (Fin k → K) → Fin k → K) (σ : K → K) (ha : ∀ v w, φ (v + w) = φ v + φ w) (hs : ∀ c v, φ (c • v) = σ c • φ v) (h0 : φ 0 = 0)
    (H : ∀ Y : Submodule K (Fin k → K), (∀ v ∈ Y, φ v ∈ Y) → Y = ⊥ ∨ Y = ⊤) {v} (hv : v ≠ 0) (n : ℕ) (hn : n ≤ k) :
    LinearIndependent K fun j : Fin n => φ^[j] v := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
    refine linearIndependent_finSucc'.2 ⟨ih (by omega), fun hm => ?_⟩
    have m : ∀ j ≤ n, φ^[j] v ∈ Submodule.span K (Set.range fun j : Fin n => φ^[j] v) := fun j hj => by
      rcases hj.eq_or_lt with rfl | h
      exacts [hm, Submodule.subset_span ⟨⟨j, h⟩, rfl⟩]
    refine (H (Submodule.span K (Set.range fun j : Fin n => φ^[j] v)) ?c).elim (fun e => ?_) fun e => ?_
    rotate_left
    · exact hv (by simpa [e] using m 0 n.zero_le)
    · have := finrank_span_eq_card (ih (by omega))
      rw [e] at this
      simp at this
      omega
    · intro w hw
      induction hw using Submodule.span_induction with
      | mem w h => obtain ⟨j, rfl⟩ := h; simpa only [iterate_succ_apply'] using m (j + 1) j.2
      | zero => rw [h0]; exact zero_mem _
      | add a b _ _ p q => rw [ha]; exact add_mem p q
      | smul c a _ p => rw [hs]; exact Submodule.smul_mem _ _ p

def HasEntriesPoleBounded (F : B.HDiv ka K) (u : Fam ka K k) : Prop := ∀ V t, B.IsUnif V t → (u V).val ∈ BoundedValuationMatrices k V (V.1.valuation t ^ (-F V))

theorem mem_boundedValuationMatrices_of_ne_zero {V : P ka K} {j : ℤ} {c : GL (Fin k) K} (hj : j = 1 ∨ j = -1) (h : (fj V j c : Om) ≠ 0) {t} (ht : B.IsUnif V t) :
    c.val ∈ BoundedValuationMatrices k V (V.1.valuation t ^ (-1 : ℤ)) := fun a b => by
  rcases hj with rfl | rfl
  · obtain ⟨M, hM, -⟩ := exists_integral_matrix_of_fp_ne_zero (by simpa [fj] using h : (fp V 1 c : Om) ≠ 0)
    rw [← hM]
    exact ((V.1.valuation_le_one_iff _).2 (M a b).2).trans (by simpa using FunctionFieldLFunctionRoots.valuation_zpow_anti_of_isUnif ht (show (-1 : ℤ) ≤ 0 by omega))
  · obtain ⟨M, hM, hd⟩ := exists_integral_matrix_of_fp_ne_zero (by simpa [fj] using h : (fp V 1 c⁻¹ : Om) ≠ 0)
    have e : c⁻¹.val.det • c.val = M.adjugate.map V.1.subtype := by
      have := V.1.subtype.map_adjugate M
      simp only [RingHom.mapMatrix_apply] at this
      rw [this, hM, ← one_mul c.val, ← smul_mul_assoc, ← adjugate_mul, mul_assoc, Units.inv_mul, mul_one]
    have e2 := congrArg V.1.valuation (congrFun (congrFun e a) b)
    rw [Matrix.smul_apply, smul_eq_mul, map_mul, hd t ht, zpow_one] at e2
    rw [_root_.zpow_neg_one, ← one_div, le_div_iff₀ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht), mul_comm, e2]
    exact (V.1.valuation_le_one_iff _).2 (M.adjugate a b).2

theorem exists_hasEntriesPoleBounded_of_kr_ne_zero {Φ : Fam ka K k → Om} {F₀} (H : ∀ u, IsAdelicFamily u → Φ u ≠ 0 → HasEntriesPoleBounded F₀ u) (l : List (P ka K × ℤ)) (hl : ∀ a ∈ l, a.1.deg = 1 ∧ (a.2 = 1 ∨ a.2 = -1)) :
    ∀ u, IsAdelicFamily u → kr l Φ u ≠ 0 → ∃ F : B.HDiv ka K, F.deg = F₀.deg + l.length ∧ HasEntriesPoleBounded F u := by
  induction l with
  | nil => exact fun u a b => ⟨F₀, by simp, H u a b⟩
  | cons a l ih =>
    intro u hu h
    obtain ⟨V, j⟩ := a
    obtain ⟨c, p, q⟩ := exists_fj_ne_zero_of_kr_cons_ne_zero h
    obtain ⟨F, e, hF⟩ := ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) _ (isAdelicFamily_mulSingle_inv_mul hu _ _) q
    obtain ⟨d1, d2⟩ := hl _ List.mem_cons_self
    refine ⟨Finsupp.single V 1 + F, by rw [FunctionFieldLFunctionRoots.divisor_deg_add₇, FunctionFieldLFunctionRoots.divisor_deg_single₆, e, d1]; simp; ring, fun W t ht => ?_⟩
    have := hF W t ht
    by_cases w : W = V
    · subst w
      have := mul_mem_boundedValuationMatrices (mem_boundedValuationMatrices_of_ne_zero d2 p ht) this
      rw [← zpow_add₀ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht).ne', ← Units.val_mul] at this
      simpa [add_comm] using this
    · simpa [w] using this

theorem not_linearIndependent_of_sum_deg_lt [Finite ka] (hF : B.IsFunField ka K) {g : Fam ka K k} {d} (hd : IsDeg g d) (E : Fin k → B.HDiv ka K) (w : Fin k → Fin k → K)
    (hw : ∀ j i, (fun V => ((g V)⁻¹.val *ᵥ w j) i) ∈ PadicSections.K.RrA (E j)) (he : ∑ j, (E j).deg < d) : ¬ LinearIndependent K w := by
  intro h
  obtain ⟨D, rfl, hD⟩ := hd
  have h1 : (of w)ᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact (isUnit_iff_isUnit_det _ |>.1 (linearIndependent_rows_iff_isUnit.1 h)).ne_zero
  have h2 := (FunctionFieldLFunctionRoots.base_holds ka K hF).2.2.1 (∑ j, E j - D) (by
    rw [FunctionFieldLFunctionRoots.divisor_deg_sub₇]; exact sub_neg.2 ((map_sum (B.degHom ka K) _ _).trans_lt he))
  refine h1 ((Submodule.mem_bot ka).1 (h2 ▸ Submodule.subset_span fun V t ht => ?_))
  have p := (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht).ne'
  rw [← Units.mul_inv_cancel_left (g V) (of w)ᵀ, det_mul, map_mul, hD V t ht, Finsupp.sub_apply, neg_sub, sub_eq_add_neg, zpow_add₀ p]
  refine mul_le_mul' le_rfl ?_
  rw [det_apply']
  refine Valuation.map_sum_le _ fun s _ => ?_
  have : V.1.valuation t ^ (-(∑ j, E j) V) = 1 * ∏ j, V.1.valuation t ^ (-E j V) := by
    rw [Finsupp.finsetSum_apply, one_mul, ← Finset.sum_neg_distrib]
    exact (map_prod (zpowersHom _ (Units.mk0 _ p)) (fun j => Multiplicative.ofAdd (-E j V)) Finset.univ |> congrArg Units.val |> fun e => by simpa using e)
  rw [this, map_mul, map_prod]
  exact mul_le_mul' ((V.1.valuation_le_one_iff _).2 (intCast_mem _ _)) (Finset.prod_le_prod' fun j _ => hw j (s j) V t ht)

variable {X : Ce ka K}
theorem exists_divisor_twisted_mulVec_mem (h : E0) (hX : X.IsValidConstantExtension) {g : ExtendedMatrixFamily X k} {δ : G X k} {F} (hF : HasEntriesPoleBounded F (g⁻¹ * cst δ * tf X g)) (E : B.HDiv X.kb X.L) :
    ∃ E' : B.HDiv X.kb X.L, E'.deg = E.deg + F.deg ∧ ∀ v, (∀ i, (fun V => ((g V)⁻¹.val *ᵥ v) i) ∈ PadicSections.K.RrA E) →
      ∀ i, (fun V => ((g V)⁻¹.val *ᵥ (δ.val *ᵥ (X.θ ∘ v))) i) ∈ PadicSections.K.RrA E' := by
  have hb := pl_bijective h hX
  obtain ⟨-, n1, -, -, -, h3, h4⟩ := h ka K X ℚ 1 hX le_rfl
  refine ⟨Finsupp.equivMapDomain (Equiv.ofBijective _ hb).symm E + F, ?_, fun v hv i V t ht => ?_⟩
  · rw [FunctionFieldLFunctionRoots.divisor_deg_add₇, add_left_inj, B.HDiv.deg, Finsupp.sum_equivMapDomain]
    refine Finsupp.sum_congr fun V _ => ?_
    obtain ⟨V, rfl⟩ := hb.2 V
    obtain ⟨x, hx, -⟩ := (h3 V).1
    have a := (((h4 x).2.1 V hx).1).trans ((h4 x).2.1 _ (ov_pl_iterate_of_comap (pl_eq_comap_theta₂ h hX) hx 1)).1.symm
    rw [Equiv.ofBijective_symm_apply_apply, Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left _ n1) a]; rfl
  · have e : (g V)⁻¹.val *ᵥ (δ.val *ᵥ (X.θ ∘ v)) = ((g⁻¹ * cst δ * tf X g : ExtendedMatrixFamily X k) V).val *ᵥ (X.θ ∘ ((g (pl X V))⁻¹.val *ᵥ v)) := by
      rw [twist_comp_mulVec, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, map_inv]
      simp [tf, cst]
    have q := hF V t ht
    show V.1.valuation (((g V)⁻¹.val *ᵥ (δ.val *ᵥ (X.θ ∘ v))) i) ≤ V.1.valuation t ^ (-(E (pl X V) + F V))
    rw [e, neg_add_rev, zpow_add₀ (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ ht).ne']
    obtain ⟨s, hs, rfl⟩ := exists_isUnif_pl_theta_eq h hX ht
    rw [mulVec, dotProduct]
    refine Valuation.map_sum_le V.1.valuation fun c _ => ?_
    rw [map_mul]
    refine mul_le_mul' (q i c) ?_
    have := hv c _ s hs
    rw [← map_zpow₀, ← valuation_map_le_iff_of_comap_eq₂ _ (pl_eq_comap_theta₂ h hX V).symm, map_zpow₀, map_zpow₀] at this
    exact this

theorem pole_bound_of_constantExtension : E0 → E1 → ClosureApproximationDescent → NoSectionVanishingOnLargeDivisor := by
  intro h h1 hB ka K _ _ _ Om _ k D r d s hD
  refine ⟨-|d| - 1 - k * (|D.M * r * D.z.deg| + s), ?_⟩
  rintro X up dn Φ g δ E E' v hX - hl hs ⟨W', -, H⟩ hI hg hd h0 hP he hv
  by_contra v0
  have hk : 1 ≤ k := Nat.pos_of_ne_zero (by rintro rfl; exact v0 (Subsingleton.elim _ _))
  have := hX.1
  obtain ⟨b, hb, -⟩ := exists_place_map_ov_iff_finite_fibers h hX
  have hb' := fun V => (hb _ V).2 rfl
  obtain ⟨E₁, a1, a2, -⟩ := (h1 ka K X ℚ k hX hk).1 E
  obtain rfl : E₁ = E' := Finsupp.ext fun V => (a1 _ V (hb' V)).trans (hP _ V (hb' V)).symm
  obtain ⟨F₀, e1, e2, -⟩ := (h1 ka K X ℚ k hX hk).1 (Finsupp.single D.z (D.M * r))
  refine (exists_hasEntriesPoleBounded_of_kr_ne_zero (Φ := Φ) (F₀ := F₀) (fun u hu z V t ht a c => ?_) (lgs up dn) (fun a ha => ?_) _ (ad_inv_mul_cst_mul_tf h hX hk hg δ) h0).elim fun F ⟨f1, f2⟩ => ?_
  rotate_left 2
  · have f3 : F.deg ≤ |D.M * r * D.z.deg| + s := by
      rw [f1, e2, FunctionFieldLFunctionRoots.divisor_deg_single₆]
      exact add_le_add (le_abs_self _) (by simp [lgs] at hs ⊢; omega)
    have it : ∀ n : ℕ, ∃ E₂ : B.HDiv X.kb X.L, E₂.deg = E.deg + n * F.deg ∧ ∀ i, (fun V => ((g V)⁻¹.val *ᵥ (fun v => δ.val *ᵥ (X.θ ∘ v))^[n] v) i) ∈ PadicSections.K.RrA E₂ := fun n => by
      induction n with
      | zero => exact ⟨E₁, by simpa using a2, hv⟩
      | succ n ih =>
        obtain ⟨E₂, p, q⟩ := ih
        obtain ⟨E₃, p', q'⟩ := exists_divisor_twisted_mulVec_mem h hX f2 E₂
        exact ⟨E₃, by rw [p', p]; push_cast; ring, by simpa only [iterate_succ_apply'] using q' _ q⟩
    choose E₂ p q using it
    refine not_linearIndependent_of_sum_deg_lt hX.2.2.1 hd (fun j => E₂ j) _ (fun j => q j) ?_ (linearIndependent_iterates_of_irreducible (fun v => δ.val *ᵥ (X.θ ∘ v)) X.θ (fun a c => ?_) (fun a c => ?_) ?_ (hI δ ⟨g, hg, h0⟩) v0 k le_rfl)
    · have c0 : (0 : ℤ) ≤ |D.M * r * D.z.deg| + s := by positivity
      refine (Finset.sum_le_card_nsmul _ _ (-|d| - 1) fun j _ => ?_).trans_lt ?_
      · have : ((j : ℕ) : ℤ) ≤ k := by exact_mod_cast j.2.le
        have := (mul_le_mul_of_nonneg_left f3 (Nat.cast_nonneg (j : ℕ))).trans (mul_le_mul_of_nonneg_right this c0)
        rw [p]; omega
      · have : (1 : ℤ) ≤ k := by exact_mod_cast hk
        simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        nlinarith [neg_abs_le d, abs_nonneg d]
    · rw [← mulVec_add]; exact congrArg _ (funext fun i => map_add X.θ _ _)
    · rw [← mulVec_smul]; exact congrArg _ (funext fun i => map_mul X.θ _ _)
    · exact (congrArg _ (funext fun i => map_zero X.θ)).trans (mulVec_zero _)
  · have := mem_boundedValuationMatrices_one_of_mem_Kx (centralShift_mul_mem_integralGL h hB hX hk hD H hu z (hb' V)) a c
    rw [e1 _ V (hb' V), Finsupp.single_apply]
    rw [CentralShiftAtPlace] at this
    by_cases e : b V = D.z
    · have u1 := (localExtensionProperties_of_isUnif h hX hD.2.1).up V (e ▸ hb' V)
      rw [if_pos e, io_sc_eq_sc_map] at this
      rw [if_pos e.symm, FunctionFieldLFunctionRoots.valuation_eq_of_isUnif₁₈ ht u1, _root_.zpow_neg, ← one_div, le_div_iff₀ (zpow_pos (FunctionFieldLFunctionRoots.valuation_pos_of_isUnif₇ u1) _), mul_comm]
      have e' : ∀ (w : X.Lˣ) (y : G X k), (sc k w * y).val a c = w.val * y.val a c := fun w y => by simp [sc]
      rw [e', map_mul] at this
      simpa using this
    · rw [if_neg e, inclusion_scalar_one, one_mul] at this
      rwa [if_neg (Ne.symm e), neg_zero, zpow_zero]
  · simp only [lgs, List.mem_append, List.mem_map] at ha hl
    rcases ha with ⟨V, p, rfl⟩ | ⟨V, p, rfl⟩
    exacts [⟨hl V (.inl p), .inl rfl⟩, ⟨hl V (.inr p), .inr rfl⟩]
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
