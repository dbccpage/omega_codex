import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.PeriodMatrixRank
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.ThetaPeriodMatrix
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.PeriodMatrixEigenvalue
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.TateCharacterInertia
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.FiniteIndexFixer
import Gln.AbelianVarieties.MumfordTate.TateForms.PadicHodgeTheory.HodgeTate.InertiaExtension
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TorsionRepresentations.LongOrbits
import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.SplitPrimes.Main

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

variable {K : IntermediateField ℚ ℂ} [FiniteDimensional ℚ K] {ι : Type} [Fintype ι]
  {X : GalRep K (g + g)} {l : ℕ} [Fact l.Prime]

theorem padic_norm_le_of_toZModPow_two_eq_zero {x : ℤ_[l]} (h : PadicInt.toZModPow 2 x = 0) :
    ‖(x : ℚ_[l])‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have h1 : x ∈ RingHom.ker (PadicInt.toZModPow 2 : ℤ_[l] →+* ZMod (l ^ 2)) := h
  rw [PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow] at h1
  rw [_root_.zpow_neg, _root_.zpow_natCast] at h1
  exact h1

theorem norm_eigenvalue_sub_one_le {R : Mat ℤ_[l] n} (hR : R.map (PadicInt.toZModPow 2) = 1) {e : Ten ℚ_[l] J n}
    (he : e ≠ 0) {c : ℚ_[l]} (h : ev e (R.map (↑)) = c • e) : ‖c - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have h0 : 0 < ‖e‖ := norm_pos_iff.2 he
  have k : ‖(c - 1) • e‖ ≤ ((l : ℝ) ^ 2)⁻¹ * ‖e‖ := by
    rw [sub_smul, one_smul, ← h]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun I => ?_
    have e1 : (ev e (R.map (↑)) - e) I = ∑ i, e i *
        ((∏ s, R (i s) (I s) - ∏ s, (1 : Mat ℤ_[l] n) (i s) (I s) : ℤ_[l]) : ℚ_[l]) := by
      conv_lhs => rw [Pi.sub_apply, ← congrFun (ev_one e) I]
      simp only [ev, ← Finset.sum_sub_distrib, ← mul_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      refine Eq.trans ?_ (show PadicInt.Coe.ringHom (p := l)
        (∏ s, R (i s) (I s) - ∏ s, (1 : Mat ℤ_[l] n) (i s) (I s)) = _ from rfl)
      rw [map_sub, map_prod, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun s _ => ?_
      rw [one_apply, one_apply]
      split_ifs <;> simp
    rw [e1]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [norm_mul, mul_comm]
    refine mul_le_mul (padic_norm_le_of_toZModPow_two_eq_zero ?_) (norm_le_pi_norm e i) (norm_nonneg _) (by positivity)
    rw [map_sub, map_prod, map_prod, sub_eq_zero]
    refine Finset.prod_congr rfl fun s _ => ?_
    have := congrFun (congrFun hR (i s)) (I s)
    rw [map_apply] at this
    rw [this, one_apply, one_apply]
    split_ifs <;> simp
  rw [norm_smul] at k
  exact le_of_mul_le_mul_right k h0

theorem mem_algebraicClosure_of_mem_finiteDimensional {F : IntermediateField ℚ ℂ} (hF : FiniteDimensional ℚ F) {z : ℂ} (hz : z ∈ F) :
    z ∈ Qb := (mem_algebraicClosure_iff').2 ((IsIntegral.of_finite ℚ (⟨z, hz⟩ : F)).map F.val)

theorem padic_norm_div_sub_one_le {a b : ℚ_[l]} (ha : ‖a - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹) (hb : ‖b - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹) :
    b ≠ 0 ∧ ‖a / b - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹ := by
  have l1 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h1 : ((l : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith)
  have nb : ‖b‖ = 1 := by
    have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := b - 1) (y := (1 : ℚ_[l]))
      (by rw [norm_one]; exact (hb.trans_lt h1).ne)
    rw [sub_add_cancel, norm_one, max_eq_right (hb.trans h1.le)] at this
    exact this
  have b0 : b ≠ 0 := by rintro rfl; simp at nb
  refine ⟨b0, ?_⟩
  have : a / b - 1 = ((a - 1) + -(b - 1)) / b := by field_simp; ring
  rw [this, norm_div, nb, div_one]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha (by rwa [norm_neg]))

omit [FiniteDimensional ℚ K] in
theorem chtop_key {u : Qb →+* PadicAlgCl l} {κ : ℂ ≃+* ℂ_[l]}
    (hκ : ∀ x : Qb, κ x = (u x : PadicAlgCl l)) {h : Gp l →* (ℂ_[l] ≃+* ℂ_[l])} (hh : IsHat h)
    {F : IntermediateField ℚ ℂ} [hF : FiniteDimensional ℚ F] (hK : K ≤ F)
    (f : (ℂ ≃ₐ[K] ℂ) → ℚ_[l])
    (dep : ∀ γ γ', Opn F γ → Opn F γ' → (∀ z ∈ Qb, γ z = γ' z) → f γ = f γ')
    (near : ∀ γ, Opn F γ → ‖f γ - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹) {x : ℂ_[l]} (hx : x ≠ 0)
    (eq : ∀ γ s, Opn F γ → (∀ z, κ (γ z) = h s (κ z)) → h s x = algebraMap ℚ_[l] ℂ_[l] (f γ) * x)
    {γ : ℂ ≃ₐ[K] ℂ} (hγ : Opn F γ) (hi : Inert u γ.toRingEquiv) : f γ = 1 := by
  obtain ⟨Γ, fi, hΓ⟩ := finiteIndex_fix u F
  have ex : ∀ s : Gp l, ∃ δ : ℂ ≃ₐ[K] ℂ, s ∈ Γ → Opn F δ ∧ ∀ z, κ (δ z) = h s (κ z) := by
    intro s
    by_cases hs : s ∈ Γ
    · let σ : ℂ ≃+* ℂ := (κ.trans (h s)).trans κ.symm
      have e1 : ∀ z, κ (σ z) = h s (κ z) := fun z => κ.apply_symm_apply _
      have e2 : ∀ z ∈ F, σ z = z := fun z hz => κ.injective (by
        have := hκ ⟨z, mem_algebraicClosure_of_mem_finiteDimensional hF hz⟩
        rw [e1, this, hh.2, (hΓ s).1 hs _ hz])
      exact ⟨AlgEquiv.ofRingEquiv (f := σ) fun z => e2 _ (hK z.2), fun _ => ⟨e2, e1⟩⟩
    · exact ⟨1, fun k => absurd k hs⟩
  choose δ hδ using ex
  obtain ⟨s, ine, hs⟩ := hi.extend
  have mem : s ∈ Γ := (hΓ s).2 fun z hz => (hs z z (hγ _ hz).symm).symm
  have := char_inert_eq_one hh Γ (fun s => f (δ s)) (fun s k => near _ (hδ s k).1) hx
    (fun s k => eq _ s (hδ s k).1 (hδ s k).2) mem ine
  rw [← this]
  refine dep _ _ hγ (hδ s mem).1 fun z hz => κ.injective ?_
  have hy : γ z ∈ Qb := (mem_algebraicClosure_iff').2
    (((mem_algebraicClosure_iff').1 hz).map (γ.restrictScalars ℚ).toAlgHom)
  rw [(hδ s mem).2, hκ ⟨z, hz⟩, hh.2, ← hs ⟨z, hz⟩ ⟨γ z, hy⟩ rfl]
  exact hκ ⟨γ z, hy⟩

theorem similitude_transpose_swap {C : Type} [Field C] {R : Mat C (g + g)} {χ : C} (h0 : χ ≠ 0)
    (h : Rᵀ * StandardAlternatingMatrix₂ C g * R = χ • StandardAlternatingMatrix₂ C g) : R * StandardAlternatingMatrix₂ C g * Rᵀ = χ • StandardAlternatingMatrix₂ C g := by
  have h1 : (-χ⁻¹) • (StandardAlternatingMatrix₂ C g * Rᵀ * StandardAlternatingMatrix₂ C g) * R = 1 := by
    rw [smul_mul_assoc, mul_assoc (StandardAlternatingMatrix₂ C g), mul_assoc (StandardAlternatingMatrix₂ C g), h, mul_smul_comm, symplecticForm_mul_self,
      smul_smul]
    simp [h0]
  have h2 := congrArg (fun M => χ • (M * StandardAlternatingMatrix₂ C g)) (mul_eq_one_comm.1 h1)
  simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, symplecticForm_mul_self, smul_smul, one_mul] at h2
  rw [← h2, mul_assoc]
  simp [h0]

theorem ThetaSystem₂.value (T : ThetaSystem₂ X g ι) (sp : Spans T.o T.Y) (im : T.Imm) (op : OpenKer X)
    (sim : ∀ N : ℕ, N ≠ 0 → ∀ γ, (X.r N γ)ᵀ * StandardAlternatingMatrix₂ (ZMod N) g * X.r N γ = X.χ N γ • StandardAlternatingMatrix₂ (ZMod N) g)
    (u : Qb →+* PadicAlgCl l) (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] {c}
    {e : Ten ℚ_[l] J (g + g)} (he : e ≠ 0) (h : EigOn X l F c e) :
    ∃ (j : ℕ) (F' : IntermediateField ℚ ℂ), FiniteDimensional ℚ F' ∧
      ∀ γ, Opn F' γ → Inert u γ.toRingEquiv → c γ = MumfordTateTateForms.chi l γ ^ j := by
  obtain ⟨κ, hκ⟩ := exists_iso u
  obtain ⟨H, hH⟩ := exists_hat l
  obtain ⟨R, hR⟩ := X.exists_padic l
  obtain ⟨t, C, lin⟩ := T.exists_lin κ
  have l0 : ∀ ν, l ^ ν ≠ 0 := fun ν => pow_ne_zero _ (Fact.out : l.Prime).ne_zero
  obtain ⟨F₁, f₁, h₁⟩ := op _ (l0 2)
  obtain ⟨F₂, f₂, h₂⟩ := cont_cyclotomic l 2
  have lim : ∀ γ, Lim X l γ ((R γ).map (↑)) := fun γ => ⟨R γ, rfl, hR γ⟩
  let F' := K ⊔ F ⊔ F₁ ⊔ F₂
  have kK : K ≤ F' := (le_sup_left.trans le_sup_left).trans le_sup_left
  have kF : F ≤ F' := (le_sup_right.trans le_sup_left).trans le_sup_left
  have k₁ : F₁ ≤ F' := le_sup_right.trans le_sup_left
  have k₂ : F₂ ≤ F' := le_sup_right
  have fix : ∀ γ γ' : ℂ ≃ₐ[K] ℂ, (∀ z ∈ Qb, γ z = γ' z) → ∀ z ∈ Qb, (γ'⁻¹ * γ) z = z :=
    fun γ γ' k z hz => by
      rw [AlgEquiv.mul_apply, k z hz]; exact γ'.symm_apply_apply z
  have depR : ∀ γ γ' : ℂ ≃ₐ[K] ℂ, (∀ z ∈ Qb, γ z = γ' z) → R γ = R γ' := fun γ γ' k => by
    ext i j : 2
    refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
    obtain ⟨G, fG, hG⟩ := op _ (l0 ν)
    have e1 := hG _ fun z hz => fix γ γ' k z (mem_algebraicClosure_of_mem_finiteDimensional fG hz)
    have e2 : X.r (l ^ ν) γ = X.r (l ^ ν) γ' := by
      conv_lhs => rw [← mul_inv_cancel_left γ' γ, map_mul, e1, mul_one]
    have := congrFun (congrFun ((hR γ ν).trans (e2.trans (hR γ' ν).symm)) i) j
    exact this
  have depχ : ∀ γ γ' : ℂ ≃ₐ[K] ℂ, (∀ z ∈ Qb, γ z = γ' z) → MumfordTateTateForms.chi l γ = MumfordTateTateForms.chi l γ' :=
    fun γ γ' k => by
    unfold MumfordTateTateForms.chi
    congr 1
    refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
    obtain ⟨G, fG, hG⟩ := cont_cyclotomic l ν
    have e1 := hG (γ'⁻¹ * γ).toRingEquiv fun z hz => fix γ γ' k z (mem_algebraicClosure_of_mem_finiteDimensional fG hz)
    rw [X.chi_eq] at e1
    rw [X.chi_eq, X.chi_eq]
    conv_lhs => rw [← mul_inv_cancel_left γ' γ, map_mul, e1, mul_one]
  have eig : ∀ γ, Opn F' γ → ev e ((R γ).map (↑)) = c γ • e := fun γ k =>
    h γ (fun z hz => k z (kF hz)) _ (lim γ)
  have nχ : ∀ (j : ℕ) (γ : ℂ ≃ₐ[K] ℂ), Opn F' γ → ‖MumfordTateTateForms.chi l γ ^ j - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹ :=
    fun j γ k => by
    have := padic_norm_le_of_toZModPow_two_eq_zero (x := (cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]) ^ j - 1) (by
      rw [map_sub, map_pow, h₂ _ fun z hz => k z (k₂ hz), one_pow, map_one, sub_self])
    rwa [PadicInt.coe_sub, PadicInt.coe_pow, PadicInt.coe_one] at this
  have nc : ∀ γ, Opn F' γ → ‖c γ - 1‖ ≤ ((l : ℝ) ^ 2)⁻¹ := fun γ k =>
    norm_eigenvalue_sub_one_le ((hR γ 2).trans (h₁ γ fun z hz => k z (k₁ hz))) he (eig γ k)
  let φ := algebraMap ℚ_[l] ℂ_[l]
  have hφ : ∀ s a, H s (φ a) = φ a := fun s a => by
    have : φ a = ((algebraMap ℚ_[l] (PadicAlgCl l) a : PadicAlgCl l) : ℂ_[l]) := rfl
    rw [this, hH.2, s.commutes]
  have sm : ∀ γ : ℂ ≃ₐ[K] ℂ, ((R γ).map (↑)).map φ * StandardAlternatingMatrix₂ ℂ_[l] g * (((R γ).map (↑)).map φ)ᵀ
      = φ (MumfordTateTateForms.chi l γ) • StandardAlternatingMatrix₂ ℂ_[l] g := fun γ => by
    have e1 : (R γ)ᵀ * StandardAlternatingMatrix₂ ℤ_[l] g * R γ
        = (cyclotomicCharacter ℂ l γ.toRingEquiv : ℤ_[l]) • StandardAlternatingMatrix₂ ℤ_[l] g := by
      ext i j : 2
      refine PadicInt.ext_of_toZModPow.1 fun ν => ?_
      have e2 := sim _ (l0 ν) γ
      rw [← hR, ← X.chi_eq, ← symplecticForm_map (PadicInt.toZModPow ν), ← transpose_map, ← Matrix.map_mul,
        ← Matrix.map_mul] at e2
      have := congrFun (congrFun e2 i) j
      simpa only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul] using this
    refine similitude_transpose_swap ((map_ne_zero φ).2 (PadicInt.coe_ne_zero.2 (Units.ne_zero _))) ?_
    have e3 := congrArg (fun M => M.map (φ.comp PadicInt.Coe.ringHom)) e1
    simp only [Matrix.map_mul, symplecticForm_map, transpose_map] at e3
    refine e3.trans ?_
    rw [← symplecticForm_map (φ.comp PadicInt.Coe.ringHom)]
    ext i j
    simp only [map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rfl
  have eqv : ∀ (γ : ℂ ≃ₐ[K] ℂ) s, (∀ z, κ (γ z) = H s (κ z)) →
      (t.map κ).map (H s : ℂ_[l] →+* ℂ_[l]) = t.map κ * ((R γ).map (↑)).map φ := fun γ s k => by
    rw [← lin.equiv (fun x => by rw [k, hH.1]) (lim γ)]
    ext i j
    exact (k _).symm
  have iso : t.map κ * StandardAlternatingMatrix₂ ℂ_[l] g * (t.map κ)ᵀ = 0 := by
    ext a b
    by_contra hx
    obtain ⟨σ, i₁, i₂, i₃⟩ := exists_inert_cyclotomic u F' one_ne_zero
    let γ : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ) fun z => i₂ _ (kK z.2)
    have := chtop_key hκ hH kK (MumfordTateTateForms.chi l) (fun γ γ' _ _ => depχ γ γ')
      (fun γ k => by simpa using nχ 1 γ k) hx (fun γ s _ k => by
        have e1 : (t.map κ * StandardAlternatingMatrix₂ ℂ_[l] g * (t.map κ)ᵀ).map (H s : ℂ_[l] →+* ℂ_[l])
            = φ (MumfordTateTateForms.chi l γ) • (t.map κ * StandardAlternatingMatrix₂ ℂ_[l] g * (t.map κ)ᵀ) := by
          rw [Matrix.map_mul, Matrix.map_mul, symplecticForm_map, transpose_map, eqv γ s k, transpose_mul,
            ← Matrix.smul_mul, ← Matrix.mul_smul, ← sm γ]
          simp only [Matrix.mul_assoc]
        exact congrFun (congrFun e1 a) b) (γ := γ) i₂ i₁
    apply i₃
    rw [pow_one]
    exact Units.ext (Subtype.ext this)
  have ht : ∀ b, b ᵥ* t.map κ = 0 → b = 0 := fun b hb => by
    have : (fun i => κ.symm (b i)) = 0 := lin.onto sp im (by
      ext a
      apply κ.injective
      have := congrFun hb a
      simpa [vecMul, dotProduct] using this)
    ext i
    simpa using congrFun this i
  have he' : (fun i => φ (e i)) ≠ 0 := fun k => he (by
    ext i
    exact (map_eq_zero φ).1 (congrFun k i))
  obtain ⟨j, x, hx, val⟩ := exists_eigenvalue ht iso he'
  refine ⟨j, F', inferInstance, fun γ hγ hi => ?_⟩
  have := chtop_key hκ hH kK (fun γ => MumfordTateTateForms.chi l γ ^ j / c γ) (fun γ γ' k k' q => by
      have e1 : c γ • e = c γ' • e := by rw [← eig γ k, ← eig γ' k', depR γ γ' q]
      rw [depχ γ γ' q, smul_left_injective _ he e1])
    (fun γ k => (padic_norm_div_sub_one_le (nχ j γ k) (nc γ k)).2) hx (fun γ s k q => by
      have c0 : φ (c γ) ≠ 0 := (map_ne_zero φ).2 (padic_norm_div_sub_one_le (nχ j γ k) (nc γ k)).1
      have := val _ _ _ (φ (c γ)) (eqv γ s q) (sm γ) (fun i => hφ s _) (by
        rw [← ev_map, eig γ k]
        ext i
        exact map_mul φ _ _)
      rw [map_div₀, map_pow, div_mul_eq_mul_div, eq_div_iff c0, mul_comm]
      exact this) hγ hi
  exact ((div_eq_one_iff_eq (padic_norm_div_sub_one_le (nχ j γ hγ) (nc γ hγ)).1).1 this).symm

end MumfordTateTateForms
