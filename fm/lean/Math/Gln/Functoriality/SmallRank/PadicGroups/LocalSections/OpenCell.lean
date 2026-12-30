import Gln.Functoriality.SmallRank.PadicGroups.LocalSections.SphericalSection
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer
open AdelicSymplecticBasics
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F} {ψ : AddChar (Fv F v) Circle}
  (M : Mp n v ψ)
namespace LA
section blk
variable {A : Type} [CommRing A]
theorem cell_val (a : GL (Fin n) A) (b β : Sym n A) : (mS a * nS b * wSp n A * nS β).val =
    fromBlocks (-(a.val * b.1)) (-(a.val * b.1) * β.1 + a.val) (-(a⁻¹).valᵀ) (-(a⁻¹).valᵀ * β.1) := by
  rw [Submonoid.coe_mul, Submonoid.coe_mul, siegelLevi_mul_siegelUnipotent_val, wSp_val, siegelUnipotent_val]
  simp [fromBlocks_multiply]
theorem cell_inj {a a' : GL (Fin n) A} {b b' β β' : Sym n A}
    (h : mS a * nS b * wSp n A * nS β = mS a' * nS b' * wSp n A * nS β') : a = a' ∧ β = β' := by
  have := congrArg Subtype.val h
  rw [cell_val, cell_val, fromBlocks_inj] at this
  obtain ⟨-, -, h1, h2⟩ := this
  have e : a = a' := inv_injective (Units.ext (transpose_injective (neg_injective h1)))
  subst e
  refine ⟨rfl, Subtype.ext ?_⟩
  have := congrArg (fun x => -a.valᵀ * x) h2
  simpa [← Matrix.mul_assoc, ← Matrix.transpose_mul] using this
end blk
theorem invTranspose_mem_principalCongruenceSubgroupGL {m : ℕ} {a : GL (Fin n) (Fv F v)} (h : a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m) : invTranspose a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m :=
  ⟨fun i j => by simpa [invTranspose, Matrix.one_apply, eq_comm] using h.2 j i,
    fun i j => by simpa [invTranspose, Matrix.one_apply, eq_comm] using h.1 j i⟩
theorem iwahori {m : ℕ} (hm : 0 < m) {j : Sp n (Fv F v)} (hj : j ∈ Kvc n v m) :
    ∃ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, ∃ b β, IsIntegralMatrix₃ v β.1 ∧ j * wSp n _ = mS a * nS b * wSp n _ * nS β := by
  have hv : (j * wSp n _).val = fromBlocks (-j.val.toBlocks₁₂) j.val.toBlocks₁₁ (-j.val.toBlocks₂₂)
      j.val.toBlocks₂₁ := by
    rw [Submonoid.coe_mul, wSp_val]
    conv_lhs => rw [← fromBlocks_toBlocks j.val]
    simp [fromBlocks_multiply]
  obtain ⟨k, hk, ek⟩ := Cong.exists_gl hm (g := j.val.toBlocks₂₂) (fun a b => by
    simpa [Matrix.one_apply, toBlocks₂₂] using hj (.inr a) (.inr b))
  obtain ⟨a, b, β, e⟩ := exists_bigcell (g := j * wSp n _) (by
    rw [hv, toBlocks_fromBlocks₂₁, ← ek]; exact k.isUnit.neg)
  have := congrArg Subtype.val e
  rw [hv, cell_val, fromBlocks_inj] at this
  obtain ⟨-, -, h1, h2⟩ := this
  have h1 := neg_injective h1
  have ea : a = invTranspose k := inv_injective (Units.ext (by
    rw [← transpose_transpose (a⁻¹).val, ← h1, ← ek]; rfl))
  refine ⟨a, ea ▸ invTranspose_mem_principalCongruenceSubgroupGL hk, b, β, ?_, e⟩
  have : β.1 = -(k⁻¹).val * j.val.toBlocks₂₁ := by
    rw [h2, ← h1, ← ek]; simp [← Matrix.mul_assoc]
  rw [this]
  exact (mem_integralGLSubgroup.1 (principalCongruenceSubgroupGL_le₄ m hk)).2.neg.mul fun a b => hj.integralMatrix_of_congruent _ _
theorem vecMul_le {x : Fin n → Fv F v} {a : Matrix (Fin n) (Fin n) (Fv F v)} (ha : IsIntegralMatrix₃ v a) {r : ℝ}
    (hr : 0 ≤ r) (hx : ‖x‖ ≤ r) : ‖x ᵥ* a‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg hr).2 fun j => norm_sum_le_of_le_local _ _ hr fun i _ => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha i j)).trans ((norm_le_pi_norm x i).trans hx)
theorem vecMul_iff {x : Fin n → Fv F v} {a : GL (Fin n) (Fv F v)} (ha : a ∈ IntegralGLSubgroup v (Fin n)) {r : ℝ}
    (hr : 0 ≤ r) : ‖x ᵥ* a.val‖ ≤ r ↔ ‖x‖ ≤ r :=
  ⟨fun h => by simpa using vecMul_le (mem_integralGLSubgroup.1 ha).2 hr h, vecMul_le (mem_integralGLSubgroup.1 ha).1 hr⟩
theorem exists_w0 : ∃ a ∈ IntegralGLSubgroup v (Fin n), M.pr (w0 M)⁻¹ = wSp n _ * mS a := by
  refine ⟨(dg fun _ => -1)⁻¹ * (Jn n _)⁻¹, mul_mem (inv_mem (diagonal_mem_integralGL_iff.2 fun _ => by simp))
    (inv_mem Jn_mem_integralGL), ?_⟩
  rw [map_inv, metaplectic_pr_w0_eq, siegelLevi_mul, siegelLevi_inv, siegelLevi_inv, ← wSp_sq]; group
theorem exists_Φ₀ (hc : Continuous ψ) (hψ : ψ ≠ 1) : ∃ Φ : SchwartzBruhatSpace n v, θ M Φ (w0 M)⁻¹ ≠ 0 ∧
    ∀ b : Sym n (Fv F v), IsIntegralMatrix₃ v b.1 → M.ω (M.nt b) Φ = Φ := by
  obtain ⟨c, hc, -⟩ := exists_conductor ψ hc hψ
  have h2 : 0 < ‖(2 : Fv F v)‖ := norm_pos_iff.2 two_ne_zero
  have hq := zpow_pos (residueCard_pos₃ v) c
  set r := min 1 (qv v ^ c * ‖(2 : Fv F v)‖) with hr
  have r0 : 0 < r := lt_min one_pos (mul_pos hq h2)
  refine ⟨closedBallIndicator 0 r r0, ?_, fun b hb => Subtype.ext (funext fun x => ?_)⟩
  · obtain ⟨a, ha, e⟩ := exists_w0 M
    have key : (M.ω (M.wt * M.mt a) (closedBallIndicator 0 r r0)).1 0 ≠ 0 := by
      rw [ω_mul, M.ω_w]
      refine mul_ne_zero M.γ0_ne ?_
      have : ∀ x : Fin n → Fv F v, (M.ω (M.mt a) (closedBallIndicator 0 r r0)).1 x * (ψ (x ⬝ᵥ 0) : ℂ) =
          {x : Fin n → Fv F v | ‖x‖ ≤ r}.indicator (fun _ => (M.γψ a.val.det)⁻¹) x := fun x => by
        simp [M.ω_m, closedBallIndicator_apply, vecMul_iff ha r0.le, norm_det_integralGLSubgroup ha, Set.indicator]
      rw [funext this, integral_indicator_const _ (meas_ball r)]
      refine smul_ne_zero ?_ (inv_ne_zero (γ_ne M a))
      exact ENNReal.toReal_ne_zero.2 ⟨((vec_ball_open r0).measure_pos _ ⟨0, by simpa using r0.le⟩).ne',
        (vec_ball_compact r).measure_lt_top.ne⟩
    rcases M.eq_or_eq_central_mul_of_proj_eq (x := (w0 M)⁻¹) (y := M.wt * M.mt a) (by rw [e, map_mul, M.proj_weylLift, M.proj_auxMap_eq])
      with h | h
    · rw [h, θ]; exact (map_ne_zero _).2 key
    · rw [h, theta_central_mul, θ]; exact neg_ne_zero.2 ((map_ne_zero _).2 key)
  · rw [M.ω_n, closedBallIndicator_apply]
    split_ifs with h
    · rw [sub_zero] at h
      rw [hc]; · simp
      rw [norm_div, div_le_iff₀ h2]
      refine norm_sum_le_of_le_local _ _ (mul_pos hq h2).le fun i _ => ?_
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm x i).trans
        (h.trans (min_le_left _ _)))).trans (((norm_le_pi_norm _ i).trans (vecMul_le hb r0.le h)).trans
        (min_le_right _ _))
    · simp
theorem exists_principalCongruence_level_fixing {X : Type} {ξ : GL (Fin n) (Fv F v) → X} (h : FSmooth ξ) (m₀ : ℕ) :
    ∃ m ≥ m₀, ∀ a ∈ PrincipalCongruenceSubgroupGL v (Fin n) m, rt a ξ = ξ := by
  obtain ⟨m, hm⟩ := exists_principalCongruenceSubgroupGL (IsOpen.mem_nhds h (rightTranslate_one₃ ξ))
  exact ⟨max m m₀, le_max_right _ _, fun a ha => hm a (principalCongruenceSubgroupGL_anti (le_max_left _ _) ha)⟩
theorem stOpen (iw : SymplecticIwasawaDecomposition n v) (hc : Continuous ψ) (hψ : ψ ≠ 1) (𝔣 : Fam n v) : StOpen M 𝔣 := by
  intro ξ hξ
  obtain ⟨Φ, hΦ, hn⟩ := exists_Φ₀ M hc hψ
  obtain ⟨a₁, ha₁, e⟩ := exists_w0 M
  rw [weylElement_mul_siegelLevi] at e
  have ha₀ : invTranspose a₁ ∈ IntegralGLSubgroup v (Fin n) := by rw [← principalCongruenceSubgroupGL_zero] at ha₁ ⊢; exact invTranspose_mem_principalCongruenceSubgroupGL ha₁
  generalize invTranspose a₁ = a₀ at e ha₀
  obtain ⟨m, hm, hfix⟩ := exists_principalCongruence_level_fixing (Fam.smooth_of_mem_inducedFamilySpace (hξ.1 0)) 1
  have dec : ∀ (a : GL (Fin n) (Fv F v)) b β, ∃ c, mS a * nS b * (mS a₀ * wSp n _ * nS β) =
      mS (a * a₀) * nS c * wSp n _ * nS β := fun a b β => by
    obtain ⟨c, hc⟩ := P_mul a a₀ b 0
    exact ⟨c, by rw [← hc, siegelUnipotent_zero₂]; group⟩
  have inj : ∀ (a : GL (Fin n) (Fv F v)) b β β', mS a₀ * wSp n _ * nS β' =
      mS a * nS b * (mS a₀ * wSp n _ * nS β) → a = 1 ∧ β' = β := fun a b β β' h => by
    obtain ⟨c, hc⟩ := dec a b β
    obtain ⟨h1, h2⟩ := cell_inj (a := a₀) (b := 0) (β := β') (by rw [← hc, ← h]; simp)
    exact ⟨by simpa using h1.symm, h2⟩
  obtain ⟨f, h1, h2, h3, h4, h5, h6⟩ := exists_sec M true 0 ((θ M Φ (w0 M)⁻¹)⁻¹ • ξ 0)
    {g | ∃ β : Sym n (Fv F v), IsIntegralMatrix₃ v β.1 ∧ g = mS a₀ * wSp n _ * nS β} (PrincipalCongruenceSubgroupGL v _ m)
    (fun a ha => ⟨norm_det_integralGLSubgroup (principalCongruenceSubgroupGL_le₄ m ha), by rw [rightTranslate_smul, hfix _ (tw_c true ha)]⟩)
    (by
      rintro _ ⟨β, -, rfl⟩ _ ⟨β', -, rfl⟩ a b h
      rw [(inj a b β β' h).1]; exact one_mem _)
    (Kvc n v m) (by
      rintro _ ⟨β, hβ, rfl⟩ j hj
      obtain ⟨a, ha, b, β', hβ', e⟩ := iwahori hm
        (Kvc_conj (mul_mem weylElement_mem_integralSp (siegelUnipotent_mem_Kv_iff.2 hβ)) hj)
      refine ⟨_, principalCongruenceSubgroupGL_conj ha₀ ha, symCongruence a₀.val b, _, ⟨β' + β, hβ'.add hβ, rfl⟩, ?_⟩
      have : mS a₀ * wSp n _ * nS β * j =
          mS a₀ * (wSp n _ * nS β * j * (wSp n _ * nS β)⁻¹ * wSp n _) * nS β := by group
      rw [this, e, ← siegelLevi_conj_siegelUnipotent, siegelLevi_mul, siegelLevi_mul, siegelLevi_inv, siegelUnipotent_add₂]; group) Φ
  have hv : IsInducedSection M 𝔣 true 0 f := ⟨h6 _ (𝔣.isRightInvariantSpace_inducedFamilySpace 0) (Submodule.smul_mem _ _ (hξ.1 0)), h1,
    by simpa using h2, open_of_nhds M _ (by
      filter_upwards [ev_K M ((Kvc_open m).mem_nhds (one_mem _)), ev_ω M Φ] with k a b
      exact h3 k a b)⟩
  have epr : ∀ b, M.pr ((w0 M)⁻¹ * M.nt b) = mS a₀ * wSp n _ * nS b := fun b => by
    rw [map_mul, e, M.proj_unipotentLift]
  have supp : ∀ z x, flatExtension iw M true 0 f z x ≠ 0 → f x ≠ 0 := fun z x h h' =>
    h (funext fun g => by simp [flatExtension, h'])
  refine ⟨_, flatSec_fext iw M hv, fun z b => ⟨fun hb => ?_, fun hb => ?_⟩, fun z x hx => ?_⟩
  · ext1 g
    have : θ M Φ ((w0 M)⁻¹ * M.nt b) = θ M Φ (w0 M)⁻¹ := by rw [θ, ω_mul, hn b hb, θ]
    rw [flatExtension, h4 _ ⟨b, hb, epr b⟩, this, smul_inv_smul₀ hΦ, epr, iwasawaBlockExponent_of_mem_maximalCompact iw _ _
      (mul_mem (mul_mem (siegelLevi_mem_Kv_iff.2 ha₀) weylElement_mem_integralSp) (siegelUnipotent_mem_Kv_iff.2 hb)), ← flat_eq hξ]
  · by_contra h
    obtain ⟨a, c, _, ⟨β, hβ, rfl⟩, e'⟩ := h5 _ (supp _ _ h)
    rw [epr] at e'
    exact hb ((inj _ _ _ _ e').2 ▸ hβ)
  · obtain ⟨a, c, _, ⟨β, hβ, rfl⟩, e'⟩ := h5 _ (supp _ _ hx)
    obtain ⟨c', hc'⟩ := dec a c β
    exact ⟨_, _, _, e'.trans hc'⟩
end LA
end SymplecticTransfer
