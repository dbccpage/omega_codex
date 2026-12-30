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
theorem squareIntegrable_gl_one_character {ι : Type} [Fintype ι] [DecidableEq ι] [Unique ι] (δ : SqInt v ι) (ha : Admis δ.π)
    (hK : ∀ k ∈ IntegralGLSubgroup v ι, δ.π k = 1) : ∃ (χ : ℂ) (x₀ : δ.V), ‖χ‖ = 1 ∧ x₀ ≠ 0 ∧
      (∀ g : GL ι (Fv F v), g.val.det = (unif v).val → δ.π g = χ • 1) ∧ ∀ x, ∃ c : ℂ, x = c • x₀ := by
  have ext : ∀ g g' : GL ι (Fv F v), g.val.det = g'.val.det → g = g' := fun g g' h => by
    ext i j
    rw [det_unique, det_unique] at h
    rw [Subsingleton.elim i default, Subsingleton.elim j default, h]
  let g₀ : GL ι (Fv F v) := ⟨diagonal fun _ => (unif v).val, diagonal fun _ => ((unif v)⁻¹).val,
    by simp, by simp⟩
  have d₀ : GeneralLinearGroup.det g₀ = unif v := Units.ext (by simp [g₀])
  obtain ⟨W, hW, hW'⟩ := ha.2 _ integralGLSubgroup_open
  have : W = ⊤ := eq_top_iff.2 fun x _ => hW' x fun j hj => by simp [hK j hj]
  subst this
  have : FiniteDimensional ℂ δ.V := Submodule.topEquiv.finiteDimensional
  have := δ.irr.1
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue (δ.π g₀)
  obtain ⟨x₀, hx⟩ := hχ.exists_hasEigenvector
  have e := hx.apply_eq_smul
  have hn : ‖χ‖ = 1 := by
    have h1 := δ.ip_inv g₀ x₀ x₀
    have h2 : δ.ip x₀ x₀ ≠ 0 := fun h => by simpa [h] using δ.ip_pos x₀ hx.2
    rw [e] at h1
    simp only [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply] at h1
    have h3 : χ * starRingEnd ℂ χ = 1 := mul_right_cancel₀ h2 (by rw [one_mul]; linear_combination h1)
    have := congrArg norm h3
    simp only [norm_mul, RCLike.norm_conj, norm_one] at this
    nlinarith [norm_nonneg χ]
  have h0 : χ ≠ 0 := fun h => by simp [h] at hn
  have hz : ∀ k : ℤ, δ.π (g₀ ^ k) x₀ = χ ^ k • x₀ := fun k => by
    induction k using Int.induction_on with
    | zero => simp
    | succ k ih => rw [_root_.zpow_add_one, map_mul, Module.End.mul_apply, e, map_smul, ih, smul_smul,
        zpow_add_one₀ h0, mul_comm]
    | pred k ih =>
      have : δ.π g₀⁻¹ x₀ = χ⁻¹ • x₀ := by
        have := congrArg (δ.π g₀⁻¹) e
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_smul] at this
        rw [eq_inv_smul_iff₀ h0, ← this]; rfl
      rw [_root_.zpow_sub_one, map_mul, Module.End.mul_apply, this, map_smul, ih, smul_smul,
        zpow_sub_one₀ h0, mul_comm]
  have hall : ∀ x, ∃ c : ℂ, x = c • x₀ := by
    have := (δ.irr.2 (Submodule.span ℂ {x₀}) fun g x hx' => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
      obtain ⟨k, u, hu, eu⟩ := exists_unif_zpow (GeneralLinearGroup.det g)
      have hd : (((g₀ ^ k)⁻¹ * g).val.det) = u.val := by
        rw [← GeneralLinearGroup.val_det_apply, map_mul, map_inv, map_zpow, d₀, eu]; simp
      have hk : (g₀ ^ k)⁻¹ * g ∈ IntegralGLSubgroup v ι := mem_integralGL_iff_norm_det.2 ⟨fun i j => by
        rw [Subsingleton.elim i default, Subsingleton.elim j default, ← det_unique ((g₀ ^ k)⁻¹ * g).val, hd, hu],
        by rw [hd, hu]⟩
      have : g = g₀ ^ k * ((g₀ ^ k)⁻¹ * g) := by simp
      rw [this, map_mul, hK _ hk, mul_one, map_smul, hz]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      ).resolve_left (by simpa using hx.2)
    intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (this ▸ Submodule.mem_top (x := x))
    exact ⟨c, hc.symm⟩
  refine ⟨χ, x₀, hn, hx.2, fun g hg => ?_, hall⟩
  rw [ext g g₀ (by rw [hg, ← d₀]; rfl)]
  ext x
  obtain ⟨c, rfl⟩ := hall x
  simp [e, smul_comm c χ]
theorem stSph2 (iw : SymplecticIwasawaDecomposition n v) (h : OddUnram v ψ) (𝔣 : Fam n v) (hu : 𝔣.Unr) (ha : InAdm 𝔣) :
    (∃ χ, 𝔣.IsSat χ ∧ ∀ i, ‖χ i‖ = 1) ∧
    ∃ ξ, 𝔣.Flat ξ ∧ (∀ z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (ξ z) = ξ z) ∧ ξ 0 ≠ 0 ∧
      (∀ z, ∀ η ∈ 𝔣.InducedFamilySpace z, (∀ k ∈ IntegralGLSubgroup v (Fin n), rt k η = η) → ∃ c : ℂ, η = c • ξ z) ∧
      ∀ du, ∃ f, FlatSec M 𝔣 du f ∧ ∀ z, f z 1 = ξ z ∧ ∀ x k, f z (x * M.s k) = f z x := by
  have key := fun i => @squareIntegrable_gl_one_character F _ _ v (𝔣.β.B i) _ _
    ⟨⟨⟨_, (𝔣.β.surj i).choose_spec⟩⟩, fun a => Subtype.ext (hu.1 (a.2.trans (𝔣.β.surj i).choose_spec.symm))⟩
    (𝔣.δ i) (ha i) (hu.2 i)
  choose χ x₀ h1 h2 h3 h4 using key
  refine ⟨⟨χ, h3, h1⟩, ?_⟩
  let y₀ : 𝔣.Y := PiTensorProduct.tprod ℂ x₀
  have y0 : y₀ ≠ 0 := by
    choose φ hφ using fun i => Module.Projective.exists_dual_eq_one ℂ (h2 i)
    intro e
    have := congrArg (PiTensorProduct.lift
      ((MultilinearMap.mkPiAlgebra ℂ (Fin 𝔣.β.r) ℂ).compLinearMap φ)) e
    simp [y₀, hφ] at this
  have yall : ∀ y : 𝔣.Y, ∃ c : ℂ, y = c • y₀ := fun y => by
    induction y using PiTensorProduct.induction_on with
    | smul_tprod r x =>
      choose c hc using fun i => h4 i (x i)
      refine ⟨r * ∏ i, c i, ?_⟩
      rw [funext hc, MultilinearMap.map_smul_univ, smul_smul]
    | add a b ha hb =>
      obtain ⟨c, rfl⟩ := ha; obtain ⟨d, rfl⟩ := hb
      exact ⟨c + d, (add_smul _ _ _).symm⟩
  let ρ : (∀ i, GL (𝔣.β.B i) (Fv F v)) → Module.End ℂ 𝔣.Y :=
    fun l => PiTensorProduct.map fun i => (𝔣.δ i).π (l i)
  have ρmul : ∀ l l', ρ (l * l') = ρ l * ρ l' := fun l l' => by
    simp only [ρ, Pi.mul_apply, map_mul]; exact PiTensorProduct.map_mul _ _
  let val : (∀ i, GL (𝔣.β.B i) (Fv F v)) → 𝔣.Y := fun l =>
    (∏ i, ((‖(l i).val.det‖ : ℝ) : ℂ) ^ ((0 : 𝔣.Z) i + 𝔣.β.rho i)) • ρ l y₀
  obtain ⟨ξ₀, hξ⟩ : ∃ ξ₀ : 𝔣.Fn, ∀ l p, ∀ k ∈ IntegralGLSubgroup v (Fin n), 𝔣.β.HasLeviComponent l p → ξ₀ (p * k) = val l := by
    choose L P K hK hQ e using exists_parabolic_mul_integral (v := v) 𝔣.β
    refine ⟨fun g => val (L g), fun l p k hk hp => ?_⟩
    have r := levi_inv_mul_mem_integralGL (hQ _) hp (hK _) hk (e _).symm
    have : L (p * k) = l * (l⁻¹ * L (p * k)) := by simp
    have r1 : ρ (l⁻¹ * L (p * k)) = 1 := by
      simp only [ρ, Pi.mul_apply, Pi.inv_apply, fun i => hu.2 i _ (r i)]
      exact PiTensorProduct.map_one
    simp only [val, norm_det_levi_eq (hQ _) hp (hK _) hk (e _).symm]
    rw [this, ρmul, r1, mul_one]
  have hK0 : ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k ξ₀ = ξ₀ := fun k hk => by
    ext1 g
    obtain ⟨l, p, k', hk', hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    rw [rightTranslate_apply₂, mul_assoc, hξ l p _ (mul_mem hk' hk) hp, hξ l p _ hk' hp]
  have h10 : ξ₀ 1 = y₀ := by
    have := hξ _ _ 1 (one_mem _) Blocks.HasLeviComponent.one
    rw [one_mul] at this
    simp [this, val, ρ, y₀]
  have hm : ξ₀ ∈ 𝔣.InducedFamilySpace 0 := by
    refine Fam.mem_Pi.2 ⟨smooth_iff_exists_open_subgroup.2 ⟨_, integralGLSubgroup_open, hK0⟩, fun l p g hp => ?_⟩
    obtain ⟨l', p', k', hk', hp', rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    rw [← mul_assoc, hξ _ _ _ hk' (hp.mul hp'), hξ _ _ _ hk' hp']
    simp only [val, ρmul, map_smul, smul_smul, Module.End.mul_apply, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.mul_apply, Units.val_mul, det_mul, norm_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _)]
  have hf := flat_ext hm (one_mem _)
  simp only [mul_one, sub_zero] at hf
  have hKz : ∀ z : 𝔣.Z, ∀ k ∈ IntegralGLSubgroup v (Fin n), rt k (fun g => mono v (ee 𝔣.β g) z • ξ₀ g) =
      fun g => mono v (ee 𝔣.β g) z • ξ₀ g := fun z k hk => by
    ext1 g; rw [rightTranslate_apply₂, ee_mul_of_mem_integralGL g hk, ← rightTranslate_apply₂ k ξ₀, hK0 k hk]
  refine ⟨_, hf, hKz, fun e => y0 (by simpa [h10] using congrFun e 1), fun z η hη hk => ?_, fun du => ?_⟩
  · obtain ⟨c, hc⟩ := yall (η 1)
    refine ⟨c, funext fun g => ?_⟩
    obtain ⟨l, p, k, hk', hp, rfl⟩ := exists_parabolic_mul_integral 𝔣.β g
    have a1 := congrFun (hk k hk') 1
    have a2 := congrFun (hKz z k hk') 1
    rw [rightTranslate_apply₂, one_mul] at a1 a2
    have a3 := (Fam.mem_Pi.1 (hf.1 z)).2 l p k hp
    beta_reduce at a3
    rw [Pi.smul_apply, (Fam.mem_Pi.1 hη).2 l p k hp, a3, a1, a2, hc,
      ee_eq_zero_of_mem_integralGL (one_mem _), mono_zero, one_smul, h10, map_smul, smul_comm]
  · obtain ⟨f, a1, a2, a3, a4, a5, a6⟩ := exists_secSph M du 0 ξ₀ h hK0
    have hv : IsInducedSection M 𝔣 du 0 f := ⟨a6 _ (𝔣.isRightInvariantSpace_inducedFamilySpace 0) hm, a1, by simpa using a2, a4⟩
    refine ⟨_, flatSec_fext iw M hv, fun z => ⟨?_, fun x k => ?_⟩⟩
    · ext1 g; simp [flatExtension, iwasawaBlockExponent_of_mem_maximalCompact iw _ du (one_mem _), a5]
    · ext1 g
      simp only [flatExtension, map_mul, M.projSection, a3]
      rw [EE_mul_of_mem_Kv iw _ du _ ((M.good h).1 ▸ k.2)]
theorem stSph (iw : SymplecticIwasawaDecomposition n v) : StSph M := fun h => ⟨stSph1 M iw h, stSph2 M iw h⟩
end LA
end SymplecticTransfer
