import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.WeilGroupSurjective
set_option autoImplicit false
set_option maxHeartbeats 800000
open IntermediateField Filter Topology
open scoped commutatorElement
noncomputable section
namespace ArtinGaloisProofs.ArtinOpenKernel
open LocalCorrespondence LocalCorrespondence.LF

variable {x : LF}

theorem smooth_level (χ : LocalCorrespondence.WD x 1) : ∃ M : IntermediateField x.K x.Kb, FiniteDimensional x.K M ∧ IsGalois x.K M ∧
    ∀ w : x.W, deg w = 0 → (∀ z ∈ M, w.1.1 z = z) → χ.ρ w = 1 := by
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  have : IsGalois x.K x.Kb := IsAlgClosure.isGalois x.K x.Kb
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 χ.smooth
  have h1 : (1 : x.W).1 ∈ U := by
    have : (1 : x.W) ∈ {w : x.W | χ.ρ w = 1} := map_one _
    rwa [← hUe] at this
  obtain ⟨V, T, hV, -, hV1, hT1, hVT⟩ := isOpen_prod_iff.1 hU 1 1 h1
  obtain ⟨E, hE, hEV⟩ := (krullTopology_mem_nhds_one_iff x.K x.Kb V).1 (hV.mem_nhds hV1)
  refine ⟨IntermediateField.normalClosure x.K E x.Kb, inferInstance, inferInstance, fun w hw hfix => ?_⟩
  have hm : w.1 ∈ U := hVT ⟨hEV ((IntermediateField.mem_fixingSubgroup_iff _ _).2 fun z hz =>
      hfix z (IntermediateField.le_normalClosure E hz)), by
    have : w.1.2 = 1 := toAdd_eq_zero.1 hw
    rwa [this]⟩
  have : w ∈ {w : x.W | χ.ρ w = 1} := hUe ▸ hm
  exact this

theorem rho_comm (χ : LocalCorrespondence.WD x 1) {w : x.W} (h : w ∈ commutator x.W) : deg w = 0 ∧ χ.ρ w = 1 := by
  refine ⟨?_, ?_⟩
  · have h' : ((MonoidHom.snd (x.Kb ≃ₐ[x.K] x.Kb) (Multiplicative ℤ)).comp x.W.subtype) w = 1 :=
      MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker _ h)
    show w.1.2.toAdd = 0
    rw [show w.1.2 = 1 from h', toAdd_one]
  · have h' : ((Matrix.detMonoidHom : LocalCorrespondence.Mat 1 →* ℂ).comp χ.ρ).toHomUnits w = 1 :=
      MonoidHom.mem_ker.1 (Abelianization.commutator_subset_ker _ h)
    have h2 : (χ.ρ w).det = 1 := congrArg Units.val h'
    rw [Matrix.det_fin_one] at h2
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, h2, Matrix.one_apply_eq]

theorem abelian_level {a : LocalCorrespondence.ArtinMapFamily} (ha : LocalCorrespondence.IsArt a) (χ : LocalCorrespondence.WD x 1) : ∃ L : IntermediateField x.K x.Kb,
    FiniteDimensional x.K L ∧ IsAbelianGalois x.K L ∧ ∀ w : x.W, deg w = 0 → (∀ z ∈ L, w.1.1 z = z) → χ.ρ w = 1 := by
  obtain ⟨M, hf, hg, hM⟩ := smooth_level χ
  let C : Subgroup (M ≃ₐ[x.K] M) := commutator (M ≃ₐ[x.K] M)
  let L0 : IntermediateField x.K M := IntermediateField.fixedField C
  have hfs : L0.fixingSubgroup = C := IntermediateField.fixingSubgroup_fixedField C
  have : C.Normal := Subgroup.commutator_normal _ _
  have hG0 : IsGalois x.K L0 := IsGalois.of_fixedField_normal_subgroup C
  let e : L0 ≃ₐ[x.K] IntermediateField.lift L0 := IntermediateField.liftAlgEquiv L0
  have hab : ∀ g h : L0 ≃ₐ[x.K] L0, g * h = h * g := fun g h => by
    obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M g
    obtain ⟨h, rfl⟩ := AlgEquiv.restrictNormalHom_surjective M h
    have hc : ⁅g, h⁆ ∈ C := Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, ← MonoidHom.mem_ker,
      IntermediateField.restrictNormalHom_ker, hfs]
    exact hc
  have : IsGalois x.K (IntermediateField.lift L0) := IsGalois.of_algEquiv e
  have : IsMulCommutative ((IntermediateField.lift L0) ≃ₐ[x.K] (IntermediateField.lift L0)) := ⟨⟨fun g h => by
    apply (AlgEquiv.autCongr e).symm.injective
    rw [map_mul, map_mul, hab]⟩⟩
  refine ⟨IntermediateField.lift L0, Module.Finite.equiv e.toLinearEquiv, ⟨⟩, fun w hw hfix => ?_⟩
  have hr : weilRestrictNormal M w ∈ C := by
    rw [← hfs, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact Subtype.ext ((coe_weilRestrictNormal M w z).trans (hfix _ ((IntermediateField.mem_lift z).2 hz)))
  have hmap : (commutator x.W).map (weilRestrictNormal M) = C := by
    show (commutator x.W).map (weilRestrictNormal M) = commutator _
    rw [commutator_def, commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ (weilRestrictNormal_surjective ha M)]
  obtain ⟨c, hc, hcw⟩ : weilRestrictNormal M w ∈ (commutator x.W).map (weilRestrictNormal M) := hmap.symm ▸ hr
  obtain ⟨hc0, hc1⟩ := rho_comm χ hc
  have hn : χ.ρ (c⁻¹ * w) = 1 := hM _ (by
      show (c⁻¹ * w).1.2.toAdd = 0
      have h1 : c.1.2.toAdd = 0 := hc0
      have h2 : w.1.2.toAdd = 0 := hw
      simp [h1, h2]) fun z hz => by
    rw [← coe_weilRestrictNormal M (c⁻¹ * w) ⟨z, hz⟩, map_mul, map_inv, hcw, inv_mul_cancel]
    rfl
  rw [← mul_inv_cancel_left c w, map_mul, hc1, hn, one_mul]

theorem near_pow {y : LocalCorrespondence.LF} {ϖ : y.Kˣ} (hϖ : ‖(ϖ : y.K)‖ < 1) {n : ℕ} (hn : 0 < n) :
    ∃ f : ℕ, ∀ z : y.K, ArtinGalois.EllipticPrimeRank.Congr y ϖ f z → ∃ b : y.K, b ^ n = z := by
  have : CharZero y.K := charZero_of_injective_algebraMap (algebraMap y.F y.K).injective
  let _ : NontriviallyNormedField y.K := NontriviallyNormedField.ofNormNeOne
    ⟨(ϖ : y.K), ϖ.ne_zero, hϖ.ne⟩
  have hd : HasStrictDerivAt (fun b : y.K => b ^ n) ((n : y.K) * 1 ^ (n - 1)) 1 := hasStrictDerivAt_pow n 1
  have hne : ((n : y.K) * 1 ^ (n - 1)) ≠ 0 := by simpa using hn.ne'
  have hm := hd.map_nhds_eq hne
  simp only [one_pow] at hm
  have hr : Set.range (fun b : y.K => b ^ n) ∈ 𝓝 (1 : y.K) := hm ▸ Filter.range_mem_map
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 hr
  obtain ⟨f, hf⟩ := exists_pow_lt_of_lt_one hε hϖ
  refine ⟨f, fun z hz => hb ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  exact (le_of_le_of_eq hz (norm_pow _ _)).trans_lt hf

end ArtinGaloisProofs.ArtinOpenKernel

theorem ArtinGalois.EllipticWhittakerLocal.weilCharacterSmoothClaim_holds : ArtinGalois.EllipticWhittakerLocal.WeilCharacterSmoothClaim := by
  intro a εf rr hL y χ ϖ hϖ
  obtain ⟨L, hfd, hab, hL'⟩ := ArtinGaloisProofs.ArtinOpenKernel.abelian_level hL.1 χ
  obtain ⟨f, hf⟩ := ArtinGaloisProofs.ArtinOpenKernel.near_pow (y := y) (ϖ := ϖ) (Valued.toNormedField.norm_lt_one_iff.2 (hϖ.symm ▸ by decide)) (n := Module.finrank y.K L) Module.finrank_pos
  refine ⟨f, fun w hw hd => hL' w hd ((hL.1 y).2.2 L w |>.2 ?_)⟩
  obtain ⟨b, hb⟩ := hf _ hw
  exact ⟨algebraMap y.K L b, by rw [Algebra.norm_algebraMap]; exact hb.symm⟩
end
