import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistsAndDuals.RankOneCharacter
import Gln.Functoriality.Statements.ArchimedeanWeilGroups.Structure
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.RankOne.CharacterTwist
set_option autoImplicit false
open NumberField Matrix Filter Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CompatibilityUnderTwist
variable {F : Type} [Field F] [NumberField F]

theorem det_eq_of_basis_fin_one (b : Module.Basis (Fin 1) ℂ (Fin 1 → ℂ)) (f : (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ)) (c : ℂ)
    (h : f (b 0) = c • b 0) : LinearMap.det f = c := by
  have e : f = c • LinearMap.id := b.ext fun i => by
    rw [Subsingleton.elim i 0, h]; rfl
  rw [e, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]; simp

theorem two_pow_eq {u : ℂ} (h : ‖ArchimedeanLanglandsParameter.complexQuasiCharacter 0 u 2‖ = 1) : u.re = 0 := by
  have e : ArchimedeanLanglandsParameter.complexQuasiCharacter 0 u 2 = ((2 : ℝ) : ℂ) ^ (2 * u) := by simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
  rw [e, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at h
  have hl := congrArg Real.log h
  rw [Real.log_rpow two_pos, Real.log_one] at hl
  have h2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have : (2 * u).re = 0 := (mul_eq_zero.1 hl).resolve_right h2
  simpa using this

theorem sqrt_cpow {x : ℝ} (hx : 0 < x) (u : ℂ) : ((Real.sqrt x : ℝ) : ℂ) ^ (2 * u) = ((x : ℝ) : ℂ) ^ u := by
  have h1 : ((Real.sqrt x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 hx).ne'
  have h2 : ((x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero h2, ← Complex.ofReal_log (Real.sqrt_nonneg _),
    ← Complex.ofReal_log hx.le, Real.log_sqrt hx.le]
  push_cast; ring_nf

theorem neg_one_pow_odd (e : ℕ) : (-1 : ℂ) ^ e = (-1 : ℂ) ^ (decide (Odd e)).toNat := by
  rcases Nat.even_or_odd e with h | h
  · have : ¬ Odd e := Nat.not_odd_iff_even.2 h
    simp [this, h.neg_one_pow]
  · simp [h, h.neg_one_pow]

theorem one_real (L : ArtinGalois.AutomorphicParameterComparison.Lent) {r : LocalCorrespondence.Rec} (π : AutomorphicRepresentation.Rep F 1) (ψ : AutomorphicRepresentation.Fam F 1) (hcu : π.Cuspidal)
    (hrec : π.Rec r ψ) (φ : RamanujanSelberg.G F 1 → ℂ) (hφV : φ ∈ π.V) (hnorm : ∀ g h, ‖φ (g * h)‖ = ‖φ g‖) (h1 : φ 1 ≠ 0)
    (τ : F →+* ℂ) (hτ : (InfinitePlace.mk τ).IsReal) (P : ArtinGalois.Par.RealParameter₄)
    (hP : (P.map fun c => SymmetricPowerDeduction.RI.dim c.1).sum = 1) (hIR : ArtinGalois.Par.HasRealParameter₂ (ψ.inf τ) P) :
    ∃ (e : Bool) (t : ℝ), P = {(.inl (e, t), 0)} ∧ ∀ (x : ℝˣ) g,
      φ (g * RamanujanSelberg.infinitePlaceEmbedding (InfinitePlace.mk τ) (InfinitePlace.Completion.ringEquivRealOfIsReal hτ) (RamanujanSelberg.blockScalarDiagonal 1 x)) =
        ArchimedeanLanglandsParameter.realQuasiCharacter e.toNat (t * I) x * φ g := by
  obtain ⟨b, l, u, e0, j, hj, hWt, hl0, hPeq⟩ := hIR
  obtain ⟨bb, t0, hbt⟩ := ArtinGaloisProofs.e_r1.single_of_dim P hP
  rw [Fin.sum_univ_one, hbt] at hPeq
  have hl : l 0 = 0 ∧ bb = (decide (Odd (e0 0)), (u 0).im) ∧ t0 = (u 0).re := by
    split_ifs at hPeq with h0 h0'
    · exact absurd (congrArg (fun p => p.1.isLeft) (Multiset.singleton_inj.1 hPeq)) (by simp)
    · have := Multiset.singleton_inj.1 hPeq
      simp only [Prod.mk.injEq, Sum.inl.injEq] at this
      exact ⟨h0', this.1, this.2⟩
    · exact absurd hPeq (Multiset.singleton_ne_zero _)
  obtain ⟨hl0', rfl, rfl⟩ := hl
  have hNR := (L.ck.2.2.2.2.2.2.1.2.2.2.1 : ArchimedeanLanglandsParameter.NormRep) F 1 π τ (ψ.inf τ) hcu (hrec.2 τ)
  have hre := hNR.2.1 (InfinitePlace.Completion.ringEquivRealOfIsReal hτ)
  have hτR : ComplexEmbedding.IsReal τ := InfinitePlace.isReal_mk_iff.1 hτ
  have hC : ∀ (z : ℂˣ), LinearMap.det ((ψ.inf τ) ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ z⟩) = ArchimedeanLanglandsParameter.complexQuasiCharacter 0 (u 0) z := fun z =>
    det_eq_of_basis_fin_one b _ _ (by rw [← hl0']; exact hWt.1 _ z 0 rfl)
  have hJ : LinearMap.det ((ψ.inf τ) j) = (-1 : ℂ) ^ (e0 0) := det_eq_of_basis_fin_one b _ _ (hl0 0 hl0')
  have key : ∀ (X : ArchimedeanLanglandsParameter.W τ) (y : ℝˣ), (y : ℝ) = X.1.val.re ^ 2 + X.1.val.imI ^ 2 - X.1.val.imJ ^ 2 - X.1.val.imK ^ 2 →
      ∀ g, φ (g * RamanujanSelberg.infinitePlaceEmbedding _ (InfinitePlace.Completion.ringEquivRealOfIsReal hτ) (RamanujanSelberg.blockScalarDiagonal 1 y)) =
        LinearMap.det ((ψ.inf τ) X) * φ g :=
    fun X y hy g => congrFun (hre X y hy φ hφV) g
  have hu : (u 0).re = 0 := by
    apply two_pow_eq
    have e := key ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat (Units.mk0 2 two_ne_zero), ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ _⟩ (Units.mk0 4 (by norm_num))
      (by simp; norm_num) 1
    rw [hC] at e
    have := hnorm 1 (RamanujanSelberg.infinitePlaceEmbedding _ (InfinitePlace.Completion.ringEquivRealOfIsReal hτ) (RamanujanSelberg.blockScalarDiagonal 1 (Units.mk0 (4 : ℝ) (by norm_num))))
    rw [e, norm_mul] at this
    have hn1 : ‖φ 1‖ ≠ 0 := norm_ne_zero_iff.2 h1
    have := mul_right_cancel₀ hn1 (this.trans (one_mul _).symm)
    simpa using this
  have hu' : u 0 = ((u 0).im : ℂ) * I := Complex.ext (by simp [hu]) (by simp)
  refine ⟨decide (Odd (e0 0)), (u 0).im, by rw [hbt, hu], fun x g => ?_⟩
  rcases lt_or_gt_of_ne x.ne_zero with hx | hx
  · have hs : 0 < Real.sqrt (-(x : ℝ)) := Real.sqrt_pos.2 (by linarith)
    let z : ℂˣ := Units.mk0 ((Real.sqrt (-(x : ℝ)) : ℝ) : ℂ) (by exact_mod_cast hs.ne')
    have hv : (((⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ z⟩ * j : ArchimedeanLanglandsParameter.W τ) : (Quaternion ℝ)ˣ) : Quaternion ℝ) =
        (((Real.sqrt (-(x : ℝ)) : ℝ) : ℂ) : Quaternion ℝ) * ArchimedeanWeilGroup.WeilGroupStructure.quatJ := by
      simp only [Subgroup.coe_mul, Units.val_mul]; rw [hj]; rfl
    have e := key (⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ z⟩ * j) x (by
      rw [hv, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
      simp [Real.sq_sqrt (by linarith : 0 ≤ -(x : ℝ))]) g
    rw [e, map_mul, map_mul, hC, hJ]
    congr 1
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, ArchimedeanLanglandsParameter.realQuasiCharacter, z, Units.val_mk0, zpow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    rw [sqrt_cpow (by linarith : 0 < -(x : ℝ)), ← hu', abs_of_neg hx, sign_neg hx, neg_one_pow_odd]
    simp [mul_comm]
  · have hs : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.2 hx
    let z : ℂˣ := Units.mk0 ((Real.sqrt (x : ℝ) : ℝ) : ℂ) (by exact_mod_cast hs.ne')
    have e := key ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ z⟩ x (by simp [z, Real.sq_sqrt hx.le]) g
    rw [e, hC]
    congr 1
    simp only [ArchimedeanLanglandsParameter.complexQuasiCharacter, ArchimedeanLanglandsParameter.realQuasiCharacter, z, Units.val_mk0, zpow_zero, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs]
    rw [sqrt_cpow hx, ← hu', abs_of_pos hx, sign_pos hx]
    simp
theorem one_cplx (L : ArtinGalois.AutomorphicParameterComparison.Lent) {r : LocalCorrespondence.Rec} (π : AutomorphicRepresentation.Rep F 1) (ψ : AutomorphicRepresentation.Fam F 1) (hcu : π.Cuspidal)
    (hrec : π.Rec r ψ) (φ : RamanujanSelberg.G F 1 → ℂ) (hφV : φ ∈ π.V) (hnorm : ∀ g h, ‖φ (g * h)‖ = ‖φ g‖) (h1 : φ 1 ≠ 0)
    (τ : F →+* ℂ) (hcx : (InfinitePlace.mk τ).IsComplex) (hτe : τ = (InfinitePlace.mk τ).embedding) (P : ArtinGalois.Par.ComplexParameter₅)
    (hIC : ArtinGalois.Par.HasComplexParameter₂ (ψ.inf τ) P) :
    ∃ (k : ℤ) (t : ℝ), P = {(k, t * I)} ∧ ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℂ), Continuous e →
      (∀ y : F, e (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y) → ∀ (z : ℂˣ) g,
        φ (g * RamanujanSelberg.infinitePlaceEmbedding (InfinitePlace.mk τ) e (RamanujanSelberg.blockScalarDiagonal 1 z)) = ArchimedeanLanglandsParameter.complexQuasiCharacter k (t * I) z * φ g := by
  obtain ⟨b, l, u, hWt, hPeq⟩ := hIC
  rw [Fin.sum_univ_one] at hPeq
  have hNR := (L.ck.2.2.2.2.2.2.1.2.2.2.1 : ArchimedeanLanglandsParameter.NormRep) F 1 π τ (ψ.inf τ) hcu (hrec.2 τ)
  have hC : ∀ (z : ℂˣ), LinearMap.det ((ψ.inf τ) ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ z⟩) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l 0) (u 0) z :=
    fun z => det_eq_of_basis_fin_one b _ _ (hWt.1 _ z 0 rfl)
  have key : ∀ (e : (InfinitePlace.mk τ).Completion ≃+* ℂ), Continuous e →
      (∀ y : F, e (algebraMap F _ y) = (InfinitePlace.mk τ).embedding y) → ∀ (z : ℂˣ) g,
        φ (g * RamanujanSelberg.infinitePlaceEmbedding (InfinitePlace.mk τ) e (RamanujanSelberg.blockScalarDiagonal 1 z)) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l 0) (u 0) z * φ g := by
    intro e he hc z g
    have hc' : ∀ y : F, e (algebraMap F _ y) = τ y := fun y => by rw [hc y, ← hτe]
    have := congrFun (hNR.2.2.1 e he hc' ⟨ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat z, ArchimedeanWeilGroup.WeilGroupStructure.complexUnitToQuat_mem_weilGroup τ z⟩ z rfl φ hφV) g
    rw [← hC]; exact this
  have e0c : Continuous (InfinitePlace.Completion.ringEquivComplexOfIsComplex hcx) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding (InfinitePlace.mk τ)).continuous
  have e0e : ∀ y : F, InfinitePlace.Completion.ringEquivComplexOfIsComplex hcx (algebraMap F _ y) =
      (InfinitePlace.mk τ).embedding y := fun y => by simp
  have hu : (u 0).re = 0 := by
    have e := key _ e0c e0e (Units.mk0 2 two_ne_zero) 1
    have := hnorm 1 (RamanujanSelberg.infinitePlaceEmbedding (InfinitePlace.mk τ) (InfinitePlace.Completion.ringEquivComplexOfIsComplex hcx)
      (RamanujanSelberg.blockScalarDiagonal 1 (Units.mk0 (2 : ℂ) two_ne_zero)))
    rw [e, norm_mul] at this
    have hn1 : ‖φ 1‖ ≠ 0 := norm_ne_zero_iff.2 h1
    have h2 := mul_right_cancel₀ hn1 (this.trans (one_mul _).symm)
    have e2 : ArchimedeanLanglandsParameter.complexQuasiCharacter (l 0) (u 0) (Units.mk0 (2 : ℂ) two_ne_zero) = ((2 : ℝ) : ℂ) ^ (2 * u 0) := by
      simp [ArchimedeanLanglandsParameter.complexQuasiCharacter]
    rw [e2, Complex.norm_cpow_eq_rpow_re_of_pos two_pos] at h2
    have hl := congrArg Real.log h2
    rw [Real.log_rpow two_pos, Real.log_one] at hl
    have : (2 * u 0).re = 0 := (mul_eq_zero.1 hl).resolve_right (Real.log_pos one_lt_two).ne'
    simpa using this
  have hu' : u 0 = ((u 0).im : ℂ) * I := Complex.ext (by simp [hu]) (by simp)
  refine ⟨l 0, (u 0).im, by rw [hPeq, ← hu'], fun e he hc z g => ?_⟩
  rw [← hu']; exact key e he hc z g

theorem compOne_of (L : ArtinGalois.AutomorphicParameterComparison.Lent) : ArtinGalois.LocalGlobalCompatibilityInputs.CompOne := by
  intro a ε r hL F _ _ χ c hn hc
  refine ⟨fun v w g => one_fin L hL χ c hn hc v w g, ?_⟩
  obtain ⟨n, pos, φ, cu⟩ := χ
  change n = 1 at hn
  subst hn
  obtain ⟨m, fin, re, co, dR, dC, unr⟩ := c
  obtain ⟨h, π, ψ, ⟨hcu, -, hsat⟩, hrec, hX⟩ := hc
  change 1 = m at h
  subst h
  have hX' : ArtinGalois.Par.IsSameParameterFamily ⟨1, fin, re, co, dR, dC, unr⟩ ψ := hX
  obtain ⟨c0, hc0, hφc, hV⟩ := rank_one_eq_span_character_det L cu π hcu hsat
  have h1 := phi_one cu c0 hφc
  have hφV : φ ∈ π.V := by
    rw [hV, Submodule.mem_span_singleton]
    exact ⟨φ 1, funext fun g => by rw [Pi.smul_apply, smul_eq_mul, hφc g]; rfl⟩
  have hnorm : ∀ g h, ‖φ (g * h)‖ = ‖φ g‖ := fun g h => by
    rw [hφc, hφc g, norm_mul, norm_mul, hc0, hc0]
  refine ⟨fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ, InfinitePlace.mk τ = w := ⟨w.embedding, w.mk_embedding⟩
    exact one_real L π ψ hcu hrec φ hφV hnorm h1 τ hw _ (dR _ hw) (hX'.2.1 τ hw)
  · obtain ⟨τ, hτ1, hτ2⟩ : ∃ τ, InfinitePlace.mk τ = w ∧ τ = w.embedding := ⟨_, w.mk_embedding, rfl⟩
    subst hτ1
    have hIC := hX'.2.2 τ hw
    rw [if_pos hτ2] at hIC
    exact one_cplx L π ψ hcu hrec φ hφV hnorm h1 τ hw hτ2 _ hIC

end ArtinGaloisProofs.CompatibilityUnderTwist
