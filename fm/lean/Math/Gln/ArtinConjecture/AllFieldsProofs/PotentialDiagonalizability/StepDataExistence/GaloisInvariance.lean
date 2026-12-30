import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.StepDataExistence.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SpecialFibreStepConstruction
open PadicHodge BreuilKisin BreuilKisin.PowerSeriesFiltrations PadicHodge.O ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Classical
variable {p : ℕ} [Fact p.Prime] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem galois_teichmuller (g : Γ p) (x : Fl p) : σA g (tm x) = tm (σF g x) := WittVector.map_teichmuller _ _ _

theorem galois_fixes_of_mem_breuilKisin (B : Base p) {g : Γ p} (hg : g ∈ B.𝒦.fixingSubgroup) (hu : σF g B.x = B.x)
    {x : Ainf p} (hx : x ∈ BreuilKisinRingClosure (WittSubringOfBase B) B.x) : σA g x = x := by
  have key : ∀ N : ℕ, ∀ x ∈ BreuilKisinRingClosure (WittSubringOfBase B) B.x, tm B.x ^ N ∣ σA g x - x := by
    intro N
    induction N with
    | zero => intro x _; simp
    | succ N ih =>
      intro x hx
      obtain ⟨w, hw, y, hy, rfl⟩ := exists_eq_add_tm_mul_of_mem_SS (hWB B) (specialFibre_B B) hx
      obtain ⟨c, hc⟩ := ih y hy
      refine ⟨c, ?_⟩
      rw [map_add, map_mul, (hWB B).σ hw hg, galois_teichmuller, hu, pow_succ']
      linear_combination tm B.x * hc
  exact sub_eq_zero.1 ((specialFibre_B B).haus (fun N => key N x hx))

theorem fixes_series_ring' (B : Base p) {g : Γ p} (hg : g ∈ B.𝒦.fixingSubgroup) (hu : σF g B.x = B.x)
    {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) : coeffTensorMap (OE E) (σA g) r = r :=
  ext_of_coord_eq₂ fun i => by rw [coord_cmap]; exact galois_fixes_of_mem_breuilKisin B hg hu ((mem_breuilKisinCoeffSubmodule_iff (hWB B) (specialFibre_B B)).1 hr i)

theorem c0_σA (g : Γ p) (Y : Ainf p) : c0 (σA g Y) = σF g (c0 Y) := rfl

theorem galois_fixes_breuilKisinImageInTilt (B : Base p) {g : Γ p} (hg : g ∈ B.𝒦.fixingSubgroup) (hu : σF g B.x = B.x)
    {y : Fl p} (hy : y ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x) : σF g y = y := by
  obtain ⟨Y, hY, rfl⟩ := mem_breuilKisinImageInTilt_iff.1 hy
  rw [← c0_σA, galois_fixes_of_mem_breuilKisin B hg hu hY]

theorem residue_galois_equivariant₃ (g : Γ p) (a : PadicComplexIntegers₃ p) : residueDatum (σO g a) = σF g (residueDatum a) := by
  have e : σO g a = PreTilt.untilt (σF g (flt a)) := by rw [untilt_σF, flt_spec]
  rw [e, residue_untilt, fl1.pi0_σ]; rfl

theorem residue_congr_of_norm_sub_lt_one {a b : PadicComplexIntegers₃ p} (h : ‖(a : ℂ_[p]) - b‖ < 1) : residueDatum a = residueDatum b := by
  rw [← sub_eq_zero, ← map_sub]; exact residue_eq_zero_iff_norm_lt_one₂.2 (by simpa using h)

theorem le_of_split {𝒦 : PadicCoeffField p} (h : Splits 𝒦 E) : 𝒦 ≤ E := fun b hb => h 𝒦.val ⟨b, hb⟩

theorem exists_integer_jS_eq_rsd (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (σ : Sg E) (a : OE E) :
    ∃ b : Qp p, b ∈ B.𝒦 ∧ ∃ hb : ‖(b : ℂ_[p])‖ ≤ 1, jS σ a = residueDatum ⟨(b : ℂ_[p]), (mem_padicComplexInt_iff_norm_le_one₃ _).2 hb⟩ := by
  have hKE := le_of_split hE.split
  obtain ⟨b, hbK, hb1, hab⟩ := hE.res a
  let b' : OE E := ⟨b, hKE hbK, hb1⟩
  have e1 : jS σ a = jS σ b' := by
    rw [← sub_eq_zero, ← map_sub]; exact J_small _ (by simpa [b'] using hab)
  have hσb : σ ⟨b, hKE hbK⟩ ∈ E := hE.split (σ.comp (IntermediateField.inclusion hKE)) ⟨b, hbK⟩
  have hσ1 : ‖σ ⟨b, hKE hbK⟩‖ ≤ 1 := by
    have := norm_embedding_integer σ b'; rw [← PadicComplex.norm_extends]; simpa [sO, b'] using this.le.trans hb1
  obtain ⟨b2, hb2K, hb21, h2⟩ := hE.res ⟨σ ⟨b, hKE hbK⟩, hσb, hσ1⟩
  refine ⟨b2, hb2K, by rwa [PadicComplex.norm_extends], ?_⟩
  rw [e1]
  refine residue_congr_of_norm_sub_lt_one ?_
  have e2 : ((thO σ (algebraMap _ (IntegersTensorAinf E) b') : PadicComplexIntegers₃ p) : ℂ_[p]) = ((σ ⟨b, hKE hbK⟩ : Qp p) : ℂ_[p]) := by
    show thS σ _ = _
    rw [thetaEmbedding_algebraMap]; rfl
  show ‖((thO σ (algebraMap _ (IntegersTensorAinf E) b') : PadicComplexIntegers₃ p) : ℂ_[p]) - (b2 : ℂ_[p])‖ < 1
  rw [e2, ← BreuilKisin.FreenessAndGeneration.c_sub, PadicComplex.norm_extends]
  exact h2

theorem psi_fix (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) (a : OE E) :
    (∀ g ∈ B.𝒦.fixingSubgroup, σF g (ψ a) = ψ a) ∧ ∃ n, 0 < n ∧ ψ a ^ p ^ n = ψ a := by
  obtain ⟨σ, hσ⟩ := j_surj ((coeffAinfFacts_holds p).step E).some ψ
  rw [j_eq] at hσ
  subst hσ
  obtain ⟨b, hbK, hb, e⟩ := exists_integer_jS_eq_rsd B hE σ a
  rw [e]
  refine ⟨fun g hg => ?_, (fl1.pi0 _).2⟩
  rw [← residue_galois_equivariant₃]
  congr 1
  apply Subtype.ext
  show σC g (b : ℂ_[p]) = b
  rw [σC_coe, (IntermediateField.mem_fixingSubgroup_iff _ _).1 hg b hbK]

theorem psi_W (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) (a : OE E) : tm (ψ a) ∈ WittSubringOfBase B :=
  (hWB B).tm (psi_fix B hE ψ a).2 (psi_fix B hE ψ a).1

theorem component_mem_breuilKisinImageInTilt (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) (a : OE E) : ψ a ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x :=
  mem_breuilKisinImageInTilt_iff.2 ⟨_, mem_closedAdjoin_of_mem (psi_W B hE ψ a), coeffZero_teichmuller _⟩

theorem eps_fix (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {g : Γ p} (hg : g ∈ B.𝒦.fixingSubgroup)
    (ψ : SpecialFibreComponents E) : coeffTensorMap (OE E) (σA g) (eps ψ) = eps ψ := by
  refine idem_eq ((eps_idem ψ).map _) (eps_idem ψ) fun ψ' => ?_
  have e := RingHom.congr_fun (T_ext (f := (red ψ').toRingHom.comp (coeffTensorMap (OE E) (σA g)).toRingHom)
    (g := (σF g).comp (red ψ').toRingHom)
    (fun a => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, cmap_algebraMap_TO, red_aT]
      exact ((psi_fix B hE ψ' a).1 g hg).symm)
    fun b => by
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, cmap_iT_eq_iT_map, reduction_ainfInclusion]
      rfl) (eps ψ)
  refine e.trans ?_
  change σF g (red ψ' _) = _
  rw [red_eps]; split_ifs <;> simp

theorem galois_fixes_componentXiElement (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {g : Γ p} (hg : g ∈ B.𝒦.fixingSubgroup)
    (hu : σF g B.x = B.x) (τ : SgK B.𝒦 E) : coeffTensorMap (OE E) (σA g) (componentXiElement B τ) = componentXiElement B τ := by
  simp only [componentXiElement, map_add, map_sub, map_mul, map_one, eps_fix B hE hg, cmap_algebraMap_TO, cmap_iT_eq_iT_map, galois_teichmuller, hu]

theorem mem_SO {r : IntegersTensorAinf E} (B : Base p) : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x ↔ r ∈ BreuilKisin.E.SO E (BreuilKisinRingClosure (WittSubringOfBase B) B.x) := by
  rw [← BreuilKisin.E.SO_eq (BreuilKisinRingClosure (WittSubringOfBase B) B.x) (closedAdjoin_eq_breuilKisinRing (hWB B) (specialFibre_B B))]; rfl

theorem breuilKisinCoeffSubmodule_mul₂ (B : Base p) {r s : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) (hs : s ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) :
    r * s ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := (mem_SO B).2 (mul_mem ((mem_SO B).1 hr) ((mem_SO B).1 hs))

theorem breuilKisinCoeffSubmodule_one₂ (B : Base p) : (1 : IntegersTensorAinf E) ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := (mem_SO B).2 (one_mem _)

theorem breuilKisinCoeffSubmodule_aT (B : Base p) (a : OE E) : algebraMap _ (IntegersTensorAinf E) a ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x :=
  (mem_SO B).2 (Subalgebra.algebraMap_mem _ _)

theorem iT_mem_breuilKisinCoeffSubmodule (B : Base p) {x : Ainf p} (hx : x ∈ BreuilKisinRingClosure (WittSubringOfBase B) B.x) : iT E x ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x :=
  (mem_SO B).2 (BreuilKisin.E.SO_i hx)

theorem eps_breuilKisinCoeffSubmodule (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) : eps ψ ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := by
  rw [mem_breuilKisinCoeffSubmodule_iff (hWB B) (specialFibre_B B)]
  intro i
  refine mem_closedAdjoin_of_mem ((hWB B).eq _ |>.2 fun n => ⟨?_, fun g hg => ?_⟩)
  · have h1 : piA p (tensorAinfCoord i (eps ψ)) = tensorAinfCoord i (eps ψ) := by rw [← coord_cmap, π_eps]
    have : (tensorAinfCoord i (eps ψ)).coeff n = pi0 p ((tensorAinfCoord i (eps ψ)).coeff n) := by
      conv_lhs => rw [← h1]
      rfl
    obtain ⟨m, hm, e⟩ := (fl1.pi0 ((tensorAinfCoord i (eps ψ)).coeff n)).2
    exact ⟨m, hm, by rw [this]; exact e⟩
  · have h2 : σA g (tensorAinfCoord i (eps ψ)) = tensorAinfCoord i (eps ψ) := by rw [← coord_cmap, eps_fix B hE hg]
    conv_rhs => rw [← h2]
    rfl

theorem xiK_breuilKisinCoeffSubmodule (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (τ : SgK B.𝒦 E) : componentXiElement B τ ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := by
  rw [mem_SO B]
  have he := (mem_SO B).1 (eps_breuilKisinCoeffSubmodule B hE (jK τ))
  exact add_mem (sub_mem (one_mem _) he) (mul_mem he (sub_mem (Subalgebra.algebraMap_mem _ _)
    (BreuilKisin.E.SO_i teichmuller_mem_closedAdjoin)))

theorem red_mem_breuilKisinImageInTilt (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) (ψ : SpecialFibreComponents E) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x) :
    red ψ r ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x := by
  rw [repr_T r, map_sum]
  refine sum_mem fun i _ => ?_
  rw [map_mul, red_aT, reduction_ainfInclusion]
  exact mul_mem (component_mem_breuilKisinImageInTilt B hE ψ _) (mem_breuilKisinImageInTilt_iff.2 ⟨_, (mem_breuilKisinCoeffSubmodule_iff (hWB B) (specialFibre_B B)).1 hr i, rfl⟩)

theorem exists_breuilKisin_lift_of_red (B : Base p) (b : SpecialFibreComponents E → Fl p) (hb : ∀ ψ, b ψ ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) :
    ∃ r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x, ∀ ψ, red ψ r = b ψ := by
  have := (coeffAinfFacts_holds p).fin E inferInstance
  have := Fintype.ofFinite (SpecialFibreComponents E)
  choose Y hY hYc using fun ψ => mem_breuilKisinImageInTilt_iff.1 (hb ψ)
  refine ⟨∑ ψ, eps ψ * iT E (Y ψ), ?_, fun ψ' => ?_⟩
  · rw [mem_SO B]
    exact sum_mem fun ψ _ => mul_mem ((mem_SO B).1 (eps_breuilKisinCoeffSubmodule B hE ψ)) (BreuilKisin.E.SO_i (hY ψ))
  · simp [red_eps, reduction_ainfInclusion, hYc]

theorem exists_breuilKisin_inv_of_isUnit_red (B : Base p) {ϖ : OE E} (hE : IsSplittingCoefficientField B E ϖ) {r : IntegersTensorAinf E} (hr : r ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x)
    (hu : ∀ ψ, IsUnit (red ψ r)) : ∃ r' ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x, r * r' = 1 := by
  have hS : ∀ ψ, ∃ w ∈ BreuilKisinImageInTilt (WittSubringOfBase B) B.x, red ψ r * w = 1 := fun ψ =>
    specialFibre_exists_inv_of_not_dvd (hWB B) (specialFibre_B B) (red_mem_breuilKisinImageInTilt B hE ψ hr) (fun hd => by
      have h1 := (integerTilt_isUnit_iff_tiltNorm_eq_one _).1 (hu ψ)
      obtain ⟨c, hc⟩ := hd
      rw [hc, fl1.mul] at h1
      have := tiltNorm_le_one₄ c
      have := (specialFibre_B B).lt
      have := tiltNorm_pos (specialFibre_B B).ne
      nlinarith)
  choose w hw hwe using hS
  obtain ⟨s0, hs0, hs0r⟩ := exists_breuilKisin_lift_of_red B w hw hE
  have hϖ := hE.unif
  obtain ⟨t, ht⟩ := (red_ker' hϖ (r * s0 - 1)).1 fun ψ => by
    rw [map_sub, map_mul, hs0r, hwe, map_one, sub_self]
  have htS : t ∈ BreuilKisinCoeffSubmodule B.𝒦 E B.x := breuilKisinCoeffSubmodule_sat (hWB B) (specialFibre_B B) hϖ (by
    rw [← ht]; exact Submodule.sub_mem _ (breuilKisinCoeffSubmodule_mul₂ B hr hs0) (breuilKisinCoeffSubmodule_one₂ B))
  obtain ⟨v, hv⟩ := (unit_of_red r hu).exists_right_inv
  set x := algebraMap _ (IntegersTensorAinf E) ϖ * t with hx
  have e0 : s0 = v * (1 - -x) := by
    have : r * s0 = 1 + x := by linear_combination ht
    calc s0 = (v * r) * s0 := by rw [mul_comm v r, hv, one_mul]
      _ = v * (r * s0) := by ring
      _ = v * (1 - -x) := by rw [this]; ring
  refine ⟨v, breuilKisinCoeffSubmodule_closed (hWB B) (specialFibre_B B) hϖ fun N =>
    ⟨s0 * ∑ k ∈ Finset.range N, (-x) ^ k, breuilKisinCoeffSubmodule_mul₂ B hs0 ?_, ?_⟩, hv⟩
  · rw [mem_SO B]
    exact sum_mem fun k _ => pow_mem (neg_mem (mul_mem (Subalgebra.algebraMap_mem _ _) ((mem_SO B).1 htS))) _
  · refine ⟨v * (-t) ^ N, ?_⟩
    rw [e0, mul_assoc, mul_neg_geom_sum, hx]
    ring

end ArtinAllFieldsProofs.SpecialFibreStepConstruction
