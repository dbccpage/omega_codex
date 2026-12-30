import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ConvolutionOperators.MonoidAction
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option maxHeartbeats 800000
open CategoryTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ConvolutionBiinvariantFunctions
open ArtinGalois.Fam

variable {B : Base} {D : Datum B} {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
  {U : Subgroup (FiniteAdelicGL₁₁ D)} {ρ : Representation R U M} {m : FiniteAdelicGL₁₁ D → M →ₗ[R] M} {S : Set (FiniteAdelicGL₁₁ D)}

theorem act_add (hM : IsAdmissibleConvolutionMonoid U ρ m S) {f f' : FiniteAdelicGL₁₁ D → R} (hf : Good U S f) (hf' : Good U S f') :
    act (U := U) (ρ := ρ) m S (f + f') = act m S f + act m S f' := by
  refine morph_ext fun F g => ?_
  show _ = (ArtinGalois.Fam.Rep.fn D (act (U := U) (ρ := ρ) m S f) F).1 g + (ArtinGalois.Fam.Rep.fn D (act (U := U) (ρ := ρ) m S f') F).1 g
  rw [act_val hM (good_add hf hf'), act_val hM hf, act_val hM hf', actF, actF, actF,
    ← finsum_add_distrib (convolutionSummand_finiteSupport hf.2.1 F.1 g) (convolutionSummand_finiteSupport hf'.2.1 F.1 g)]
  simp only [Pi.add_apply, add_smul]

theorem act_zsmul (hM : IsAdmissibleConvolutionMonoid U ρ m S) (z : ℤ) {f : FiniteAdelicGL₁₁ D → R} (hf : Good U S f) :
    act (U := U) (ρ := ρ) m S (z • f) = z • act m S f := by
  refine morph_ext fun F g => ?_
  show _ = z • (ArtinGalois.Fam.Rep.fn D (act (U := U) (ρ := ρ) m S f) F).1 g
  rw [act_val hM (good_zsmul z hf), act_val hM hf, actF, actF, smul_finsum' z (convolutionSummand_finiteSupport hf.2.1 F.1 g)]
  simp only [Pi.smul_apply, smul_assoc]

theorem act_reps (hM : IsAdmissibleConvolutionMonoid U ρ m S) {X : Set (FiniteAdelicGL₁₁ D)} (hX : Good U S (setIndicatorFun X : FiniteAdelicGL₁₁ D → R)) {Rs : Finset (FiniteAdelicGL₁₁ D)}
    (h1 : ∀ x ∈ Rs, x ∈ X) (h2 : ∀ y ∈ X, ∃! x, x ∈ Rs ∧ x⁻¹ * y ∈ U) (F : Fu D U ρ) (g : FiniteAdelicGL₁₁ D) :
    (ArtinGalois.Fam.Rep.fn D (act (U := U) (ρ := ρ) m S (setIndicatorFun X : FiniteAdelicGL₁₁ D → R)) F).1 g = ∑ x ∈ Rs, m x (F.1 (g * x)) := by
  rw [act_val hM hX, actF, finsum_eq_sum_of_support_subset _ (s := Rs.image fun x => (QuotientGroup.mk x : FiniteAdelicGL₁₁ D ⧸ U)) ?_,
    Finset.sum_image ?_]
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [term_eq hM hX.1 hX.2.2, show (setIndicatorFun X : FiniteAdelicGL₁₁ D → R) x = 1 from if_pos (h1 x hx), one_smul]
  · intro x hx y hy hxy
    have hxy' : x⁻¹ * y ∈ U := QuotientGroup.eq.1 hxy
    exact (h2 y (h1 y hy)).unique ⟨hx, hxy'⟩ ⟨hy, by rw [inv_mul_cancel]; exact U.one_mem⟩
  · intro c hc
    have hcX : c.out ∈ X := by
      by_contra hne
      exact hc (by show (setIndicatorFun X : FiniteAdelicGL₁₁ D → R) c.out • _ = 0; rw [show (setIndicatorFun X : FiniteAdelicGL₁₁ D → R) c.out = 0 from if_neg hne, zero_smul])
    obtain ⟨x, ⟨hx, hxc⟩, -⟩ := h2 _ hcX
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨x, hx, ?_⟩)
    rw [← QuotientGroup.out_eq' c]
    exact QuotientGroup.eq.2 hxc

theorem act_one (hM : IsAdmissibleConvolutionMonoid U ρ m S) (hX : Good U S (setIndicatorFun (U : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → R)) :
    act (U := U) (ρ := ρ) m S (setIndicatorFun (U : Set (FiniteAdelicGL₁₁ D)) : FiniteAdelicGL₁₁ D → R) = 𝟙 _ := by
  refine morph_ext fun F g => ?_
  rw [act_reps hM hX (Rs := {1}) (fun x hx => by rw [Finset.mem_singleton.1 hx]; exact U.one_mem)
    (fun y hy => ⟨1, ⟨Finset.mem_singleton_self _, by simpa using hy⟩, fun x hx => Finset.mem_singleton.1 hx.1⟩),
    Finset.sum_singleton, mul_one]
  have e : m 1 = ρ 1 := hM.2.2.2 1
  rw [e, map_one, Module.End.one_apply]
  rfl

theorem act_conv (hM : IsAdmissibleConvolutionMonoid U ρ m S) {f f' : FiniteAdelicGL₁₁ D → R} (hf : Good U S f) (hf' : Good U S f') :
    act (U := U) (ρ := ρ) m S (cosetConvolution₂ U f f') = act m S f' ≫ act m S f := by
  refine morph_ext fun F g => ?_
  have hc := good_conv hM.2.1 hf hf'
  rw [act_val hM hc]
  show _ = (convolutionActionLinearMap (U := U) (ρ := ρ) m S f (convolutionActionLinearMap m S f' F)).1 g
  rw [convolutionActionLinearMap_val hM hf]
  unfold actF
  symm
  let Q := FiniteAdelicGL₁₁ D ⧸ U
  let T : Q → Q → M := fun a c => (f a.out * f' (a.out⁻¹ * c.out)) • m c.out (F.1 (g * c.out))
  have inner : ∀ a : Q, f a.out • m a.out ((convolutionActionLinearMap (U := U) (ρ := ρ) m S f' F).1 (g * a.out)) = ∑ᶠ c, T a c := fun a => by
    rw [convolutionActionLinearMap_val hM hf']
    unfold actF
    have hR := ((f a.out) • m a.out).toAddMonoidHom.map_finsum (convolutionSummand_finiteSupport (m := m) hf'.2.1 F.1 (g * a.out))
    simp only [LinearMap.toAddMonoidHom_coe] at hR
    rw [← LinearMap.smul_apply, hR]
    refine finsum_eq_of_bijective (fun c : Q => a.out • c) (MulAction.bijective a.out) fun c => ?_
    show ((f a.out) • m a.out) (f' c.out • m c.out (F.1 (g * a.out * c.out))) = T a (a.out • c)
    simp only [T, mk_smul]
    rw [term_gen hM F g _ _ (fun h0 => ?_)]
    · have e1 : a.out⁻¹ * (QuotientGroup.mk (a.out * c.out) : Q).out = c.out * (((a.out * c.out))⁻¹ * (QuotientGroup.mk (a.out * c.out) : Q).out) := by group
      rw [e1, biInvariant_mul_right hf'.1 (out_mem U _), LinearMap.smul_apply, map_smul, smul_smul, mul_assoc g]
      by_cases h0 : f a.out * f' c.out = 0
      · rw [h0, zero_smul, zero_smul]
      rw [hM.2.2.1 _ (hf.2.2 _ (left_ne_zero_of_mul h0)) _ (hf'.2.2 _ (right_ne_zero_of_mul h0)), LinearMap.comp_apply]
    · have e1 : a.out⁻¹ * (QuotientGroup.mk (a.out * c.out) : Q).out = c.out * (((a.out * c.out))⁻¹ * (QuotientGroup.mk (a.out * c.out) : Q).out) := by group
      rw [e1, biInvariant_mul_right hf'.1 (out_mem U _)] at h0
      exact hM.2.1 _ (hf.2.2 _ (left_ne_zero_of_mul h0)) _ (hf'.2.2 _ (right_ne_zero_of_mul h0))
  have supp : ∀ a : Q, Function.HasFiniteSupport fun c : Q => T a c := fun a => by
    refine (hf'.2.1.image fun c : Q => a.out • c).subset fun c hc => ⟨a.out⁻¹ • c, ?_, smul_inv_smul _ _⟩
    show f' (a.out⁻¹ • c : Q).out ≠ 0
    rw [mk_smul, out_val hf'.1]
    intro h0
    exact hc (by simp [T, h0])
  rw [finsum_congr inner, finsum_eq_sum_of_support_subset _ (s := hf.2.1.toFinset) ?_,
    ← finsum_sum_comm _ _ fun a _ => supp a]
  · refine finsum_congr fun c => ?_
    rw [show cosetConvolution₂ U f f' c.out = ∑ a ∈ hf.2.1.toFinset, f a.out * f' (a.out⁻¹ * c.out) from
      finsum_eq_sum_of_support_subset _ (fun a ha => Finset.mem_coe.2 (hf.2.1.mem_toFinset.2 (left_ne_zero_of_mul ha))),
      Finset.sum_smul]
  · intro a ha
    refine Finset.mem_coe.2 (hf.2.1.mem_toFinset.2 fun h0 => ?_)
    exact ha (finsum_eq_zero_of_forall_eq_zero fun c => by simp [T, show f a.out = 0 from h0])

end ArtinGaloisProofs.ConvolutionBiinvariantFunctions
