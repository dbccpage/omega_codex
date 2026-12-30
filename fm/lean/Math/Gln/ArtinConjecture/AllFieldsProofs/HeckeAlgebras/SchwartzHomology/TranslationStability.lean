import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.AnnihilationLemmaStatements
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.ShapiroFiniteGeneration
import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzHomology.HeckePreservesSchwartz
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.Dual.Lemmas
set_option autoImplicit false
set_option maxHeartbeats 400000
open MeasureTheory
open scoped Pointwise TensorProduct Topology
noncomputable section
namespace ArtinAllFieldsLemmas.CongruenceUnimodularity
open ArtinAllFieldsProofs.P3_11

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V] {W : Type} [AddCommGroup W] [Module ℂ W]

structure Dat (ι : O →+* ℂ) (J : Subgroup G) (σ : Representation O J V) (σℂ : Representation ℂ G W)
    (B : V →+ Module.Dual ℂ W) (μ : Measure G) : Prop where
  cpt : IsCompact (J : Set G)
  opn : IsOpen (J : Set G)
  semilin : ∀ (o : O) (v : V), B (o • v) = ι o • B v
  contra : ∀ (j : J) (v : V), B (σ j v) = (B v).comp (σℂ (j : G)⁻¹)
  basis : ∃ (κ : Type) (_ : Finite κ) (e : Module.Basis κ O V), LinearIndependent ℂ (fun i => B (e i)) ∧
    Submodule.span ℂ (Set.range fun i => B (e i)) = ⊤
  haar : μ.IsHaarMeasure
  shift : ∀ f : G → ℂ, Continuous f → HasCompactSupport f → ∀ g, ∫ x, f (x * g) ∂μ = ∫ x, f x ∂μ

variable {ι : O →+* ℂ} {J : Subgroup G} {σ : Representation O J V} {σℂ : Representation ℂ G W}
  {B : V →+ Module.Dual ℂ W} {μ : Measure G}

theorem transl_tr (ι : O →+* ℂ) (x : MonoidAlgebra O G) (f : G → W) (g : G) :
    ArithmeticGroupCohomology.transl W (MonoidAlgebra.mapRingHom G ι (IntegralWeightHeckeData.tr x)) f g =
      ∑ h ∈ x.coeff.support, ι (x.coeff h) • f (g * h⁻¹) := by
  classical
  change _ = x.coeff.sum fun h c => ι c • f (g * h⁻¹)
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp [IntegralWeightHeckeData.tr]
  | add a b ha hb =>
    simp only [IntegralWeightHeckeData.tr] at ha hb ⊢
    rw [MonoidAlgebra.mapDomain_add, map_add, map_add, LinearMap.add_apply, Pi.add_apply, ha, hb,
      MonoidAlgebra.coeff_add, Finsupp.sum_add_index' (by simp) (by simp [add_smul])]
  | single h c =>
    simp [IntegralWeightHeckeData.tr, ArithmeticGroupCohomology.transl_single]

def v0 (F : G → V ⊗[O] O) (g : G) : V := TensorProduct.rid O V (F g)

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
theorem rid_act (j : J) (x : V ⊗[O] O) :
    TensorProduct.rid O V (SchwartzLifting.tensorCoeffAction J σ j x) = σ j (TensorProduct.rid O V x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v o => simp [SchwartzLifting.tensorCoeffAction, map_smul]
  | add a b ha hb => simp [ha, hb]

def fp (σℂ : Representation ℂ G W) (f : G → W) (g : G) : W := σℂ g⁻¹ (f g)

def phi (σℂ : Representation ℂ G W) (B : V →+ Module.Dual ℂ W) (f : G → W) (F : G → V ⊗[O] O) (g : G) : ℂ :=
  B (v0 F g) (fp σℂ f g)

section
variable (D : Dat ι J σ σℂ B μ) {f : G → W} (hf : ∀ g, ∀ j ∈ J, f (g * j) = f g)
  {F : G → V ⊗[O] O} (hF : F ∈ SchwartzLifting.A O J σ)
include D hf hF

theorem phi_mul (g : G) (j : J) : phi σℂ B f F (g * j) = phi σℂ B f F g := by
  have e : v0 F (g * j) = σ j⁻¹ (v0 F g) := by rw [v0, hF.2, rid_act]; rfl
  rw [phi, e, D.contra, phi, fp, fp, hf g j j.2]
  simp [← Module.End.mul_apply, ← map_mul]

theorem phi_shift_mul (g h : G) (hh : σℂ h = 1) (j : J) (hj : h⁻¹ * j * h ∈ J) :
    B (v0 F (g * j * h)) (fp σℂ f (g * j)) = B (v0 F (g * h)) (fp σℂ f g) := by
  have e : g * j * h = g * h * (⟨_, hj⟩ : J) := by simp [mul_assoc]
  have hi : σℂ h⁻¹ = 1 := by
    have := congrArg σℂ (inv_mul_cancel h)
    rwa [map_mul, map_one, hh, mul_one] at this
  rw [e, v0, hF.2, rid_act, D.contra, fp, fp, hf g j j.2]
  simp [map_mul, hh, hi, ← Module.End.mul_apply]
  simp [← map_mul]
  rfl

theorem term_cont (h : G) (hh : σℂ h = 1) :
    Continuous fun g => B (v0 F (g * h)) (fp σℂ f g) := by
  refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x => ?_)
  have ho : IsOpen ((fun y => x⁻¹ * y) ⁻¹' (J : Set G) ∩ (fun y => h⁻¹ * (x⁻¹ * y) * h) ⁻¹' (J : Set G)) :=
    (D.opn.preimage (continuous_const_mul _)).inter
      (D.opn.preimage (((continuous_const_mul _).comp (continuous_const_mul _)).mul continuous_const))
  filter_upwards [ho.mem_nhds ⟨by simp [one_mem], by simp [one_mem]⟩] with y hy
  have := phi_shift_mul D hf hF x h hh ⟨_, hy.1⟩ hy.2
  simpa using this

omit hf in
theorem term_supp (f : G → W) (h : G) : HasCompactSupport fun g => B (v0 F (g * h)) (fp σℂ f g) := by
  refine (hF.1.comp_homeomorph (Homeomorph.mulRight h)).mono fun g hg => ?_
  contrapose! hg
  simp only [Function.mem_support, not_not, Function.comp_apply, Homeomorph.coe_mulRight] at hg
  simp [v0, hg]

theorem phi_cont : Continuous (phi σℂ B f F) := by
  have := term_cont D hf hF 1 (map_one σℂ)
  simp only [mul_one] at this
  exact this

theorem phi_supp : HasCompactSupport (phi σℂ B f F) := by
  have := term_supp D hF f 1
  simp only [mul_one] at this
  exact this

theorem phi_int : Integrable (phi σℂ B f F) μ :=
  have := D.haar
  (phi_cont D hf hF).integrable_of_hasCompactSupport (phi_supp D hf hF)

theorem adjoint (x : MonoidAlgebra O G) (hx : ∀ h ∈ x.coeff.support, σℂ h = 1) :
    ∫ g, phi σℂ B (ArithmeticGroupCohomology.transl W (MonoidAlgebra.mapRingHom G ι (IntegralWeightHeckeData.tr x)) f) F g ∂μ =
      ∫ g, phi σℂ B f (ArithmeticGroupCohomology.transl (V ⊗[O] O) x F) g ∂μ := by
  classical
  have := D.haar
  have e1 : ∀ g, phi σℂ B (ArithmeticGroupCohomology.transl W (MonoidAlgebra.mapRingHom G ι (IntegralWeightHeckeData.tr x)) f) F g =
      ∑ h ∈ x.coeff.support, ι (x.coeff h) * B (v0 F g) (σℂ g⁻¹ (f (g * h⁻¹))) := by
    intro g
    have : ArithmeticGroupCohomology.transl W (MonoidAlgebra.mapRingHom G ι (IntegralWeightHeckeData.tr x)) f g =
        ∑ h ∈ x.coeff.support, ι (x.coeff h) • f (g * h⁻¹) := transl_tr ι x f g
    rw [phi, fp, this, map_sum, map_sum]
    simp [map_smul]
  have e2 : ∀ g, phi σℂ B f (ArithmeticGroupCohomology.transl (V ⊗[O] O) x F) g =
      ∑ h ∈ x.coeff.support, ι (x.coeff h) * B (v0 F (g * h)) (fp σℂ f g) := by
    intro g
    rw [phi, v0, ArtinAllFieldsLemmas.HeckeSchwartzConv.transl_apply, map_sum, map_sum]
    simp [v0, D.semilin]
  simp only [e1, e2]
  have hi2 : ∀ h ∈ x.coeff.support, Integrable (fun g => ι (x.coeff h) * B (v0 F (g * h)) (fp σℂ f g)) μ :=
    fun h hh => ((term_cont D hf hF h (hx h hh)).integrable_of_hasCompactSupport (term_supp D hF f h)).const_mul _
  have e3 : ∀ h ∈ x.coeff.support, ∀ g, B (v0 F g) (σℂ g⁻¹ (f (g * h⁻¹))) =
      B (v0 F (g * h⁻¹ * h)) (fp σℂ f (g * h⁻¹)) := fun h hh g => by
    simp [fp, map_mul, hx h hh]
  have hi1 : ∀ h ∈ x.coeff.support, Integrable (fun g => ι (x.coeff h) * B (v0 F g) (σℂ g⁻¹ (f (g * h⁻¹)))) μ :=
    fun h hh => by
    simp only [e3 h hh]
    exact (((term_cont D hf hF h (hx h hh)).comp (continuous_mul_const h⁻¹)).integrable_of_hasCompactSupport
      ((term_supp D hF f h).comp_homeomorph (Homeomorph.mulRight h⁻¹))).const_mul _
  rw [integral_finsetSum _ hi1, integral_finsetSum _ hi2]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [integral_const_mul, integral_const_mul]
  simp only [e3 h hh]
  rw [D.shift (fun g => B (v0 F (g * h)) (fp σℂ f g)) (term_cont D hf hF h (hx h hh)) (term_supp D hF f h) h⁻¹]

end

def dlt (D : Dat ι J σ σℂ B μ) (g : G) (v : V) : SchwartzLifting.A O J σ :=
  ShapiroFiniteGeneration.bumpLinearMap O J σ g D.cpt ((TensorProduct.rid O V).symm v)

open Classical in
theorem deltaSection_apply [T2Space G] (D : Dat ι J σ σℂ B μ) (g x : G) (v : V) :
    v0 (dlt D g v).1 x = if h : g⁻¹ * x ∈ J then σ (⟨_, h⟩ : J)⁻¹ v else 0 := by
  change TensorProduct.rid O V (ShapiroFiniteGeneration.bump J σ g _ x) = _
  unfold ShapiroFiniteGeneration.bump
  split_ifs with h
  · refine (rid_act _ _).trans ?_
    rw [LinearEquiv.apply_symm_apply]
  · simp

theorem A_ext (D : Dat ι J σ σℂ B μ) [T2Space G] (φ : SchwartzLifting.A O J σ →+ ℂ) (h : ∀ g v, φ (dlt D g v) = 0)
    (F : SchwartzLifting.A O J σ) : φ F = 0 := by
  classical
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology D.opn
  have hS : ((QuotientGroup.mk : G → G ⧸ J) '' tsupport F.1).Finite :=
    (IsCompact.image F.2.1 continuous_quotient_mk').finite_of_discrete
  have e : F = ∑ c ∈ hS.toFinset, dlt D c.out (v0 F.1 c.out) := by
    refine Subtype.ext (funext fun x => (TensorProduct.rid O V).injective ?_)
    rw [Submodule.coe_sum, Finset.sum_apply, map_sum]
    change v0 F.1 x = ∑ c ∈ hS.toFinset, v0 (dlt D c.out (v0 F.1 c.out)).1 x
    rw [Finset.sum_eq_single (x : G ⧸ J)]
    · have hx : (Quotient.out (x : G ⧸ J))⁻¹ * x ∈ J :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (x : G ⧸ J))
      rw [deltaSection_apply, dif_pos hx, v0, v0, ← rid_act, ← F.2.2]
      simp
    · intro c _ hc
      rw [deltaSection_apply, dif_neg]
      exact fun hx => hc (by rw [← QuotientGroup.out_eq' c]; exact QuotientGroup.eq.2 hx)
    · intro hx
      have h0 : F.1 (Quotient.out (x : G ⧸ J)) = 0 := by
        by_contra hne
        exact hx (hS.mem_toFinset.2 ⟨_, subset_tsupport _ hne, QuotientGroup.out_eq' _⟩)
      rw [deltaSection_apply, show v0 F.1 (Quotient.out (x : G ⧸ J)) = 0 by simp [v0, h0]]
      simp
  rw [e, map_sum, Finset.sum_eq_zero fun c _ => h _ _]

def mass (J : Subgroup G) (μ : Measure G) : ℂ := ((μ.real (J : Set G) : ℝ) : ℂ)

theorem mass_ne (D : Dat ι J σ σℂ B μ) : mass J μ ≠ 0 := by
  have := D.haar
  exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2
    ⟨D.opn.measure_ne_zero μ ⟨1, J.one_mem⟩, D.cpt.measure_lt_top.ne⟩)

theorem integral_pairing_deltaSection [T2Space G] (D : Dat ι J σ σℂ B μ) {f : G → W} (hf : ∀ g, ∀ j ∈ J, f (g * j) = f g)
    (g : G) (v : V) : ∫ x, phi σℂ B f (dlt D g v).1 x ∂μ = mass J μ * B v (fp σℂ f g) := by
  classical
  have := D.haar
  have e : ∀ x, phi σℂ B f (dlt D g v).1 x = ((g • (J : Set G)).indicator (fun _ => B v (fp σℂ f g))) x := by
    intro x
    by_cases h : g⁻¹ * x ∈ J
    · rw [Set.indicator_of_mem (by exact ⟨_, h, by simp⟩)]
      have := phi_mul D hf (dlt D g v).2 g ⟨_, h⟩
      rw [show g * (g⁻¹ * x) = x by simp] at this
      rw [this, phi, deltaSection_apply, dif_pos (by simp [one_mem])]
      simp only [inv_mul_cancel]
      rw [show ((⟨1, _⟩ : J)) = 1 from rfl, inv_one, map_one]
      rfl
    · rw [Set.indicator_of_notMem, phi, deltaSection_apply, dif_neg h]
      · simp
      · rintro ⟨j, hj, rfl⟩
        exact h (by simpa using hj)
  simp only [e]
  rw [integral_indicator_const _ (D.opn.smul g).measurableSet, measureReal_def, measure_smul, Complex.real_smul]
  rfl

theorem sep (D : Dat ι J σ σℂ B μ) {w : W} (h : ∀ v, B v w = 0) : w = 0 := by
  obtain ⟨κ, _, e, -, hs⟩ := D.basis
  refine (Module.forall_dual_apply_eq_zero_iff ℂ w).1 fun φ => ?_
  have : φ ∈ Submodule.span ℂ (Set.range fun i => B (e i)) := hs ▸ Submodule.mem_top
  induction this using Submodule.span_induction with
  | mem x hx => obtain ⟨i, rfl⟩ := hx; exact h _
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

theorem exists_w (D : Dat ι J σ σℂ B μ) (r : V →ₛₗ[ι] ℂ) : ∃ w, ∀ v, B v w = r v := by
  obtain ⟨κ, _, e, hl, hs⟩ := D.basis
  let b := Module.Basis.mk hl hs.ge
  have : Module.Finite ℂ (Module.Dual ℂ W) := Module.Finite.of_basis b
  have : Module.Finite ℂ W := (Module.finite_dual_iff ℂ).1 this
  refine ⟨(Module.evalEquiv ℂ W).symm (b.constr ℂ fun i => r (e i)), fun v => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply]
  induction e.mem_span v using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    rw [← Module.Basis.mk_apply hl hs.ge i]
    exact b.constr_basis ℂ _ i
  | zero => simp
  | add a c _ _ ha hc => simp [ha, hc]
  | smul o a _ ha => simp [D.semilin, ha, LinearMap.map_smulₛₗ]

theorem B_inj (D : Dat ι J σ σℂ B μ) {κ : Type} {e : Module.Basis κ O V}
    (hl : LinearIndependent ℂ fun i => B (e i)) (hι : Function.Injective ι) {v : V} (h : B v = 0) : v = 0 := by
  have hv := e.linearCombination_repr v
  rw [Finsupp.linearCombination_apply, Finsupp.sum] at hv
  rw [← hv, map_sum] at h
  simp only [D.semilin] at h
  have h0 := linearIndependent_iff'.1 hl _ _ h
  refine e.forall_coord_eq_zero_iff.1 fun i => ?_
  by_contra hne
  exact hne (hι (by rw [map_zero]; exact h0 i (Finsupp.mem_support_iff.2 hne)))

theorem transl_mem (D : Dat ι J σ σℂ B μ) (Jt : Subgroup G) (hι : Function.Injective ι) (hJt : Jt ≤ J) (htriv : ∀ j ∈ Jt, σℂ j = 1)
    (x : MonoidAlgebra O G) (hx : x ∈ (ArithmeticGroupCohomology.Level.triv O Jt).hecke)
    (hdec : ∀ j : J, ∃ a : J, ∃ k ∈ Jt, (j : G) = a * k ∧ ∀ h ∈ x.coeff.support, (a : G) * h = h * a)
    {F : G → V ⊗[O] O} (hF : F ∈ SchwartzLifting.A O J σ) : ArithmeticGroupCohomology.transl (V ⊗[O] O) x F ∈ SchwartzLifting.A O J σ := by
  classical
  have hσ : ∀ j : J, (j : G) ∈ Jt → σ j = 1 := fun j hj => LinearMap.ext fun v => by
    obtain ⟨κ, _, e, hl, -⟩ := D.basis
    have : B (σ j v - v) = 0 := by
      rw [map_sub, D.contra, htriv _ (Jt.inv_mem hj)]
      exact sub_self _
    refine sub_eq_zero.1 (B_inj D hl hι this)
  have hact : ∀ j : J, (j : G) ∈ Jt → ∀ y : V ⊗[O] O, SchwartzLifting.tensorCoeffAction J σ j y = y := fun j hj y =>
    (TensorProduct.rid O V).injective (by rw [rid_act, hσ j hj]; rfl)
  have hinv : F ∈ (ArithmeticGroupCohomology.Level.triv O Jt).sub (V ⊗[O] O) := fun k g => by
    have := hF.2 g ⟨k.1, hJt k.2⟩
    rw [hact _ (Jt.inv_mem k.2)] at this
    exact this.trans (one_smul O _).symm
  have hψ : ∀ k ∈ Jt, ∀ g, ArithmeticGroupCohomology.transl (V ⊗[O] O) x F (g * k) = ArithmeticGroupCohomology.transl (V ⊗[O] O) x F g := fun k hk g =>
    ((ArithmeticGroupCohomology.Level.triv O Jt).transl_mem hx hinv ⟨k, hk⟩ g).trans (one_smul O _)
  refine ⟨?_, fun g j => ?_⟩
  · have : ArithmeticGroupCohomology.transl (V ⊗[O] O) x F = ∑ h ∈ x.coeff.support, fun g => x.coeff h • F (g * h) :=
      funext fun g => by rw [ArtinAllFieldsLemmas.HeckeSchwartzConv.transl_apply, Finset.sum_apply]
    rw [this]
    refine Finset.sum_induction _ (fun a => HasCompactSupport a) (fun a b ha hb => ha.add hb) HasCompactSupport.zero
      fun h _ => (hF.1.comp_homeomorph (Homeomorph.mulRight h)).mono fun g hg => by
        simp only [Function.mem_support, Function.comp_apply, Homeomorph.coe_mulRight] at hg ⊢
        exact fun h0 => hg (by rw [h0, smul_zero])
  · obtain ⟨a, k, hk, he, hc⟩ := hdec j
    have ej : j = a * ⟨k, hJt hk⟩ := Subtype.ext he
    rw [he, ← mul_assoc, hψ k hk, ArtinAllFieldsLemmas.HeckeSchwartzConv.transl_apply, ArtinAllFieldsLemmas.HeckeSchwartzConv.transl_apply, map_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    rw [mul_assoc, hc h hh, ← mul_assoc, hF.2, map_smul, ej, mul_inv_rev]
    congr 1
    refine (TensorProduct.rid O V).injective ?_
    rw [rid_act, rid_act, map_mul, hσ (⟨k, hJt hk⟩⁻¹ : J) (Jt.inv_mem hk)]
    rfl

end ArtinAllFieldsLemmas.CongruenceUnimodularity
