import Mathlib

open scoped TensorProduct NNReal
open Ideal

namespace PadicHodge
noncomputable section

section
variable {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) (f : R →+* S)
  (h : I ≤ J.comap f)
def compLev (n : ℕ) : AdicCompletion I R →+* S ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f ((Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow f n))).comp
    (AdicCompletion.evalₐ I n).toRingHom

theorem factorPow_comp_completionLevel {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (compLev I J f h n) = compLev I J f h m := by
  ext x
  induction x using AdicCompletion.induction_on with
  | _ x =>
    simp only [compLev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk]
    rw [← AdicCompletion.Ideal.mk_eq_mk I hle x]
    rfl

def compMap : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (compLev I J f h) (factorPow_comp_completionLevel I J f h)

theorem evalₐ_compMap (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (compMap I J f h x) = compLev I J f h n x :=
  AdicCompletion.evalₐ_liftRingHom J _ (factorPow_comp_completionLevel I J f h) n x

theorem compMap_of (x : R) : compMap I J f h (algebraMap R _ x) = algebraMap S _ (f x) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_compMap]
  simp [compLev, AdicCompletion.algebraMap_apply]
end

abbrev PadicCompletionRing₂ (p : ℕ) (R : Type) [CommRing R] : Type := AdicCompletion (span {(p : R)}) R
def padicCompletionMap₂ (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : PadicCompletionRing₂ p R →+* PadicCompletionRing₂ p S :=
  compMap _ _ f (by simp [span_le])

variable (p : ℕ) [Fact p.Prime]

abbrev Qp : Type := PadicAlgCl p
abbrev Γ : Type := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
abbrev PadicComplexIntegers₃ : Type := 𝓞_ℂ_[p]

variable {p}
theorem norm_gal (g : Γ p) (x : Qp p) : ‖g x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv g x).symm

theorem isometry_gal (g : Γ p) : Isometry g :=
  AddMonoidHomClass.isometry_of_norm g (norm_gal g)

def σC (g : Γ p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom (g : Qp p →+* Qp p) (isometry_gal g).continuous

theorem σC_coe (g : Γ p) (x : Qp p) : σC g (x : ℂ_[p]) = (g x : Qp p) :=
  UniformSpace.Completion.mapRingHom_coe _ x

theorem norm_σC (g : Γ p) (x : ℂ_[p]) : ‖σC g x‖ = ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (UniformSpace.Completion.continuous_map.norm) continuous_norm
  | ih a => rw [σC_coe, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_gal]

theorem norm_eq_val (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : ℝ≥0) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]

theorem mem_padicComplexInt_iff_norm_le_one₃ (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, norm_eq_val]
  exact_mod_cast Iff.rfl

def σO (g : Γ p) : PadicComplexIntegers₃ p →+* PadicComplexIntegers₃ p :=
  (σC g).restrict _ _ fun x hx => by
    rw [mem_padicComplexInt_iff_norm_le_one₃] at hx ⊢
    rwa [norm_σC]

theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_eq_val, PadicComplex.valuation_p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa using inv_lt_one_of_one_lt₀ this

theorem p_ne_zero : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero

instance : Fact ¬ IsUnit (p : PadicComplexIntegers₃ p) := ⟨fun h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have h1 : (p : ℂ_[p]) * (u : ℂ_[p]) = 1 := by simpa using congrArg (Subtype.val) hu
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one] at h2
  have h3 := (mem_padicComplexInt_iff_norm_le_one₃ _).1 u.2
  nlinarith [norm_p_lt (p := p), norm_nonneg (p : ℂ_[p]), norm_nonneg (u : ℂ_[p])]⟩

theorem mem_span_p_pow_iff_norm_le (n : ℕ) (x : PadicComplexIntegers₃ p) :
    x ∈ (span {(p : PadicComplexIntegers₃ p)}) ^ n ↔ ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hp : 0 < ‖(p : ℂ_[p])‖ ^ n := pow_pos (norm_pos_iff.2 p_ne_zero) n
  rw [span_singleton_pow, mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have := (mem_padicComplexInt_iff_norm_le_one₃ _).1 a.2
    push_cast
    rw [norm_mul, norm_pow]
    nlinarith
  · intro h
    refine ⟨⟨x / p ^ n, (mem_padicComplexInt_iff_norm_le_one₃ _).2 ?_⟩, Subtype.ext ?_⟩
    · rwa [norm_div, norm_pow, div_le_one hp]
    · push_cast
      exact div_mul_cancel₀ _ (pow_ne_zero _ p_ne_zero)

instance : IsAdicComplete (span {(p : PadicComplexIntegers₃ p)}) (PadicComplexIntegers₃ p) where
  haus' x hx := by
    simp only [SModEq.zero, smul_eq_mul, mul_top, mem_span_p_pow_iff_norm_le] at hx
    have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt) hx
    exact Subtype.ext (norm_le_zero_iff.1 this)
  prec' x hx := by
    simp only [SModEq.sub_mem, smul_eq_mul, mul_top, mem_span_p_pow_iff_norm_le] at hx ⊢
    have hc : CauchySeq fun n => (x n : ℂ_[p]) :=
      cauchySeq_of_le_tendsto_0' (fun n => ‖(p : ℂ_[p])‖ ^ n)
        (fun n m h => by rw [dist_eq_norm]; exact_mod_cast hx h)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨L, (mem_padicComplexInt_iff_norm_le_one₃ _).2 (le_of_tendsto' hL.norm fun n => (mem_padicComplexInt_iff_norm_le_one₃ _).1 (x n).2)⟩, fun n => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds (x := (x n : ℂ_[p]))).sub hL).norm ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact_mod_cast hx hm

variable (p)
abbrev Fl : Type := PreTilt (PadicComplexIntegers₃ p) p
abbrev Ainf : Type := WittVector p (Fl p)
abbrev θ : Ainf p →+* PadicComplexIntegers₃ p := WittVector.fontaineTheta (PadicComplexIntegers₃ p) p
def zpW (R : Type) [CommRing R] [CharP R p] : ℤ_[p] →+* WittVector p R :=
  (WittVector.map (ZMod.castHom (dvd_refl p) R)).comp (WittVector.fromPadicInt p)
instance instAlgebraPadicIntAinf : Algebra ℤ_[p] (Ainf p) := (zpW p (Fl p)).toAlgebra

variable {p}
theorem wittVector_map_padicInt {R S : Type} [CommRing R] [CharP R p] [CommRing S] [CharP S p] (f : R →+* S)
    (a : ℤ_[p]) : WittVector.map f (zpW p R a) = zpW p S a := by
  ext n
  simp only [zpW, RingHom.comp_apply, WittVector.map_coeff]
  exact RingHom.congr_fun (RingHom.ext_zmod (f.comp _) _) _

def σP (g : Γ p) : ModP (PadicComplexIntegers₃ p) p →+* ModP (PadicComplexIntegers₃ p) p :=
  Ideal.quotientMap _ (σO g) (by simp [span_le])
def σF (g : Γ p) : Fl p →+* Fl p := Perfection.map p (σP g)
def σA (g : Γ p) : Ainf p →ₐ[ℤ_[p]] Ainf p := ⟨WittVector.map (σF g), wittVector_map_padicInt _⟩
def φA : Ainf p →ₐ[ℤ_[p]] Ainf p := ⟨WittVector.map (frobenius (Fl p) p), wittVector_map_padicInt _⟩
abbrev tm (x : Fl p) : Ainf p := WittVector.teichmuller p x

theorem σC_mul (g h : Γ p) (x : ℂ_[p]) : σC (g * h) x = σC g (σC h x) := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq UniformSpace.Completion.continuous_map
            (UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map)
  | ih a => simp only [σC_coe, AlgEquiv.mul_apply]
theorem σC_one (x : ℂ_[p]) : σC 1 x = x := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq UniformSpace.Completion.continuous_map continuous_id
  | ih a => simp only [σC_coe, AlgEquiv.one_apply]
theorem σP_mul (g h : Γ p) (x) : σP (g * h) x = σP g (σP h x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (σC_mul g h y))
theorem σP_one (x) : σP (1 : Γ p) x = x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact congrArg (Ideal.Quotient.mk _) (Subtype.ext (σC_one (y : ℂ_[p])))
theorem σF_mul (g h : Γ p) (x) : σF (g * h) x = σF g (σF h x) :=
  Perfection.ext fun _ => σP_mul g h _
theorem σF_one (x) : σF (1 : Γ p) x = x := Perfection.ext fun _ => σP_one _
theorem σA_mul (g h : Γ p) (x) : σA (g * h) x = σA g (σA h x) :=
  WittVector.ext fun _ => σF_mul g h _
theorem σA_one (x) : σA (1 : Γ p) x = x := WittVector.ext fun _ => σF_one _

theorem untilt_σF (g : Γ p) (x : Fl p) : (σF g x).untilt = σO g x.untilt := by
  refine Perfection.teichmuller_spec (I := span {(p : PadicComplexIntegers₃ p)}) fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n x)
  refine ⟨σO g y, ?_, ?_⟩
  · exact congrArg (σP g) hy
  · have := (Perfection.teichmuller_sModEq hy).symm
    rw [SModEq.sub_mem, mem_span_p_pow_iff_norm_le] at this ⊢
    rw [← map_pow, ← norm_σC g] at *
    erw [← map_sub (σO g)]
    rw [norm_σC]
    exact this

theorem θ_σA (g : Γ p) (x : Ainf p) : θ p (σA g x) = σO g (θ p x) := by
  rw [IsHausdorff.eq_iff_smodEq (I := span {(p : PadicComplexIntegers₃ p)})]
  intro n
  rw [smul_eq_mul, mul_top, SModEq.idealQuotientMk]
  refine RingHom.congr_fun (WittVector.eq_of_apply_teichmuller_eq
    ((Ideal.Quotient.mk _).comp ((θ p).comp (σA g).toRingHom))
    ((Ideal.Quotient.mk _).comp ((σO g).comp (θ p))) ⟨n, ?_⟩ fun y => ?_) x
  · rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self _) _
  · simp [σA, WittVector.map_teichmuller, untilt_σF]

end
end PadicHodge
