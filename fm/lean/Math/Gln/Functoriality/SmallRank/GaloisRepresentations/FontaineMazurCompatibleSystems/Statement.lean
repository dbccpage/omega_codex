import Mathlib
import Gln.Functoriality.SmallRank.Statements.CuspForms.Statement

namespace DworkFamily.St
open scoped TensorProduct NNReal
open Ideal
noncomputable section
section
variable {R S : Type} [CommRing R] [CommRing S] (I : Ideal R) (J : Ideal S) (f : R →+* S)
  (h : I ≤ J.comap f)
def compLev (n : ℕ) : AdicCompletion I R →+* S ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f ((Ideal.pow_right_mono h n).trans (Ideal.le_comap_pow f n))).comp
    (AdicCompletion.evalₐ I n).toRingHom
theorem factorPow_comp_compLev {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (compLev I J f h n) = compLev I J f h m := by
  ext x
  induction x using AdicCompletion.induction_on with
  | _ x =>
    simp only [compLev, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      AdicCompletion.evalₐ_mk]
    rw [← AdicCompletion.Ideal.mk_eq_mk I hle x]
    rfl
def compMap : AdicCompletion I R →+* AdicCompletion J S :=
  AdicCompletion.liftRingHom J (compLev I J f h) (factorPow_comp_compLev I J f h)
theorem evalₐ_compMap (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (compMap I J f h x) = compLev I J f h n x :=
  AdicCompletion.evalₐ_liftRingHom J _ (factorPow_comp_compLev I J f h) n x
theorem compMap_of (x : R) : compMap I J f h (algebraMap R _ x) = algebraMap S _ (f x) := by
  refine AdicCompletion.ext_evalₐ fun n => ?_
  rw [evalₐ_compMap]
  simp [compLev, AdicCompletion.algebraMap_apply]
end
abbrev PadicCompletionRing (p : ℕ) (R : Type) [CommRing R] : Type := AdicCompletion (span {(p : R)}) R
def padicCompletionMap (p : ℕ) {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : PadicCompletionRing p R →+* PadicCompletionRing p S :=
  compMap _ _ f (by simp [span_le])
variable (p : ℕ) [Fact p.Prime]
abbrev PadicAlgClosure : Type := PadicAlgCl p
abbrev Γ : Type := PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p
abbrev PadicComplexIntegers : Type := 𝓞_ℂ_[p]
variable {p}
theorem norm_gal (g : Γ p) (x : PadicAlgClosure p) : ‖g x‖ = ‖x‖ := by
  rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
  exact (spectralNorm_eq_of_equiv g x).symm
theorem isometry_gal (g : Γ p) : Isometry g :=
  AddMonoidHomClass.isometry_of_norm g (norm_gal g)
def σC (g : Γ p) : ℂ_[p] →+* ℂ_[p] :=
  UniformSpace.Completion.mapRingHom (g : PadicAlgClosure p →+* PadicAlgClosure p) (isometry_gal g).continuous
theorem σC_coe (g : Γ p) (x : PadicAlgClosure p) : σC g (x : ℂ_[p]) = (g x : PadicAlgClosure p) :=
  UniformSpace.Completion.mapRingHom_coe _ x
theorem norm_σC (g : Γ p) (x : ℂ_[p]) : ‖σC g x‖ = ‖x‖ := by
  induction x using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_eq (UniformSpace.Completion.continuous_map.norm) continuous_norm
  | ih a => rw [σC_coe, PadicComplex.norm_extends, PadicComplex.norm_extends, norm_gal]
theorem norm_eq_val (x : ℂ_[p]) : ‖x‖ = ((Valued.v x : ℝ≥0) : ℝ) := by
  rw [PadicComplex.norm_eq_norm, Valuation.norm_def, PadicComplex.RankOne.hom_eq_embedding,
    Valuation.embedding_restrict]
theorem mem_padicComplexIntegers_iff (x : ℂ_[p]) : x ∈ 𝓞_ℂ_[p] ↔ ‖x‖ ≤ 1 := by
  rw [PadicComplexInt, Valuation.mem_valuationSubring_iff, norm_eq_val]
  exact_mod_cast Iff.rfl
def σO (g : Γ p) : PadicComplexIntegers p →+* PadicComplexIntegers p :=
  (σC g).restrict _ _ fun x hx => by
    rw [mem_padicComplexIntegers_iff] at hx ⊢
    rwa [norm_σC]
theorem norm_p_lt : ‖(p : ℂ_[p])‖ < 1 := by
  rw [norm_eq_val, PadicComplex.valuation_p]
  have : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simpa using inv_lt_one_of_one_lt₀ this
theorem p_ne_zero : (p : ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
instance : Fact ¬ IsUnit (p : PadicComplexIntegers p) := ⟨fun h => by
  obtain ⟨u, hu⟩ := h.exists_right_inv
  have h1 : (p : ℂ_[p]) * (u : ℂ_[p]) = 1 := by simpa using congrArg (Subtype.val) hu
  have h2 := congrArg norm h1
  rw [norm_mul, norm_one] at h2
  have h3 := (mem_padicComplexIntegers_iff _).1 u.2
  nlinarith [norm_p_lt (p := p), norm_nonneg (p : ℂ_[p]), norm_nonneg (u : ℂ_[p])]⟩
theorem mem_span_pow_padicComplexIntegers_iff (n : ℕ) (x : PadicComplexIntegers p) :
    x ∈ (span {(p : PadicComplexIntegers p)}) ^ n ↔ ‖(x : ℂ_[p])‖ ≤ ‖(p : ℂ_[p])‖ ^ n := by
  have hp : 0 < ‖(p : ℂ_[p])‖ ^ n := pow_pos (norm_pos_iff.2 p_ne_zero) n
  rw [span_singleton_pow, mem_span_singleton']
  constructor
  · rintro ⟨a, rfl⟩
    have := (mem_padicComplexIntegers_iff _).1 a.2
    push_cast
    rw [norm_mul, norm_pow]
    nlinarith
  · intro h
    refine ⟨⟨x / p ^ n, (mem_padicComplexIntegers_iff _).2 ?_⟩, Subtype.ext ?_⟩
    · rwa [norm_div, norm_pow, div_le_one hp]
    · push_cast
      exact div_mul_cancel₀ _ (pow_ne_zero _ p_ne_zero)
instance : IsAdicComplete (span {(p : PadicComplexIntegers p)}) (PadicComplexIntegers p) where
  haus' x hx := by
    simp only [SModEq.zero, smul_eq_mul, mul_top, mem_span_pow_padicComplexIntegers_iff] at hx
    have := ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt) hx
    exact Subtype.ext (norm_le_zero_iff.1 this)
  prec' x hx := by
    simp only [SModEq.sub_mem, smul_eq_mul, mul_top, mem_span_pow_padicComplexIntegers_iff] at hx ⊢
    have hc : CauchySeq fun n => (x n : ℂ_[p]) :=
      cauchySeq_of_le_tendsto_0' (fun n => ‖(p : ℂ_[p])‖ ^ n)
        (fun n m h => by rw [dist_eq_norm]; exact_mod_cast hx h)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) norm_p_lt)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨⟨L, (mem_padicComplexIntegers_iff _).2 (le_of_tendsto' hL.norm fun n => (mem_padicComplexIntegers_iff _).1 (x n).2)⟩, fun n => ?_⟩
    refine le_of_tendsto ((tendsto_const_nhds (x := (x n : ℂ_[p]))).sub hL).norm ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hm
    exact_mod_cast hx hm
variable (p)
abbrev Fl : Type := PreTilt (PadicComplexIntegers p) p
abbrev Ainf : Type := WittVector p (Fl p)
abbrev θ : Ainf p →+* PadicComplexIntegers p := WittVector.fontaineTheta (PadicComplexIntegers p) p
def padicIntToWittVector (R : Type) [CommRing R] [CharP R p] : ℤ_[p] →+* WittVector p R :=
  (WittVector.map (ZMod.castHom (dvd_refl p) R)).comp (WittVector.fromPadicInt p)
instance instAlgebraPadicIntAinf : Algebra ℤ_[p] (Ainf p) := (padicIntToWittVector p (Fl p)).toAlgebra
variable {p}
theorem map_padicIntToWittVector {R S : Type} [CommRing R] [CharP R p] [CommRing S] [CharP S p] (f : R →+* S)
    (a : ℤ_[p]) : WittVector.map f (padicIntToWittVector p R a) = padicIntToWittVector p S a := by
  ext n
  simp only [padicIntToWittVector, RingHom.comp_apply, WittVector.map_coeff]
  exact RingHom.congr_fun (RingHom.ext_zmod (f.comp _) _) _
def σP (g : Γ p) : ModP (PadicComplexIntegers p) p →+* ModP (PadicComplexIntegers p) p :=
  Ideal.quotientMap _ (σO g) (by simp [span_le])
def σF (g : Γ p) : Fl p →+* Fl p := Perfection.map p (σP g)
def σA (g : Γ p) : Ainf p →ₐ[ℤ_[p]] Ainf p := ⟨WittVector.map (σF g), map_padicIntToWittVector _⟩
abbrev teichmullerAinf (x : Fl p) : Ainf p := WittVector.teichmuller p x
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
  refine Perfection.teichmuller_spec (I := span {(p : PadicComplexIntegers p)}) fun n => ?_
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (Perfection.coeff _ p n x)
  refine ⟨σO g y, ?_, ?_⟩
  · exact congrArg (σP g) hy
  · have := (Perfection.teichmuller_sModEq hy).symm
    rw [SModEq.sub_mem, mem_span_pow_padicComplexIntegers_iff] at this ⊢
    rw [← map_pow, ← norm_σC g] at *
    erw [← map_sub (σO g)]
    rw [norm_σC]
    exact this
theorem θ_σA (g : Γ p) (x : Ainf p) : θ p (σA g x) = σO g (θ p x) := by
  rw [IsHausdorff.eq_iff_smodEq (I := span {(p : PadicComplexIntegers p)})]
  intro n
  rw [smul_eq_mul, mul_top, SModEq.idealQuotientMk]
  refine RingHom.congr_fun (WittVector.eq_of_apply_teichmuller_eq
    ((Ideal.Quotient.mk _).comp ((θ p).comp (σA g).toRingHom))
    ((Ideal.Quotient.mk _).comp ((σO g).comp (θ p))) ⟨n, ?_⟩ fun y => ?_) x
  · rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.pow_mem_pow (mem_span_singleton_self _) _
  · simp [σA, WittVector.map_teichmuller, untilt_σF]
end
end DworkFamily.St

namespace DworkFamily.St
open scoped TensorProduct Nat
open Ideal
noncomputable section
variable (p : ℕ) [Fact p.Prime]
def AinfInvertP : Type := Localization.Away (p : Ainf p)
instance : CommRing (AinfInvertP p) := inferInstanceAs (CommRing (Localization.Away (p : Ainf p)))
instance : Algebra (Ainf p) (AinfInvertP p) := inferInstanceAs (Algebra _ (Localization.Away (p : Ainf p)))
instance : Algebra ℤ_[p] (AinfInvertP p) := inferInstanceAs (Algebra _ (Localization.Away (p : Ainf p)))
instance : IsLocalization.Away (p : Ainf p) (AinfInvertP p) :=
  inferInstanceAs (IsLocalization.Away _ (Localization.Away (p : Ainf p)))
def kerThetaInvertP : Ideal (AinfInvertP p) := RingHom.ker (fontaineThetaInvertP (PadicComplexIntegers p) p)
def dividedPowerGenerators : Set (AinfInvertP p) :=
  {y | ∃ x : Ainf p, θ p x = 0 ∧ ∃ n : ℕ, (n ! : AinfInvertP p) * y = algebraMap _ _ x ^ n}
def AinfDividedPowerEnvelope : Subalgebra (Ainf p) (AinfInvertP p) := Algebra.adjoin _ (dividedPowerGenerators p)
def Acris : Type := PadicCompletionRing p (AinfDividedPowerEnvelope p)
instance : CommRing (Acris p) := inferInstanceAs (CommRing (PadicCompletionRing p (AinfDividedPowerEnvelope p)))
instance : Algebra (AinfDividedPowerEnvelope p) (Acris p) := inferInstanceAs (Algebra _ (PadicCompletionRing p (AinfDividedPowerEnvelope p)))
instance : Algebra (Ainf p) (Acris p) := inferInstanceAs (Algebra _ (PadicCompletionRing p (AinfDividedPowerEnvelope p)))
def muSet : Set (Ainf p) := {y | ∃ e : Fl p, e.untilt = 1 ∧ e ≠ 1 ∧ y = teichmullerAinf e - 1}
def muMon : Submonoid (Acris p) := (Submonoid.closure (muSet p)).map (algebraMap (Ainf p) (Acris p))
def Bcris : Type := Localization (muMon p)
instance : CommRing (Bcris p) := inferInstanceAs (CommRing (Localization (muMon p)))
instance : Algebra (Acris p) (Bcris p) := inferInstanceAs (Algebra _ (Localization (muMon p)))
instance : IsLocalization (muMon p) (Bcris p) :=
  inferInstanceAs (IsLocalization _ (Localization (muMon p)))
instance : Algebra ℤ_[p] (Bcris p) := ((algebraMap (Acris p) (Bcris p)).comp
  ((algebraMap (Ainf p) (Acris p)).comp (algebraMap ℤ_[p] (Ainf p)))).toAlgebra
abbrev DeRhamPlusRing : Type := BDeRhamPlus (PadicComplexIntegers p) p
instance instAlgebraAinfPBdRp : Algebra (AinfInvertP p) (DeRhamPlusRing p) :=
  inferInstanceAs (Algebra (AinfInvertP p) (AdicCompletion (kerThetaInvertP p) (AinfInvertP p)))
abbrev BdR : Type := BDeRham (PadicComplexIntegers p) p
instance instCommRingBdR : CommRing (BdR p) := inferInstanceAs (CommRing (Localization _))
instance instAlgebraBdRpBdR : Algebra (DeRhamPlusRing p) (BdR p) := inferInstanceAs (Algebra (DeRhamPlusRing p) (Localization _))
instance instAlgebraPadicIntBdR : Algebra ℤ_[p] (BdR p) := ((algebraMap (DeRhamPlusRing p) (BdR p)).comp
  ((algebraMap (AinfInvertP p) (DeRhamPlusRing p)).comp (algebraMap ℤ_[p] (AinfInvertP p)))).toAlgebra
variable {p}
def extendToAinfInvertP (f : Ainf p →ₐ[ℤ_[p]] Ainf p) : AinfInvertP p →+* AinfInvertP p :=
  IsLocalization.map (M := Submonoid.powers (p : Ainf p)) (T := Submonoid.powers (p : Ainf p)) _
    (f : Ainf p →+* Ainf p) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)
theorem extendToAinfInvertP_algebraMap (f : Ainf p →ₐ[ℤ_[p]] Ainf p) (x : Ainf p) :
    extendToAinfInvertP f (algebraMap _ _ x) = algebraMap _ _ (f x) := IsLocalization.map_eq _ _
structure Good (f : Ainf p →ₐ[ℤ_[p]] Ainf p) : Prop where
  pd : ∀ y ∈ dividedPowerGenerators p, extendToAinfInvertP f y ∈ AinfDividedPowerEnvelope p
  mu : ∀ y ∈ muSet p, f y ∈ muSet p
theorem Good.mem {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : ∀ y ∈ AinfDividedPowerEnvelope p, extendToAinfInvertP f y ∈ AinfDividedPowerEnvelope p := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact h.pd x hx
  | algebraMap r => rw [extendToAinfInvertP_algebraMap]; exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ a b => rw [map_add]; exact add_mem a b
  | mul x y _ _ a b => rw [map_mul]; exact mul_mem a b
def extendToAcris {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Acris p →+* Acris p :=
  padicCompletionMap p ((extendToAinfInvertP f).restrict _ _ h.mem)
theorem extendToAcris_algebraMap {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) (x : Ainf p) :
    extendToAcris h (algebraMap _ _ x) = algebraMap _ _ (f x) := by
  refine (compMap_of _ _ _ _ (algebraMap (Ainf p) (AinfDividedPowerEnvelope p) x)).trans ?_
  exact congrArg (algebraMap (AinfDividedPowerEnvelope p) (Acris p)) (Subtype.ext (extendToAinfInvertP_algebraMap f x))
def extendToBcris {f : Ainf p →ₐ[ℤ_[p]] Ainf p} (h : Good f) : Bcris p →ₐ[ℤ_[p]] Bcris p where
  toRingHom := IsLocalization.map (M := muMon p) (T := muMon p) _ (extendToAcris h) (by
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨f x, ?_, (extendToAcris_algebraMap h x).symm⟩
      exact (Submonoid.closure_le (S := (Submonoid.closure (muSet p)).comap f)).2
        (fun y hy => Submonoid.subset_closure (h.mu y hy)) hx)
  commutes' a := by
    change IsLocalization.map _ _ _ (algebraMap (Acris p) _ (algebraMap (Ainf p) _
      (algebraMap _ _ a))) = algebraMap (Acris p) _ (algebraMap (Ainf p) _ (algebraMap _ _ a))
    refine (IsLocalization.map_eq _ _).trans (congrArg _ ?_)
    rw [extendToAcris_algebraMap, AlgHom.commutes]
theorem σF_injective (g : Γ p) : Function.Injective (σF g) :=
  Function.LeftInverse.injective (g := σF g⁻¹) fun x => by rw [← σF_mul, inv_mul_cancel, σF_one]
theorem good_σ (g : Γ p) : Good (σA g) where
  pd := by
    rintro y ⟨x, hx, n, hn⟩
    refine Algebra.subset_adjoin ⟨σA g x, by rw [θ_σA, hx, map_zero], n, ?_⟩
    simpa [extendToAinfInvertP_algebraMap] using congrArg (extendToAinfInvertP (σA g)) hn
  mu := by
    rintro _ ⟨e, h1, h2, rfl⟩
    refine ⟨σF g e, by rw [untilt_σF, h1, map_one], fun h => h2 (σF_injective g (by simpa using h)), ?_⟩
    simp [σA, WittVector.map_teichmuller]
def σB (g : Γ p) : Bcris p →ₐ[ℤ_[p]] Bcris p := extendToBcris (good_σ g)
theorem ker_σ (g : Γ p) : kerThetaInvertP p ≤ (kerThetaInvertP p).comap (extendToAinfInvertP (σA g)) := by
  intro x hx
  let T : AinfInvertP p →+* _ := fontaineThetaInvertP (PadicComplexIntegers p) p
  have hT : ∀ y, T (algebraMap _ _ y) = algebraMap _ _ (θ p y) := fun y =>
    IsLocalization.lift_eq (S := Localization.Away (p : Ainf p)) _ y
  have e : T.comp (extendToAinfInvertP (σA g)) =
      (IsLocalization.map (M := Submonoid.powers (p : PadicComplexIntegers p)) (T := Submonoid.powers (p : PadicComplexIntegers p)) _
        (σO g) (by rintro _ ⟨n, rfl⟩; exact ⟨n, by simp⟩)).comp T := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p)) (RingHom.ext fun y => ?_)
    simp [extendToAinfInvertP_algebraMap, hT, θ_σA]
  change T.comp (extendToAinfInvertP (σA g)) x = 0
  rw [e, RingHom.comp_apply, show T x = 0 from hx, map_zero]
theorem extendToAinfInvertP_galois_inv_cancel (g : Γ p) (x) : extendToAinfInvertP (σA g) (extendToAinfInvertP (σA g⁻¹) x) = x := by
  refine RingHom.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers (p : Ainf p))
    (j := (extendToAinfInvertP (σA g)).comp (extendToAinfInvertP (σA g⁻¹))) (k := RingHom.id _) (RingHom.ext fun y => ?_)) x
  simp [extendToAinfInvertP_algebraMap, ← σA_mul, σA_one]
def σDp (g : Γ p) : DeRhamPlusRing p →+* DeRhamPlusRing p := compMap _ _ (extendToAinfInvertP (σA g)) (ker_σ g)
theorem gen_σ (g : Γ p) (a : AinfInvertP p) (h : kerThetaInvertP p = span {a}) :
    kerThetaInvertP p = span {extendToAinfInvertP (σA g) a} := by
  refine le_antisymm (fun x hx => ?_) ?_
  · obtain ⟨c, hc⟩ := mem_span_singleton'.1 (h ▸ ker_σ g⁻¹ hx)
    exact mem_span_singleton'.2 ⟨extendToAinfInvertP (σA g) c, by rw [← map_mul, hc, extendToAinfInvertP_galois_inv_cancel]⟩
  · exact (span_singleton_le_iff_mem _).2 (ker_σ g (h ▸ mem_span_singleton_self a))
variable (p) in
def deRhamSubmonoid : Submonoid (DeRhamPlusRing p) := Submonoid.closure (algebraMap (AinfInvertP p) (DeRhamPlusRing p) ''
  {a | kerThetaInvertP p = span {a}})
instance instIsLocalizationBdRpDeRhamSubmonoidBdR : IsLocalization (deRhamSubmonoid p) (BdR p) :=
  inferInstanceAs (IsLocalization (deRhamSubmonoid p) (Localization (deRhamSubmonoid p)))
def σD (g : Γ p) : BdR p →ₐ[ℤ_[p]] BdR p where
  toRingHom := IsLocalization.map (M := deRhamSubmonoid p) (T := deRhamSubmonoid p) (BdR p) (σDp g) (by
    refine Submonoid.closure_le.2 ?_
    rintro _ ⟨a, ha, rfl⟩
    exact Submonoid.subset_closure ⟨_, gen_σ g a ha, (compMap_of _ _ _ (ker_σ g) a).symm⟩)
  commutes' a := by
    change IsLocalization.map _ _ _ (algebraMap (DeRhamPlusRing p) _ (algebraMap (AinfInvertP p) _
      (algebraMap (Ainf p) _ (algebraMap _ _ a)))) = algebraMap (DeRhamPlusRing p) _ (algebraMap (AinfInvertP p) _
      (algebraMap (Ainf p) _ (algebraMap _ _ a)))
    refine (IsLocalization.map_eq _ _).trans (congrArg _ ?_)
    refine (compMap_of _ _ _ (ker_σ g) _).trans ?_
    rw [extendToAinfInvertP_algebraMap, AlgHom.commutes]
    rfl
end
end DworkFamily.St

namespace DworkFamily.St
open scoped TensorProduct Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
abbrev LocalGaloisMatrixFunction (p : ℕ) [Fact p.Prime] (n : ℕ) : Type := Γ p → GL (Fin n) (PadicAlgClosure p)
def IsContinuousRepOnOpenSubgroup (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Prop :=
  IsOpen (H : Set (Γ p)) ∧ (∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b) ∧
    ContinuousOn (fun g => (ρ g).val) H
section
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R (PadicAlgClosure p)] [Algebra R B]
def baseChangeAlgHom (f : B →ₐ[R] B) : PadicAlgClosure p ⊗[R] B →ₐ[PadicAlgClosure p] PadicAlgClosure p ⊗[R] B :=
  Algebra.TensorProduct.map (AlgHom.id _ _) f
def act (σ : Γ p → B →ₐ[R] B) (ρ : LocalGaloisMatrixFunction p n) (g : Γ p)
    (W : Matrix (Fin n) (Fin n) (PadicAlgClosure p ⊗[R] B)) : Matrix (Fin n) (Fin n) (PadicAlgClosure p ⊗[R] B) :=
  (ρ g).val.map (algebraMap _ _) * W.map (baseChangeAlgHom (σ g))
def Adm (σ : Γ p → B →ₐ[R] B) (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Prop :=
  ∃ W : GL (Fin n) (PadicAlgClosure p ⊗[R] B), ∀ g ∈ H, act σ ρ g W.val = W.val
end
def IsCrystallineRep (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Prop := IsContinuousRepOnOpenSubgroup H ρ ∧ Adm σB H ρ
def IsDeRhamLocalRep (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) : Prop := IsContinuousRepOnOpenSubgroup H ρ ∧ Adm σD H ρ
def localCyclotomicCharacter (g : Γ p) : (PadicAlgClosure p)ˣ :=
  Units.map (algebraMap ℤ_[p] (PadicAlgClosure p)).toMonoidHom (cyclotomicCharacter (PadicAlgClosure p) p g.toRingEquiv)
def σCa (g : Γ p) : ℂ_[p] →ₐ[ℚ_[p]] ℂ_[p] where
  toRingHom := σC g
  commutes' a := by
    change σC g (algebraMap _ _ a) = _
    rw [IsScalarTower.algebraMap_apply ℚ_[p] (PadicAlgClosure p) ℂ_[p], ← PadicComplex.coe_eq, σC_coe,
      AlgEquiv.commutes]
def HodgeTateSpace (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) (γ : Γ p) (i : ℤ) :
    Submodule (PadicAlgClosure p) (Fin n → PadicAlgClosure p ⊗[ℚ_[p]] ℂ_[p]) where
  carrier := {x | (∀ g ∈ H, ((localCyclotomicCharacter g ^ i : (PadicAlgClosure p)ˣ) : PadicAlgClosure p) •
      ((ρ g).val.map (algebraMap _ _) *ᵥ fun l => baseChangeAlgHom (σCa g) (x l)) = x) ∧
    ∀ a : PadicAlgClosure p, (∀ g ∈ H, g a = a) → ∀ l, γ a • x l = ((1 : PadicAlgClosure p) ⊗ₜ (a : ℂ_[p])) * x l}
  zero_mem' := ⟨fun g _ => by
    rw [show (fun l => baseChangeAlgHom (σCa g) ((0 : Fin n → _) l)) = 0 from funext fun _ => map_zero _]
    simp, by simp⟩
  add_mem' := fun {x y} hx hy => ⟨fun g hg => by
    rw [show (fun l => baseChangeAlgHom (σCa g) ((x + y) l)) =
      (fun l => baseChangeAlgHom (σCa g) (x l)) + fun l => baseChangeAlgHom (σCa g) (y l) from funext fun _ => map_add _ _ _,
      Matrix.mulVec_add, smul_add, hx.1 g hg, hy.1 g hg],
    fun a ha l => by rw [Pi.add_apply, smul_add, mul_add, hx.2 a ha, hy.2 a ha]⟩
  smul_mem' := fun c x hx => ⟨fun g hg => by
    rw [show (fun l => baseChangeAlgHom (σCa g) ((c • x) l)) =
      c • (fun l => baseChangeAlgHom (σCa g) (x l)) from funext fun l => map_smul _ c (x l),
      Matrix.mulVec_smul, smul_comm, hx.1 g hg],
    fun a ha l => by rw [Pi.smul_apply, smul_comm, hx.2 a ha, mul_smul_comm]⟩
def HasHodgeTateWeightMultiset (H : Subgroup (Γ p)) (ρ : LocalGaloisMatrixFunction p n) (γ : Γ p) (M : Multiset ℤ) : Prop :=
  ∀ i, M.count i = Module.finrank (PadicAlgClosure p) (HodgeTateSpace H ρ γ i)
end
end DworkFamily.St

open scoped NumberField Polynomial Pointwise
open Polynomial NumberField IsDedekindDomain

noncomputable section
namespace DworkFamily.St
abbrev Qb : Type := AlgebraicClosure ℚ
abbrev AbsGaloisRat : Type := Qb ≃ₐ[ℚ] Qb
abbrev Zb : Type := 𝓞 Qb
abbrev Fld : Type := IntermediateField ℚ Qb
instance : IsAlgClosure ℚ Qb := AlgebraicClosure.instIsAlgClosure ℚ
instance : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
def Gal (k : Fld) : Subgroup AbsGaloisRat := k.fixingSubgroup
def DecompositionGroupAt (P : Ideal Zb) : Subgroup AbsGaloisRat := MulAction.stabilizer AbsGaloisRat P
def Ine (P : Ideal Zb) : Subgroup AbsGaloisRat := P.inertia AbsGaloisRat
def qN (k : Fld) (P : Ideal Zb) : ℕ := Nat.card (𝓞 k ⧸ P.under (𝓞 k))
def IsFrob (k : Fld) (P : Ideal Zb) (g : AbsGaloisRat) : Prop := g ∈ Gal k ∧ ∀ x : Zb, g • x - x ^ qN k P ∈ P
def Off (B : Finset ℕ) (P : Ideal Zb) : Prop := ∀ p ∈ B, p.Prime → (p : Zb) ∉ P
def cyc (e : ℕ) : Fld := IntermediateField.adjoin ℚ {z : Qb | z ^ e = 1}
variable {l n : ℕ} [Fact l.Prime]
abbrev Ql (l : ℕ) [Fact l.Prime] : Type := PadicAlgCl l
abbrev Rep (l n : ℕ) [Fact l.Prime] : Type := AbsGaloisRat → GL (Fin n) (Ql l)
def IsRep (k : Fld) (ρ : Rep l n) : Prop :=
  (∀ a ∈ Gal k, ∀ b ∈ Gal k, ρ (a * b) = ρ a * ρ b) ∧ ContinuousOn (fun g => (ρ g).val) (Gal k)
def eps (l : ℕ) [Fact l.Prime] (g : AbsGaloisRat) : Ql l :=
  algebraMap ℚ_[l] (Ql l) ((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l])
def res (j : Qb →+* Ql l) : Γ l →* AbsGaloisRat :=
  letI := j.toAlgebra
  (AlgEquiv.restrictNormalHom Qb).comp ⟨⟨fun γ => γ.restrictScalars ℚ, rfl⟩, fun _ _ => rfl⟩
def Ind (j : Qb →+* Ql l) (P : Ideal Zb) : Prop := ∀ x : Zb, x ∈ P ↔ ‖j x‖ < 1
def localGaloisSubgroup (j : Qb →+* Ql l) (k : Fld) (P : Ideal Zb) : Subgroup (Γ l) := (DecompositionGroupAt P ⊓ Gal k).comap (res j)
def pullbackToLocalGalois (j : Qb →+* Ql l) (ρ : Rep l n) : LocalGaloisMatrixFunction l n := fun γ => ρ (res j γ)
def CrisEta (k : Fld) (P : Ideal Zb) (ρ : Rep l n) : Prop := ∀ j : Qb →+* Ql l, Ind j P →
  IsCrystallineRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) ∧ IsDeRhamLocalRep (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) ∧
    HasHodgeTateWeightMultiset (localGaloisSubgroup j k P) (pullbackToLocalGalois j ρ) 1 (Finset.univ.val.map fun i : Fin n => (i.val : ℤ))
def HasTameInertialType (e : ℕ) (k : Fld) (P : Ideal Zb) (ρ : Rep l n) : Prop :=
  ¬ e ∣ qN k P ∧ orderOf (qN k P : ZMod e) = n ∧ ∃ (ϑ : AbsGaloisRat → (Ql l)ˣ) (Y : GL (Fin n) (Ql l)),
    (∀ a ∈ Ine P ⊓ Gal k, ∀ b ∈ Ine P ⊓ Gal k, ϑ (a * b) = ϑ a * ϑ b) ∧ (∀ g ∈ Ine P ⊓ Gal k, ϑ g ^ e = 1) ∧
    (∃ g ∈ Ine P ⊓ Gal k, orderOf (ϑ g) = e) ∧
    ∀ g ∈ Ine P ⊓ Gal k, (Y * ρ g * Y⁻¹).val = Matrix.diagonal fun i : Fin n => ((ϑ g ^ qN k P ^ i.val : (Ql l)ˣ) : Ql l)
def IsSplitInCMField (k : Fld) [NumberField k] [IsCMField k] (P : Ideal Zb) : Prop :=
  ∀ s ∈ DecompositionGroupAt P, (∀ x : k, s (x : Qb) = ((IsCMField.complexConj k x : k) : Qb)) → False

def FontaineMazurSystemsOddPrimeRank : Prop := ∀ n : ℕ, n.Prime → n ≠ 2 → ∃ J : ℕ, ∀ (e : ℕ) (F E : Fld) [NumberField F] [IsCMField F]
  (φ₀ : Qb →+* ℂ) (r : ∀ (l : ℕ) [Fact l.Prime], (Ql l ≃+* ℂ) → Rep l n) (H : Ideal Zb → Qb[X]) (B : Finset ℕ)
  (P₁ P₂ : Ideal Zb), FiniteDimensional ℚ E → (∀ P, ∀ i, (H P).coeff i ∈ E) →
  (∀ (l : ℕ) [Fact l.Prime] ι, IsRep F (r l ι)) →
  (∀ (l : ℕ) [Fact l.Prime] ι (s : AbsGaloisRat), (∀ x : F, s (x : Qb) = ((IsCMField.complexConj F x : F) : Qb)) → ∃ X : GL (Fin n) (Ql l),
    ∀ g ∈ Gal F, (r l ι (s * g * s⁻¹)).val = (eps l g)⁻¹ ^ (n - 1) • (X.val * ((r l ι g)⁻¹).val.transpose * X⁻¹.val)) →
  (∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → Off B P → (l : Zb) ∉ P →
    (∀ g ∈ Ine P ⊓ Gal F, r l ι g = 1) ∧
      ∀ φ, IsFrob F P φ → ((r l ι φ⁻¹).val.charpoly.map ι.toRingHom) = (H P).map φ₀) →
  (∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), P.IsMaximal → (l : Zb) ∉ P →
    (r l ι '' (Ine P ⊓ Gal F : Subgroup AbsGaloisRat)).Finite) →
  (∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] ι (P : Ideal Zb), C < l → P.IsMaximal → (l : Zb) ∈ P →
    CrisEta F P (r l ι)) →
  e.Prime → J < e → P₁.IsMaximal → P₂.IsMaximal →
  (∀ p : ℕ, p.Prime → (p : Zb) ∈ P₁ → (p : Zb) ∉ P₂) → IsSplitInCMField F P₁ → IsSplitInCMField F P₂ →
  (2 : Zb) ∉ P₁ → (2 : Zb) ∉ P₂ → (n : Zb) ∉ P₁ → (n : Zb) ∉ P₂ →
  (∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] ι, C < l → HasTameInertialType e F P₁ (r l ι) ∧ HasTameInertialType e F P₂ (r l ι)) →
  (∀ z ∈ IntermediateField.normalClosure ℚ (E ⊔ F ⊔ cyc e : Fld) Qb, z ^ n = 1 → z = 1) →
  ∃ φ : RamanujanSelberg.G F n → ℂ, RamanujanSelberg.IsCuspForm φ ∧
    (∀ τ : F →+* ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ φ ((Multiset.range n).map fun k : ℕ => ((n : ℂ) - 1) / 2 - k)) ∧
    (∃ B' : Finset ℕ, ∀ v v' : HeightOneSpectrum (𝓞 F), (∀ p ∈ B', p.Prime → (p : 𝓞 F) ∉ v.asIdeal) →
      (∀ x : 𝓞 F, x ∈ v.asIdeal ↔ IsCMField.ringOfIntegersComplexConj F x ∈ v'.asIdeal) →
      ∀ a b, RamanujanSelberg.Sat v φ a → RamanujanSelberg.Sat v' φ b → b = a.map (·⁻¹)) ∧
    ∀ (l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ), ∃ B' : Finset ℕ,
    ∀ (P : Ideal Zb) (v : HeightOneSpectrum (𝓞 F)), P.IsMaximal → Off B' P → (l : Zb) ∉ P →
      v.asIdeal = P.under (𝓞 F) → ∃ a : Multiset ℂ, RamanujanSelberg.Sat v φ a ∧ ∀ f, IsFrob F P f →
        (r l ι f⁻¹).val.charpoly.map ι.toRingHom =
          (a.map fun z => X - C ((Real.sqrt (RamanujanSelberg.q v) : ℂ) ^ (n - 1) * z)).prod
end DworkFamily.St
