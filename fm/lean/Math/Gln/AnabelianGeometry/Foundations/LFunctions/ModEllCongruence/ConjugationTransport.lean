import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.Defs

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

open Polynomial KummerReductionSourceData HE

section Port

variable {Ka Kb Oa Ob : Type} [Field Ka] [Field Kb] [Field Oa] [Field Ob] [Algebra Ka Oa]
  [Algebra Kb Ob]

def ConjugateFixesBase (Kb : Type) [Field Kb] [Algebra Kb Ob] (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa) : Prop :=
  ∀ k : Kb, e (g (e.symm (algebraMap Kb Ob k))) = algebraMap Kb Ob k

def ConjugateAlgEquiv (Kb : Type) [Field Kb] [Algebra Kb Ob] (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa)
    (H : ConjugateFixesBase Kb e g) : Ob ≃ₐ[Kb] Ob :=
  AlgEquiv.ofRingEquiv (f := (e.symm.trans g.toRingEquiv).trans e) H

theorem conjugateAlgEquiv_apply (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa) (H : ConjugateFixesBase Kb e g) (x : Ob) :
    ConjugateAlgEquiv Kb e g H x = e (g (e.symm x)) := rfl

theorem conjugateAlgEquiv_inv_apply (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa) (H : ConjugateFixesBase Kb e g) (x : Ob) :
    (ConjugateAlgEquiv Kb e g H)⁻¹ x = e (g⁻¹ (e.symm x)) := by
  apply (ConjugateAlgEquiv Kb e g H).injective
  rw [AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, conjugateAlgEquiv_apply, RingEquiv.symm_apply_apply,
    AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]

open Classical in
def PullbackAlongConjugation (e : Oa ≃+* Ob) {Z : Type} [Zero Z] (f : (Ob ≃ₐ[Kb] Ob) → Z) :
    (Oa ≃ₐ[Ka] Oa) → Z :=
  fun g => if H : ConjugateFixesBase Kb e g then f (ConjugateAlgEquiv Kb e g H) else 0

theorem pullbackAlongConjugation_pos (e : Oa ≃+* Ob) {Z : Type} [Zero Z] (f : (Ob ≃ₐ[Kb] Ob) → Z)
    {g : Oa ≃ₐ[Ka] Oa} (H : ConjugateFixesBase Kb e g) : PullbackAlongConjugation e f g = f (ConjugateAlgEquiv Kb e g H) := by
  unfold PullbackAlongConjugation; rw [dif_pos H]

theorem pullbackAlongConjugation_neg (e : Oa ≃+* Ob) {Z : Type} [Zero Z] (f : (Ob ≃ₐ[Kb] Ob) → Z)
    {g : Oa ≃ₐ[Ka] Oa} (H : ¬ ConjugateFixesBase Kb e g) : PullbackAlongConjugation e f g = 0 := by
  unfold PullbackAlongConjugation; rw [dif_neg H]

theorem pullbackAlongConjugation_pull (e : Oa ≃+* Ob) {Z : Type} [Zero Z] (f : (Ob ≃ₐ[Kb] Ob) → Z)
    (hsupp : ∀ h : Ob ≃ₐ[Kb] Ob, ¬ ConjugateFixesBase Ka (e.symm : Ob ≃+* Oa) h → f h = 0) :
    PullbackAlongConjugation (Ka := Kb) e.symm (PullbackAlongConjugation (Ka := Ka) e f) = f := by
  funext h
  by_cases H : ConjugateFixesBase Ka (e.symm : Ob ≃+* Oa) h
  · rw [pullbackAlongConjugation_pos _ _ H]
    have H' : ConjugateFixesBase Kb e (ConjugateAlgEquiv Ka e.symm h H) := fun k => by
      simp [conjugateAlgEquiv_apply]
    rw [pullbackAlongConjugation_pos _ _ H']
    congr 1
    ext x
    simp [conjugateAlgEquiv_apply]
  · rw [pullbackAlongConjugation_neg _ _ H, hsupp h H]

def PullbackAlongConjugationLinear (e : Oa ≃+* Ob) (l : ℕ) :
    ((Ob ≃ₐ[Kb] Ob) → ZMod l) →ₗ[ZMod l] ((Oa ≃ₐ[Ka] Oa) → ZMod l) where
  toFun := PullbackAlongConjugation e
  map_add' f g := by
    funext x
    show PullbackAlongConjugation e (f + g) x = PullbackAlongConjugation e f x + PullbackAlongConjugation e g x
    by_cases H : ConjugateFixesBase Kb e x
    · simp only [pullbackAlongConjugation_pos _ _ H, Pi.add_apply]
    · simp only [pullbackAlongConjugation_neg _ _ H, add_zero]
  map_smul' c f := by
    funext x
    show PullbackAlongConjugation e (c • f) x = c • PullbackAlongConjugation e f x
    by_cases H : ConjugateFixesBase Kb e x
    · simp only [pullbackAlongConjugation_pos _ _ H, Pi.smul_apply]
    · simp only [pullbackAlongConjugation_neg _ _ H, smul_zero]

theorem pullbackAlongConjugationLinear_apply (e : Oa ≃+* Ob) (l : ℕ) (f : (Ob ≃ₐ[Kb] Ob) → ZMod l) :
    PullbackAlongConjugationLinear (Ka := Ka) e l f = PullbackAlongConjugation e f := rfl

theorem ringEquiv_apply_mem_kO_iff {p : ℕ} (e : Oa ≃+* Ob) (x : Oa) : e x ∈ kO Ob p ↔ x ∈ kO Oa p := by
  simp only [kO, Set.mem_ofPred_eq, ← map_pow, e.injective.eq_iff]

theorem conjugateAlgEquiv_fixes_kO_iff {p : ℕ} (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa) (H : ConjugateFixesBase Kb e g) :
    (∀ x ∈ kO Ob p, ConjugateAlgEquiv Kb e g H x = x) ↔ ∀ x ∈ kO Oa p, g x = x := by
  constructor
  · intro h x hx
    have := h (e x) ((ringEquiv_apply_mem_kO_iff e x).2 hx)
    rw [conjugateAlgEquiv_apply, RingEquiv.symm_apply_apply] at this
    exact e.injective this
  · intro h x hx
    rw [conjugateAlgEquiv_apply, h _ ((ringEquiv_apply_mem_kO_iff e _).1 (by simpa using hx)), RingEquiv.apply_symm_apply]

theorem conjugateAlgEquiv_fixes_root_and_kO_iff {p : ℕ} (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa) (H : ConjugateFixesBase Kb e g) (y : Oa) :
    (ConjugateAlgEquiv Kb e g H (e y) = e y ∧ ∀ x ∈ kO Ob p, ConjugateAlgEquiv Kb e g H x = x) ↔
      (g y = y ∧ ∀ x ∈ kO Oa p, g x = x) := by
  rw [conjugateAlgEquiv_fixes_kO_iff e g H, conjugateAlgEquiv_apply, RingEquiv.symm_apply_apply, e.injective.eq_iff]

theorem chi_conjugateAlgEquiv {p : ℕ} [Fact p.Prime] {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : Oa → AlgebraicClosure kk) (y : Oa)
    (e : Oa ≃+* Ob) (g : Oa ≃ₐ[Ka] Oa) (H : ConjugateFixesBase Kb e g) :
    chi om io (fun x => ep (e.symm x)) (e y) (ConjugateAlgEquiv Kb e g H) = chi om io ep y g := by
  unfold chi
  rw [conjugateAlgEquiv_apply, RingEquiv.symm_apply_apply, ← map_div₀]
  simp only [RingEquiv.symm_apply_apply]

theorem valuation_lt_one_iff_mem_and_not_unit {O : Type} [Field O] (A : ValuationSubring O) (x : O) :
    A.valuation x < 1 ↔ x ∈ A ∧ ¬ (x ≠ 0 ∧ x⁻¹ ∈ A) := by
  constructor
  · intro h
    have hx : x ∈ A := (A.valuation_le_one_iff x).1 h.le
    refine ⟨hx, fun ⟨h0, hi⟩ => ?_⟩
    have hu : IsUnit (⟨x, hx⟩ : A) :=
      ⟨⟨⟨x, hx⟩, ⟨x⁻¹, hi⟩, Subtype.ext (mul_inv_cancel₀ h0), Subtype.ext (inv_mul_cancel₀ h0)⟩, rfl⟩
    have := (A.valuation_eq_one_iff _).1 hu
    simp only at this
    rw [this] at h
    exact lt_irrefl _ h
  · rintro ⟨hx, hn⟩
    rcases A.valuation_lt_one_or_eq_one ⟨x, hx⟩ with h | h
    · exact h
    · exfalso
      obtain ⟨b, hb⟩ := ((A.valuation_eq_one_iff _).2 h).exists_right_inv
      have hb' : x * (b : O) = 1 := congrArg Subtype.val hb
      apply hn
      refine ⟨left_ne_zero_of_mul_eq_one hb', ?_⟩
      rw [inv_eq_of_mul_eq_one_right hb']
      exact b.2

theorem valuation_comap_symm_lt_one_iff (w : ValuationSubring Oa) (e : Oa ≃+* Ob) (x : Ob) :
    (w.comap (e.symm : Ob ≃+* Oa).toRingHom).valuation x < 1 ↔ w.valuation (e.symm x) < 1 := by
  rw [valuation_lt_one_iff_mem_and_not_unit, valuation_lt_one_iff_mem_and_not_unit]
  simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀,
    ne_eq, map_eq_zero_iff _ e.symm.injective]

theorem pullback_mem_kummerCharacters {p : ℕ} [Fact p.Prime] {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : Oa → AlgebraicClosure kk) (y : Oa)
    (e : Oa ≃+* Ob)
    (hfix : ∀ g : Oa ≃ₐ[Ka] Oa, (∀ x ∈ kO Oa p, g x = x) → ConjugateFixesBase Kb e g)
    (hE : ∀ E2 : IntermediateField Kb Ob, FiniteDimensional Kb E2 →
      ∃ E1 : IntermediateField Ka Oa, FiniteDimensional Ka E1 ∧
        ∀ h : Oa ≃ₐ[Ka] Oa, (∀ x ∈ E1, h x = x) → ∀ x ∈ E2, e (h (e.symm x)) = x)
    (ka : (Ob ≃ₐ[Kb] Ob) → ZMod l)
    (hka : ka ∈ ContinuousModLCharacterSet om io (fun x => ep (e.symm x)) (e y) (∅ : Set (ValuationSubring Kb))) :
    PullbackAlongConjugation e ka ∈ ContinuousModLCharacterSet om io ep y (∅ : Set (ValuationSubring Ka)) := by
  obtain ⟨k1, k2, ⟨E2, hE2f, hE2⟩, k4, k5⟩ := hka
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    by_cases H : ConjugateFixesBase Kb e g
    · rw [pullbackAlongConjugation_pos _ _ H]
      exact k1 _ (by rwa [conjugateAlgEquiv_fixes_root_and_kO_iff])
    · exact pullbackAlongConjugation_neg _ _ H
  · intro h1 h2 hh1 hh2
    have H1 := hfix h1 hh1.2
    have H2 := hfix h2 hh2.2
    have H12 := hfix (h1 * h2) (fun x hx => by rw [AlgEquiv.mul_apply, hh2.2 x hx, hh1.2 x hx])
    rw [pullbackAlongConjugation_pos _ _ H12, pullbackAlongConjugation_pos _ _ H1, pullbackAlongConjugation_pos _ _ H2]
    have : ConjugateAlgEquiv Kb e (h1 * h2) H12 = ConjugateAlgEquiv Kb e h1 H1 * ConjugateAlgEquiv Kb e h2 H2 := by
      ext x; simp [conjugateAlgEquiv_apply]
    rw [this]
    exact k2 _ _ ((conjugateAlgEquiv_fixes_root_and_kO_iff e h1 H1 y).2 hh1) ((conjugateAlgEquiv_fixes_root_and_kO_iff e h2 H2 y).2 hh2)
  · obtain ⟨E1, hf, hE1⟩ := hE E2 hE2f
    refine ⟨E1, hf, fun h hh => ?_⟩
    have H : ConjugateFixesBase Kb e h := fun k => hE1 h hh _ (E2.algebraMap_mem k)
    rw [pullbackAlongConjugation_pos _ _ H]
    exact hE2 _ (fun x hx => hE1 h hh x hx)
  · intro w hw _ h hI
    by_cases H : ConjugateFixesBase Kb e h
    · rw [pullbackAlongConjugation_pos _ _ H]
      refine k4 (w.comap (e.symm : Ob ≃+* Oa).toRingHom) ?_ (Set.notMem_empty _) _ ⟨fun a => ?_, fun a ha => ?_⟩
      · intro htop
        apply hw
        rw [eq_top_iff]
        intro x _
        have : e x ∈ w.comap (e.symm : Ob ≃+* Oa).toRingHom := by rw [htop]; trivial
        simpa [ValuationSubring.mem_comap] using this
      · simp only [ValuationSubring.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          conjugateAlgEquiv_apply, RingEquiv.symm_apply_apply]
        exact hI.1 _
      · rw [valuation_comap_symm_lt_one_iff]
        have ha' : e.symm a ∈ w := by simpa [ValuationSubring.mem_comap] using ha
        simpa [conjugateAlgEquiv_apply, map_sub] using hI.2 _ ha'
    · exact pullbackAlongConjugation_neg _ _ H
  · intro g h hg hh
    have Hg := hfix g hg
    have Hh := hfix h hh.2
    have hgi : ∀ x ∈ kO Oa p, g⁻¹ x = x := fun x hx => by
      rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq]; exact (hg x hx).symm
    have Hc := hfix (g * h * g⁻¹) (fun x hx => by
      rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, hgi x hx, hh.2 x hx, hg x hx])
    rw [pullbackAlongConjugation_pos _ _ Hc, pullbackAlongConjugation_pos _ _ Hh, ← chi_conjugateAlgEquiv om io ep y e g Hg]
    have : ConjugateAlgEquiv Kb e (g * h * g⁻¹) Hc =
        ConjugateAlgEquiv Kb e g Hg * ConjugateAlgEquiv Kb e h Hh * (ConjugateAlgEquiv Kb e g Hg)⁻¹ := by
      ext x; simp [conjugateAlgEquiv_apply, conjugateAlgEquiv_inv_apply]
    rw [this]
    exact k5 _ _ ((conjugateAlgEquiv_fixes_kO_iff e g Hg).2 hg) ((conjugateAlgEquiv_fixes_root_and_kO_iff e h Hh y).2 hh)

theorem map_aeval_apply_of_intertwining {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
    [Module R N] (T : M →ₗ[R] N) (P1 : Module.End R M) (P2 : Module.End R N)
    (h : ∀ m, T (P1 m) = P2 (T m)) (B : R[X]) (m : M) :
    T (Polynomial.aeval P1 B m) = Polynomial.aeval P2 B (T m) := by
  have hit : ∀ n m, T ((P1 ^ n) m) = (P2 ^ n) (T m) := by
    intro n
    induction n with
    | zero => intro m; simp
    | succ n ih => intro m; rw [pow_succ', Module.End.mul_apply, h, ih, pow_succ', Module.End.mul_apply]
  induction B using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
      map_smul, hit]

end Port

section Port2

variable {K1 K2 O1 O2 : Type} [Field K1] [Field K2] [Field O1] [Field O2] [Algebra K1 O1]
  [Algebra K2 O2]

theorem pullbackAlongConjugation_Ph {p : ℕ} [Fact p.Prime] {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : O1 → AlgebraicClosure kk) (y : O1)
    (ψ : O1 ≃+* O2) (ga1 : O1 ≃ₐ[K1] O1) (ga2 : O2 ≃ₐ[K2] O2)
    (hga : ∀ x, ga2 x = ψ (ga1 (ψ.symm x))) (f : (O1 ≃ₐ[K1] O1) → ZMod l) :
    PullbackAlongConjugation (Ka := K2) (ψ.symm : O2 ≃+* O1) (TwistedConjugationOperator om io ep y ga1 f) =
      TwistedConjugationOperator om io (fun x => ep (ψ.symm x)) (ψ y) ga2 (PullbackAlongConjugation (Ka := K2) (ψ.symm : O2 ≃+* O1) f) := by
  have H0 : ConjugateFixesBase K2 ψ ga1 := fun k => by rw [← hga]; exact ga2.commutes k
  have hg2 : ga2 = ConjugateAlgEquiv K2 ψ ga1 H0 := AlgEquiv.ext hga
  subst hg2
  funext h
  simp only [TwistedConjugationOperator, LinearMap.smul_apply, LinearMap.funLeft_apply, Pi.smul_apply,
    smul_eq_mul, chi_conjugateAlgEquiv]
  have hiff : ConjugateFixesBase K1 (ψ.symm : O2 ≃+* O1) (ConjugateAlgEquiv K2 ψ ga1 H0 * h * (ConjugateAlgEquiv K2 ψ ga1 H0)⁻¹)
      ↔ ConjugateFixesBase K1 (ψ.symm : O2 ≃+* O1) h := by
    unfold ConjugateFixesBase
    refine forall_congr' fun k => ?_
    have h1 : ga1⁻¹ (algebraMap K1 O1 k) = algebraMap K1 O1 k := by
      rw [AlgEquiv.aut_inv]; exact ga1.symm.commutes k
    simp only [AlgEquiv.mul_apply, conjugateAlgEquiv_inv_apply, conjugateAlgEquiv_apply, RingEquiv.symm_symm,
      RingEquiv.symm_apply_apply, h1]
    constructor
    · intro hk
      apply ga1.injective
      rw [hk, ga1.commutes]
    · intro hk
      rw [hk, ga1.commutes]
  by_cases H : ConjugateFixesBase K1 (ψ.symm : O2 ≃+* O1) h
  · have H' := hiff.2 H
    rw [pullbackAlongConjugation_pos _ _ H, pullbackAlongConjugation_pos _ _ H']
    simp only [LinearMap.smul_apply, LinearMap.funLeft_apply, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul]
    congr 1
    apply congrArg f
    ext x
    simp [conjugateAlgEquiv_apply, conjugateAlgEquiv_inv_apply]
  · have H' : ¬ _ := fun h' => H (hiff.1 h')
    rw [pullbackAlongConjugation_neg _ _ H, pullbackAlongConjugation_neg _ _ H', mul_zero]

theorem kummerCharacters_transport {p : ℕ} [Fact p.Prime] {kk : Type} [Field kk] (om : TeichmullerMapData kk p) {Q l : ℕ}
    (io : Subring.closure (SUnitExceptionalSet.TeichmullerImageOfFiniteField om Q) →+* ZMod l) (ep : O1 → AlgebraicClosure kk) (y : O1)
    (ψ : O1 ≃+* O2) (ga1 : O1 ≃ₐ[K1] O1) (ga2 : O2 ≃ₐ[K2] O2)
    (hga : ∀ x, ga2 x = ψ (ga1 (ψ.symm x)))
    (h12 : ∀ g : O1 ≃ₐ[K1] O1, (∀ x ∈ kO O1 p, g x = x) → ConjugateFixesBase K2 ψ g)
    (h21 : ∀ g : O2 ≃ₐ[K2] O2, (∀ x ∈ kO O2 p, g x = x) → ConjugateFixesBase K1 (ψ.symm : O2 ≃+* O1) g)
    (hE : ∀ E2 : IntermediateField K2 O2, FiniteDimensional K2 E2 →
      ∃ E1 : IntermediateField K1 O1, FiniteDimensional K1 E1 ∧
        ∀ h : O1 ≃ₐ[K1] O1, (∀ x ∈ E1, h x = x) → ∀ x ∈ E2, ψ (h (ψ.symm x)) = x)
    (B' : (ZMod l)[X]) :
    Kills (TwistedConjugationOperator om io ep y ga1) B' (ContinuousModLCharacterSet om io ep y (∅ : Set (ValuationSubring K1))) →
      Kills (TwistedConjugationOperator om io (fun x => ep (ψ.symm x)) (ψ y) ga2) B'
        (ContinuousModLCharacterSet om io (fun x => ep (ψ.symm x)) (ψ y) (∅ : Set (ValuationSubring K2))) := by
  intro hK ka hka
  have hS := pullback_mem_kummerCharacters om io ep y ψ h12 hE ka hka
  have h0 := hK _ hS
  have hTS : PullbackAlongConjugation (Ka := K2) (ψ.symm : O2 ≃+* O1) (PullbackAlongConjugation (Ka := K1) ψ ka) = ka := by
    apply pullbackAlongConjugation_pull
    intro h hh
    apply hka.1
    rintro ⟨-, hfx⟩
    exact hh (h21 h hfx)
  rw [← hTS, ← pullbackAlongConjugationLinear_apply, ← map_aeval_apply_of_intertwining, h0, map_zero]
  intro m
  rw [pullbackAlongConjugationLinear_apply, pullbackAlongConjugationLinear_apply]
  exact pullbackAlongConjugation_Ph om io ep y ψ ga1 ga2 hga m

end Port2

end LFunctionModPrime
end G
end PadicSections
