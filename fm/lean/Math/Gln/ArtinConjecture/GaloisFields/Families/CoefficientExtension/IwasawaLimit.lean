import Gln.ArtinConjecture.GaloisFields.Families.CoefficientExtension.FiniteOrderCharacters
set_option autoImplicit false
open Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IwasawaLimitEvaluation
open ArtinGalois.Fam ArtinGalois.Fam.UnramifiedIwasawaPoints
open ArtinSoluble ArtinSoluble.Iwasawa
open DworkFamily.St (Ql)

variable {B : Base} {D : Datum B} {c : Coef B}

theorem norm_nat (l : ℕ) (h : ¬ B.p ∣ l) : ‖(l : Ql B.p)‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[B.p] (Ql B.p)), PadicAlgCl.norm_extends]
  exact Padic.norm_natCast_eq_one_iff.2 ((Fact.out : B.p.Prime).coprime_iff_not_dvd.2 h)

theorem norm_p_lt_one_padicComplex : ‖(B.p : ℂ_[B.p])‖ < 1 := by
  rw [← map_natCast (algebraMap (Ql B.p) ℂ_[B.p])]
  exact (PadicComplex.norm_extends _ _).trans_lt ArtinGaloisProofs.EisensteinLimitFiniteness.norm_p_lt

theorem p_mem {A : Type} [CommRing A] [IsLocalRing A] {x : A} (h : ¬ IsUnit x) : x ∈ IsLocalRing.maximalIdeal A :=
  (IsLocalRing.mem_maximalIdeal _).2 h

theorem rings (hO : CoefficientRingProperties) (c : Coef B) :
    ArtinSoluble.PComplete B.p c.O ∧ ArtinSoluble.PComplete B.p c.Br ∧ ArtinSoluble.PComplete B.p c.WW ∧
      ∀ l : ℕ, ¬ B.p ∣ l → IsUnit (l : c.O) := by
  obtain ⟨_, _, hc, -, hu, ⟨_, _, hcb, -, hub⟩, _, _, hcw, -, -, huw⟩ := (hO B c).1
  refine ⟨?_, ?_, ?_, fun l hl => (hu _).2 ?_⟩
  · refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.O) (p_mem fun h => ?_)
    have h1 := (hu _).1 h
    push_cast at h1
    exact absurd h1 ArtinGaloisProofs.EisensteinLimitFiniteness.norm_p_lt.ne
  · refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.Br) (p_mem fun h => ?_)
    have h1 := (hub _).1 h
    push_cast at h1
    exact absurd h1 norm_p_lt_one_padicComplex.ne
  · refine ArtinSoluble.PComplete.of_mem (IsLocalRing.maximalIdeal c.WW) (p_mem fun h => ?_)
    have h1 := (huw _).1 h
    push_cast at h1
    rw [← map_natCast (algebraMap ℂ_[B.p] (PadicComplexUltrapower B.p)), ArtinSoluble.Ultra.norm_const] at h1
    exact absurd h1 norm_p_lt_one_padicComplex.ne
  · push_cast
    exact norm_nat l hl

theorem sub_le (o : c.O) : ‖(o : Ql B.p)‖ ≤ 1 := (ArtinGaloisProofs.F8R_S.mem_Oof.1 o.2).2

abbrev coefficientInclusion₂ (c : Coef B) : c.O →+* Ql B.p := (Oof B c.Ep).subtype

abbrev fB (c : Coef B) : c.Br →+* ℂ_[B.p] := (Obr (Oof B c.Ep)).subtype

abbrev fW (c : Coef B) : c.WW →+* PadicComplexUltrapower B.p := (ArtinGalois.Fam.WW (Oof B c.Ep)).subtype

abbrev chC (χ : WeightGroup D →* (Ql B.p)ˣ) : WeightGroup D →* ℂ_[B.p]ˣ :=
  (Units.map (algebraMap (Ql B.p) ℂ_[B.p]).toMonoidHom).comp χ

abbrev chU (χ : WeightGroup D →* (Ql B.p)ˣ) : WeightGroup D →* (PadicComplexUltrapower B.p)ˣ := (Units.map (cstQ B.p).toMonoidHom).comp χ

theorem chC_one {χ : WeightGroup D →* (Ql B.p)ˣ} {U : OpenSubgroup (WeightGroup D)} (hU : ∀ g ∈ U, χ g = 1) :
    ∀ g ∈ U, chC χ g = 1 := fun g hg => by simp [chC, hU g hg]

theorem chU_eq_one {χ : WeightGroup D →* (Ql B.p)ˣ} {U : OpenSubgroup (WeightGroup D)} (hU : ∀ g ∈ U, χ g = 1) :
    ∀ g ∈ U, chU χ g = 1 := fun g hg => by simp [chU, hU g hg]

theorem norm_chr_eq_one {x : WeightIwasawaAlgebra D c →+* Ql B.p} (hx : IsFiniteOrderCharacterPoint x) (g : WeightGroup D) : ‖(chr x g : Ql B.p)‖ = 1 := by
  obtain ⟨N, hN, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (hx.2 g)
  rw [chr_coe]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN.ne').1 (by rw [← norm_pow, h, norm_one])

variable [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)]

theorem exists_level_eq_evalLevel_of_isCh [ArtinSoluble.PComplete B.p c.O] (hl : ∀ l : ℕ, ¬ B.p ∣ l → IsUnit (l : c.O)) {m : ℕ}
    (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) {x : WeightIwasawaAlgebra D c →+* Ql B.p} (hx : IsFiniteOrderCharacterPoint x) :
    ∃ (U : OpenSubgroup (WeightGroup D)) (hU : ∀ g ∈ U, chr x g = 1),
      ∀ z, x z = evalLevel (coefficientInclusion₂ c) (chr x) U hU (proj U z) := by
  obtain ⟨U, hU⟩ := exists_level_one (p := B.p) hl b x hx.2
  exact ⟨U, hU, eq_eval (p := B.p) U x _ _ hU hx.1 fun g => rfl⟩

theorem exists_isUnramifiedLinearExtension {x : WeightIwasawaAlgebra D c →+* Ql B.p} {U : OpenSubgroup (WeightGroup D)} (hU : ∀ g ∈ U, chr x g = 1)
    (hx : ∀ z, x z = evalLevel (coefficientInclusion₂ c) (chr x) U hU (proj U z)) : ∃ φ, IsUnramifiedLinearExtension x φ := by
  refine ⟨(evalLevel (fB c) (chC (chr x)) U (chC_one hU)).comp
    (proj (A := c.Br) U).toRingHom, ?_, fun o => eval_algebraMap U _ _ _ o⟩
  exact comp_eval U (integersToCompletedUnramified c) (coefficientInclusion₂ c) (algebraMap (Ql B.p) ℂ_[B.p]) (fB c) (fun a => rfl) (chr x) hU _ x hx

theorem exists_extension_of_evalLevel {x : WeightIwasawaAlgebra D c →+* Ql B.p} {U : OpenSubgroup (WeightGroup D)} (hU : ∀ g ∈ U, chr x g = 1)
    (hx : ∀ z, x z = evalLevel (coefficientInclusion₂ c) (chr x) U hU (proj U z)) : ∃ Φ, ExW x Φ := by
  refine ⟨(evalLevel (fW c) (chU (chr x)) U (chU_eq_one hU)).comp
    (proj (A := c.WW) U).toRingHom, ?_, fun o => eval_algebraMap U _ _ _ o⟩
  exact comp_eval U (oW c) (coefficientInclusion₂ c) (cstQ B.p) (fW c) (fun a => rfl) (chr x) hU _ x hx

theorem eq_evalLevel_of_isUnramifiedLinearExtension [ArtinSoluble.PComplete B.p c.Br] {x : WeightIwasawaAlgebra D c →+* Ql B.p} {U : OpenSubgroup (WeightGroup D)}
    (hU : ∀ g ∈ U, chr x g = 1) {φ : ArtinSoluble.Iwasawa c.Br (WeightGroup D) →+* ℂ_[B.p]} (hφ : IsUnramifiedLinearExtension x φ)
    (z : ArtinSoluble.Iwasawa c.Br (WeightGroup D)) :
    φ z = evalLevel (fB c) (chC (chr x)) U (chC_one hU) (proj U z) :=
  eq_eval (p := B.p) U φ _ _ _ hφ.2 (fun g => by
    simpa using congrArg (fun h : WeightIwasawaAlgebra D c →+* ℂ_[B.p] => h (ArtinSoluble.Iwasawa.of c.O g)) hφ.1) z

theorem extension_eq_evalLevel [ArtinSoluble.PComplete B.p c.WW] {x : WeightIwasawaAlgebra D c →+* Ql B.p} {U : OpenSubgroup (WeightGroup D)}
    (hU : ∀ g ∈ U, chr x g = 1) {Φ : ArtinSoluble.Iwasawa c.WW (WeightGroup D) →+* PadicComplexUltrapower B.p} (hΦ : ExW x Φ)
    (z : ArtinSoluble.Iwasawa c.WW (WeightGroup D)) :
    Φ z = evalLevel (fW c) (chU (chr x)) U (chU_eq_one hU) (proj U z) :=
  eq_eval (p := B.p) U Φ _ _ _ hΦ.2 (fun g => by
    simpa using congrArg (fun h : WeightIwasawaAlgebra D c →+* PadicComplexUltrapower B.p => h (ArtinSoluble.Iwasawa.of c.O g)) hΦ.1) z

omit [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)] in
theorem exists_limHom (c : Coef B) : ∃ L : (ℕ → c.Br) →+* c.WW,
    ∀ a : ℕ → c.Br, ArtinSoluble.Ultra.HasLim (fun n => (a n).1) (L a).1 := by
  choose z hz using fun a : ℕ → c.Br =>
    ArtinSoluble.Ultra.exists_hasLim (a := fun n => (a n).1) (C := 1) (Eventually.of_forall fun n => ArtinGaloisProofs.UnramifiedCoeffCharacters.norm_breve_le_one (a n))
  refine ⟨{ toFun := fun a => ⟨z a, fun n => (a n).1, fun n => (a n).2, hz a⟩
            map_one' := Subtype.ext ((hz 1).unique ArtinSoluble.Ultra.HasLim.one)
            map_mul' := fun a a' => Subtype.ext ((hz _).unique ((hz a).mul (hz a')))
            map_zero' := Subtype.ext ((hz 0).unique ArtinSoluble.Ultra.HasLim.zero)
            map_add' := fun a a' => Subtype.ext ((hz _).unique ((hz a).add (hz a'))) }, hz⟩

theorem lim_eval (U : OpenSubgroup (WeightGroup D)) (L : (ℕ → c.Br) →+* c.WW)
    (hL : ∀ a : ℕ → c.Br, ArtinSoluble.Ultra.HasLim (fun n => (a n).1) (L a).1) (χ : WeightGroup D →* (Ql B.p)ˣ)
    (hU : ∀ g ∈ U, χ g = 1) (y : Level (ℕ → c.Br) U) :
    ArtinSoluble.Ultra.HasLim
      (fun n => evalLevel (fB c) (chC χ) U (chC_one hU)
        (MonoidAlgebra.mapRingHom _ (Pi.evalRingHom (fun _ => c.Br) n) y))
      (evalLevel (fW c) (chU χ) U (chU_eq_one hU) (MonoidAlgebra.mapRingHom _ L y)) := by
  induction y using Level.induction with
  | single g a =>
    simp only [MonoidAlgebra.mapRingHom_single, evalLevel_single]
    exact (hL a).mul (ArtinSoluble.Ultra.HasLim.const _)
  | add u v hu hv => simp only [map_add]; exact hu.add hv

set_option maxHeartbeats 800000 in
theorem lim_main [ArtinSoluble.PComplete B.p c.O] [ArtinSoluble.PComplete B.p c.Br] [ArtinSoluble.PComplete B.p c.WW]
    (hl : ∀ l : ℕ, ¬ B.p ∣ l → IsUnit (l : c.O)) {m : ℕ}
    (b : WeightGroup D ≃ₜ* Multiplicative (Fin m → ℤ_[B.p])) (r : ℕ → ArtinSoluble.Iwasawa c.Br (WeightGroup D)) :
    ∃ r' : ArtinSoluble.Iwasawa c.WW (WeightGroup D),
    ∀ (x : WeightIwasawaAlgebra D c →+* Ql B.p) (φ : ℕ → ArtinSoluble.Iwasawa c.Br (WeightGroup D) →+* ℂ_[B.p]) Φ, IsFiniteOrderCharacterPoint x →
      (∀ᶠ n in (hyperfilter ℕ : Filter ℕ), IsUnramifiedLinearExtension x (φ n)) → ExW x Φ → ArtinSoluble.Ultra.HasLim (fun n => φ n (r n)) (Φ r') := by
  obtain ⟨R, hR⟩ := exists_iwasawa_pi_mapCoeff_eq (p := B.p) r
  obtain ⟨L, hL⟩ := exists_limHom c
  refine ⟨mapCoeff (WeightGroup D) L R, fun x φ Φ hx hφ hΦ => ?_⟩
  obtain ⟨U, hU, -⟩ := exists_level_eq_evalLevel_of_isCh hl b hx
  exact lim_cast R r L U hR (evalLevel (fB c) (chC (chr x)) U (chC_one hU))
    (evalLevel (fW c) (chU (chr x)) U (chU_eq_one hU)) φ Φ (hφ.mono fun n hn z => eq_evalLevel_of_isUnramifiedLinearExtension hU hn z)
    (fun z => extension_eq_evalLevel hU hΦ z) (lim_eval U L hL (chr x) hU (proj U R))

omit [ArtinSoluble.IsFiniteZpModule B.p (WeightGroup D)] in
theorem hasLim_apply_of_iwasawaUltralimit {x : WeightIwasawaAlgebra D c →+* Ql B.p} {U : OpenSubgroup (WeightGroup D)} (hU : ∀ g ∈ U, chr x g = 1)
    (hx : ∀ z, x z = evalLevel (coefficientInclusion₂ c) (chr x) U hU (proj U z)) (hb : ∀ z, ‖x z‖ ≤ 1)
    {a : ℕ → WeightIwasawaAlgebra D c} {a' : WeightIwasawaAlgebra D c} (h : IsIwasawaUltralimit B.p a a') :
    ArtinSoluble.Ultra.HasLim (fun n => algebraMap (Ql B.p) ℂ_[B.p] (x (a n))) (cstQ B.p (x a')) := by
  have ht := ArtinGaloisProofs.EisensteinLimitFiniteness.tendsto_of_isIwasawaUltralimit₂ B.p x hb ArtinGaloisProofs.EisensteinLimitFiniteness.norm_p_lt (fun k => ⟨U, fun z hz => by
    rw [hx z, hz, map_zero, norm_zero]; positivity⟩) h
  refine ArtinSoluble.Ultra.hasLim_const_iff.2 ?_
  have hc : Continuous (algebraMap (Ql B.p) ℂ_[B.p]) :=
    (AddMonoidHomClass.isometry_of_norm _ fun z => PadicComplex.norm_extends _ z).continuous
  exact (hc.tendsto _).comp ht

end ArtinGaloisProofs.IwasawaLimitEvaluation
