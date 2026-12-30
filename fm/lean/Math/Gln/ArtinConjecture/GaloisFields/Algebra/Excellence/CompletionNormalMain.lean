import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.CoefficientRing
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.CompletedLocalRing
import Gln.ArtinConjecture.GaloisFields.Algebra.Excellence.Statement
set_option autoImplicit false
set_option maxHeartbeats 800000
open IsLocalRing MvPowerSeries ArtinGalois.ReciprocityTheoremAssembly
noncomputable section
namespace ArtinGaloisProofs.NormalRetract

theorem C_alg {σ R : Type} [CommRing R] (r : R) : (C r : MvPowerSeries σ R) = algebraMap R _ r := by
  simp [MvPowerSeries.algebraMap_apply]

theorem alg_C {σ R T : Type} [CommRing R] [CommRing T] [Algebra R T] (f : MvPowerSeries σ R →ₐ[R] T) (r : R) :
    f (C r) = algebraMap R T r := by
  rw [C_alg, f.commutes]

abbrev Z (σ R : Type) [CommRing R] : Ideal (MvPowerSeries σ R) := RingHom.ker (constantCoeff (σ := σ) (R := R))

abbrev Z2 (σ τ R : Type) [CommRing R] : Ideal (MvPowerSeries σ (MvPowerSeries τ R)) :=
  (Z τ R).comap (constantCoeff (σ := σ) (R := MvPowerSeries τ R))

instance Z_complete {σ R : Type} [CommRing R] [Finite σ] : IsAdicComplete (Z σ R) (MvPowerSeries σ R) :=
  ArtinSoluble.CA.isAdicComplete_comap_constantCoeff ⊥

instance Z2_complete {σ τ R : Type} [CommRing R] [Finite σ] [Finite τ] :
    IsAdicComplete (Z2 σ τ R) (MvPowerSeries σ (MvPowerSeries τ R)) :=
  ArtinSoluble.CA.isAdicComplete_comap_constantCoeff _

theorem X_mem_Z {σ R : Type} [CommRing R] (i : σ) : (X i : MvPowerSeries σ R) ∈ Z σ R := by simp [Z]

theorem C_X_mem_Z2 {σ τ R : Type} [CommRing R] (i : τ) : (C (X i) : MvPowerSeries σ (MvPowerSeries τ R)) ∈ Z2 σ τ R := by
  simp [Z2, Z]

theorem X_mem_Z2 {σ τ R : Type} [CommRing R] (i : σ) : (X i : MvPowerSeries σ (MvPowerSeries τ R)) ∈ Z2 σ τ R := by
  simp [Z2, Z]

abbrev Ac (O : Type) [CommRing O] {m : ℕ} (J : Set (Fin m)) : Type := MvPowerSeries {i : Fin m // i ∉ J} O
abbrev IteratedPowerSeriesSplit (O : Type) [CommRing O] {m : ℕ} (J : Set (Fin m)) : Type := MvPowerSeries {i : Fin m // i ∈ J} (Ac O J)

theorem main (hB : HatBasic) (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m : ℕ)
    (J : Set (Fin m)) [(Spc O J).IsPrime] :
    IsDomain (Hat (Spc O J)) ∧ IsIntegrallyClosed (Hat (Spc O J)) := by
  classical
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have hϖm : ϖ ∈ maximalIdeal O := hϖ.maximalIdeal_eq ▸ Ideal.mem_span_singleton_self ϖ
  obtain ⟨incl, hincl⟩ := ArtinSoluble.CA.exists_eval (R := O) (S := MvPowerSeries (Fin m) O)
    (Z (Fin m) O) (fun j : {i : Fin m // i ∉ J} => (X j.1 : MvPowerSeries (Fin m) O)) (fun j => X_mem_Z _)
  obtain ⟨φ₁, hφ₁⟩ := ArtinSoluble.CA.exists_eval (R := O) (S := IteratedPowerSeriesSplit O J) (Z2 _ _ O)
    (fun i : Fin m => if h : i ∈ J then (X ⟨i, h⟩ : IteratedPowerSeriesSplit O J) else C (X ⟨i, h⟩ : Ac O J))
    (fun i => by by_cases h : i ∈ J <;> simp only [h, CompatibilityTheory.dite_true, CompatibilityTheory.dite_false, X_mem_Z2, C_X_mem_Z2])
  have hincC : ∀ o, incl (C o) = C o := fun o => by rw [alg_C, C_alg]
  have hφ₁C : ∀ o, φ₁ (C o) = C (C o) := fun o => by
    rw [alg_C, MvPowerSeries.algebraMap_apply, ← C_alg]
  let ψ : MvPowerSeries (Fin m) O →+* Ac O J := constantCoeff.comp φ₁.toRingHom
  have hψC : ∀ o, ψ (C o) = C o := fun o => by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ₁C, constantCoeff_C]
  have hψX : ∀ i, ψ (X i) = if h : i ∈ J then 0 else X ⟨i, h⟩ := fun i => by
    simp only [ψ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ₁]
    by_cases h : i ∈ J <;> simp [h]
  have hψincl : ∀ s, ψ (incl s) = s := by
    have := hom_eq (Z _ O) (ψ.comp incl.toRingHom) (RingHom.id _)
      (fun o => by simp [hincC, hψC]) (fun j => by simp [hincl, hψX, j.2])
      (fun j => by simpa [hincl, hψX, j.2] using X_mem_Z (R := O) j)
    exact fun s => RingHom.congr_fun this s
  have hψq : ∀ a ∈ Spc O J, C ϖ ∣ ψ a := by
    have : Spc O J ≤ (Ideal.span {(C ϖ : Ac O J)}).comap ψ := by
      refine sup_le ?_ ?_
      · rw [Ideal.map_le_iff_le_comap]
        intro o ho
        rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton] at ho
        obtain ⟨t, rfl⟩ := ho
        rw [Ideal.mem_comap, Ideal.mem_comap, hψC, map_mul]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
      · rw [Ideal.span_le]
        rintro _ ⟨i, hi, rfl⟩
        show ψ (X i) ∈ Ideal.span {(C ϖ : Ac O J)}
        rw [hψX, dif_pos hi]
        exact zero_mem _
    exact fun a ha => Ideal.mem_span_singleton.1 (this ha)
  have hXm : ∀ i, (X i : MvPowerSeries (Fin m) O) ∈ maximalIdeal _ := fun i => by
    simp [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff]
  have hdec : ∀ a, a - incl (ψ a) ∈ Ideal.span ((X : Fin m → MvPowerSeries (Fin m) O) '' J) := by
    set K := Ideal.span ((X : Fin m → MvPowerSeries (Fin m) O) '' J)
    have hKm : K ≤ maximalIdeal _ := by
      rw [Ideal.span_le]; rintro _ ⟨i, -, rfl⟩; exact hXm i
    haveI : Nontrivial (MvPowerSeries (Fin m) O ⧸ K) :=
      Ideal.Quotient.nontrivial_iff.2 (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top hKm)
    haveI : IsLocalRing (MvPowerSeries (Fin m) O ⧸ K) :=
      IsLocalRing.of_surjective' (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
    have hmaxQ : (maximalIdeal (MvPowerSeries (Fin m) O ⧸ K)).comap (Ideal.Quotient.mk K) = maximalIdeal _ := by
      have := Ideal.comap_isMaximal_of_surjective (Ideal.Quotient.mk K) Ideal.Quotient.mk_surjective
        (K := maximalIdeal (MvPowerSeries (Fin m) O ⧸ K))
      exact IsLocalRing.eq_maximalIdeal this
    haveI : IsHausdorff (maximalIdeal (MvPowerSeries (Fin m) O ⧸ K)) (MvPowerSeries (Fin m) O ⧸ K) :=
      IsHausdorff.of_isLocalRing _ _ (maximalIdeal.isMaximal _).ne_top
    have := hom_eq (maximalIdeal _) (Ideal.Quotient.mk K) ((Ideal.Quotient.mk K).comp (incl.toRingHom.comp ψ))
      (fun o => by simp [hψC, hincC])
      (fun i => by
        by_cases h : i ∈ J
        · simp only [RingHom.comp_apply, hψX, dif_pos h, map_zero]
          exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, h, rfl⟩)
        · simp [hψX, h, hincl])
      (fun i => Ideal.mem_comap.1 (hmaxQ.symm ▸ hXm i))
    exact fun a => Ideal.Quotient.eq.1 (RingHom.congr_fun this a)
  have hq : ∀ a, a ∈ Spc O J ↔ C ϖ ∣ ψ a := fun a => ⟨hψq a, fun ⟨t, ht⟩ => by
    have hK : Ideal.span ((X : Fin m → MvPowerSeries (Fin m) O) '' J) ≤ Spc O J := le_sup_right
    have hC' : incl (ψ a) ∈ Spc O J := by
      rw [ht, map_mul, hincC]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hϖm))
    simpa using add_mem (hK (hdec a)) hC'⟩
  obtain ⟨⟨hBn, hBl, hBc⟩, -, hu, -, huniv, -⟩ := hB (MvPowerSeries (Fin m) O) (Spc O J)
  have hBcnl : IsCompleteNoetherianLocal₆ (Hat (Spc O J)) := ⟨hBn, hBl, hBc⟩
  have hmaxB : maximalIdeal (Hat (Spc O J)) = (Spc O J).map (toHat (Spc O J)) :=
    ArtinSoluble.CompletedLocal.maximalIdeal_eq (Spc O J)
  have hin : ∀ a ∈ Spc O J, toHat (Spc O J) a ∈ maximalIdeal (Hat (Spc O J)) := fun a ha => by
    rw [hmaxB]; exact Ideal.mem_map_of_mem _ ha
  have hCϖ : incl (C ϖ) ∈ Spc O J := by
    rw [hincC]; exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hϖm)
  set r := red O {i : Fin m // i ∉ J} hϖ
  obtain ⟨h₀, hh₀⟩ := r.exists_lift (y0 O _) (maximalIdeal (Hat (Spc O J))) ((toHat (Spc O J)).comp incl.toRingHom)
    (hin _ hCϖ) (fun s hs => (hu _).2 fun h => hs (by
      obtain ⟨t, ht⟩ := hψq _ h
      rw [show ψ (incl.toRingHom s) = s from hψincl s] at ht
      exact Ideal.mem_bot.2 ((r.ker s).2 ⟨t, ht⟩)))
  have hunit : ¬ IsUnit (uC O {i : Fin m // i ∉ J} hϖ) := fun h => by
    have := h.map h₀
    rw [uC, ArtinSoluble.Reduction.uO, hh₀] at this
    exact hin _ hCϖ this
  obtain ⟨locC, compC, domC, -⟩ := C_facts hϖ hunit
  have hE : IsCompleteNoetherianLocal₆ (MvPowerSeries {i : Fin m // i ∈ J} (CompletedCoefficientRing O {i : Fin m // i ∉ J} hϖ)) :=
    ⟨inferInstance, inferInstance, ArtinSoluble.CA.isAdicComplete_mvPowerSeries _⟩
  let φ : MvPowerSeries (Fin m) O →+* MvPowerSeries {i : Fin m // i ∈ J} (CompletedCoefficientRing O {i : Fin m // i ∉ J} hϖ) :=
    (MvPowerSeries.map (algebraMap (Ac O J) (CompletedCoefficientRing O {i : Fin m // i ∉ J} hϖ))).comp φ₁.toRingHom
  have hφu : ∀ a, IsUnit (φ a) ↔ a ∉ Spc O J := fun a => by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    change IsUnit (algebraMap (Ac O J) (CompletedCoefficientRing O {i : Fin m // i ∉ J} hϖ) (ψ a)) ↔ _
    constructor
    · intro h ha
      obtain ⟨t, ht⟩ := (hq a).1 ha
      rw [ht, map_mul] at h
      exact hunit (isUnit_of_mul_isUnit_left h)
    · intro ha
      exact r.isUnit_algebraMap (y0 O _) fun h => ha ((hq a).2 ((r.ker _).1 (Ideal.mem_bot.1 h)))
  obtain ⟨G, ⟨hGl, hG⟩, -⟩ := huniv _ hE φ hφu
  let _ : Algebra (CompletedCoefficientRing O {i : Fin m // i ∉ J} hϖ) (Hat (Spc O J)) := h₀.toAlgebra
  obtain ⟨H, hH⟩ := ArtinSoluble.CA.exists_eval (R := CompletedCoefficientRing O {i : Fin m // i ∉ J} hϖ) (maximalIdeal (Hat (Spc O J)))
    (fun j : {i : Fin m // i ∈ J} => toHat (Spc O J) (X j.1))
    (fun j => hin _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j.1, j.2, rfl⟩)))
  have hHC : ∀ c, H (C c) = h₀ c := fun c => by rw [alg_C]; rfl
  have hφ₁incl : ∀ s, φ₁ (incl s) = C s := by
    have := hom_eq (Z2 {i : Fin m // i ∈ J} {i : Fin m // i ∉ J} O) (σ := {i : Fin m // i ∉ J}) (R := O)
      (φ₁.toRingHom.comp incl.toRingHom) (C : Ac O J →+* IteratedPowerSeriesSplit O J)
      (fun o => by simp [hincC, hφ₁C])
      (fun j => by simp [hincl, hφ₁, j.2])
      (fun j => by
        show φ₁ (incl (X j)) ∈ _
        rw [hincl, hφ₁, dif_neg j.2]
        exact C_X_mem_Z2 j)
    exact fun s => RingHom.congr_fun this s
  let _ : Algebra (Ac O J) (MvPowerSeries (Fin m) O) := incl.toRingHom.toAlgebra
  obtain ⟨Φ, hΦ⟩ := ArtinSoluble.CA.exists_eval (R := Ac O J) (S := MvPowerSeries (Fin m) O) (Z (Fin m) O)
    (fun j : {i : Fin m // i ∈ J} => (X j.1 : MvPowerSeries (Fin m) O)) (fun j => X_mem_Z _)
  have hΦC : ∀ s, Φ (C s) = incl s := fun s => by rw [alg_C]; rfl
  have hΦφ₁ : ∀ a, Φ (φ₁ a) = a := by
    have := hom_eq (Z _ O) (RingHom.id _) (Φ.toRingHom.comp φ₁.toRingHom)
      (fun o => by simp [hφ₁C, hΦC, hincC])
      (fun i => by
        by_cases h : i ∈ J
        · simp [hφ₁, h, hΦ]
        · simp [hφ₁, h, hΦC, hincl])
      (fun i => X_mem_Z i)
    exact fun a => (RingHom.congr_fun this a).symm
  have hHφ : ∀ a, H (φ a) = toHat (Spc O J) a := by
    have hcomp : (toHat (Spc O J)).comp Φ.toRingHom = (H.toRingHom.comp φ).comp Φ.toRingHom :=
      hom_eq (maximalIdeal (Hat (Spc O J))) _ _
        (fun s => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦC, φ, hφ₁incl,
            MvPowerSeries.map_C, hHC]
          exact (hh₀ s).symm)
        (fun j => by simp [φ, hΦ, hφ₁, j.2, hH])
        (fun j => by
          simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦ]
          exact hin _ (Ideal.mem_sup_right (Ideal.subset_span ⟨j.1, j.2, rfl⟩)))
    intro a
    have := RingHom.congr_fun hcomp (φ₁ a)
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hΦφ₁] at this
    exact this.symm
  have hHGt : (H.toRingHom.comp G).comp (toHat (Spc O J)) = toHat (Spc O J) := RingHom.ext fun a => by
    simp [hG, hHφ]
  have hloc : IsLocalHom (H.toRingHom.comp G) := by
    refine ((local_hom_TFAE _).out 1 4).2 ?_
    rw [hmaxB, ← Ideal.map_le_iff_le_comap, Ideal.map_map, hHGt]
  have hHG : H.toRingHom.comp G = RingHom.id _ :=
    (huniv _ hBcnl (toHat (Spc O J)) hu).unique ⟨hloc, fun a => RingHom.congr_fun hHGt a⟩
      ⟨inferInstance, fun a => rfl⟩
  exact retract G H.toRingHom (fun x => RingHom.congr_fun hHG x)

end ArtinGaloisProofs.NormalRetract
