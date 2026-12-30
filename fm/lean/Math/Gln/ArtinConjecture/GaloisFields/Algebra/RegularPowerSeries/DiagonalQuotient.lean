import Gln.ArtinConjecture.GaloisFields.Algebra.RegularPowerSeries.ChangeOfVariables
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
open MvPowerSeries IsLocalRing ArtinGalois.FA
namespace ArtinGaloisProofs.F8A_setup

section Abar
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m f : ℕ) [NeZero f]

def diagRingHom : B0 O m f →+* MvPowerSeries (Fin m) O := (diag O m f).toRingHom
def diagSection : MvPowerSeries (Fin m) O →+* B0 O m f := (rename (R := O) (e0 m f)).toRingHom

lemma diagRingHom_apply (x : B0 O m f) : diagRingHom O m f x = diag O m f x := rfl
lemma diagRingHom_diagSection (c : MvPowerSeries (Fin m) O) : diagRingHom O m f (diagSection O m f c) = c := diag_rename_e0 O m f c
lemma ker_diagRingHom : RingHom.ker (diagRingHom O m f) = RingHom.ker (diag O m f) := rfl

lemma diag_surj : Function.Surjective (diagRingHom O m f) := fun z => ⟨_, diagRingHom_diagSection O m f z⟩

variable (q : Ideal (B0 O m f)) [q.IsPrime]

lemma comap_map_q (hI : RingHom.ker (diag O m f) ≤ q) :
    (q.map (diagRingHom O m f)).comap (diagRingHom O m f) = q := by
  rw [Ideal.comap_map_of_surjective' _ (diag_surj O m f)]
  exact sup_eq_left.2 hI

lemma comap_sec (hI : RingHom.ker (diag O m f) ≤ q) :
    q.comap (diagSection O m f) = q.map (diagRingHom O m f) := by
  ext c
  rw [Ideal.mem_comap]
  constructor
  · intro h
    rw [← diagRingHom_diagSection O m f c]
    exact Ideal.mem_map_of_mem _ h
  · intro h
    rw [← comap_map_q O m f q hI, Ideal.mem_comap, diagRingHom_diagSection]
    exact h

def LocalizedDiagonalIdeal : Ideal (Localization.AtPrime q) :=
  (RingHom.ker (diag O m f)).map (algebraMap (B0 O m f) (Localization.AtPrime q))

variable [hI : Fact (RingHom.ker (diag O m f) ≤ q)]

instance isPrime_map_diagR : (q.map (diagRingHom O m f)).IsPrime :=
  Ideal.map_isPrime_of_surjective (diag_surj O m f) hI.out

def localizedDiag : Localization.AtPrime q →+* Localization.AtPrime (q.map (diagRingHom O m f)) :=
  Localization.localRingHom q (q.map (diagRingHom O m f)) (diagRingHom O m f) (comap_map_q O m f q hI.out).symm

lemma IA_le_ker_locD : LocalizedDiagonalIdeal O m f q ≤ RingHom.ker (localizedDiag O m f q) := by
  rw [LocalizedDiagonalIdeal, Ideal.map_le_iff_le_comap]
  intro x hx
  rw [Ideal.mem_comap, RingHom.mem_ker, localizedDiag, Localization.localRingHom_to_map]
  rw [RingHom.mem_ker] at hx
  rw [diagRingHom_apply, hx, map_zero]

def fwd : Localization.AtPrime q ⧸ LocalizedDiagonalIdeal O m f q →+* Localization.AtPrime (q.map (diagRingHom O m f)) :=
  Ideal.Quotient.lift (LocalizedDiagonalIdeal O m f q) (localizedDiag O m f q) (fun _ ha => (RingHom.mem_ker).1 (IA_le_ker_locD O m f q ha))

lemma fwd_mk (a : Localization.AtPrime q) : fwd O m f q (Ideal.Quotient.mk _ a) = localizedDiag O m f q a :=
  Ideal.Quotient.lift_mk _ _ _

def localizedDiagSection : Localization.AtPrime (q.map (diagRingHom O m f)) →+* Localization.AtPrime q :=
  Localization.localRingHom (q.map (diagRingHom O m f)) q (diagSection O m f) (comap_sec O m f q hI.out).symm

def bwd : Localization.AtPrime (q.map (diagRingHom O m f)) →+* Localization.AtPrime q ⧸ LocalizedDiagonalIdeal O m f q :=
  (Ideal.Quotient.mk (LocalizedDiagonalIdeal O m f q)).comp (localizedDiagSection O m f q)

def localizationQuotDiagEquiv : Localization.AtPrime q ⧸ LocalizedDiagonalIdeal O m f q ≃+* Localization.AtPrime (q.map (diagRingHom O m f)) :=
  RingEquiv.ofRingHom (fwd O m f q) (bwd O m f q)
    (IsLocalization.ringHom_ext (q.map (diagRingHom O m f)).primeCompl (RingHom.ext fun c => by
      change fwd O m f q (Ideal.Quotient.mk _ (localizedDiagSection O m f q (algebraMap _ _ c))) = algebraMap _ _ c
      rw [localizedDiagSection, Localization.localRingHom_to_map, fwd_mk, localizedDiag,
        Localization.localRingHom_to_map, diagRingHom_diagSection]))
    (Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext q.primeCompl (RingHom.ext fun x => by
      change Ideal.Quotient.mk _ (localizedDiagSection O m f q (fwd O m f q (Ideal.Quotient.mk _ (algebraMap _ _ x)))) =
        Ideal.Quotient.mk _ (algebraMap _ _ x)
      rw [fwd_mk, localizedDiag, Localization.localRingHom_to_map, localizedDiagSection,
        Localization.localRingHom_to_map, Ideal.Quotient.eq, ← map_sub]
      refine Ideal.mem_map_of_mem _ ?_
      rw [RingHom.mem_ker, map_sub, ← diagRingHom_apply, ← diagRingHom_apply, diagRingHom_diagSection, sub_self])))
end Abar

section Abar2
variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (m f : ℕ) [NeZero f]
variable (q : Ideal (B0 O m f)) [q.IsPrime] [hI : Fact (RingHom.ker (diag O m f) ≤ q)]

open Classical in
lemma map_diagRingHom_eq_coordinatePrime (J : Set (Fin m))
    (hJ : q = RingHom.ker (diag O m f) ⊔ (maximalIdeal O).map (C : O →+* B0 O m f) ⊔
      Ideal.span ((fun i => (X (i, 0) : B0 O m f)) '' J)) :
    q.map (diagRingHom O m f) = coordinatePrime (O := O) (σ := Fin m) J.toFinset := by
  have hC : ∀ r : O, diagRingHom O m f (C r) = C r := fun r => rename_C _ r
  have hX : ∀ i : Fin m, diagRingHom O m f (X (i, 0)) = X i := fun i => rename_X _ (i, 0)
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap, hJ]
    refine sup_le (sup_le ?_ ?_) ?_
    · intro x hx
      rw [RingHom.mem_ker] at hx
      rw [Ideal.mem_comap, diagRingHom_apply, hx]
      exact zero_mem _
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, Ideal.mem_comap, hC]
      exact Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hr)
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Ideal.mem_comap]
      show diagRingHom O m f (X (i, 0)) ∈ _
      rw [hX]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, by simpa using hi, rfl⟩)
  · rw [coordinatePrime]
    refine sup_le ?_ ?_
    · rw [Ideal.map_le_iff_le_comap]
      intro r hr
      rw [Ideal.mem_comap, ← hC]
      refine Ideal.mem_map_of_mem _ ?_
      rw [hJ]
      exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ hr))
    · rw [Ideal.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe]
      show X i ∈ _
      rw [← hX]
      refine Ideal.mem_map_of_mem _ ?_
      rw [hJ]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨i, by simpa using hi, rfl⟩)

theorem isRegularLocalRing_quotient_IA (hs : SpQ O m f q) :
    IsRegularLocalRing (Localization.AtPrime q ⧸ LocalizedDiagonalIdeal O m f q) := by
  classical
  obtain ⟨J, hJ⟩ := hs
  haveI := reg_of_eq O (J.toFinset) (q.map (diagRingHom O m f)) (map_diagRingHom_eq_coordinatePrime O m f q J hJ)
  exact IsRegularLocalRing.of_ringEquiv (localizationQuotDiagEquiv O m f q).symm

instance charZero_C [CharZero O] : CharZero (MvPowerSeries (Fin m) O) :=
  ⟨fun a b h => by
    have := congrArg (constantCoeff (R := O) (σ := Fin m)) h
    simpa using this⟩

theorem charZero_quotient_IA [CharZero O] : CharZero (Localization.AtPrime q ⧸ LocalizedDiagonalIdeal O m f q) := by
  haveI : CharZero (Localization.AtPrime (q.map (diagRingHom O m f))) :=
    charZero_of_injective_algebraMap (IsLocalization.injective _
      (q.map (diagRingHom O m f)).primeCompl_le_nonZeroDivisors)
  refine ⟨fun a b h => Nat.cast_injective (R := Localization.AtPrime (q.map (diagRingHom O m f))) ?_⟩
  have := congrArg (localizationQuotDiagEquiv O m f q) h
  simpa using this
end Abar2
end ArtinGaloisProofs.F8A_setup
