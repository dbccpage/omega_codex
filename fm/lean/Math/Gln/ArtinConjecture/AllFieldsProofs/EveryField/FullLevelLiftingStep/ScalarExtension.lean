import Gln.ArtinConjecture.AllFieldsProofs.EveryField.FullLevelLiftingStep.QuotientSpace
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.OrderLiftingStep
open ArtinAllFields.Gal ArtinAllFields.EF.EveryFieldAutomorphy

section Kappa
variable {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ} (𝒜 : Subalgebra R (Mat n R))

def extendScalarsResidue (f : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) :
    IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R ⧸ IsLocalRing.maximalIdeal R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) :=
  f.extendScalarsOfSurjective Ideal.Quotient.mk_surjective

variable {𝒜}

theorem extendScalarsResidue_apply (f : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R))
    (v : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) : extendScalarsResidue 𝒜 f v = f v := rfl

theorem extendScalarsResidue_comp (f g : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) :
    extendScalarsResidue 𝒜 (f ∘ₗ g) = extendScalarsResidue 𝒜 f ∘ₗ extendScalarsResidue 𝒜 g := LinearMap.ext fun _ => rfl

theorem extendScalarsResidue_id : extendScalarsResidue 𝒜 (LinearMap.id : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] _) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

theorem extendScalarsResidue_inj {f g : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)}
    (h : extendScalarsResidue 𝒜 f = extendScalarsResidue 𝒜 g) : f = g :=
  LinearMap.ext fun v => LinearMap.congr_fun h v

open Classical in
def residueClassOfMatrix (a : Mat n R) : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) :=
  if h : a ∈ 𝒜 then Submodule.Quotient.mk ⟨a, h⟩ else 0

theorem residueClassOfMatrix_of_mem {a : Mat n R} (h : a ∈ 𝒜) :
    (residueClassOfMatrix a : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) = Submodule.Quotient.mk ⟨a, h⟩ := by
  rw [residueClassOfMatrix, dif_pos h]

theorem span_residueClassOfMatrix_eq_top {s : Finset (Mat n R)} (hs : Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule) :
    Submodule.span R (residueClassOfMatrix '' (s : Set (Mat n R)) : Set (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  induction v using Submodule.Quotient.induction_on with
  | H a =>
    obtain ⟨a, ha⟩ := a
    have ha' : a ∈ Submodule.span R (s : Set (Mat n R)) := hs ▸ ha
    have key : ∀ y ∈ Submodule.span R (s : Set (Mat n R)),
        (residueClassOfMatrix y : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) ∈ Submodule.span R (residueClassOfMatrix '' (s : Set (Mat n R))) := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
      | zero =>
        rw [residueClassOfMatrix_of_mem (zero_mem 𝒜)]
        show Submodule.Quotient.mk (0 : 𝒜.toSubmodule) ∈ _
        rw [Submodule.Quotient.mk_zero]
        exact zero_mem _
      | add y z hy hz iy iz =>
        have hy' : y ∈ 𝒜 := (hs ▸ hy : y ∈ 𝒜.toSubmodule)
        have hz' : z ∈ 𝒜 := (hs ▸ hz : z ∈ 𝒜.toSubmodule)
        rw [residueClassOfMatrix_of_mem (add_mem hy' hz')]
        rw [residueClassOfMatrix_of_mem hy'] at iy
        rw [residueClassOfMatrix_of_mem hz'] at iz
        have e : (Submodule.Quotient.mk ⟨y + z, add_mem hy' hz'⟩ : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) =
            Submodule.Quotient.mk ⟨y, hy'⟩ + Submodule.Quotient.mk ⟨z, hz'⟩ := by
          rw [← Submodule.Quotient.mk_add]; rfl
        rw [e]; exact add_mem iy iz
      | smul r y hy iy =>
        have hy' : y ∈ 𝒜 := (hs ▸ hy : y ∈ 𝒜.toSubmodule)
        rw [residueClassOfMatrix_of_mem (Subalgebra.smul_mem 𝒜 hy' r)]
        rw [residueClassOfMatrix_of_mem hy'] at iy
        have e : (Submodule.Quotient.mk ⟨r • y, Subalgebra.smul_mem 𝒜 hy' r⟩ : IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) =
            r • Submodule.Quotient.mk ⟨y, hy'⟩ := by
          rw [← Submodule.Quotient.mk_smul]; rfl
        rw [e]; exact Submodule.smul_mem _ r iy
    have := key a ha'
    rwa [residueClassOfMatrix_of_mem ha] at this

theorem span_residueField_residueClassOfMatrix_eq_top {s : Finset (Mat n R)} (hs : Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule) :
    Submodule.span (R ⧸ IsLocalRing.maximalIdeal R)
      (residueClassOfMatrix '' (s : Set (Mat n R)) : Set (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R))) = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v ∈ Submodule.span R (residueClassOfMatrix '' (s : Set (Mat n R)) : Set (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R))) := by
    rw [span_residueClassOfMatrix_eq_top hs]; trivial
  exact Submodule.span_le_restrictScalars R (R ⧸ IsLocalRing.maximalIdeal R) _ hv

theorem finiteK {s : Finset (Mat n R)} (hs : Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule) :
    Module.Finite (R ⧸ IsLocalRing.maximalIdeal R) (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) := by
  classical
  refine ⟨⟨s.image residueClassOfMatrix, ?_⟩⟩
  rw [Finset.coe_image]
  exact span_residueField_residueClassOfMatrix_eq_top hs

theorem finrankK_le {s : Finset (Mat n R)} (hs : Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule) :
    Module.finrank (R ⧸ IsLocalRing.maximalIdeal R) (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) ≤ s.card := by
  classical
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  have h := finrank_span_finset_le_card (R := R ⧸ IsLocalRing.maximalIdeal R)
    (s.image (residueClassOfMatrix : Mat n R → IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)))
  rw [Set.finrank, Finset.coe_image, span_residueField_residueClassOfMatrix_eq_top hs, finrank_top] at h
  exact h.trans Finset.card_image_le

end Kappa

section Reps
open ArtinSoluble ArtinAllFields.EF ArtinAllFieldsProofs.EventuallyFullOrder

theorem reps_gen {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} (hQ : IsTrivialisingSubgroupPair D n M₁ M₂)
    {R κ V : Type} [CommRing R] [Field κ] [CharP κ p] [Algebra R κ] [AddCommGroup V] [Module R V] [Module κ V]
    [IsScalarTower R κ V] [Module.Finite κ V] (hsurj : Function.Surjective (algebraMap R κ))
    (hdim : Module.finrank κ V ≤ 2 * (n + 1) ^ 2) (L : 𝔾 p → (V →ₗ[R] V))
    (hmul : ∀ g ∈ D.L, ∀ h ∈ D.L, L (g * h) = L g ∘ₗ L h)
    (hlc : ∃ U : OpenSubgroup (𝔾 p), ∀ g₀ ∈ D.L, ∀ g ∈ D.L, g₀⁻¹ * g ∈ U → L g = L g₀)
    (hpow : ∀ g ∈ D.L, ∃ t : ℕ, L (g ^ p ^ t) = LinearMap.id)
    (hunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → L g = LinearMap.id) :
    ∀ g ∈ M₁, L g = LinearMap.id := by
  let b := Module.finBasis κ V
  let χ : 𝔾 p → Matrix (Fin (Module.finrank κ V)) (Fin (Module.finrank κ V)) κ :=
    fun g => LinearMap.toMatrix b b ((L g).extendScalarsOfSurjective hsurj)
  have hext_id : (LinearMap.id : V →ₗ[R] V).extendScalarsOfSurjective hsurj = LinearMap.id :=
    LinearMap.ext fun _ => rfl
  have hid : ∀ g, L g = LinearMap.id → χ g = 1 := by
    intro g h
    show LinearMap.toMatrix b b ((L g).extendScalarsOfSurjective hsurj) = 1
    rw [h, hext_id, LinearMap.toMatrix_id]
  have hχmul : ∀ g ∈ D.L, ∀ h ∈ D.L, χ (g * h) = χ g * χ h := by
    intro g hg h hh
    show LinearMap.toMatrix b b ((L (g * h)).extendScalarsOfSurjective hsurj) =
      LinearMap.toMatrix b b ((L g).extendScalarsOfSurjective hsurj) *
        LinearMap.toMatrix b b ((L h).extendScalarsOfSurjective hsurj)
    rw [← LinearMap.toMatrix_comp b b b, hmul g hg h hh]
    rfl
  have hχlc : IsLocallyConstant (fun g : D.L.toSubgroup => χ g) := by
    obtain ⟨U, hU⟩ := hlc
    refine (IsLocallyConstant.iff_exists_open _).2 fun g₀ => ?_
    refine ⟨(fun g : D.L.toSubgroup => (g₀ : 𝔾 p)⁻¹ * g) ⁻¹' (U : Set (𝔾 p)),
      U.isOpen.preimage (continuous_const.mul continuous_subtype_val), ?_, fun g hg => ?_⟩
    · show (g₀ : 𝔾 p)⁻¹ * g₀ ∈ U
      rw [inv_mul_cancel]; exact U.one_mem
    · show LinearMap.toMatrix b b ((L g).extendScalarsOfSurjective hsurj) =
        LinearMap.toMatrix b b ((L g₀).extendScalarsOfSurjective hsurj)
      rw [hU g₀ g₀.2 g g.2 hg]
  have hχpow1 : ∀ g ∈ D.L, ∀ k : ℕ, χ (g ^ (k + 1)) = χ g ^ (k + 1) := by
    intro g hg k
    induction k with
    | zero => simp only [zero_add, pow_one]
    | succ k ih =>
      rw [pow_succ g (k + 1), hχmul _ (pow_mem hg _) g hg, ih, ← pow_succ]
  have hχpow : ∀ g ∈ D.L, ∃ t : ℕ, χ g ^ p ^ t = 1 := by
    intro g hg
    obtain ⟨t, ht⟩ := hpow g hg
    refine ⟨t, ?_⟩
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p ^ t = k + 1 :=
      ⟨p ^ t - 1, (Nat.sub_add_cancel (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos)).symm⟩
    have h1 := hχpow1 g hg k
    rw [← hk] at h1
    rw [← h1]
    exact hid _ ht
  have hχunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → χ g = 1 :=
    fun w hw g hg hgL => hid g (hunr w hw g hg hgL)
  intro g hg
  have h1 := hQ.reps _ hdim κ χ hχmul hχlc hχpow hχunr g hg
  have h2 : (L g).extendScalarsOfSurjective hsurj = LinearMap.id :=
    (LinearMap.toMatrix b b).injective (by rw [LinearMap.toMatrix_id]; exact h1)
  exact LinearMap.ext fun v => LinearMap.congr_fun h2 v

theorem reps_V {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {M₁ M₂ : Subgroup (𝔾 p)} (hQ : IsTrivialisingSubgroupPair D n M₁ M₂)
    {R : Type} [CommRing R] [IsLocalRing R] {𝒜 : Subalgebra R (Mat n R)}
    (hp : (p : R) ∈ IsLocalRing.maximalIdeal R) {s : Finset (Mat n R)} (hs : s.card ≤ 2 * (n + 1) ^ 2)
    (hspan : Submodule.span R (s : Set (Mat n R)) = 𝒜.toSubmodule)
    (L : 𝔾 p → (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R) →ₗ[R] IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)))
    (hmul : ∀ g ∈ D.L, ∀ h ∈ D.L, L (g * h) = L g ∘ₗ L h)
    (hlc : ∃ U : OpenSubgroup (𝔾 p), ∀ g₀ ∈ D.L, ∀ g ∈ D.L, g₀⁻¹ * g ∈ U → L g = L g₀)
    (hpow : ∀ g ∈ D.L, ∃ t : ℕ, L (g ^ p ^ t) = LinearMap.id)
    (hunr : ∀ w ∉ pPlaces p, ∀ g ∈ w.I, g ∈ D.L → L g = LinearMap.id) :
    ∀ g ∈ M₁, L g = LinearMap.id := by
  let _ : Field (R ⧸ IsLocalRing.maximalIdeal R) := Ideal.Quotient.field _
  have _ : CharP (R ⧸ IsLocalRing.maximalIdeal R) p := by
    refine (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 ?_
    rw [← map_natCast (Ideal.Quotient.mk (IsLocalRing.maximalIdeal R)) p]
    exact Ideal.Quotient.eq_zero_iff_mem.2 hp
  have _ : Module.Finite (R ⧸ IsLocalRing.maximalIdeal R) (IdealQuotientSpace 𝒜 (IsLocalRing.maximalIdeal R)) := finiteK hspan
  exact reps_gen hQ Ideal.Quotient.mk_surjective ((finrankK_le hspan).trans hs) L hmul hlc hpow hunr

end Reps

end ArtinAllFieldsProofs.OrderLiftingStep
