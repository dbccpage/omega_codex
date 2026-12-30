import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.OneStepLemma
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CrystallineScalarChange

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.RigidityLengthInduction
open ArtinGaloisProofs.RigidityModEta
variable {p : ℕ} [Fact p.Prime]

theorem integers_eq_zero_of_mem_span_pow {E : Cf p} (o : OE E) (h : ∀ j : ℕ, o ∈ Ideal.span {(p : OE E) ^ j}) : o = 0 := by
  have hp : ‖((p : ℕ) : Ql p)‖ < 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] (Ql p)), norm_algebraMap']
    exact Padic.norm_p_lt_one
  have key : ∀ j : ℕ, ‖(o : Ql p)‖ ≤ ‖((p : ℕ) : Ql p)‖ ^ j := by
    intro j
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (h j)
    rw [← hu]
    have e : (((u * (p : OE E) ^ j : OE E)) : Ql p) = (u : Ql p) * ((p : ℕ) : Ql p) ^ j := by push_cast; rfl
    rw [e, norm_mul, norm_pow]
    have hu1 : ‖(u : Ql p)‖ ≤ 1 := LocalLiftingRing.nle u
    calc ‖(u : Ql p)‖ * ‖((p : ℕ) : Ql p)‖ ^ j ≤ 1 * ‖((p : ℕ) : Ql p)‖ ^ j := by gcongr
      _ = _ := one_mul _
  have h0 : ‖(o : Ql p)‖ = 0 :=
    le_antisymm (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hp) key) (norm_nonneg _)
  exact Subtype.ext (norm_eq_zero.1 h0)

theorem th_one {A : Type} [CommRing A] (u : ℤˣ) : th u (1 : GL (Fin p) A) = 1 := by
  unfold th
  split_ifs
  · rfl
  · ext a b
    simp [inverseTranspose₆]

theorem base {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A]
    (hm : IsLocalRing.maximalIdeal A = ⊥) {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι} {r0 : Rep p (OE E)}
    {d : ι → A} {ρ ρ' : (ℕ → G) → GL (Fin p) A} (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) (h' : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ') :
    ∀ g ∈ EventuallyGaloisSequences F, ρ' g = ρ g := by
  intro g hg
  ext a b
  have hw : ∀ j : ℕ, ∃ w : OE E, w ∈ Ideal.span {(p : OE E) ^ j} ∧
      (ρ' g).val a b - (ρ g).val a b = algebraMap E A ⟨w, w.2.1⟩ := by
    intro j
    obtain ⟨n, hn, hn'⟩ := ((h.red g hg j).and (h'.red g hg j)).exists
    obtain ⟨o, ho1, ho2⟩ := hn a b
    obtain ⟨o', ho1', ho2'⟩ := hn' a b
    rw [hm, Ideal.mem_bot, sub_eq_zero] at ho2 ho2'
    refine ⟨o' - o, ?_, ?_⟩
    · have := Ideal.sub_mem _ ho1' ho1
      simpa using this
    · rw [ho2, ho2', ← map_sub]
      congr 1
  obtain ⟨w0, -, hw0⟩ := hw 0
  have hall : ∀ j : ℕ, w0 ∈ Ideal.span {(p : OE E) ^ j} := by
    intro j
    obtain ⟨w, hw1, hw2⟩ := hw j
    have e : (⟨w, w.2.1⟩ : E) = ⟨w0, w0.2.1⟩ := (algebraMap E A).injective (hw2.symm.trans hw0)
    have e2 : ((⟨w, w.2.1⟩ : E) : Ql p) = ((⟨w0, w0.2.1⟩ : E) : Ql p) := by rw [e]
    have e' : w = w0 := Subtype.ext e2
    rwa [← e']
  have := integers_eq_zero_of_mem_span_pow w0 hall
  subst this
  rw [← sub_eq_zero, hw0]
  exact (map_eq_zero_iff _ (algebraMap E A).injective).2 (Subtype.ext (by simp))

theorem socle {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] [FiniteDimensional E A]
    (hm : IsLocalRing.maximalIdeal A ≠ ⊥) :
    ∃ η : A, η ≠ 0 ∧ η ∈ IsLocalRing.maximalIdeal A ∧ ∀ m ∈ IsLocalRing.maximalIdeal A, η * m = 0 := by
  have : IsArtinianRing A := IsArtinianRing.of_finite E A
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
  have hex : ∃ k, IsLocalRing.maximalIdeal A ^ k = ⊥ := ⟨k, hk⟩
  have hk0 : IsLocalRing.maximalIdeal A ^ Nat.find hex = ⊥ := Nat.find_spec hex
  have hpos : Nat.find hex ≠ 0 := by
    intro h0
    rw [h0, pow_zero, Ideal.one_eq_top] at hk0
    exact top_ne_bot hk0
  have hj1 : IsLocalRing.maximalIdeal A ^ (Nat.find hex - 1) ≠ ⊥ := Nat.find_min hex (by omega)
  have hj0 : Nat.find hex - 1 ≠ 0 := by
    intro h0
    apply hm
    have e : Nat.find hex = 1 := by omega
    rw [e, pow_one] at hk0
    exact hk0
  obtain ⟨η, hη, hη0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hj1
  refine ⟨η, hη0, Ideal.pow_le_self hj0 hη, fun m hm' => ?_⟩
  have h1 : η * m ∈ IsLocalRing.maximalIdeal A ^ (Nat.find hex - 1 + 1) := by
    rw [pow_succ]
    exact Ideal.mul_mem_mul hη hm'
  have e : Nat.find hex - 1 + 1 = Nat.find hex := by omega
  rw [e, hk0] at h1
  exact (Ideal.mem_bot).1 h1

theorem mk_max {A : Type} [CommRing A] [IsLocalRing A] (I : Ideal A) (hI : I ≤ IsLocalRing.maximalIdeal A)
    [IsLocalRing (A ⧸ I)] (x : A) (hx : x ∈ IsLocalRing.maximalIdeal A) :
    Ideal.Quotient.mk I x ∈ IsLocalRing.maximalIdeal (A ⧸ I) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq] at hy
  have h1 : x * y' ∈ IsLocalRing.maximalIdeal A := Ideal.mul_mem_right _ _ hx
  have h2 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
    have := Ideal.sub_mem _ h1 (hI hy)
    simpa using this
  exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).2 h2)

theorem map_th {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (u : ℤˣ) (X : GL (Fin p) A) :
    Matrix.GeneralLinearGroup.map f (th u X) = th u (Matrix.GeneralLinearGroup.map f X) := by
  unfold th
  split_ifs
  · rfl
  · ext a b
    simp only [inverseTranspose₆]
    rw [← map_inv]
    rfl

end ArtinGaloisProofs.RigidityLengthInduction
