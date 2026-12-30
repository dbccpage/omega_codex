import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Rigidity.SocleQuotient

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option synthInstance.maxHeartbeats 400000

open scoped Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes ArtinGalois.BNodes3 ArtinGalois.BNodes33
open ArtinSoluble.Main (Cond ImpLarge)
noncomputable section
namespace ArtinGaloisProofs.RigidityLengthInduction
open ArtinGaloisProofs.RigidityModEta
variable {p : ℕ} [Fact p.Prime]

theorem fd_quot {E : Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] (I : Ideal A) :
    FiniteDimensional E (A ⧸ I) :=
  Module.Finite.of_surjective (Ideal.Quotient.mkₐ E I).toLinearMap (Ideal.Quotient.mkₐ_surjective E I)

theorem typeDc_push {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] [FiniteDimensional E A]
    (I : Ideal A) (hI : I ≤ IsLocalRing.maximalIdeal A) [IsLocalRing (A ⧸ I)] {δ s : Qb} {F : Fld} {ι : Type}
    {Q : ℕ → FrobeniusTameData ι} {r0 : Rep p (OE E)} {d : ι → A} {ρ : (ℕ → G) → GL (Fin p) A}
    (h : IsContinuousTameTypeDeformation E A δ s F Q r0 d ρ) :
    IsContinuousTameTypeDeformation E (A ⧸ I) δ s F Q r0 (fun i => Ideal.Quotient.mk I (d i))
      (fun g => Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) (ρ g)) := by
  haveI := fd_quot (E := E) I
  obtain ⟨A₀, f, ρ₀, hf, hfin, hlim, hρ, hτ⟩ := h.model
  have hle : RingHom.ker f ≤ RingHom.ker ((Ideal.Quotient.mk I).comp f) := fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢
    simp [hx]
  refine ⟨⟨A₀, (Ideal.Quotient.mk I).comp f, ρ₀, ?_, ?_, hlim, ?_, ?_⟩, ?_, ?_⟩
  · intro o
    simp only [RingHom.comp_apply, hf o]
    rfl
  · exact Module.Finite.of_surjective (Ideal.Quotient.factorₐ (OE E) hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  · intro g hg
    rw [hρ g hg]
    ext a b
    rfl
  · intro i
    obtain ⟨e₀, he, he'⟩ := hτ i
    refine ⟨e₀, he, ?_⟩
    ext a b
    have := congrArg (fun M : Matrix (Fin p) (Fin p) A => Ideal.Quotient.mk I (M a b)) he'
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul] at this ⊢
    rw [show (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk I) (ρ fun n => (Q n).τ i)).val a b =
      Ideal.Quotient.mk I ((ρ fun n => (Q n).τ i).val a b) from rfl, this]
    split_ifs <;> simp
  · intro g hg j
    filter_upwards [h.red g hg j] with n hn a b
    obtain ⟨o, ho1, ho2⟩ := hn a b
    refine ⟨o, ho1, ?_⟩
    have := mk_max I hI _ ho2
    rw [map_sub, Ideal.Quotient.mk_algebraMap] at this
    exact this
  · intro P hP hp j hj
    exact ArtinGaloisProofs.GermRepresentationCrystalline.crysA_of_conj_map le_rfl (Ideal.Quotient.mk I)
      (fun x => by rw [Ideal.Quotient.mk_algebraMap]; rfl) 1 (fun g _ => by simp) (h.crys P hP hp j hj)

theorem jet_quot {E : Cf p} {A : Type} [CommRing A] [IsLocalRing A] [Algebra E A] (hJ : Jet E A) (I : Ideal A)
    (hI : I ≤ IsLocalRing.maximalIdeal A) [IsLocalRing (A ⧸ I)] : Jet E (A ⧸ I) := by
  haveI := hJ.fin
  refine ⟨fd_quot I, fun b => ?_⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨e, he⟩ := hJ.res a
  refine ⟨e, ?_⟩
  have := mk_max I hI _ he
  rwa [map_sub, Ideal.Quotient.mk_algebraMap] at this

theorem finrank_quot_lt {E : Cf p} {A : Type} [CommRing A] [Algebra E A] [FiniteDimensional E A] (η : A)
    (hη : η ≠ 0) : Module.finrank E (A ⧸ Ideal.span {η}) < Module.finrank E A := by
  haveI := fd_quot (E := E) (Ideal.span {η})
  let L := (Ideal.Quotient.mkₐ E (Ideal.span {η})).toLinearMap
  have h1 := LinearMap.finrank_range_add_finrank_ker L
  have h2 : LinearMap.range L = ⊤ := LinearMap.range_eq_top.2 (Ideal.Quotient.mkₐ_surjective E _)
  rw [h2, finrank_top] at h1
  have hk : η ∈ LinearMap.ker L := by
    rw [LinearMap.mem_ker]
    show Ideal.Quotient.mk _ η = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self η)
  have h3 : 0 < Module.finrank E (LinearMap.ker L) :=
    Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨η, hk⟩, fun h => hη (congrArg Subtype.val h)⟩
  omega

end ArtinGaloisProofs.RigidityLengthInduction
