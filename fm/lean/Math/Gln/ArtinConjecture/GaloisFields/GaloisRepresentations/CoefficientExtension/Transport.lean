import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.CoefficientExtension.JacobsonRadical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.BMid IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime]

theorem supPrimePow_le_comap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (i : ℕ) {𝔞 : Ideal A} {𝔟 : Ideal B}
    (h : 𝔞 ≤ 𝔟.comap φ) : pa p i 𝔞 ≤ (pa p i 𝔟).comap φ := by
  rw [← Ideal.map_le_iff_le_comap]
  unfold pa
  rw [Ideal.map_mul, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]
  exact Ideal.mul_mono_right (Ideal.map_le_iff_le_comap.2 h)

theorem span_le_comap {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (i : ℕ) :
    Ideal.span {(p : A) ^ i} ≤ (Ideal.span {(p : B) ^ i}).comap φ := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem ne_top_span {E : Cf p} (B : CompleteNoetherianLocalAlgebra E) (i : ℕ) (hi : 0 < i) : Ideal.span {(p : B.R) ^ i} ≠ ⊤ := by
  intro h
  have h1 : Ideal.span {(p : B.R) ^ i} ≤ maximalIdeal B.R :=
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.pow_mem_of_mem _ (LocalLiftingRing.A.l_mem B) i hi)
  exact (maximalIdeal.isMaximal B.R).ne_top (top_le_iff.1 (h ▸ h1))

theorem supPrimePow_ne_top {E : Cf p} (B : CompleteNoetherianLocalAlgebra E) (i : ℕ) (hi : 0 < i) (𝔞 : Ideal B.R) : pa p i 𝔞 ≠ ⊤ := fun h =>
  ne_top_span B i hi (top_le_iff.1 (h ▸ (pa_add_le_span_pow p i 0 𝔞)))

theorem transport {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
    {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {S : NewtonLiftingData p}
    {x₀ x₁ : S.B.R →ₐ[OE S.E] OE S.E} {r₀ r₁ : DworkFamily.St.AbsGaloisRat → GL (Fin p) (OE S.E)}
    (h : AtData d10 S x₀ x₁ r₀ r₁) {E' : Cf p} (hE : S.E ≤ E') (fd' : FiniteDimensional ℚ_[p] E')
    (B' : CompleteNoetherianLocalAlgebra E') (φ : S.B.R →+* B'.R) (hφ : ∀ b ∈ maximalIdeal S.B.R, φ b ∈ maximalIdeal B'.R)
    (y₀ y₁ : B'.R →ₐ[OE E'] OE E') (h0 : ∀ b, y₀ (φ b) = LocalLiftingRing.inc hE (x₀ b))
    (h1 : ∀ b, y₁ (φ b) = LocalLiftingRing.inc hE (x₁ b)) (dom : IsDomain B'.R)
    (onto : ∀ a b : OE E', rs E' a = rs E' b → ∃ d, y₀ d = a ∧ y₁ d = b)
    (crys : ∀ P ∈ S.V, IsCrystallineArtinianQuotients E' B'.R (kF S.δ S.F₀) P (push φ (S.ρl P))) :
    ∃ (S' : NewtonLiftingData p) (y₀ y₁ : S'.B.R →ₐ[OE S'.E] OE S'.E) (s₀ s₁ : DworkFamily.St.AbsGaloisRat → GL (Fin p) (OE S'.E)),
      E' ≤ S'.E ∧ AtData d10 S' y₀ y₁ s₀ s₁ := by
  let 𝔞' : Ideal B'.R := RingHom.ker y₀ ⊓ RingHom.ker y₁
  have hsub : S.𝔞 ≤ 𝔞'.comap φ := fun a ha => by
    rw [h.pts.ker] at ha
    rw [Ideal.mem_comap, Ideal.mem_inf, RingHom.mem_ker, RingHom.mem_ker, h0, h1,
      RingHom.mem_ker.1 ha.1, RingHom.mem_ker.1 ha.2, map_zero]
    exact ⟨rfl, rfl⟩
  let k := 2 * S.ν + 1 + 2 * S.ν
  have hJ := supPrimePow_le_comap (p := p) φ k hsub
  let φb : S.B.R ⧸ pa p k S.𝔞 →+* B'.R ⧸ pa p k 𝔞' := Ideal.quotientMap _ φ hJ
  let m := 2 * S.ν + 1
  have hm := span_le_comap (p := p) φ (A := S.B.R) (B := B'.R) m
  let ψ : S.B.R ⧸ Ideal.span {(p : S.B.R) ^ m} →+* B'.R ⧸ Ideal.span {(p : B'.R) ^ m} :=
    Ideal.quotientMap _ φ hm
  have hjφ : ∀ a ∈ Ring.jacobson S.B.R, φ a ∈ Ring.jacobson B'.R := fun a ha => by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at ha ⊢; exact hφ a ha
  have hjb : ∀ a ∈ Ring.jacobson (S.B.R ⧸ pa p k S.𝔞), φb a ∈ Ring.jacobson (B'.R ⧸ pa p k 𝔞') :=
    jac_quot φ hφ (supPrimePow_ne_top S.B k (by omega) _) (supPrimePow_ne_top B' k (by omega) _) hJ
  have hjψ : ∀ a ∈ Ring.jacobson (S.B.R ⧸ Ideal.span {(p : S.B.R) ^ m}),
      ψ a ∈ Ring.jacobson (B'.R ⧸ Ideal.span {(p : B'.R) ^ m}) :=
    jac_quot φ hφ (ne_top_span S.B m (by omega)) (ne_top_span B' m (by omega)) hm
  have : Nontrivial (B'.R ⧸ Ideal.span {(p : B'.R) ^ m}) :=
    Ideal.Quotient.nontrivial_iff.2 (ne_top_span B' m (by omega))
  have hcpl : IsCompleteNoetherianLocal₅ p (B'.R ⧸ Ideal.span {(p : B'.R) ^ m}) :=
    ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective (ArtinGaloisProofs.LiftingTowerInduction.complete_deformationRing fd' y₀) _ Ideal.Quotient.mk_surjective
  have hfac : push (Ideal.Quotient.factor (pa_add_le_span_pow p (2 * S.ν + 1) (2 * S.ν) 𝔞')) (push φb S.r') =
      push ψ (push (Ideal.Quotient.factor (pa_add_le_span_pow p (2 * S.ν + 1) (2 * S.ν) S.𝔞)) S.r') := by
    funext g
    rw [LocalLiftingRing.push_push, LocalLiftingRing.push_push]
    congr 1
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun b => ?_)
    rfl
  have hmod := mod_push S.mod ψ hcpl hjψ
  rw [← hfac] at hmod
  let S' : NewtonLiftingData p :=
    { E := E', δ := S.δ, s := S.s, F₀ := S.F₀, F := S.F, W := S.W, V := S.V, B := B', 𝔞 := 𝔞',
      ρl := fun P => push φ (S.ρl P), ν := S.ν, r' := push φb S.r', fd := fd', fd0 := S.fd0, le := S.le,
      pl := S.pl
      loc := fun P hP => ⟨LocalLiftingRing.IsHom.isHom_push₂ φ (S.loc P hP).1, LocalLiftingRing.Cont.push φ hjφ (S.loc P hP).2⟩
      lift := lift_push' S.lift φb hjb
      unr := ArtinGaloisProofs.LiftingIteration.unr_push S.unr φb fun _ x => x
      std := std_conv (ArtinGaloisProofs.LiftingIteration.std_push S.std φb) fun P _ x => by
        rw [LocalLiftingRing.push_push]
        show _ = push ((Ideal.quotientMap _ φ hJ).comp _) _ _
        rw [Ideal.quotientMap_comp_mk]
      mod := hmod }
  have hinc : ∀ r : DworkFamily.St.AbsGaloisRat → GL (Fin p) (OE S.E),
      push (toPadicAlgClosure E') (push (LocalLiftingRing.inc hE) r) = push (toPadicAlgClosure S.E) r := fun r => by
    funext g; rw [LocalLiftingRing.push_push]; rfl
  refine ⟨S', y₀, y₁, push (LocalLiftingRing.inc hE) r₀, push (LocalLiftingRing.inc hE) r₁, le_rfl, ?_⟩
  have hJy0 : pa p k 𝔞' ≤ RingHom.ker (y₀ : B'.R →+* OE E') := fun a ha => (Ideal.mem_inf.1 (Ideal.mul_le_right ha)).1
  have hJy1 : pa p k 𝔞' ≤ RingHom.ker (y₁ : B'.R →+* OE E') := fun a ha => (Ideal.mem_inf.1 (Ideal.mul_le_right ha)).2
  exact
    { δ := h.δ, s := h.s, F := h.F, W := h.W, V := h.V
      pts := ⟨dom, rfl, onto,
        atPt_push φ hJ (LocalLiftingRing.inc hE) h.pts.at0 h0 hJy0, atPt_push φ hJ (LocalLiftingRing.inc hE) h.pts.at1 h1 hJy1⟩
      l0 := lift_push' h.l0 _ (jac_inc hE)
      l1 := lift_push' h.l1 _ (jac_inc hE)
      i0 := by show AutomorphyLiftingStatement.Iso _ _ (push (toPadicAlgClosure E') (push (LocalLiftingRing.inc hE) r₀)); rw [hinc]; exact h.i0
      i1 := by
        obtain ⟨hh, hi⟩ := h.i1
        exact ⟨hh, by show AutomorphyLiftingStatement.Iso _ _ (push (toPadicAlgClosure E') (push (LocalLiftingRing.inc hE) r₁)); rw [hinc]; exact hi⟩
      crys := crys }
end ArtinGaloisProofs.B3large
