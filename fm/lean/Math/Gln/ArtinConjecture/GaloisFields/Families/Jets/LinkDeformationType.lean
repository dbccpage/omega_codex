import Gln.ArtinConjecture.GaloisFields.Statements.Rigidity.CrystallineJets
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.CharpolyPowers
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.PolarisedLifts.ComplexConjugation
import Gln.ArtinConjecture.GaloisFields.Families.GermRepresentation.CrystallineScalarChange

set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped Classical NumberField Polynomial
open Polynomial CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.LinkDeformationType
open ArtinGaloisProofs.CompletedRingCrystallineJets


section push
variable {p : ℕ} [Fact p.Prime]

theorem map_max {E : Cf p} {A A' : Type} [CommRing A'] [IsLocalRing A'] [Algebra E A'] [CommRing A] [IsLocalRing A]
    [Algebra E A] (hA' : Jet E A') (ψ : A' →ₐ[E] A) {x : A'} (hx : x ∈ IsLocalRing.maximalIdeal A') :
    ψ x ∈ IsLocalRing.maximalIdeal A := by
  have : FiniteDimensional E A' := hA'.fin
  have : IsArtinianRing A' := IsArtinianRing.of_finite E A'
  have hn : IsNilpotent x := by
    obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A')
    refine ⟨k, ?_⟩
    have hj : Ideal.jacobson (⊥ : Ideal A') = IsLocalRing.maximalIdeal A' :=
      IsLocalRing.jacobson_eq_maximalIdeal (⊥ : Ideal A') bot_ne_top
    have : x ^ k ∈ (Ideal.jacobson (⊥ : Ideal A')) ^ k := Ideal.pow_mem_pow (by rw [hj]; exact hx) k
    rw [hk] at this; exact this
  exact (IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 (hn.map ψ).not_isUnit)

theorem typeD_map {E : Cf p} {A A' : Type} [CommRing A'] [IsLocalRing A'] [Algebra E A'] [CommRing A] [IsLocalRing A]
    [Algebra E A] (hA' : Jet E A') (hA : Jet E A) (ψ : A' →ₐ[E] A) {δ s : Qb} {F : Fld} {ι : Type} {Q : ℕ → FrobeniusTameData ι}
    {r0 : Rep p (OE E)} {d : ι → A'} {ρ : (ℕ → G) → GL (Fin p) A'} (h : DeformationOfType E A' δ s F Q r0 d ρ) :
    DeformationOfType E A δ s F Q r0 (fun i => ψ (d i)) (fun g => Matrix.GeneralLinearGroup.map ψ.toRingHom (ρ g)) := by
  obtain ⟨A₀, f, ρ₀, hf, hl, hρ, hloc⟩ := h.model
  refine ⟨⟨A₀, ψ.toRingHom.comp f, ρ₀, fun o => ?_, hl, fun g hg => ?_, fun i => ?_⟩, fun g hg j => ?_, fun P hP hp => ?_⟩
  · simp [hf o]
  · rw [hρ g hg]; ext a b; rfl
  · obtain ⟨e₀, he, h1⟩ := hloc i
    refine ⟨e₀, he, ?_⟩
    show (ρ fun n => (Q n).τ i).val.map ψ = _
    rw [h1]; ext a b
    simp [Matrix.map_apply, Matrix.one_apply]
  · filter_upwards [h.red g hg j] with n hn a b
    obtain ⟨o, ho1, ho2⟩ := hn a b
    refine ⟨o, ho1, ?_⟩
    have := map_max hA' ψ ho2
    simpa using this
  · intro j hj
    have : FiniteDimensional E A := hA.fin
    exact ArtinGaloisProofs.GermRepresentationCrystalline.crysA_of_conj_map le_rfl ψ.toRingHom (fun x => by simp) 1 (fun g _ => by simp) (h.crys P hP hp j hj)

end push

section gen
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem charpoly_identity_of_algHom (hB : PropB8_2 d10) {S : NewtonLiftingData p} {x₀ x₁ r₀ r₁} (hD : ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁)
    (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs) (hQ : ∀ m g, (Q m).P g = d11.q g m) (hok : ∀ m, (Q m).Ok p m d9.F)
    (Gm : Germ S.E d11.gs) (hI : Imp d9 S r₀ Q Gm) (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A]
    (hA : Jet S.E A) (π : Gm.O →ₐ[S.E] A) :
    ∃ ρ, DeformationOfType S.E A S.δ S.s d9.F Q r₀ (fun i => π (Gm.δ i)) ρ ∧
      ∀ (P : Ideal Zb) (f : ℕ), P.IsMaximal → (p : Zb) ∉ P → DworkFamily.St.qN (d9.K ⊔ d6.Mt) P = DworkFamily.St.qN d9.K P ^ f →
        ∀ φ, IsFrob (d9.K ⊔ d6.Mt) P φ → IsRootPowerPolynomial f ((Gm.H P).map π.toRingHom) (ρ fun _ => φ⁻¹).val.charpoly := by
  have hne : RingHom.ker π ≠ ⊤ := by
    intro h
    have h1 : (1 : Gm.O) ∈ RingHom.ker π := h ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have : Nontrivial (Gm.O ⧸ RingHom.ker π) := Ideal.Quotient.nontrivial_iff.2 hne
  have : IsLocalRing (Gm.O ⧸ RingHom.ker π) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (RingHom.ker π)) Ideal.Quotient.mk_surjective
  let ψ : (Gm.O ⧸ RingHom.ker π) →ₐ[S.E] A := Ideal.kerLiftAlg π
  have hψ : Function.Injective ψ := Ideal.kerLiftAlg_injective π
  have : FiniteDimensional S.E A := hA.fin
  have hJ : Jet S.E (Gm.O ⧸ RingHom.ker π) := by
    refine ⟨FiniteDimensional.of_injective ψ.toLinearMap hψ, fun a => ?_⟩
    obtain ⟨e, he⟩ := hA.res (ψ a)
    refine ⟨e, ?_⟩
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hc
    have := hc.map ψ
    rw [map_sub, AlgHom.commutes] at this
    exact (IsLocalRing.mem_maximalIdeal _).1 he this
  obtain ⟨ρ, hT, hP⟩ := hB S x₀ x₁ r₀ r₁ hD d11 Q hQ hok Gm hI (Gm.O ⧸ RingHom.ker π) hJ
    (Ideal.Quotient.mkₐ S.E (RingHom.ker π)) (Ideal.Quotient.mkₐ_surjective S.E _)
  have hc : ∀ x, ψ (Ideal.Quotient.mkₐ S.E (RingHom.ker π) x) = π x := fun x => Ideal.kerLiftAlg_mk π x
  have hT' := typeD_map hJ hA ψ hT
  simp only [hc] at hT'
  refine ⟨_, hT', fun P f hP1 hP2 hq φ hφ => ?_⟩
  obtain ⟨n, M, h1, h2⟩ := hP P f hP1 hP2 hq φ hφ
  refine ⟨n, M.map ψ.toRingHom, ?_, ?_⟩
  · rw [Matrix.charpoly_map, h1, Polynomial.map_map]
    congr 1
  · have e : (M.map ψ.toRingHom) ^ f = (M ^ f).map ψ.toRingHom :=
      ((RingHom.mapMatrix ψ.toRingHom).map_pow M f).symm
    rw [e, Matrix.charpoly_map, h2, ← Matrix.charpoly_map]
    rfl

end gen

section link
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9}

theorem link_typeD (hC : CrysLink) {S : NewtonLiftingData p} {x₀ x₁ r₀ r₁} (hD : ArtinGalois.BMid.AtData d10 S x₀ x₁ r₀ r₁)
    (d11 : ReflectionTowerDatum d10) (Q : ℕ → FrobeniusTameData d11.gs) (hQ : ∀ m g, (Q m).P g = d11.q g m) (hok : ∀ m, (Q m).Ok p m d9.F)
    {ρ : (ℕ → G) → GL (Fin p) S.B.R} (hL : IsLink S x₀ x₁ r₀ r₁ Q ρ) {dB : d11.gs → S.B.R}
    (hdB : ∀ i, IsTameProjectorForm (ρ fun n => (Q n).φ i) (ρ fun n => (Q n).τ i) (dB i))
    (A : Type) [CommRing A] [IsLocalRing A] [Algebra S.E A] (hA : Jet S.E A) (q : S.B.R →+* A)
    (hq : ∀ o : OE S.E, q (algebraMap (OE S.E) S.B.R o) = algebraMap S.E A (toE S.E o))
    (hr : ∀ r, q r - algebraMap S.E A (toE S.E (x₀ r)) ∈ IsLocalRing.maximalIdeal A) :
    DeformationOfType S.E A S.δ S.s d9.F Q r₀ (fun i => q (dB i)) (fun g => Matrix.GeneralLinearGroup.map q (ρ g)) := by
  have hF : S.F = d9.F := hD.F
  refine ⟨⟨S.B, q, ρ, fun o => hq o, hF ▸ hL.lim, fun g _ => rfl, fun i => ?_⟩, fun g hg j => ?_, fun P hP hp => ?_⟩
  · obtain ⟨e, he, h1⟩ := hdB i
    refine ⟨e, he, ?_⟩
    show (ρ fun n => (Q n).τ i).val.map q = _
    rw [h1]; ext a b
    simp [Matrix.map_apply, Matrix.one_apply]
  · have h0 := hL.at0 g (hF ▸ hg) j
    filter_upwards [h0] with n hn a b
    exact ⟨x₀ ((ρ g).val a b), hn a b, hr _⟩
  · have : FiniteDimensional S.E A := hA.fin
    exact hC p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 S x₀ x₁ r₀ r₁ hD d11 Q hQ hok ρ hL P hP hp A q hq

end link

end ArtinGaloisProofs.LinkDeformationType
