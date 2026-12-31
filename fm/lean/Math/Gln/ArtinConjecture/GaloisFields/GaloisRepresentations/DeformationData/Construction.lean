import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.FiniteImage
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DeformationData.ProjectorsAlongTower
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.PushForward
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.Ultralimits

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IsLocalRing

namespace ArtinGaloisProofs.B3setup
open ArtinGaloisProofs.LiftOfSeedRepresentation (jac_loc isComplete_integers_of_finiteDimensional fiberProduct_ext isLift_push)
open ArtinGaloisProofs.LiftingTowerInduction (complete_deformationRing x_surj res_eq)

variable {p : ℕ} [Fact p.Prime] {E : Cf p}

theorem f_local (fd : FiniteDimensional ℚ_[p] E) {D B : CompleteNoetherianLocalAlgebra E} {f : D.R →ₐ[OE E] B.R}
    {y₀ : B.R →ₐ[OE E] OE E} {x₀ : D.R →ₐ[OE E] OE E} (h0 : y₀.comp f = x₀) :
    ∀ d ∈ Ring.jacobson D.R, f d ∈ Ring.jacobson B.R := by
  have := (isComplete_integers_of_finiteDimensional fd).loc
  intro d hd
  rw [← ArtinGaloisProofs.LiftingIteration.jac_comap (y₀ : B.R →+* OE E) (x_surj y₀), Ideal.mem_comap]
  rw [← ArtinGaloisProofs.LiftingIteration.jac_comap (x₀ : D.R →+* OE E) (x_surj x₀), Ideal.mem_comap] at hd
  rw [← h0] at hd
  exact hd

set_option maxHeartbeats 800000 in
theorem build (hPF : ProjFacts) (h62 : LemmaB6_2) (h7 : 7 ≤ p) (fd : FiniteDimensional ℚ_[p] E) {δ s : Qb}
    {T T' : Finset ℕ} {Fs F₀ : Fld} (fd0 : FiniteDimensional ℚ F₀) {m : ℕ} {t : ℕ → Fld}
    (ht : ArtinGalois.Data.Tower p T T' Fs F₀ m t) (hok : Ok δ s (t m))
    {r : Rep p (OO E)} (hl : ArtinGalois.Lift.IsLift δ s F₀ r) {ν : ℕ} (hev : Even ν)
    (hsp : Spans ((p : OO E) ^ (ν / 2)) (Gal (kF δ F₀)) r)
    {V : Finset (Ideal Zb)} {D : CompleteNoetherianLocalAlgebra E} {x₀ x₁ : D.R →ₐ[OE E] OE E} {ρl : Ideal Zb → Rep p D.R}
    (hfam : Fam (kF δ F₀) V (push (p0 E) r) (push (p1 E) r) D x₀ x₁ ρl)
    {B : CompleteNoetherianLocalAlgebra E} (f : D.R →ₐ[OE E] B.R) {y₀ y₁ : B.R →ₐ[OE E] OE E}
    (h0 : y₀.comp f = x₀) (h1 : y₁.comp f = x₁) {j₀ j : ℕ}
    (hj : (maximalIdeal D.R ^ j₀).map f ≤ Ideal.span {(p : B.R)}) (hjj : j = j₀ * (2 * ν + 1 + 2 * ν) + 1)
    {J 𝔞D : Ideal D.R} (h𝔞D : 𝔞D = RingHom.ker x₀ ⊓ RingHom.ker x₁) (hJdef : J = 𝔞D ⊓ maximalIdeal D.R ^ j)
    {r' : Rep p (D.R ⧸ J)}
    (hl' : ArtinGalois.Lift.IsLift δ s (t m) r')
    (ha0 : AtPt (Gal (t m)) _ r' (x₀ : D.R →+* OE E) (push (p0 E) r))
    (ha1 : AtPt (Gal (t m)) _ r' (x₁ : D.R →+* OE E) (push (p1 E) r))
    (hu' : UnrOff δ (t m) (fun P => (p : Zb) ∈ P) r')
    (hs' : ArtinGalois.Lift.Std δ F₀ (t m) V ρl (Ideal.Quotient.mk _) r')
    (hfull : ∀ X : Matrix (Fin p) (Fin p) (D.R ⧸ J),
      (∀ a b, X a b ∈ 𝔞D.map (Ideal.Quotient.mk _)) →
      ∃ g ∈ Gal (kF δ (t m)), (r' g).val = 1 + X)
    {W : Fld} (hW : AuxiliaryFieldConditions₂ p δ s (t m) W) :
    ∃ rB : Rep p (B.R ⧸ pa p (2 * ν + 1 + 2 * ν) (RingHom.ker y₀ ⊓ RingHom.ker y₁)),
      ArtinGalois.Lift.IsLift δ s (t m) rB ∧ UnrOff δ (t m) (fun P => (p : Zb) ∈ P) rB ∧
      ArtinGalois.Lift.Std δ F₀ (t m) V (fun P => push (f : D.R →+* B.R) (ρl P)) (Ideal.Quotient.mk _) rB ∧
      Mod p (2 * ν + 1) ν δ s (t m) W
        (push (Ideal.Quotient.factor (pa_add_le_span_pow p (2 * ν + 1) (2 * ν) (RingHom.ker y₀ ⊓ RingHom.ker y₁))) rB) ∧
      AtPt (Gal (t m)) _ rB (y₀ : B.R →+* OE E) (push (p0 E) r) ∧
      AtPt (Gal (t m)) _ rB (y₁ : B.R →+* OE E) (push (p1 E) r) := by
  set K := 2 * ν + 1 + 2 * ν with hK
  set 𝔞 : Ideal B.R := RingHom.ker y₀ ⊓ RingHom.ker y₁ with h𝔞
  have hJm : J ≤ maximalIdeal D.R ^ j := hJdef ▸ inf_le_right
  have hy0 : ∀ d, y₀ (f d) = x₀ d := AlgHom.congr_fun h0
  have hy1 : ∀ d, y₁ (f d) = x₁ d := AlgHom.congr_fun h1
  have hsmall : ∀ d ∈ maximalIdeal D.R ^ j, f d ∈ Ideal.span {(p : B.R) ^ K} := by
    intro d hd
    have h2 : d ∈ (maximalIdeal D.R ^ j₀) ^ K := by
      rw [← pow_mul]; exact Ideal.pow_le_pow_right (by omega) hd
    have h3 := Ideal.mem_map_of_mem f h2
    rw [Ideal.map_pow] at h3
    rw [← Ideal.span_singleton_pow]
    exact Ideal.pow_right_mono hj K h3
  have hcont : J ≤ (pa p K 𝔞).comap (f : D.R →+* B.R) := by
    intro d hd
    rw [hJdef, h𝔞D] at hd
    obtain ⟨hda, hdm⟩ := Ideal.mem_inf.1 hd
    obtain ⟨hd0, hd1⟩ := Ideal.mem_inf.1 hda
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (hsmall d hdm)
    rw [Ideal.mem_comap]
    show f d ∈ pa p K 𝔞
    rw [← hb, mul_comm]
    refine Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.mem_inf.2 ⟨?_, ?_⟩)
    · have h4 : y₀ b * y₀ ((p : B.R) ^ K) = 0 := by
        rw [← map_mul, hb, hy0]; exact RingHom.mem_ker.1 hd0
      exact RingHom.mem_ker.2 ((mul_eq_zero.1 h4).resolve_right (ArtinGaloisProofs.UltralimitLink.cast_p y₀ K))
    · have h4 : y₁ b * y₁ ((p : B.R) ^ K) = 0 := by
        rw [← map_mul, hb, hy1]; exact RingHom.mem_ker.1 hd1
      exact RingHom.mem_ker.2 ((mul_eq_zero.1 h4).resolve_right (ArtinGaloisProofs.UltralimitLink.cast_p y₁ K))
  let φ : D.R ⧸ J →+* B.R ⧸ pa p K 𝔞 := Ideal.quotientMap _ (f : D.R →+* B.R) hcont
  have hφmk : φ.comp (Ideal.Quotient.mk J) = (Ideal.Quotient.mk _).comp (f : D.R →+* B.R) :=
    RingHom.ext fun _ => rfl
  have hpK : pa p K 𝔞 ≤ Ring.jacobson B.R := by
    refine Ideal.mul_le_left.trans ?_
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.pow_mem_of_mem _ (complete_deformationRing fd y₀).ch K (by omega)
  have hcB := complete_deformationRing fd y₀
  have hcD := complete_deformationRing fd x₀
  have := hcB.loc
  have := hcD.loc
  have : Nontrivial (D.R ⧸ J) := Ideal.Quotient.nontrivial_iff.2 fun e =>
    (IsLocalRing.maximalIdeal.isMaximal D.R).ne_top (top_le_iff.1 (e ▸ hJm.trans (Ideal.pow_le_self (by omega))))
  have hcA : IsCompleteNoetherianLocal₅ p (D.R ⧸ J) := ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective hcD _ Ideal.Quotient.mk_surjective
  have := hcA.loc
  have : Nontrivial (B.R ⧸ pa p K 𝔞) := Ideal.Quotient.nontrivial_iff.2 fun e =>
    (IsLocalRing.maximalIdeal.isMaximal B.R).ne_top (top_le_iff.1 (by rw [← jac_loc]; exact e ▸ hpK))
  have : IsLocalRing (B.R ⧸ pa p K 𝔞) := (ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective hcB _ Ideal.Quotient.mk_surjective).loc
  have hφloc : ∀ a ∈ Ring.jacobson (D.R ⧸ J), φ a ∈ Ring.jacobson (B.R ⧸ pa p K 𝔞) := by
    intro a ha
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective a
    have h2 : d ∈ Ring.jacobson D.R := by
      rw [← ArtinGaloisProofs.LiftingIteration.jac_comap (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective]; exact ha
    have h3 := f_local fd h0 d h2
    rw [← ArtinGaloisProofs.LiftingIteration.jac_comap (Ideal.Quotient.mk (pa p K 𝔞)) Ideal.Quotient.mk_surjective] at h3
    exact h3
  let rB : Rep p (B.R ⧸ pa p K 𝔞) := push φ r'
  have hlB : ArtinGalois.Lift.IsLift δ s (t m) rB := isLift_push φ hφloc hl'
  have huB : UnrOff δ (t m) (fun P => (p : Zb) ∈ P) rB := ArtinGaloisProofs.LiftingIteration.unr_push hu' φ fun _ h => h
  have hsB : ArtinGalois.Lift.Std δ F₀ (t m) V (fun P => push (f : D.R →+* B.R) (ρl P)) (Ideal.Quotient.mk _) rB := by
    intro P hP g hg
    obtain ⟨X, hX⟩ := ArtinGaloisProofs.LiftingIteration.std_push hs' φ P hP g hg
    refine ⟨X, fun h hh => ?_⟩
    refine (hX h hh).trans ?_
    rw [hφmk]
    rfl
  have hat : ∀ (y : B.R →ₐ[OE E] OE E) (x : D.R →ₐ[OE E] OE E) (q : Rep p (OE E)), (∀ d, y (f d) = x d) →
      (∀ b ∈ 𝔞, y b = 0) → AtPt (Gal (t m)) J r' (x : D.R →+* OE E) q →
      AtPt (Gal (t m)) (pa p K 𝔞) rB (y : B.R →+* OE E) q := by
    intro y x q hxy hker hat g hg i i' a ha
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective ((r' g).val i i')
    have h2 : Ideal.Quotient.mk (pa p K 𝔞) a = Ideal.Quotient.mk (pa p K 𝔞) (f d) := by
      rw [ha]; show φ ((r' g).val i i') = _; rw [← hd]; rfl
    have h3 : a - f d ∈ 𝔞 := Ideal.mul_le_right (Ideal.Quotient.eq.1 h2)
    have h4 := hker _ h3
    rw [map_sub, sub_eq_zero, hxy] at h4
    show y a = _
    rw [h4]
    exact hat g hg i i' d hd
  let Φ : D.R →+* OO E := RingHom.codRestrict ((x₀ : D.R →+* OE E).prod (x₁ : D.R →+* OE E)) (OO E)
    fun d => res_eq fd x₀ x₁ d
  have hΦ : Function.Surjective Φ := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨d, e0, e1⟩ := hfam.onto a b hab
    exact ⟨d, Subtype.ext (Prod.ext e0 e1)⟩
  let I : Ideal (D.R ⧸ J) := 𝔞D.map (Ideal.Quotient.mk J)
  let q : D.R →+* (D.R ⧸ J) ⧸ I := (Ideal.Quotient.mk I).comp (Ideal.Quotient.mk J)
  have hq : RingHom.ker Φ ≤ RingHom.ker q := fun d hd => Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.mem_map_of_mem _ (h𝔞D ▸ Ideal.mem_inf.2
      ⟨congrArg (fun z : OO E => z.1.1) (RingHom.mem_ker.1 hd), congrArg (fun z : OO E => z.1.2) (RingHom.mem_ker.1 hd)⟩))
  let ψ : OO E →+* (D.R ⧸ J) ⧸ I := RingHom.liftOfSurjective Φ hΦ ⟨q, hq⟩
  have hψ : ∀ d, ψ (Φ d) = q d := fun d => RingHom.liftOfRightInverse_comp_apply _ _ _ _ d
  have hkm : Gal (kF δ (t m)) ≤ Gal (t m) := ArtinGaloisProofs.LiftingTowerInduction.gal_le le_sup_left
  have hagree : ∀ g ∈ Gal (kF δ (t m)), push ψ r g = push (Ideal.Quotient.mk I) r' g := by
    intro g hg
    refine Units.ext (Matrix.ext fun i i' => ?_)
    obtain ⟨d, hd⟩ := Ideal.Quotient.mk_surjective ((r' g).val i i')
    have h5 : Φ d = (r g).val i i' := fiberProduct_ext (ha0 g (hkm hg) i i' d hd) (ha1 g (hkm hg) i i' d hd)
    show ψ ((r g).val i i') = Ideal.Quotient.mk I ((r' g).val i i')
    rw [← h5, hψ, ← hd]
    rfl
  have h2A : IsUnit (2 : D.R ⧸ J) := isUnit_two h7 (by rw [← jac_loc]; exact hcA.ch)
  have hspA : Spans ((p : (D.R ⧸ J) ⧸ I) ^ (ν / 2)) (Gal (kF δ (t m))) (push (Ideal.Quotient.mk I) r') := by
    have h6 : Spans ((p : OO E) ^ (ν / 2)) (Gal (kF δ (t m))) r := by
      intro X
      exact (congrArg (fun S => (p : OO E) ^ (ν / 2) • X ∈ Submodule.span (OO E) S)
        (spans_tower hPF h7 (ArtinGaloisProofs.LiftOfSeedRepresentation.isComplete_integerModel fd) ht fd0 hok hl)).mpr (hsp X)
    have h7' := spans_congr hagree (spans_push h6 ψ (by simpa [map_ofNat] using h2A.map (Ideal.Quotient.mk I)))
    simpa using h7'
  have hspF := h62 p δ s (t m) (D.R ⧸ J) I r' ν h7 hok hcA hl' hev hfull hspA
  refine ⟨rB, hlB, huB, hsB, ?_, hat y₀ x₀ _ hy0 (fun b hb => (Ideal.mem_inf.1 hb).1) ha0,
    hat y₁ x₁ _ hy1 (fun b hb => (Ideal.mem_inf.1 hb).2) ha1⟩
  set q1 := Ideal.Quotient.factor (pa_add_le_span_pow p (2 * ν + 1) (2 * ν) 𝔞) with hq1
  have : Nontrivial (B.R ⧸ Ideal.span {(p : B.R) ^ (2 * ν + 1)}) := Ideal.Quotient.nontrivial_iff.2 fun e =>
    (IsLocalRing.maximalIdeal.isMaximal B.R).ne_top (top_le_iff.1 (by
      rw [← e, Ideal.span_le, Set.singleton_subset_iff, ← jac_loc]
      exact Ideal.pow_mem_of_mem _ hcB.ch _ (by omega)))
  have hcQ : IsCompleteNoetherianLocal₅ p (B.R ⧸ Ideal.span {(p : B.R) ^ (2 * ν + 1)}) :=
    ArtinGaloisProofs.LiftingIteration.completeLocal_of_surjective hcB _ Ideal.Quotient.mk_surjective
  refine ⟨h7, hok, hW, hcQ, ?_, ArtinGaloisProofs.LiftingIteration.lift_push hlB q1 (Ideal.Quotient.factor_surjective _),
    ArtinGaloisProofs.LiftingIteration.unr_push huB q1 fun _ h => h, ?_, ?_⟩
  · rw [← map_natCast (Ideal.Quotient.mk (Ideal.span {(p : B.R) ^ (2 * ν + 1)})), ← map_pow,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · have := ArtinGaloisProofs.UltralimitLink.finite_quotient_maximalIdeal_pow₂ D fd j
    let ψ' : D.R ⧸ maximalIdeal D.R ^ j →+* B.R ⧸ Ideal.span {(p : B.R) ^ (2 * ν + 1)} :=
      Ideal.quotientMap _ (f : D.R →+* B.R) fun d hd =>
        (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (by omega))) (hsmall d hd)
    exact finite_image ψ' (Ideal.Quotient.factor hJm) (q1.comp φ)
      (Ideal.Quotient.ringHom_ext (RingHom.ext fun _ => rfl)) r' _
  · have := hcQ.loc
    have h8 := spans_push hspF (q1.comp φ) (isUnit_two h7 (by rw [← jac_loc]; exact hcQ.ch))
    simp only [map_pow, map_natCast] at h8
    exact h8

end ArtinGaloisProofs.B3setup
