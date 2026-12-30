import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphyLifting.CoefficientExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingInduction.PushForward
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.InductionInvariant
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.TameRelation
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IsLocalRing
noncomputable section
namespace ArtinGaloisProofs.B3large
variable {p : ℕ} [Fact p.Prime]

theorem mem_jacobson_integers_iff {E : Cf p} {o : OE E} : o ∈ Ring.jacobson (OE E) ↔ ‖(o : Ql p)‖ < 1 := by
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact LocalLiftingRing.mem_lam

theorem jac_inc {E E' : Cf p} (h : E ≤ E') (o : OE E) (ho : o ∈ Ring.jacobson (OE E)) :
    LocalLiftingRing.inc h o ∈ Ring.jacobson (OE E') := by
  rw [mem_jacobson_integers_iff] at ho ⊢; exact ho

section gen
variable {n : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem lift_push' {δ s : Qb} {F : Fld} {r : Rep n A} (h : IsLift δ s F r) (f : A →+* B)
    (hj : ∀ a ∈ Ring.jacobson A, f a ∈ Ring.jacobson B) : IsLift δ s F (push f r) where
  hom := fun a ha b hb => by
    simp only [push]
    rw [h.hom a ha b hb, map_mul, ArtinGaloisProofs.LiftingIteration.map_th]
  cont := LocalLiftingRing.Cont.push f hj h.cont
  red := fun g hg i j => by
    have h1 := hj _ (h.red g hg i j)
    simpa [push, sg, Matrix.diagonal_apply, apply_ite f] using h1

theorem two_unit {q : ℕ} (hq : 7 ≤ q) (hqp : q.Prime) (hc : IsCompleteNoetherianLocal₅ q B) : IsUnit (2 : B) := by
  have := hc.loc
  by_contra h2
  have hm : (2 : B) ∈ maximalIdeal B := h2
  have hqm : (q : B) ∈ maximalIdeal B := by
    have := hc.ch; rwa [IsLocalRing.ringJacobson_eq_maximalIdeal] at this
  obtain ⟨k, hk⟩ := hqp.odd_of_ne_two (by omega)
  have : (1 : B) = (q : B) - 2 * (k : B) := by rw [hk]; push_cast; ring
  exact (maximalIdeal.isMaximal B).ne_top ((Ideal.eq_top_iff_one _).2
    (this ▸ sub_mem hqm (Ideal.mul_mem_right _ _ hm)))

theorem spans_push {c : A} {H : Subgroup G} {r : Rep n A} (h : Spans c H r) (f : A →+* B)
    (h2 : IsUnit (2 : B)) : Spans (f c) H (push f r) := by
  have key : ∀ Y : Matrix (Fin n) (Fin n) A, Y ∈ Submodule.span A (InvolutionProjectors H r) →
      Y.map f ∈ Submodule.span B (InvolutionProjectors H (push f r)) := by
    intro Y hY
    induction hY using Submodule.span_induction with
    | mem e he =>
      obtain ⟨g, hg, h1, h3, h4⟩ := he
      have h4' : (2 : B) • e.map f = 1 - (push f r g).val := by
        have := congrArg (fun M => M.map f) h4
        have e2 : ((2 : A) • e).map f = (2 : B) • e.map f := by ext i j; simp [map_ofNat]
        simpa [e2, Matrix.map_sub, push] using this
      by_cases hg1 : push f r g = 1
      · have h5 : (2 : B) • e.map f = 0 := by rw [h4', hg1]; simp
        have : e.map f = 0 := by
          have := congrArg (fun M => (h2.unit⁻¹ : Bˣ).val • M) h5
          simpa [smul_smul] using this
        rw [this]; exact zero_mem _
      · refine Submodule.subset_span ⟨g, hg, ?_, hg1, h4'⟩
        simp only [push]
        rw [← map_mul, h1, map_one]
    | zero => simp
    | add x y _ _ hx hy => simpa [Matrix.map_add] using add_mem hx hy
    | smul a x _ hx =>
      have := Submodule.smul_mem _ (f a) hx
      convert this using 1
      ext i j; simp
  intro X
  have e : f c • (X : Matrix (Fin n) (Fin n) B) =
      ∑ i, ∑ j, X i j • ((c • Matrix.single i j (1 : A)).map f) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext a b
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb, mul_comm]
  rw [e]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (key _ (h _))

theorem mod_push {m ν : ℕ} {δ s : Qb} {F W : Fld} {ρ : Rep p A} (h : Mod p m ν δ s F W ρ) (f : A →+* B)
    (hc : IsCompleteNoetherianLocal₅ p B) (hj : ∀ a ∈ Ring.jacobson A, f a ∈ Ring.jacobson B) : Mod p m ν δ s F W (push f ρ) where
  p7 := h.p7
  ok := h.ok
  w := h.w
  ringComplete := hc
  pm := by have := congrArg f h.pm; simpa using this
  lift := lift_push' h.lift f hj
  unr := ArtinGaloisProofs.LiftingIteration.unr_push h.unr f fun _ x => x
  fin := by
    have : (push f ρ '' (Gal F : Set G)) =
        (Matrix.GeneralLinearGroup.map f) '' (ρ '' (Gal F : Set G)) := by
      rw [Set.image_image]; rfl
    rw [this]; exact h.fin.image _
  span := by
    have := spans_push h.span f (two_unit h.p7 (Fact.out) hc)
    simpa using this

theorem atPt_push {O O' : Type} [CommRing O] [CommRing O'] {H : Subgroup G}
    {J : Ideal A} {J' : Ideal B} (φ : A →+* B) (hJ : J ≤ J'.comap φ) {r : Rep n (A ⧸ J)} {x : A →+* O}
    {y : B →+* O'} (ι : O →+* O') {r₀ : Rep n O} (h : AtPt H J r x r₀) (hy : ∀ b, y (φ b) = ι (x b))
    (hJy : J' ≤ RingHom.ker y) : AtPt H J' (push (Ideal.quotientMap J' φ hJ) r) y (push ι r₀) := by
  intro g hg i j a ha
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective ((r g).val i j)
  have e1 := h g hg i j b hb
  have : Ideal.Quotient.mk J' a = Ideal.Quotient.mk J' (φ b) := by
    rw [ha]; simp [push, ← hb]
  have h3 : y (a - φ b) = 0 := hJy (Ideal.Quotient.eq.1 this)
  rw [map_sub, sub_eq_zero] at h3
  rw [h3, hy, e1]; rfl

theorem std_conv {D D' : Type} [CommRing D] [CommRing D'] {δ : Qb} {F₀ F : Fld} {V : Finset (Ideal Zb)}
    {ρl : Ideal Zb → Rep n D} {ρl' : Ideal Zb → Rep n D'} {g : D →+* A} {g' : D' →+* A} {r : Rep n A}
    (h : Std δ F₀ F V ρl g r) (e : ∀ P ∈ V, ∀ x, push g' (ρl' P) x = push g (ρl P) x) :
    Std δ F₀ F V ρl' g' r := fun P hP x hx => by
  obtain ⟨X, hX⟩ := h P hP x hx
  exact ⟨X, fun y hy => by rw [hX y hy, e P hP]⟩

theorem jac_quot [IsLocalRing A] [IsLocalRing B] (φ : A →+* B) (hφ : ∀ a ∈ maximalIdeal A, φ a ∈ maximalIdeal B)
    {I : Ideal A} {I' : Ideal B} (hI : I ≠ ⊤) (hI' : I' ≠ ⊤) (h : I ≤ I'.comap φ) :
    ∀ a ∈ Ring.jacobson (A ⧸ I), Ideal.quotientMap I' φ h a ∈ Ring.jacobson (B ⧸ I') := by
  have : Nontrivial (A ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : Nontrivial (B ⧸ I') := Ideal.Quotient.nontrivial_iff.2 hI'
  have : IsLocalRing (A ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have : IsLocalRing (B ⧸ I') := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  intro a ha
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx : x ∈ Ring.jacobson A := by
    rw [← ArtinGaloisProofs.LiftingIteration.jac_comap (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective]; exact ha
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal] at hx
  have h1 : φ x ∈ Ring.jacobson B := by rw [IsLocalRing.ringJacobson_eq_maximalIdeal]; exact hφ x hx
  have := ArtinGaloisProofs.LiftingIteration.jac_map (Ideal.Quotient.mk I') Ideal.Quotient.mk_surjective (Ideal.mem_map_of_mem _ h1)
  simpa using this
end gen
end ArtinGaloisProofs.B3large
