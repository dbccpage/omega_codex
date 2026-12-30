import Gln.ArtinConjecture.GaloisFields.Statements.Deformations.IntermediateStatements
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.InductionInvariant
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LiftingTower.SpanOfImage

set_option autoImplicit false

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton IsLocalRing

namespace ArtinGaloisProofs.B3setup
open ArtinGaloisProofs.LiftOfSeedRepresentation (jac_loc rs0 isComplete_integers_of_finiteDimensional fiberProduct_ext fiberProduct_isUnit_of_residue_ne_zero fiberProduct_mem_maximalIdeal_iff fiberProduct_mem_maximalIdeal_pow isLift_push push_val)

variable {p : ℕ} [Fact p.Prime] {E : Cf p} {δ s : Qb} {F : Fld} {n : ℕ}

theorem pair (fd : FiniteDimensional ℚ_[p] E) {r₀ r₁ : Rep n (OE E)} {S : Ideal Zb → Prop}
    (h0 : ArtinGalois.Lift.IsLift δ s F r₀) (h1 : ArtinGalois.Lift.IsLift δ s F r₁)
    (u0 : UnrOff δ F S r₀) (u1 : UnrOff δ F S r₁) :
    ∃ r : Rep n (OO E), ArtinGalois.Lift.IsLift δ s F r ∧ UnrOff δ F S r ∧
      ∀ g ∈ Gal F, push (p0 E) r g = r₀ g ∧ push (p1 E) r g = r₁ g := by
  have := (isComplete_integers_of_finiteDimensional fd).loc
  have hrs : ∀ g ∈ Gal F, ∀ i j, rs E ((r₀ g).val i j) = rs E ((r₁ g).val i j) := by
    intro g hg i j
    have a0 := h0.red g hg i j
    have a1 := h1.red g hg i j
    rw [jac_loc, ← rs0, map_sub, sub_eq_zero] at a0 a1
    rw [a0, a1]
  let M : G → Matrix (Fin n) (Fin n) (OO E) := fun g i j =>
    if h : g ∈ Gal F then ⟨((r₀ g).val i j, (r₁ g).val i j), hrs g h i j⟩ else (1 : Matrix (Fin n) (Fin n) (OO E)) i j
  have m0 : ∀ g ∈ Gal F, (M g).map (p0 E) = (r₀ g).val := fun g hg => by
    refine Matrix.ext fun i j => ?_; show p0 E (M g i j) = _; simp only [M, dif_pos hg]; rfl
  have m1 : ∀ g ∈ Gal F, (M g).map (p1 E) = (r₁ g).val := fun g hg => by
    refine Matrix.ext fun i j => ?_; show p1 E (M g i j) = _; simp only [M, dif_pos hg]; rfl
  have hu : ∀ g ∈ Gal F, IsUnit (M g) := fun g hg => by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine fiberProduct_isUnit_of_residue_ne_zero ?_
    rw [RingHom.map_det]
    show rs E ((M g).map (p0 E)).det ≠ 0
    rw [m0 g hg]
    exact (((r₀ g).isUnit.map Matrix.detMonoidHom).map (rs E)).ne_zero
  let r : Rep n (OO E) := fun g => if h : g ∈ Gal F then (hu g h).unit else 1
  have hr0 : ∀ g ∈ Gal F, push (p0 E) r g = r₀ g := fun g hg => Units.ext (by
    rw [← m0 g hg, ArtinGaloisProofs.LiftOfSeedRepresentation.push_val]; simp only [r, dif_pos hg]; rfl)
  have hr1 : ∀ g ∈ Gal F, push (p1 E) r g = r₁ g := fun g hg => Units.ext (by
    rw [← m1 g hg, ArtinGaloisProofs.LiftOfSeedRepresentation.push_val]; simp only [r, dif_pos hg]; rfl)
  have e0 : ∀ g ∈ Gal F, ∀ i j, p0 E ((r g).val i j) = (r₀ g).val i j := fun g hg i j => by
    rw [← hr0 g hg]; rfl
  have e1 : ∀ g ∈ Gal F, ∀ i j, p1 E ((r g).val i j) = (r₁ g).val i j := fun g hg i j => by
    rw [← hr1 g hg]; rfl
  refine ⟨r, ⟨fun a ha b hb => ?_, fun N => ?_, fun g hg i j => ?_⟩, fun P hP hS g hg => ?_,
    fun g hg => ⟨hr0 g hg, hr1 g hg⟩⟩
  · have hab := mul_mem ha hb
    have A0 : push (p0 E) r (a * b) = push (p0 E) r a * th (chi δ a) (push (p0 E) r b) := by
      rw [hr0 _ hab, hr0 _ ha, hr0 _ hb]; exact h0.hom a ha b hb
    have A1 : push (p1 E) r (a * b) = push (p1 E) r a * th (chi δ a) (push (p1 E) r b) := by
      rw [hr1 _ hab, hr1 _ ha, hr1 _ hb]; exact h1.hom a ha b hb
    simp only [push, ← ArtinGaloisProofs.LiftingIteration.map_th, ← map_mul] at A0 A1
    refine Units.ext (Matrix.ext fun i j => fiberProduct_ext ?_ ?_)
    · exact congrArg (fun Z : GL (Fin n) (OE E) => Z.val i j) A0
    · exact congrArg (fun Z : GL (Fin n) (OE E) => Z.val i j) A1
  · obtain ⟨U, hU, c0⟩ := h0.cont N
    obtain ⟨U', hU', c1⟩ := h1.cont N
    refine ⟨U ∩ U', Filter.inter_mem hU hU', fun g hg hgF i j => ?_⟩
    rw [jac_loc]
    have a0 := c0 g hg.1 hgF i j
    have a1 := c1 g hg.2 hgF i j
    rw [jac_loc] at a0 a1
    refine fiberProduct_mem_maximalIdeal_pow ?_ ?_
    · simpa [Matrix.one_apply, apply_ite (p0 E), e0 g hgF i j] using a0
    · simpa [Matrix.one_apply, apply_ite (p1 E), e1 g hgF i j] using a1
  · rw [jac_loc, fiberProduct_mem_maximalIdeal_iff]
    have a0 := h0.red g hg i j
    have a1 := h1.red g hg i j
    rw [jac_loc] at a0 a1
    refine ⟨?_, ?_⟩
    · simp only [map_sub, e0 g hg i j, sg, Matrix.diagonal_apply] at a0 ⊢
      split_ifs at a0 ⊢ <;> simpa using a0
    · simp only [map_sub, e1 g hg i j, sg, Matrix.diagonal_apply] at a1 ⊢
      split_ifs at a1 ⊢ <;> simpa using a1
  · obtain ⟨a0, b0⟩ := u0 P hP hS g hg
    obtain ⟨a1, -⟩ := u1 P hP hS g hg
    refine ⟨Units.ext (Matrix.ext fun i j => fiberProduct_ext ?_ ?_), b0⟩
    · rw [e0 g hg.2 i j, a0]; simp [Matrix.one_apply, apply_ite (p0 E)]
    · rw [e1 g hg.2 i j, a1]; simp [Matrix.one_apply, apply_ite (p1 E)]

variable {A B : Type} [CommRing A] [CommRing B] {H : Subgroup G}

theorem projs_congr {ρ ρ' : Rep n A} (h : ∀ g ∈ H, ρ g = ρ' g) : InvolutionProjectors H ρ = InvolutionProjectors H ρ' := by
  ext e
  simp only [InvolutionProjectors, Set.mem_ofPred_eq]
  refine exists_congr fun g => and_congr_right fun hg => ?_
  rw [h g hg]

theorem spans_congr {c : A} {ρ ρ' : Rep n A} (h : ∀ g ∈ H, ρ g = ρ' g) (hs : Spans c H ρ) : Spans c H ρ' :=
  fun X => projs_congr h ▸ hs X

theorem spans_push {c : A} {ρ : Rep n A} (hs : Spans c H ρ) (f : A →+* B) (h2 : IsUnit (2 : B)) :
    Spans (f c) H (push f ρ) := by
  intro X
  have key : ∀ M ∈ Submodule.span A (InvolutionProjectors H ρ), M.map f ∈ Submodule.span B (InvolutionProjectors H (push f ρ)) := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem e he =>
      obtain ⟨g, hg, hsq, -, h2e⟩ := he
      have hsq' : push f ρ g * push f ρ g = 1 := by simp [push, ← map_mul, hsq]
      have h2' : (2 : B) • e.map f = 1 - (push f ρ g).val := by
        ext i j
        have h3 := congrArg (fun Z : Matrix (Fin n) (Fin n) A => f (Z i j)) h2e
        simpa [push, Matrix.one_apply, apply_ite f, map_ofNat] using h3
      by_cases h1 : push f ρ g = 1
      · rw [h1] at h2'
        simp only [Units.val_one, sub_self] at h2'
        rw [(h2.smul_eq_zero (x := e.map f)).1 h2']
        exact zero_mem _
      · exact Submodule.subset_span ⟨g, hg, hsq', h1, h2'⟩
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.map_add f (map_add f)]; exact add_mem hx hy
    | smul a x _ hx =>
      rw [show (a • x).map f = f a • x.map f by ext i j; simp]
      exact Submodule.smul_mem _ _ hx
  have hX : f c • X = ∑ i, ∑ j, X i j • (c • Matrix.single i j (1 : A)).map f := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext a b
    simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.single_apply, smul_eq_mul]
    split_ifs <;> simp [mul_comm]
  rw [hX]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (key _ (hs _))

theorem isUnit_two {R : Type} [CommRing R] [IsLocalRing R] (h7 : 7 ≤ p) (hp : (p : R) ∈ maximalIdeal R) :
    IsUnit (2 : R) := by
  simpa using ArtinGaloisProofs.StableMatrixSubgroup.unit_cast (p := p) (k := 2) hp (by omega) (by omega)

theorem finite_image {C : Type} [CommRing C] [Finite C] (ψ : C →+* B) (π : A →+* C) (f : A →+* B)
    (hf : ψ.comp π = f) (ρ : Rep n A) (S : Set G) : (push f ρ '' S).Finite := by
  subst hf
  refine (Set.finite_range (Matrix.GeneralLinearGroup.map ψ : GL (Fin n) C → GL (Fin n) B)).subset ?_
  rintro _ ⟨g, -, rfl⟩
  exact ⟨push π ρ g, rfl⟩

end ArtinGaloisProofs.B3setup
