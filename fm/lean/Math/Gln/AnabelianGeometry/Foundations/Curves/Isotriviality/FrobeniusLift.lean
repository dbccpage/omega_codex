import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.AscentStatements
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.FrobeniusOnConstants
import Gln.AnabelianGeometry.Foundations.Curves.Isotriviality.FrobeniusRestriction

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.B

theorem exists_ringAut_lift_frobenius {k F A : Type} [Field k] [Field F] [Algebra k F] [Field A]
    (hk : IsAlgClosed k) (ι : F →+* A) (U : RingAut A) (J : Finset F) (Q : ℕ) (hQ : 0 < Q)
    (hJ : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) = ⊤)
    (hUJ : ∀ y ∈ J, U (ι y) = ι y)
    (hUc : ∀ c : k, U (ι (algebraMap k F c)) = ι (algebraMap k F (c ^ Q))) :
    ∃ σ : RingAut F, ∀ a : F, ι (σ a) = U (ι a) := by
  have hroot : ∀ c : k, ∃ c' : k, c' ^ Q = c := fun c => IsAlgClosed.exists_pow_nat_eq c hQ
  have hUc' : ∀ c : k, ∃ c' : k, U.symm (ι (algebraMap k F c)) = ι (algebraMap k F c') := by
    intro c
    obtain ⟨c', hc'⟩ := hroot c
    refine ⟨c', U.symm_apply_eq.2 ?_⟩
    rw [hUc, hc']
  have hUJ' : ∀ y ∈ J, U.symm (ι y) = ι y := fun y hy => U.symm_apply_eq.2 (hUJ y hy).symm
  have h1 : ∀ a : F, ∃ b, U (ι a) = ι b := by
    have : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) ≤
        Subfield.comap ((U : A →+* A).comp ι) ι.fieldRange := by
      rw [Subfield.closure_le]
      rintro z (⟨c, rfl⟩ | hz)
      · exact ⟨_, (hUc c).symm⟩
      · exact ⟨z, (hUJ z hz).symm⟩
    rw [hJ] at this
    intro a
    obtain ⟨b, hb⟩ := this (Subfield.mem_top a)
    exact ⟨b, hb.symm⟩
  have h2 : ∀ b : F, ∃ a, U.symm (ι b) = ι a := by
    have : Subfield.closure (Set.range (algebraMap k F) ∪ (J : Set F)) ≤
        Subfield.comap ((U.symm : A →+* A).comp ι) ι.fieldRange := by
      rw [Subfield.closure_le]
      rintro z (⟨c, rfl⟩ | hz)
      · obtain ⟨c', hc'⟩ := hUc' c
        exact ⟨_, hc'.symm⟩
      · exact ⟨z, (hUJ' z hz).symm⟩
    rw [hJ] at this
    intro a
    obtain ⟨b, hb⟩ := this (Subfield.mem_top a)
    exact ⟨b, hb.symm⟩
  choose σf hσf using h1
  choose τf hτf using h2
  let σ : F ≃+* F :=
    { toFun := σf
      invFun := τf
      left_inv := fun a => ι.injective (by rw [← hτf, ← hσf, RingEquiv.symm_apply_apply])
      right_inv := fun b => ι.injective (by rw [← hσf, ← hτf, RingEquiv.apply_symm_apply])
      map_mul' := fun a b => ι.injective (by rw [← hσf, map_mul, map_mul, map_mul, hσf, hσf])
      map_add' := fun a b => ι.injective (by rw [← hσf, map_add, map_add, map_add, hσf, hσf]) }
  exact ⟨σ, fun a => (hσf a).symm⟩

theorem isotrivialFrobeniusWithGenerators_holds : IsotrivialFrobeniusWithGenerators := by
  intro p k F _ _ _ _ hp hk hF hM
  obtain ⟨J, hJ, x₀, hx₀J, htk, halg⟩ := exists_generators_algebraic_over_transcendental hF hM
  obtain ⟨T, hTx, hTc⟩ := exists_aut_frobenius_on_constants p hp hk hF htk
  have hq : ∀ y ∈ J, ∃ q : Polynomial (AlgebraicClosure F), q ≠ 0 ∧
      q.eval (algebraMap F _ y) = 0 ∧ ∀ z, q.eval z = 0 → q.eval (T z) = 0 :=
    fun y hy => exists_polynomial_roots_stable (algebraMap F (AlgebraicClosure F)) T hTx (halg y hy)
  choose! q hq0 hqy hqT using hq
  let R : Finset (AlgebraicClosure F) := J.biUnion (fun y => (q y).roots.toFinset)
  have hR : ∀ z ∈ R, T z ∈ R := by
    intro z hz
    obtain ⟨y, hy, hz⟩ := Finset.mem_biUnion.1 hz
    have hz' := (Polynomial.mem_roots (hq0 y hy)).1 (Multiset.mem_toFinset.1 hz)
    exact Finset.mem_biUnion.2 ⟨y, hy, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (hq0 y hy)).2 (hqT y hy z hz'))⟩
  obtain ⟨n, hn, hfix⟩ := exists_pow_fixes_stable_finset T R hR
  have hUc : ∀ (m : ℕ) (c : k), (T ^ m) (algebraMap F _ (algebraMap k F c)) =
      algebraMap F _ (algebraMap k F (c ^ p ^ m)) := by
    intro m
    induction m with
    | zero => intro c; simp
    | succ m ih =>
      intro c
      rw [ringAut_pow_succ_apply₂, ih, hTc, ← pow_mul, pow_succ]
  have hUJ : ∀ y ∈ J, (T ^ n) (algebraMap F _ y) = algebraMap F _ y := fun y hy =>
    hfix _ (Finset.mem_biUnion.2 ⟨y, hy, Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (hq0 y hy)).2 (hqy y hy))⟩)
  have hQ : 0 < p ^ n := pow_pos hp.pos n
  obtain ⟨σ, hσ⟩ := exists_ringAut_lift_frobenius hk (algebraMap F (AlgebraicClosure F)) (T ^ n) J (p ^ n)
    hQ hJ hUJ (hUc n)
  have hσc : ∀ c : k, σ (algebraMap k F c) = algebraMap k F (c ^ p ^ n) := fun c =>
    (algebraMap F (AlgebraicClosure F)).injective (by rw [hσ, hUc])
  have hσJ : ∀ y ∈ J, σ y = y := fun y hy =>
    (algebraMap F (AlgebraicClosure F)).injective (by rw [hσ, hUJ y hy])
  have hσs : ∀ c : k, ∃ c' : k, σ.symm (algebraMap k F c) = algebraMap k F c' := by
    intro c
    obtain ⟨c', hc'⟩ := IsAlgClosed.exists_pow_nat_eq c hQ
    refine ⟨c', σ.symm_apply_eq.2 ?_⟩
    rw [hσc, hc']
  exact ⟨J, ⟨σ, fun c => ⟨c ^ p ^ n, hσc c⟩, hσs⟩, n, hJ, hn, hσc, hσJ⟩

end PadicSections.G.Mv
