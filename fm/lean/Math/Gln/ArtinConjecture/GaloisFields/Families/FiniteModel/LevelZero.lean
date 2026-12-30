import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.FiniteModelCases
set_option autoImplicit false
open CategoryTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.FiniteModelLevelZero
open ArtinGalois.Fam
open DworkFamily.St (Ql)

theorem maxGen_map {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (T : Module.End K V) (T' : Module.End K W) (h : ∀ z, e (T z) = T' (e z)) (a : K) {x : V}
    (hx : x ∈ T.maxGenEigenspace a) : e x ∈ T'.maxGenEigenspace a := by
  rw [Module.End.mem_maxGenEigenspace] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  have key : ∀ (k : ℕ) (y : V), e (((T - a • 1) ^ k) y) = ((T' - a • 1) ^ k) (e y) := by
    intro k
    induction k with
    | zero => intro y; simp
    | succ k ih =>
      intro y
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
      simp [h]
  exact ⟨k, by rw [← key, hk, map_zero]⟩

theorem unit_map {B : Base} {V W : Type} [AddCommGroup V] [Module (Ql B.p) V] [AddCommGroup W] [Module (Ql B.p) W]
    (e : V ≃ₗ[Ql B.p] W) (T : Module.End (Ql B.p) V) (T' : Module.End (Ql B.p) W) (h : ∀ z, e (T z) = T' (e z))
    {x : V} (hx : x ∈ unitPart (B := B) T) : e x ∈ unitPart (B := B) T' := by
  unfold unitPart at hx ⊢
  exact Submodule.iSup_induction _ (motive := fun y => e y ∈ ⨆ a : {a : Ql B.p // ‖a‖ = 1}, T'.maxGenEigenspace a.1)
    hx (fun a y hy => Submodule.mem_iSup_of_mem a (maxGen_map e T T' h a.1 hy)) (by simp)
    (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz)

theorem nil_map {B : Base} {V W : Type} [AddCommGroup V] [Module (Ql B.p) V] [AddCommGroup W] [Module (Ql B.p) W]
    (e : V ≃ₗ[Ql B.p] W) (T : Module.End (Ql B.p) V) (T' : Module.End (Ql B.p) W) (h : ∀ z, e (T z) = T' (e z))
    {x : V} (hx : x ∈ nilPart (B := B) T) : e x ∈ nilPart (B := B) T' := by
  unfold nilPart at hx ⊢
  exact Submodule.iSup_induction _ (motive := fun y => e y ∈ ⨆ a : {a : Ql B.p // ‖a‖ < 1}, T'.maxGenEigenspace a.1)
    hx (fun a y hy => Submodule.mem_iSup_of_mem a (maxGen_map e T T' h a.1 hy)) (by simp)
    (fun y z hy hz => by rw [map_add]; exact Submodule.add_mem _ hy hz)

set_option maxHeartbeats 800000 in
theorem head : ArtinGalois.Fam.FiniteModelFinOrderOfComparison := by
  intro hA hB
  unfold FinModel0cF
  intro h1 h2 h3 h4 B D c W0 C hOK hS χ f0 hδ hor hEv hn hu I hI hfin hcomp
  obtain ⟨πU, hπ, hfi, hfk, c0, hc0⟩ := hA h1 h2 h3 h4 B D c W0 C hOK hS χ f0 hδ hor hEv hn hu I hI hfin hcomp
  obtain ⟨cc, hcc, o, wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, heq, hlev, g, hginj, hgT⟩ :=
    hB h1 h2 h3 h4 B D c W0 C hOK hS χ f0 hδ hor hEv hn hu I hI hfin hcomp πU hπ c0
  obtain ⟨rkZ, dZ, uZ, nZ, tZ, huZ, hnZ, htZ, hdd, hb, hcomm, hmod, eZ, heZ⟩ := hc0 cc hcc o
  refine ⟨wt, V, i1, i2, σ, Vp, i3, i4, ρ, e, U, Uw, hwt, hbij, heq, hlev, rkZ, dZ, InvertibleOperatorIndex D 0, NilpotentOperatorIndex D 0, hfi, hfk,
    uZ, nZ, tZ, huZ, hnZ, htZ, hdd, hb, hcomm, hmod, g ∘ₗ (eZ D.β).toLinearMap, ?_, ?_⟩
  · intro z hz hEz
    obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.mp hz
    have hz' : eZ D.β z ∈ (⨅ j, unitPart (B := B) (InvertibleOperatorFamilyAtLevel o D.β j)) ⊓ ⨅ k, nilPart (B := B) (TopNilpotentOperatorFamily o D.β k) :=
      Submodule.mem_inf.mpr ⟨Submodule.mem_iInf _ |>.mpr fun j =>
          unit_map (eZ D.β) _ _ (fun z => (heZ D.β).1 j z) (Submodule.mem_iInf _ |>.mp hz1 j),
        Submodule.mem_iInf _ |>.mpr fun k =>
          nil_map (eZ D.β) _ _ (fun z => (heZ D.β).2.1 k z) (Submodule.mem_iInf _ |>.mp hz2 k)⟩
    have h0 := hginj _ hz' hEz
    exact (eZ D.β).map_eq_zero_iff.mp h0
  · intro w j ϖ hϖ t hL φp hH z
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [(heZ D.β).2.2 w j z]
    exact hgT w j ϖ hϖ t hL φp hH _
end ArtinGaloisProofs.FiniteModelLevelZero

theorem ArtinGalois.Fam.finiteModelFinOrderOfComparison_holds : ArtinGalois.Fam.FiniteModelFinOrderOfComparison := ArtinGaloisProofs.FiniteModelLevelZero.head
