import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.AdelicSpheres
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.SmashProduct
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphereTwists.TateCollapse
import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PerfectRings.AdelicLine.Line
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Classical
open Function
namespace ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
open Ch
open Matrix NumberField
open ArtinSoluble.Z.K (Af Pl idem)
variable {p N d : ℕ} [Fact p.Prime] [StableData p] [Stable p] {E K G : Type} [Field E] [NumberField E] [IsTotallyComplex E] [Field K] [NumberField K]
  [IsTotallyComplex K] [Algebra E K] [Group G] [MulSemiringAction G K] [SMulCommClass G E K] {J : Type} [Fintype J] [DecidableEq J]

theorem comap_dual_of_form {Γ : Type} [Group Γ] (R : Γ →* GL J E) (B : LinearMap.BilinForm E (J → E)) (nd : B.SeparatingLeft)
    (inv : ∀ g x y, B ((R g).val *ᵥ x) ((R g).val *ᵥ y) = B x y) (L : Pic p (GL J E)) : Pic.comap R (Pic.comap EisensteinKronecker₂.dual L) = Pic.comap R L := by
  let M := GeneralLinearGroup.mkOfDetNeZero B.toMatrix' (separatingLeft_iff_det_ne_zero.1 nd.toMatrix₂')
  have (g : Γ) : M * R g = EisensteinKronecker₂.dual (R g) * M := by
    rw [← inv_mul_eq_iff_eq_mul, ← mul_assoc]
    exact Units.ext ((B.mul_toMatrix'_mul (R g).valᵀ (R g).val).trans (congrArg _ (LinearMap.ext₂ (inv g))))
  rw [← Pic.comap_comp]
  exact OrientedSphereDiagram.comap_eq_of_hom (u := R.toFunctor) (w := (EisensteinKronecker₂.dual.comp R).toFunctor) ⟨fun _ => M, fun _ _ => this⟩ L

theorem comap_dual_end (e : Matrix (Fin N) (Fin N) K ≃ₗ[E] J → E) (R : Sym₁ N K G →* GL J E)
    (eqv : ∀ g a, (R g).val *ᵥ e a = e (g.1.val * (g.2 • a) * g.1⁻¹.val)) (L : Pic p (GL J E)) : Pic.comap R (Pic.comap EisensteinKronecker₂.dual L) = Pic.comap R L := by
  obtain ⟨B, h⟩ : ∃ B : LinearMap.BilinForm E (J → E), ∀ a b, B (e a) (e b) = Algebra.trace E K (a * b).trace :=
    ⟨LinearMap.BilinForm.congr e ((LinearMap.mul E _).compr₂ (Algebra.trace E K ∘ₗ traceLinearMap (Fin N) E K)), by simp⟩
  refine comap_dual_of_form R B (e.surjective.forall.2 fun a z => e.map_eq_zero_iff.2 ?_) (fun g => e.surjective.forall₂.2 fun a b => ?_) L
  · ext i j
    exact (traceForm_nondegenerate E K).1 _ fun x => by simpa [h, trace_mul_single] using z (e (single j i x))
  · rw [eqv, eqv, h, h, ← Algebra.trace_eq_of_algEquiv (MulSemiringAction.toAlgEquiv E K g.2) (a * b).trace]
    refine congrArg _ (.trans ?_ ((trace_units_conj g.1 (g.2 • a * g.2 • b)).trans ?_))
    · simp only [mul_assoc, Units.inv_mul_cancel_left]
    · simp [Matrix.trace, Matrix.mul_apply]

variable (E) in
theorem exists_nonreal : ∃ j : E, ∀ φ : E →+* ℂ, starRingEnd ℂ (φ j) ≠ φ j :=
  let b := Field.powerBasisOfFiniteOfSeparable ℚ E
  ⟨b.gen, fun φ h => IsTotallyComplex.complexEmbedding_not_isReal φ
    (congrArg AlgHom.toRingHom (b.algHom_ext (f := (ComplexEmbedding.conjugate φ).toRatAlgHom) (g := φ.toRatAlgHom) h))⟩

open Ch.PD HermitianFamily in
theorem comap_ratTw_univ (e : Matrix (Fin N) (Fin N) K ≃ₗ[E] J → E) (R : Sym₁ N K G →* GL J E)
    (eqv : ∀ g a, (R g).val *ᵥ e a = e (g.1.val * (g.2 • a) * g.1⁻¹.val)) : Pic.comap R (ratTw p J .univ) = hermTw p N K G ^ 2 := by
  obtain ⟨j, hj⟩ := exists_nonreal E
  let ρ : Representation ℤ (Sym₁ N K G) (J → E) :=
    ⟨⟨fun g => (R g).val.mulVecLin.restrictScalars ℤ, LinearMap.ext (by simp)⟩, fun _ _ => LinearMap.ext (by simp)⟩
  let b := Pi.basis fun _ : J => integralBasis E
  have int (a : E) : a • 1 ∈ PerfectRings.AdelicHalfLine.lat (E := E) .univ ↔ a ∈ Submodule.span ℤ (.range (integralBasis E)) := by
    rw [mem_span_integralBasis, ← PerfectRings.AdelicHalfLine.hl_algebraMap, PerfectRings.AdelicHalfLine.hl_mem]
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := ArtinSoluble.Z.K.Ad.of_alg_mem fun w => h w trivial
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩ w -; exact ArtinSoluble.Z.K.Ad.alg_mem x w
  have key (g x Q) : lie (e.symm (ρ g x)) (hfRep symSemi g Q) = hfRep symSemi g (lie (e.symm x) Q) := lie_hfRep _ _ (fun v => by
    obtain ⟨a, rfl⟩ := e.surjective x
    change e.symm ((R g).val *ᵥ e a) *ᵥ (g.1.val *ᵥ g.2 • v) = _
    rw [eqv, e.symm_apply_apply, e.symm_apply_apply, mulVec_mulVec, Units.inv_mul_cancel_right, ← mulVec_mulVec]
    exact congrArg (g.1.val *ᵥ ·) (funext ((MulSemiringAction.toRingHom G K g.2).map_mulVec a v)).symm) Q
  rw [sq, hermTw, ← linTw_prod, ratTw, ← Pic.comap_comp]
  refine Frame.tw_real (ρ := ρ) _ _ (.mk' (fun a i => a i • 1) fun _ _ => funext fun _ => add_smul _ _ _) (fun g a => funext fun i => Subtype.ext ?_)
    (DenseRange.piMap fun _ => PerfectRings.AdelicHalfLine.dense _) b (.pi .univ fun _ => (PerfectRings.AdelicHalfLine.lat .univ).1) (isCompact_univ_pi fun _ => PerfectRings.AdelicHalfLine.compact_lat _)
    (isOpen_set_pi Set.finite_univ fun _ _ => (PerfectRings.AdelicHalfLine.lat _).isOpen) (fun a => ?_) ((lie₂ (algebraMap E K j)).comp e.symm.toAddMonoidHom)
    (C := pos K N) convex_pos (fun Q m => ?_) (hfRep symSemi · 1) (fun _ => hfRep_pos _ _ one_mem_pos) fun γ g a => ?_
  · rw [adRep_apply]
    change (∑ t, (R g).val i t * a t) • idem (.univ : Set (Pl E)) = ∑ t, algebraMap E (Af E) ((R g).val i t) * a t • idem .univ
    simp only [Finset.sum_smul, mul_smul, ← Algebra.smul_def]
  · simp [AddSubgroup.mem_pi, int, Module.Basis.mem_span_iff_repr_mem, b, Sigma.forall]
  · let F := (lie₂ (algebraMap E K j)).comp e.symm.toAddMonoidHom
    refine ⟨basisOfTopLeSpanOfCardEqFinrank (fun i => F (b i) Q) ?_ ?_, fun _ => by rw [coe_basisOfTopLeSpanOfCardEqFinrank]⟩
    · rw [← span_lie₂ (fun φ => hj (φ.comp (algebraMap E K))) m, Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := e.symm.surjective a
      change F x Q ∈ _
      rw [← b.sum_repr x, map_sum, LinearMap.sum_apply]
      refine sum_mem fun i _ => ?_
      rw [← Rat.cast_id (b.repr x i), map_ratCast_smul F ℚ ℝ]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [← finrank_hf₂, (e.restrictScalars ℚ).finrank_eq, Module.finrank_eq_card_basis b]
  · rw [map_mul]
    exact Prod.ext (key γ a _) (by simpa [ρ, lie₂, mulVec_smul] using key γ (j • a) (hfRep symSemi g 1))

theorem comap_ratTw_end (e : Matrix (Fin N) (Fin N) K ≃ₗ[E] J → E) (R : Sym₁ N K G →* GL J E)
    (eqv : ∀ g a, (R g).val *ᵥ e a = e (g.1.val * (g.2 • a) * g.1⁻¹.val)) {P : Set (Pl E)} (du : Pic.comap EisensteinKronecker₂.dual (ratTw p J P) = ratTw p J Pᶜ) :
    Pic.comap R (ratTw p J Pᶜ) = hermTw p N K G := Pic.sq_injective <| by
  rw [← comap_ratTw_univ e R eqv, ← ratTw_mul_compl p J P, map_mul, ← comap_dual_end e R eqv (ratTw p J P), du, sq]

end ArtinAllFields.SphereSpectrum.OrientedSphereDiagram
