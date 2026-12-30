import Gln.ArtinConjecture.GaloisFields.Statements.FamilyHypotheses.UnramifiedHeckeOperator
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.UnramifiedParameter.SphericalVector
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CuspFormSpan.SphericalVector
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnramifiedOperators.LevelFiniteIndex
set_option autoImplicit false
set_option maxHeartbeats 800000
open Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SphericalIdempotentNonzero

section glob
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem unr_of_loc (hn : 0 < n) {w : RamanujanSelberg.Pl F} {φ : RamanujanSelberg.G F n → ℂ} (hc : RamanujanSelberg.IsCuspForm φ) (hs : ArtinGalois.Aut.Sph φ)
    {σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) n} (hσ : ArtinGalois.Aut.Loc w φ σ) (hS : (ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 σ).Sph) : ArtinGalois.Aut.Unr w φ := by
  obtain ⟨π, hu, hL⟩ : ∃ π : AutomorphicRepresentationsGL.Cusp F (Fin n), π.Unitary ∧ RamanujanSelberg.Link φ π := RamanujanSelberg.down F ⟨n, hn, φ, hc⟩
  obtain ⟨⟨m, pos, φ', c'⟩, e', hU, -⟩ := RamanujanSelberg.up F ⟨⟨n, π⟩, hn, hu⟩
  obtain rfl : m = n := e'
  have key : ∀ u a, RamanujanSelberg.Sat u φ a → RamanujanSelberg.Sat u φ' a := fun u a h => by
    obtain ⟨h1, h2⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F m φ π u hL).1 a h
    rw [← h2]
    exact hU u h1
  have hmem : φ' ∈ ArtinGalois.Aut.SatakeSpan φ :=
    Submodule.subset_span ⟨hs, c', Eventually.of_forall fun u a h => key u a h⟩
  obtain ⟨e, he⟩ := ArtinGaloisProofs.UnramifiedWeilDeligneSum.component_iso_local_of_linked hn hσ π hL
  obtain ⟨y, hy0, hy⟩ := hS
  have hP : (π.loc w).Sph :=
    ⟨e y, fun h => hy0 (e.injective (h.trans (map_zero e).symm)), fun k hk => by rw [← he, hy k hk]⟩
  exact ⟨hs, φ', hmem, c'.ne, _, hU w hP⟩

end glob

open ArtinGalois.Fam in
theorem go_iff {B : Base} (D : Datum B) (w : RamanujanSelberg.Pl D.K) {g : GL (Fin D.N) (w.adicCompletion D.K)} :
    g ∈ IntegralGeneralLinear₃ D w ↔ g ∈ RamanujanSelberg.KO w D.N := by
  rw [(RamanujanSelberg.hkL D.K D.N w).1, SymplecticTransfer.IntegralGLSubgroup]
  refine ⟨fun h => Subgroup.subset_closure ⟨fun i j => Valued.toNormedField.norm_le_one_iff.2 (h.1 i j),
    fun i j => Valued.toNormedField.norm_le_one_iff.2 (h.2 i j)⟩, fun h => ?_⟩
  exact (Subgroup.closure_le (K := IntegralGLAtPlace w)).2 (fun k hk => ⟨fun i j => Valued.toNormedField.norm_le_one_iff.1 (hk.1 i j),
    fun i j => Valued.toNormedField.norm_le_one_iff.1 (hk.2 i j)⟩) h

open ArtinGalois.Fam in
theorem mem_fix {x : LocalCorrespondence.LF} {n : ℕ} (σ : LocalCorrespondence.Irr x n) (S : Set (GL (Fin n) x.K)) (v : σ.V) :
    v ∈ FixedVectorsOfSet σ S ↔ ∀ g ∈ S, σ.π g v = v := by
  simp [FixedVectorsOfSet, Submodule.mem_iInf, sub_eq_zero]

end ArtinGaloisProofs.SphericalIdempotentNonzero

open ArtinGaloisProofs.SphericalIdempotentNonzero in
theorem ArtinGalois.Fam.unrLoc_holds : ArtinGalois.Fam.UnrLoc := by
  unfold ArtinGalois.Fam.UnrLoc
  intro B D c _ _ w _ u hu φ hc hs σ hσ T hT
  have hn : 0 < D.N := B.fp.out.pos
  obtain ⟨Rs, hR, hRu⟩ := reps w
  let a : ℂ := B.iC ((u : c.O) : DworkFamily.St.Ql B.p)
  have ha : a ≠ 0 := fun h => hu (Subtype.ext ((map_eq_zero_iff _ B.iC.injective).1 h))
  have hval : ∀ v, (T v : σ.V) = a • ∑ x ∈ Rs, σ.π x (v : σ.V) := fun v => by
    rw [hT Rs (fun x hx => by show (if x ∈ IntegralGeneralLinear₃ D w then u else 0) ≠ 0; rw [if_pos (hR x hx)]; exact hu)
      (fun y hy => hRu y (by by_contra h; exact hy (if_neg h))) v, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    show B.iC (((if x ∈ IntegralGeneralLinear₃ D w then u else 0 : c.O)) : DworkFamily.St.Ql B.p) • _ = _
    rw [if_pos (hR x hx)]
  have hK : RamanujanSelberg.KO w D.N = SymplecticTransfer.IntegralGLSubgroup w (Fin D.N) := (RamanujanSelberg.hkL D.K D.N w).1
  constructor
  · intro h0
    obtain ⟨v, hv⟩ : ∃ v, T v ≠ 0 := by
      by_contra h; push Not at h; exact h0 (LinearMap.ext h)
    have hfix : ∀ k ∈ IntegralGeneralLinear₃ D w, σ.π k (T v : σ.V) = (T v : σ.V) := by
      intro k hk
      rw [hval, map_smul, map_sum]
      congr 1
      choose f hf hf' using fun y (hy : y ∈ IntegralGeneralLinear₃ D w) => hRu y hy
      refine Finset.sum_bij (fun x hx => f (k * x) (ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul hk (hR x hx)))
        (fun x hx => (hf _ _).1) (fun x hx x' hx' e => ?_) (fun y hy => ?_) (fun x hx => ?_)
      · have h1 := (hf (k * x) (ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul hk (hR x hx))).2
        have h2 := (hf (k * x') (ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul hk (hR x' hx'))).2
        rw [← e] at h2
        have h3 := ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_mul_mem₂ (ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ h2) h1
        have h4 : x'⁻¹ * x ∈ Ucg (D := D) w := by simpa [mul_assoc] using h3
        exact ((hRu x (hR x hx)).unique ⟨hx, by simpa using ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_congruenceSubgroup⟩ ⟨hx', h4⟩)
      · have hky := ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul (ArtinGaloisProofs.BernsteinMaximalCompactElement.go_inv hk) (hR y hy)
        refine ⟨f (k⁻¹ * y) hky, (hf _ hky).1, (hf' _ _ y ⟨hy, ?_⟩).symm⟩
        have h3 := ArtinGaloisProofs.LocalLevelHeckeOperator.congruenceSubgroup_inv_mem₂ (hf _ hky).2
        simpa [mul_assoc] using h3
      · have h1 := (hf (k * x) (ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul hk (hR x hx))).2
        set z := f (k * x) (ArtinGaloisProofs.BernsteinMaximalCompactElement.go_mul hk (hR x hx))
        have h5 : σ.π (z⁻¹ * (k * x)) (v : σ.V) = (v : σ.V) :=
          (mem_fix σ _ _).1 v.2 _ h1
        calc σ.π k (σ.π x (v : σ.V)) = σ.π (z * (z⁻¹ * (k * x))) (v : σ.V) := by
              rw [mul_inv_cancel_left, map_mul, Module.End.mul_apply]
          _ = σ.π z (v : σ.V) := by rw [map_mul, Module.End.mul_apply, h5]
    have hS : (ArtinGaloisProofs.UnramifiedWeilDeligneSum.rp0 σ).Sph :=
      ⟨(T v : σ.V), fun h => hv (Subtype.ext h), fun k hk => hfix k ((go_iff D w).2 (hK ▸ hk))⟩
    obtain ⟨-, ψ, hψ, hne, b, hb⟩ := unr_of_loc hn hc hs hσ hS
    exact ⟨b, ψ, hψ, hne, hb⟩
  · rintro ⟨b, ψ, hψ, hne, hb⟩ h0
    obtain ⟨y', hy0', hy'⟩ := ArtinGaloisProofs.UnramifiedWeilDeligneSum.sph_of_unr hn hc ⟨hs, ψ, hψ, hne, b, hb⟩ hσ
    obtain ⟨y, hy0, hy⟩ : ∃ y : σ.V, y ≠ 0 ∧ ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin D.N), σ.π k y = y := ⟨y', hy0', hy'⟩
    have hyf : ∀ k ∈ IntegralGeneralLinear₃ D w, σ.π k y = y := fun k hk => hy k (hK ▸ (go_iff D w).1 hk)
    let v : FixedVectorsOfSet σ (Ucg (D := D) w) :=
      ⟨y, (mem_fix σ _ _).2 fun k hk => hyf k (ArtinGaloisProofs.BernsteinMaximalCompactElement.mem_GO_of_mem_Ucg hk)⟩
    have e := hval v
    rw [h0, LinearMap.zero_apply, Finset.sum_congr rfl (fun x hx => hyf x (hR x hx)), Finset.sum_const] at e
    obtain ⟨x, ⟨hx, -⟩, -⟩ := hRu 1 ArtinGaloisProofs.LocalLevelHeckeOperator.one_mem_integralPoints
    have hcard : Rs.card ≠ 0 := Finset.card_ne_zero_of_mem hx
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ZeroMemClass.coe_zero] at e
    exact (smul_ne_zero (mul_ne_zero ha (Nat.cast_ne_zero.2 hcard)) hy0) e.symm
