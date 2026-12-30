import Gln.ArtinConjecture.GaloisFields.Families.EtaleNeighbourhood.DominatingComponent
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
open scoped TensorProduct
noncomputable section
namespace ArtinGaloisProofs.f6_63u
open ArtinGalois.Fam

section
variable {B : Base} {D : Datum B} {c : Coef B} {H : Type} {C : Cx D c H} {b : Bse D c}
  {B' : Type} [CommRing B'] [Algebra b.A B'] {A2 : Type} [CommRing A2] {f2 : A2 →+* B'} {I : Ideal A2}
  {θ : bT D c →+* A2 ⧸ I} {e : List (bT D c × A2)} {s2 : bS D c →+* A2}

theorem assemble (hC : C.FamilyComplexHypotheses) (hF : OccurringPointsClosed) (hdesc : EtaleDescentAlongEtale) [IsNoetherianRing b.A] [Module.Finite b.A (b.X C)]
    [IsDomain B'] [Algebra.Etale b.A B'] [IsReduced (B' ⊗[b.A] b.X C)]
    (hs2 : ∀ s, f2 (s2 s) = algebraMap b.A B' (b.s s)) (hb : SectionHypotheses C θ e s2) (hI0 : ∀ x ∈ I, f2 x = 0)
    (hθS : θ.comp (levelwiseAlgebraMap D c) = (Ideal.Quotient.mk I).comp s2)
    (hesum : (e.map fun p => (Ideal.Quotient.mk I) p.2 * θ p.1).sum = 1)
    (UD : ∀ {L L' : Type} [Field L] [Field L'] (ι : L →+* L') (y : bT D c →+* L),
      C.IsUnobstructed₂ D.β (ι.comp y) → C.IsUnobstructed₂ D.β y)
    (Kq : Type) [Field Kq] (z0 : B' ⊗[b.A] b.X C →+* Kq) (hz0 : z0 (Eel C b f2 e) ≠ 0) :
    ∃ g : b.X C, z0 (Algebra.TensorProduct.includeRight g) ≠ 0 ∧ Algebra.Etale b.A (Localization.Away g) ∧
      ∀ (L' : Type) [Field L'] (y' : b.X C →+* L'), y' g ≠ 0 →
        C.Simple D.β (b.pt C y') ∧
          ((∀ (L : Type) [Field L] (ψ : A2 ⧸ I →+* L), C.IsUnobstructed₂ D.β (ψ.comp θ)) → C.IsUnobstructed₂ D.β (b.pt C y')) := by
  classical
  obtain ⟨Θb, hΘb⟩ := theta_exists (C := C) hC hF hI0 hθS hs2 hesum hb
  haveI hEt := sect_et hC hF hs2 hb hI0 hesum Θb hΘb
  obtain ⟨𝔮0, h𝔮0, hm0⟩ := ker_ideal z0
  obtain ⟨g, hg, hXg⟩ := hdesc b.A B' (b.X C) 𝔮0
    ⟨Eel C b f2 e, fun h => hz0 ((hm0 _).1 h), hEt⟩
  haveI := hXg
  have hg' : z0 (Algebra.TensorProduct.includeRight g) ≠ 0 := fun h => hg (by
    rw [Ideal.mem_comap]; exact (hm0 _).2 h)
  have hUo := img_open (C := C) (b := b) (f2 := f2) (e := e)
  set U := (PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom) ''
      {P | Eel C b f2 e ∉ P.asIdeal} with hU
  have hq : PrimeSpectrum.comap (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom
      ⟨𝔮0, h𝔮0⟩ ∈ U := ⟨_, fun h => hz0 ((hm0 _).1 h), rfl⟩
  obtain ⟨_, ⟨g3, rfl⟩, hq3, hsub⟩ := PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hq hUo
  have hg3 : z0 (Algebra.TensorProduct.includeRight g3) ≠ 0 := by
    intro h
    exact (PrimeSpectrum.mem_basicOpen _ _).1 hq3 (by
      rw [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]; exact (hm0 _).2 h)
  refine ⟨g * g3, by rw [map_mul, map_mul]; exact mul_ne_zero hg' hg3, away_mul_etale g g3, ?_⟩
  intro L' _ y' hy'
  haveI hQ' : (RingHom.ker y').IsPrime := RingHom.ker_isPrime y'
  have hy3 : y' g3 ≠ 0 := fun h => hy' (by rw [map_mul, h, mul_zero])
  obtain ⟨P, hP, hPe⟩ := hsub ((PrimeSpectrum.mem_basicOpen _ (⟨RingHom.ker y', hQ'⟩ : PrimeSpectrum (b.X C))).2
    (fun h => hy3 (RingHom.mem_ker.1 h)))
  obtain ⟨K, _, z1, hz1⟩ := exists_point P.asIdeal
  have hzE : z1 (Eel C b f2 e) ≠ 0 := fun h => hP ((hz1 _).1 h)
  obtain ⟨ψ, -, hψθ, hsimp⟩ := pt_fac hC hF hs2 hb K z1 hzE
  have hker : ∀ x, x ∈ RingHom.ker y' ↔ (z1.comp (Algebra.TensorProduct.includeRight).toRingHom) x = 0 := by
    intro x
    rw [RingHom.comp_apply, hz1]
    have h' : Ideal.comap (Algebra.TensorProduct.includeRight (R := b.A) (A := B') (B := b.X C)).toRingHom P.asIdeal =
        RingHom.ker y' := by
      have := congrArg PrimeSpectrum.asIdeal hPe
      rwa [PrimeSpectrum.comap_asIdeal] at this
    rw [← h', Ideal.mem_comap]
  obtain ⟨ι', hι'⟩ := res_lift (RingHom.ker y') y' (fun _ => RingHom.mem_ker)
  obtain ⟨κ1, hκ1⟩ := res_lift (RingHom.ker y') (z1.comp (Algebra.TensorProduct.includeRight).toRingHom) hker
  have e1 : b.pt C y' = ι'.comp (b.pt C (algebraMap (b.X C) (RingHom.ker y').ResidueField)) := by
    rw [← pt_comp, hι']
  have e2 : b.pt C (z1.comp (Algebra.TensorProduct.includeRight).toRingHom) =
      κ1.comp (b.pt C (algebraMap (b.X C) (RingHom.ker y').ResidueField)) := by
    rw [← pt_comp, hκ1]
  refine ⟨?_, fun hUn => ?_⟩
  · rw [e1, simple_comp C hC]
    rw [e2, simple_comp C hC] at hsimp
    exact hsimp
  · have h1 := hUn K ψ
    rw [hψθ, e2] at h1
    rw [e1]
    exact unobstructed_comp C ι' _ D.β hC (UD κ1 _ h1)

end
end ArtinGaloisProofs.f6_63u
