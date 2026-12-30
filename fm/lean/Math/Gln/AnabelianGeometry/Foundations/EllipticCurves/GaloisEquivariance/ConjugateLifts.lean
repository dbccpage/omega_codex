import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.GaloisEquivariance.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section U4EB
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R} {r : ℕ}
  {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ} {M : GaussModel b F} {τ : Au l → ConstantPreservingAut₃ Ω F}
  {S : Sv P r} {a : κ} {ε : ℤˣ}

theorem galois_fixes_lift_parameter (E : El P b a ε) {σ : Au l} (hσ : IsIsometryFixingField k σ) : σ E.la.1 = E.la.1 :=
  hσ.2 _ (mem_field_of_mem_integerSubring₂ E.la.2)

theorem residueAut_algebraMap_param (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n) {σ : Au l} (hσ : IsIsometryFixingField k σ) :
    (InducedResidueAutomorphism M X.pl.1 σ hσ i).σ (algebraMap κ (M.Fb i) a) = algebraMap κ (M.Fb i) a := by
  obtain ⟨-, -, -, -, ⟨c0, hj, hr⟩, -, -⟩ := E.ok
  obtain ⟨c', h1, h2⟩ := X.pl.1.1.cst σ hσ c0.1
  have hc' : c' = c0.1 := by
    apply b.j.injective
    rw [h2, hj]
    exact galois_fixes_lift_parameter E hσ
  rw [hc'] at h1
  rw [← hr]
  exact componentResidueFieldEquiv_algebraMap_r M _ i i _ c0 c0 h1

theorem exists_aut_const_point_eq {L : Type} [Field L] [Algebra κ L] (s : ConstantPreservingAut₃ κ L) (hb : s.σ (algebraMap κ L a) = algebraMap κ L a)
    (c : Pt a) : ∃ c' : Pt a, AutomorphismOnPoints s _ hb (ct a c) = ct a c' := by
  rcases PadicSections.G.LtL_TR_A.co_cases c with rfl | ⟨x0, y0, h0⟩
  · exact ⟨0, by rw [PadicSections.G.LtL_T0_A.constantPoint_zero₂, map_zero]⟩
  · have h1 := co_automorphismOnPoints s _ hb (PadicSections.G.LtL_T0_A.coords_constantPoint (L := L) h0)
    obtain ⟨x1, hx1⟩ := s.keep x0
    obtain ⟨y1, hy1⟩ := s.keep y0
    rw [hx1, hy1] at h1
    obtain ⟨hns, -⟩ := h1
    have hns' : (LegendreAffineCurve (algebraMap κ κ a)).Nonsingular x1 y1 :=
      PadicSections.G.LtL_TR_A.legendre_nonsingular_of_algHom a (Algebra.ofId κ L) (by simpa using hns)
    rw [Algebra.algebraMap_self, RingHom.id_apply] at hns'
    refine ⟨WeierstrassCurve.Affine.Point.some x1 y1 hns', ?_⟩
    have h2 := PadicSections.G.LtL_T0_A.coords_constantPoint (L := L) (⟨hns', rfl⟩ : HasAffineCoordinates₂ (WeierstrassCurve.Affine.Point.some x1 y1 hns' : Pt a) x1 y1)
    have h3 : HasAffineCoordinates₂ (AutomorphismOnPoints s _ hb (ct a c)) (algebraMap κ L x1) (algebraMap κ L y1) := by
      have := co_automorphismOnPoints s _ hb (PadicSections.G.LtL_T0_A.coords_constantPoint (L := L) h0)
      rwa [hx1, hy1] at this
    exact PadicSections.G.LtL_TR_A.co_uniq h3 h2

theorem ev_expansion_galois_conj (X : ModelInDiscsAtInfinity M τ S.C) {σ : Au l} (hσ : IsIsometryFixingField k σ) (x : F) (j : Fin (r + 1)) (z : ℂ_[l]) :
    S.C.ev (X.ex ((τ σ).σ x)) j z = σ (S.C.ev (X.ex x) j (σ.symm z)) := by
  unfold Lr.ev
  rw [aut_map_tsum_of_norm_eq σ hσ.1]
  congr 1
  funext n
  rw [(X.xp.2.2 x).2.2.1 σ hσ j n, map_mul, map_pow, RingEquiv.apply_symm_apply]

theorem exists_near_galois_conj (X : ModelInDiscsAtInfinity M τ S.C) (E : El P b a ε) (i : Fin M.n) (v : PtL a (M.Fb i)) (x2 x3 : F)
    (hv : HasAffineCoordinates₂ v (M.red i x2) (M.red i x3)) (hfix : ∀ σ, IsIsometryFixingField k σ → (τ σ).σ x2 = x2 ∧ (τ σ).σ x3 = x3)
    {σ : Au l} (hσ : IsIsometryFixingField k σ) {c : Pt a} {p : Fin (r + 1) → ℂ_[l] → Pt E.la.1} {δ : ℝ}
    (hn : LiftsPointOnDiscs X E i (v + ct a c) p δ) :
    ∃ c' : Pt a, LiftsPointOnDiscs X E i (v + ct a c') (fun j z => GaloisPointMap σ (galois_fixes_lift_parameter E hσ) (p j (σ.symm z))) δ := by
  have hb := residueAut_algebraMap_param X E i hσ
  obtain ⟨c', hc'⟩ := exists_aut_const_point_eq (InducedResidueAutomorphism M X.pl.1 σ hσ i) hb c
  have hTv : AutomorphismOnPoints (InducedResidueAutomorphism M X.pl.1 σ hσ i) _ hb v = v := by
    refine automorphismOnPoints_eq_self_of_fixed _ hb v fun x y hxy => ?_
    obtain ⟨e1, e2⟩ := PadicSections.G.LtL_TR_A.co_eq hxy hv
    subst e1; subst e2
    refine ⟨?_, ?_⟩
    · show (InducedResidueAutomorphism M X.pl.1 σ hσ i).σ _ = _
      rw [← red_galois_eq_inducedResidueAutomorphism, (hfix σ hσ).1]
    · show (InducedResidueAutomorphism M X.pl.1 σ hσ i).σ _ = _
      rw [← red_galois_eq_inducedResidueAutomorphism, (hfix σ hσ).2]
  obtain ⟨hρδ, hδ1, x, hx, y, hy, hco, hj⟩ := hn
  have hV := fun z => ((X.pl.1.2 σ hσ).2.1 i z)
  have hsn : ∀ z, ‖σ.symm z‖ = ‖z‖ := fun z => by rw [← hσ.1 (σ.symm z), RingEquiv.apply_symm_apply]
  refine ⟨c', hρδ, hδ1, (τ σ).σ x, (hV x).2 hx, (τ σ).σ y, (hV y).2 hy, ?_, fun j => ⟨?_, ?_⟩⟩
  · have := co_automorphismOnPoints (InducedResidueAutomorphism M X.pl.1 σ hσ i) _ hb hco
    rw [map_add, hTv, hc', ← red_galois_eq_inducedResidueAutomorphism, ← red_galois_eq_inducedResidueAutomorphism] at this
    exact this
  · intro hne
    have h0 := (hj j).1 hne
    funext z
    simp only [h0, Pi.zero_apply, map_zero]
  · intro heq
    obtain ⟨hneg, hz⟩ := (hj j).2 heq
    refine ⟨fun n hn => ?_, fun z hz1 => ?_⟩
    · rw [(X.xp.2.2 x).2.2.1 σ hσ j n, (X.xp.2.2 y).2.2.1 σ hσ j n, (hneg n hn).1, (hneg n hn).2, map_zero]
      exact ⟨rfl, rfl⟩
    · obtain ⟨x', y', hc2, h1, h2⟩ := hz (σ.symm z) (by rw [hsn]; exact hz1)
      refine ⟨σ x', σ y', coords_galoisPointMap σ _ hc2, ?_, ?_⟩
      · rw [ev_expansion_galois_conj X hσ, ← map_sub, hσ.1]; exact h1
      · rw [ev_expansion_galois_conj X hσ, ← map_sub, hσ.1]; exact h2
end U4EB
end PadicSections.G.LocalCurveModels
