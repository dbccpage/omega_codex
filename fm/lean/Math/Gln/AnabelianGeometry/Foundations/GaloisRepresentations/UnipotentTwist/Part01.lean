import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.WeilGroupCommutator.NonUnipotenceStatement
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TateModuleLift.StableActions
noncomputable section
open Classical Matrix
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis Fx)

set_option maxHeartbeats 800000 in
theorem LtL_nuI (hU4 : U4) (hK1 : K1) (hTM : ArtinSchreierPicard.TM) : GaloisEquivariantMaps := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X k₀ T φ θ ζ ζ' g hGc _hSc _hRs V0 hV0 io0 g0 hIc hg0 i hi j hj
  obtain ⟨-, hNl, -, hSr, n, u, u', N, hBl⟩ := hGc
  obtain ⟨_x, _y, _e, _J, _J', _h1, _h2, _h3, hLa⟩ := hU4 l f r k ρ R Ω κ F B P b a ε E Y M τ S X n u u' N hBl
  obtain ⟨hK1a, hK1b, -⟩ := hK1 l f r k ρ R Ω κ F B P b a ε E Y M τ S X hSr
  have hi0 : IsIsometryFixingField k₀ i := ⟨hi.1, fun c hc => hi.2 c (hNl.1 hc)⟩
  have hl0 : ((l : ℚ_[l])) ≠ 0 := by exact_mod_cast (Fact.out : l.Prime).ne_zero
  have hio : ∀ v : V0, io0 (g0 (some i) v) = S.V.g i (io0 v) := by
    intro v
    set yv : ℕ → Pic Ω F := fun n => Pic.push (τ i) (T.b (((l : ℚ_[l]) ^ n)⁻¹ • v.1)) with hyv
    have h1 : X.PicardSequenceMapsTo yv (S.V.g i (io0 v)) := hK1a i _ _ hi (hIc v)
    have h2 : X.PicardSequenceMapsTo yv (io0 (g0 (some i) v)) := by
      have h := hIc (g0 (some i) v)
      have e : (fun n => T.b (((l : ℚ_[l]) ^ n)⁻¹ • (g0 (some i) v).1)) = yv := by
        funext n
        rw [hyv, (hg0 v).2 i hi0, ← LinearMap.map_smul, ← map_torsion_basis_eq_matrix_apply hTM T (Pic.push (τ i))]
      rw [e] at h
      exact h
    have hw : (g0 (some i) v).1 ∈ V0 := (g0 (some i) v).2
    have hSy : yv ∈ CompatibleDivisionSequences l (Pic Ω F) := by
      simp only [CompatibleDivisionSequences, AddMonoidHom.mem_ker]
      funext n
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
        AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, hyv]
      have hs : (l : ℚ_[l]) * ((l : ℚ_[l]) ^ (n + 1))⁻¹ = ((l : ℚ_[l]) ^ n)⁻¹ := by
        rw [pow_succ, mul_inv, ← mul_assoc, mul_comm (l : ℚ_[l]), mul_assoc, mul_inv_cancel₀ hl0, mul_one]
      rw [← map_nsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, sub_eq_zero, hs]
    have hPf : ∀ n, yv n ∈ M.SameDiscClasses := by
      intro n
      have := ((hV0 _).1 hw).2 n
      rw [hyv]
      simp only
      rw [map_torsion_basis_eq_matrix_apply hTM T (Pic.push (τ i)), LinearMap.map_smul, ← (hg0 v).2 i hi0]
      exact this
    exact (hK1b yv hSy hPf).unique h2 h1
  induction hj using AddSubgroup.closure_induction with
  | mem j hj =>
    obtain ⟨j', hj', rfl⟩ := hj
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.comp_apply]
    rw [hio]
    exact LinearMap.congr_fun ((hLa j' hj').2.2.1 i hi) (io0 v)
  | zero => simp
  | add j j' _ _ h h' =>
    refine LinearMap.ext fun v => ?_
    have e1 := LinearMap.congr_fun h v
    have e2 := LinearMap.congr_fun h' v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, map_add] at e1 e2 ⊢
    rw [e1, e2]
  | neg j _ h =>
    refine LinearMap.ext fun v => ?_
    have e1 := LinearMap.congr_fun h v
    simp only [LinearMap.comp_apply, LinearMap.neg_apply, map_neg] at e1 ⊢
    rw [e1]

end PadicSections.G.LocalCurveModels
