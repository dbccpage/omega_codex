import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.PicardGaloisEquivariance.EquivariantMapVanishing
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem equivariantMapVanishing_of (hC2 : C2) (hN1 : N1) (hN2 : N2) (hM9 : M9) (hD : DiscPointClassesDense) (hF : PicClassFixedByOpenSubgroup)
    (hS : PrimePowerMultiplesShrink) (hY : PicClassIsSystemLevel) : EquivariantMapVanishing := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Yx M τ S X hSr j hCt hEq hT
  have hAc : Ac b.j k τ := X.pl.1.1
  obtain ⟨k₀, hk₀⟩ := hM9 l Ω κ F b M k τ hAc
  obtain ⟨hkk, -, hM⟩ := hk₀ k₀ le_rfl
  have hGk : ∀ σ, IsIsometryFixingField k₀ σ → IsIsometryFixingField k σ := fun σ hσ => ⟨hσ.1, fun c hc => hσ.2 c (hkk hc)⟩
  have hM' := hM (fun σ hσ => hSr σ (hGk σ hσ))
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hρpos : 0 < ρ := lt_of_lt_of_le (inv_pos.2 (by exact_mod_cast (Fact.out : l.Prime).pos)) P.ul.2.2.1
  obtain ⟨ρ₀, hρ₀, ρ', hρ', hCt'⟩ := hCt
  obtain ⟨m, hm⟩ := hS l S.K S.C.toCe ρ ρ₀ Fact.out (norm_prime_cover_lt_one S.C) hρ1 hρ₀
  have hjg : ∀ σ, IsIsometryFixingField k σ → ∀ v, j (S.V.g σ v) = E.V.g σ (j v) := fun σ hσ v => by
    have := LinearMap.congr_fun (hEq σ hσ) v
    simpa using this
  have hC2E : ∀ v : E.toSv.Z, (∃ k' : FinitePadicSubfield l, ∀ σ, IsIsometryFixingField k' σ → IsInertiaElement₄ k σ → E.V.g σ v = v) → v = 0 := fun v hv =>
    (hC2 l f 0 k ρ R E.toSv.K P E.toSv.D E.toSv.C E.toSv.V v).1 hv
  have hmain : ∀ σ σ' (z : S.Z), IsIsometryFixingField k₀ σ → IsInertiaElement₄ k σ → IsIsometryFixingField k₀ σ' → IsInertiaElement₄ k σ' →
      j (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z)) = 0 := by
    intro σ σ' z hσ hIσ hσ' hIσ'
    refine system_eq_of_sub_mem_filtration hN2 Fact.out E.C.toCe (norm_prime_cover_lt_one E.C) _ 0 ρ' hρ' fun n => ?_
    obtain ⟨x, hx, hzx⟩ := hD l f r k ρ R Ω κ F P b M τ S X z (n + m) ρ hρpos
    obtain ⟨y, hy, hyN⟩ := hY l Ω κ F b M hAc.ff.1 hAc.ff.2.1 x hx (n + m)
    subst hyN
    let T : Pic Ω F →+ Pic Ω F :=
      (Pic.push (τ σ) - AddMonoidHom.id _).comp (Pic.push (τ σ') - AddMonoidHom.id _)
    have hT' : ∀ v, T v = Pic.push (τ σ) (Pic.push (τ σ') v - v) - (Pic.push (τ σ') v - v) := fun v => rfl
    have hyp305 : ∀ v, T v ∈ M.SameDiscClasses := fun v => by
      rw [hT']; exact (hM' σ σ' _ hσ').2 ⟨hσ, hIσ.2⟩ (hM' σ σ' v hσ').1
    have hYsy : (fun i => T (y i)) ∈ CompatibleDivisionSequences l (Pic Ω F) := mem_Sy_of_nsmul_succ_sub_eq_zero _ fun i => by
      rw [← map_nsmul, ← map_sub, nsmul_succ_sub_eq_zero_of_mem_Sy y hy i, map_zero]
    obtain ⟨z'', hz'', -⟩ := systemUniqueCoverPoint_holds l f r k ρ R Ω κ F B P b a ε E Yx M τ S X hSr _ hYsy fun i => hyp305 (y i)
    obtain ⟨k'', hk''⟩ := hF l r k Ω κ F b M τ S.D S.K S.C X (T (y 0)) (hyp305 (y 0))
    have hjz := equivariantMap_eq_zero_of_push_fixed hC2 hN1 hN2 S E Yx X hSr j hT hjg _ z'' hz'' k'' hk''
    have hL := at_secondDifference_sub_mem_G hN1 S X σ σ' (hGk σ hσ) (hGk σ' hσ') z z'' (n + m) (y (n + m)) hx hρpos hzx
      (hz'' (n + m))
    have e := splitting_at_eq_pow_nsmul_at_add S.C.toCe (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'') m n
    have hLn : S.at (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'') n ∈ S.C.toCe.G ρ₀ := by
      rw [show S.at (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'') n = _ from e]
      exact hm _ hL
    have e5 : j (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'') =
        j (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z)) := by
      rw [j.map_sub, hjz, sub_zero]
    have h5 : E.C.toCe.at (j (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'')) n ∈ E.C.toCe.G ρ' :=
      hCt' (S.V.g σ (S.V.g σ' z - z) - (S.V.g σ' z - z) - z'') n hLn
    rw [e5] at h5
    have e6 : E.C.toCe.at (0 : E.toSv.Z) n = 0 := rfl
    rw [e6, sub_zero]
    exact h5
  refine LinearMap.ext fun z => ?_
  show j z = 0
  have step1 : ∀ σ', IsIsometryFixingField k₀ σ' → IsInertiaElement₄ k σ' → E.V.g σ' (j z) = j z := by
    intro σ' hσ' hI'
    have h0 := hC2E (E.V.g σ' (j z) - j z) ⟨k₀, fun σ hσ hI => by
      have := hmain σ σ' z hσ hI hσ' hI'
      rw [j.map_sub, hjg σ (hGk σ hσ), j.map_sub, hjg σ' (hGk σ' hσ')] at this
      exact sub_eq_zero.1 this⟩
    exact sub_eq_zero.1 h0
  exact hC2E (j z) ⟨k₀, step1⟩
end PadicSections.G.LocalCurveModels
