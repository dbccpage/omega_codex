import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.TiltChordComparison.ModuloFiltration
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)

theorem eq_zero_of_mem_filtration_zero₂ {K : Type} [NormedCommRing K] (C : Ce K) {g : C.Q} (h : g ∈ C.G 0) : g = 0 := by
  have hle : C.G 0 ≤ ⊥ := by
    apply (AddSubgroup.closure_le ⊥).2
    rintro _ ⟨u, ⟨-, hu⟩, rfl⟩
    have h1 : u = 1 := by
      have h2 : ‖u - 1‖ = 0 := le_antisymm hu (norm_nonneg _)
      exact sub_eq_zero.1 (norm_eq_zero.1 h2)
    rw [h1, class_one_eq_zero]
    exact zero_mem _
  exact (AddSubgroup.mem_bot).1 (hle h)

theorem coverMapIsTiltChordMap_of_agreement (hN2 : N2) (hMq : TiltChordAgreementModFiltration) : CoverMapIsTiltChordMap := by
  intro l f r _ k ρ R Ω κ F B _ _ _ _ _ _ _ P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ z n
  obtain ⟨δ, hδ, hq⟩ := hMq l f r k ρ R Ω κ F B P b a ε E Y M τ S X U i u x y hx hy hτ hCo hNc jumpPattern_of_ne x' y' e J' hx' hy' hSh hUp φ hφ z
  have hp : l.Prime := Fact.out
  have hbe := Y.be
  have hβ : ∀ m, Y.β z m ∈ NearOriginSubgroup (algebraMap κ B a) 1 := ((hbe.2.1 (Y.β z)).1 ⟨z, rfl⟩).2
  have hSy : Y.β z ∈ CompatibleDivisionSequences l (Pt (algebraMap κ B a)) := ((hbe.2.1 (Y.β z)).1 ⟨z, rfl⟩).1
  have hadd : ∀ p ∈ NearOriginSubgroup (algebraMap κ B a) 1, ∀ p' ∈ NearOriginSubgroup (algebraMap κ B a) 1, φ (p + p') = φ p + φ p' := fun p hp p' hp' => by
    have h := eq_zero_of_mem_filtration_zero₂ U.C.toCe ((hφ.1 p hp).2.2 p' hp')
    rw [sub_sub, sub_eq_zero] at h
    exact h
  have hsm : ∀ (m : ℕ) (p : Pt (algebraMap κ B a)), p ∈ NearOriginSubgroup (algebraMap κ B a) 1 → φ (m • p) = m • φ p := by
    intro m p hp
    induction m with
    | zero =>
      have h := hadd 0 (zero_mem _) 0 (zero_mem _)
      rw [add_zero] at h
      have h2 : φ 0 + 0 = φ 0 + φ 0 := by rw [add_zero]; exact h
      simpa using (add_left_cancel h2).symm
    | succ m ih => rw [succ_nsmul, hadd _ (AddSubgroup.nsmul_mem _ hp m) _ hp, ih, succ_nsmul]
  have hG : ∀ m, φ (Y.β z m) ∈ U.C.toCe.G 1 := fun m => (hφ.1 _ (hβ m)).1
  have hsy : ∀ m, l • Y.β z (m + 1) = Y.β z m := fun m => by
    have h := congrFun (AddMonoidHom.mem_ker.1 hSy) m
    simpa [sub_eq_zero, LinearMap.funLeft] using h
  let s : U.C.toCe.Z l := ⟨fun m => ⟨φ (Y.β z m), hG m⟩, by
    apply AddMonoidHom.mem_ker.2
    funext m
    apply Subtype.ext
    simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, LinearMap.toAddMonoidHom_coe, LinearMap.funLeft_apply,
      AddMonoidHom.id_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, Function.comp, AddSubgroup.coe_sub,
      AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]
    rw [← hsm l _ (hβ _), hsy, sub_self]⟩
  have hl : ‖(l : U.K)‖ < 1 := by
    have hc : CharP κ l := (U.xt.1 i).2.1
    have h0 : (l : U.K) = 0 := by
      rw [← map_natCast U.C.c l, ← map_natCast (algebraMap κ B) l, CharP.cast_eq_zero, map_zero, map_zero]
    rw [h0, norm_zero]; exact zero_lt_one
  have heq := system_eq_of_sub_mem_filtration hN2 hp U.C.toCe hl (U.ψ (J' z)) s δ hδ hq
  rw [heq]

end PadicSections.G.LocalCurveModels
