import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.DiscAutomorphisms.Statement
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverVanishing.InertiaInvariants
noncomputable section
open Classical Filter Topology
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
section O6eA
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

theorem bundledCover_isUnit_of_principalUnit (S : Sv P r) {u : S.K} (hu : U1 u) : IsUnit u := by
  have : CompleteSpace S.K := S.C.toCe.um.2.1
  have h : ‖1 - u‖ < 1 := by rw [norm_sub_rev]; exact hu
  exact ⟨Units.oneSub (1 - u) h, by simp⟩

def BallSubgroupRestrict (S : Sv P r) (ψ : S.C.toCe.Q →+ S.C.toCe.Q) (hψ : ∀ g ∈ S.C.toCe.G 1, ψ g ∈ S.C.toCe.G 1) :
    S.C.toCe.G 1 →+ S.C.toCe.G 1 :=
  (ψ.comp (S.C.toCe.G 1).subtype).codRestrict _ (fun g => hψ g.1 g.2)

def CompatibleSeqMap (S : Sv P r) (ψ : S.C.toCe.Q →+ S.C.toCe.Q) (hψ : ∀ g ∈ S.C.toCe.G 1, ψ g ∈ S.C.toCe.G 1) :
    S.Z →+ S.Z :=
  ((AddMonoidHom.compLeft (BallSubgroupRestrict S ψ hψ) ℕ).comp (CompatibleDivisionSequences l (S.C.toCe.G 1)).subtype).codRestrict _ (fun z => by
    have hz : ∀ n, l • z.1 (n + 1) - z.1 n = 0 := fun n => by
      have := congrFun (AddMonoidHom.mem_ker.1 z.2) n
      simpa [LinearMap.funLeft] using this
    refine AddMonoidHom.mem_ker.2 (funext fun n => ?_)
    have := congrArg (BallSubgroupRestrict S ψ hψ) (hz n)
    simpa [LinearMap.funLeft, map_sub, map_nsmul] using this)

theorem exists_induced_map_on_classes (hN4 : N4) (S : Sv P r) (ζ : S.K ≃+* S.K) (hmo : S.C.toCe.IsContractingMorphism S.C.toCe ζ.toRingHom) :
    ∃ (ψ : S.C.toCe.Q →+ S.C.toCe.Q) (s' : Module.End ℚ_[l] S.Z),
      (∀ u, IsUnit u → ψ (S.C.toCe.cl u) = S.C.toCe.cl (ζ u)) ∧ (∀ σ0, ∀ g ∈ S.C.toCe.G σ0, ψ g ∈ S.C.toCe.G σ0) ∧
      ∀ z n, S.at (s' z) n = ψ (S.at z n) := by
  obtain ⟨_, hN⟩ := hN4 l S.K S.C.toCe (ck_norm_prime_lt_one S.C)
  have hN' := hN S.K S.C.toCe (ck_norm_prime_lt_one S.C)
  obtain ⟨ψ, h1, h2⟩ := hN'.1 ζ.toRingHom hmo
  have hlin := hN'.2 (CompatibleSeqMap S ψ (h2 1)) S.V.md.2.1 S.V.md.2.1
    ⟨1 / 2, by norm_num, 1 / 2, by norm_num, fun x n hx => h2 _ _ hx⟩
  exact ⟨ψ, { toFun := CompatibleSeqMap S ψ (h2 1), map_add' := (CompatibleSeqMap S ψ (h2 1)).map_add, map_smul' := fun c x => hlin c x },
    h1, h2, fun z n => rfl⟩

theorem levelComponent_eq_unitClass_map (S : Sv P r) (ζ : S.K ≃+* S.K) (ψ : S.C.toCe.Q →+ S.C.toCe.Q) (s' : Module.End ℚ_[l] S.Z)
    (h1 : ∀ u, IsUnit u → ψ (S.C.toCe.cl u) = S.C.toCe.cl (ζ u)) (h3 : ∀ z n, S.at (s' z) n = ψ (S.at z n)) :
    ∀ z n u, U1 u → S.at z n = S.C.toCe.cl u → S.at (s' z) n = S.C.toCe.cl (ζ u) := by
  intro z n u hu h
  rw [h3, h, h1 u (bundledCover_isUnit_of_principalUnit S hu)]

end O6eA
end PadicSections.G.LocalCurveModels
