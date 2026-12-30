import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.Descent
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.CappedGroupWeights.Multiplicities
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.SenOperatorExistence.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.OperatorExistence.FiniteDimension

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section
variable (p : ℕ) [Fact p.Prime]

abbrev inertiaActionProperty : Type 1 := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F], (H0 →* MulAut F) → Prop

def passesToQuotients (J : inertiaActionProperty p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E]
    [TotallyDisconnectedSpace E] (ρ' : H0 →* MulAut E) (π : F →* E), IsOpen (H0 : Set (padicInertiaSubgroup p)) →
    isJointlyContinuousAction p H0 F ρ → Continuous π → Function.Surjective π →
    (∀ (σ : H0) (z : F), π (ρ σ z) = ρ' σ (π z)) → J H0 F ρ → J H0 E ρ'

def passesToOpenSubgroups (J : inertiaActionProperty p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (V : Subgroup F) (H1 : Subgroup (padicInertiaSubgroup p)) (h : H1 ≤ H0) (ρ1 : H1 →* MulAut V),
    IsOpen (V : Set F) → IsOpen (H1 : Set (padicInertiaSubgroup p)) → isJointlyContinuousAction p H0 F ρ →
    (∀ (σ : H1) (v : V), ((ρ1 σ v : V) : F) = ρ ⟨σ, h σ.2⟩ v) → J H0 F ρ → J H1 V ρ1

def closedGroupWeights (J : inertiaActionProperty p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g : ℕ) (a b : Fin g → (⊤ : Subgroup F)) (s : ℤ → ℕ), Hyp p ρ a b s → J H0 F ρ → OnlyWeightsZeroOne p ρ

def cuspidalGroupWeights (J : inertiaActionProperty p) : Prop := ∀ (H0 : Subgroup (padicInertiaSubgroup p)) (F : Type) [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] (ρ : H0 →* MulAut F)
    (g n : ℕ) (α β : Fin g → F) (x : Fin n → F), MarkedGaloisHypotheses p H0 F ρ α β x →
    GaloisEigenclassElements p ρ ⊆ Cusp x → J H0 F ρ → OnlyWeightsZeroOne p ρ

section
variable {p} {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem weight_top_eq_zero_or_one (J : inertiaActionProperty p) (hQ : CappedQuotientExists p) (hU : CappedGroupUniformWeights p) (hJQ : passesToQuotients p J)
    (hWc : closedGroupWeights p J) (ρ : H0 →* MulAut F) {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hyp : MarkedGaloisHypotheses p H0 F ρ α β x) (hZ : GaloisEigenclassElements p ρ ⊆ Cusp x) (hJ : J H0 F ρ)
    (H : Subgroup (padicInertiaSubgroup p)) (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hHH0 : H ≤ H0) (k : ℤ)
    (φ : (⊤ : Subgroup F) → ℂ_[p]) (hφ0 : φ ≠ 0) (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) : k = 0 ∨ k = 1 := by
  have htop : IsOpen ((⊤ : Subgroup F) : Set F) := by rw [Subgroup.coe_top]; exact isOpen_univ
  rcases Nat.lt_or_ge g 2 with hg | hg
  · rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · exact AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.genus_zero_weights_zero_one p H0 F ρ 0 n α β x hyp rfl ⊤ H k φ htop hH hHH0 hφ0 hφ
    · by_contra hk
      push_neg at hk
      obtain ⟨Th, hTh⟩ := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.OpenSubgroupSenOperator.th_exists p H0 F ρ hyp.1 ⊤ htop
      haveI := AbsoluteGrothendieck.SenOperatorFreeProP.FreeSenOperatorExistence.th_fd (p := p) ρ hyp.1 ⊤ htop
      have hm := ((AbsoluteGrothendieck.ClosedSurfaceGroups.cappedGroupWeights_holds p H0 F ρ 1 n α β x hyp hZ le_rfl Th hTh).2.2 k hk.1 hk.2).1 rfl
      have hbot : Module.End.eigenspace Th (k : ℂ_[p]) = ⊥ := Submodule.finrank_eq_zero.1 hm
      let ψ : ContinuousPadicComplexHoms p (⊤ : Subgroup F) := ⟨φ, hφ.1⟩
      have hψ : Th ψ = (k : ℂ_[p]) • ψ := hTh H k ψ hH hHH0
        (fun _ _ _ => iff_of_true (Subgroup.mem_top _) (Subgroup.mem_top _)) hφ
      have hmem : ψ ∈ Module.End.eigenspace Th (k : ℂ_[p]) := Module.End.mem_eigenspace_iff.2 hψ
      rw [hbot, Submodule.mem_bot] at hmem
      exact hφ0 (congrArg Subtype.val hmem)
  · by_cases hk1 : k = 1
    · exact Or.inr hk1
    obtain ⟨E, _, _, _, _, _, _, ρ', π, a, b, hCd, hGS, hSS, hH2⟩ := hQ H0 F ρ g n α β x hyp hg
    obtain ⟨s, hUs⟩ := hU H0 F ρ g n α β x hyp hZ E ρ' π a b hCd hGS hSS hH2
    have hJE := hJQ H0 F ρ E ρ' π hyp.1.2.1 hyp.1.2.2.2.2.1 hCd.1 hCd.2.1 hCd.2.2.1 hJ
    have hW := hWc H0 E ρ' g a b s ⟨hGS, hSS, hH2, hUs⟩ hJE
    have htopE : IsOpen ((⊤ : Subgroup E) : Set E) := by rw [Subgroup.coe_top]; exact isOpen_univ
    obtain ⟨ψ, hψ0, hψ⟩ := exists_eigenHom_cappedGroup ρ ρ' π hCd.1 hCd.2.1 hCd.2.2.1 x hCd.2.2.2 H k φ hφ
      (fun c t => AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CappedGroupWeights.eigen_hom_kills_cusp_of_weight_ne_one p hyp ⊤ htop H hH hHH0 k hk1 φ hφ _
        ⟨c, t, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers _)⟩) hφ0
    exact hW ⊤ H k ψ htopE hH hHH0 hψ0 hψ

end
end
end AbsoluteGrothendieck.UniformWeights.CapQ
