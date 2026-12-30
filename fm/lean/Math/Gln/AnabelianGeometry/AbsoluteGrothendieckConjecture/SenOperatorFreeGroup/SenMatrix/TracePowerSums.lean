import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.TraceOfWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorFreeGroup.SenMatrix.TriangularTrace

namespace AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights Matrix

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem trace_pow_eq_sum_weights_pow {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) (V : Subgroup F) (e : ℕ) (g : Fin e → V) (hV : IsOpen (V : Set F))
    (hfree : IsFreeProPBasis p V e g) (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ)
    (T : Matrix (Fin e) (Fin e) ℂ_[p])
    (hT : ∀ φ ∈ crossedHomSubmodule p V ψ, ∀ (k : ℤ) (H : Subgroup (padicInertiaSubgroup p)), IsOpen (H : Set (padicInertiaSubgroup p)) →
        H ≤ H0 → (∀ σ : H0, (σ : padicInertiaSubgroup p) ∈ H → twistedEquivarianceDefect p ρ V σ k φ ∈ coboundarySubmodule p V ψ) →
        ∃ a : ℂ_[p], Matrix.vecMul (fun j => φ (g j)) T =
          (k : ℂ_[p]) • (fun j => φ (g j)) + a • (fun j => (ψ (g j) : ℂ_[p]) - 1))
    (hu : Matrix.vecMul (fun j => (ψ (g j) : ℂ_[p]) - 1) T = 0)
    (d : ℕ) (ks : Fin d → ℤ) (hW : HasCohomologyWeights p ρ V ψ d ks) (j : ℕ) (hj : 1 ≤ j) :
    Matrix.trace (T ^ j) = ∑ i, ((ks i : ℤ) : ℂ_[p]) ^ j := by
  obtain ⟨H, hHo, hHH0, _hK, φ, hφZ, hind, hspan, htw⟩ := hW
  have hex := ((free_basis_exists_homs p) F V e g hV hfree).2.2 ψ hψ
  set u : Fin e → ℂ_[p] := fun j => (ψ (g j) : ℂ_[p]) - 1 with hudef
  have hpsi := locallyConstant_char_sub_one_mem_crossedHomSubmodule V ψ hψ.1
  have hinj : ∀ f ∈ crossedHomSubmodule p V ψ, (∀ j, f (g j) = 0) → f = 0 := by
    intro f hf h0
    obtain ⟨f0, _, huniq⟩ := hex 0
    rw [huniq f ⟨hf, h0⟩, huniq 0 ⟨Submodule.zero_mem _, fun _ => rfl⟩]
  have hT' : ∀ i, ∃ a : ℂ_[p], (fun j => φ i (g j)) ᵥ* T =
      ((ks i : ℤ) : ℂ_[p]) • (fun j => φ i (g j)) + a • u :=
    fun i => hT (φ i) (hφZ i) (ks i) H hHo hHH0 (fun σ hσ => htw σ hσ i)
  choose a ha using hT'
  exact trace_pow_tri T (fun i j => φ i (g j)) u (fun i => ((ks i : ℤ) : ℂ_[p])) a ha hu
    (by
      intro c b hcb
      set f : V → ℂ_[p] := ∑ i, c i • φ i + b • (fun v => (ψ v : ℂ_[p]) - 1) with hfdef
      have hfZ : f ∈ crossedHomSubmodule p V ψ :=
        Submodule.add_mem _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hφZ i))
          (Submodule.smul_mem _ _ hpsi)
      have hf0 : f = 0 := hinj f hfZ fun j => by
        have := congrFun hcb j
        simpa [hfdef, Finset.sum_apply, hudef] using this
      have hc : c = 0 := by
        apply hind c
        have : ∑ i, c i • φ i = (-b) • (fun v => (ψ v : ℂ_[p]) - 1) := by
          rw [neg_smul, eq_neg_iff_add_eq_zero, ← hfdef, hf0]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      refine ⟨hc, ?_⟩
      simpa [hc] using hcb)
    (by
      intro v
      obtain ⟨f, ⟨hfZ, hfv⟩, _⟩ := hex v
      obtain ⟨c, hc⟩ := hspan f hfZ
      obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 hc
      refine ⟨c, b, funext fun j => ?_⟩
      have h1 := congrFun hb (g j)
      rw [← hfv j]
      simp only [Pi.smul_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul] at h1
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hudef]
      linear_combination -h1)
    j hj

end

end AbsoluteGrothendieck.SenOperatorFreeProP.SenMatrix
